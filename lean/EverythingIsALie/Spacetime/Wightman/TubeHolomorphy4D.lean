/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.WightmanTubeAndJost
import EverythingIsALie.Spacetime.Wightman.WightmanAxioms4D
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Multivariable Tube Holomorphy, Real-Boundary Identity Theorems, and Extended-Tube Connectedness

Shared complex-analytic foundation for the 4D Reeh–Schlieder theorem and Jost's dynamical CPT
theorem on `ForwardTube n` and `ExtendedTube n`:

1. **1D Upper Half-Plane Real-Boundary Identity (`eqOn_zero_upperHalfPlane_of_real_interval_zero`):**
   Via Morera's theorem (`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn`) and
   Cauchy–Goursat, a function holomorphic on `{w : ℂ | 0 < w.im}` that vanishes continuously on a
   nonempty open real interval `(a, b)` vanishes identically on `{w | 0 < w.im}`.
2. **Multivariable Holomorphic Identity Theorems:** Uniqueness on open convex domains, open
   connected domains, real-open subsets (via polydisk coordinate induction), and the real boundary
   of `ForwardTube n` (`forwardTube_identity_of_real_open_zero`, `forwardTube_real_boundary_eq_zero`).
3. **Connectedness of `SL(2, ℂ)` and `ExtendedTube n`:** Elementary shear, diagonal, and rotation
   paths prove `IsPathConnected (Set.univ : Set SL2C)`, yielding `IsConnected (ExtendedTube n)`
   and the Jost-point uniqueness theorem `extendedTube_identity_of_jost_zero`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Cone Bridges and Tube Definitions -/

lemma closedForwardCone_eq : Spacetime.Wightman.ClosedForwardCone = Spacetime.WightmanTube.ClosedForwardCone := by
  ext p; simp [Spacetime.Wightman.ClosedForwardCone, Spacetime.WightmanTube.ClosedForwardCone, minkNormSq_eq, minkowskiQuad]
lemma openForwardCone_eq : Spacetime.Wightman.OpenForwardCone = Spacetime.WightmanTube.ForwardCone := by
  ext y; simp [Spacetime.Wightman.OpenForwardCone, Spacetime.WightmanTube.ForwardCone, minkNormSq_eq, minkowskiQuad]
/-- Closed `n`-point forward tube `{ z ∈ (ℂ⁴)^n | ∀ k, Im(z_k) ∈ V̄₊ }`. -/
def ClosedForwardTube (n : ℕ) : Set (Fin n → (Fin 4 → ℂ)) :=
  { z | ∀ k, imVec (z k) ∈ Spacetime.WightmanTube.ClosedForwardCone }
/-- Product of `n` closed forward light cones `(V̄₊)^n ⊆ (ℝ⁴)^n`. -/
def ClosedForwardConeConfig (n : ℕ) : Set (Fin n → Momentum) :=
  { p | ∀ k, p k ∈ Spacetime.WightmanTube.ClosedForwardCone }
lemma forwardTube_subset_closedForwardTube (n : ℕ) :
    Spacetime.WightmanTube.ForwardTube n ⊆ ClosedForwardTube n :=
  fun _ hz k => forwardCone_subset_closedForwardCone (hz k)
lemma ofRealConfig_mem_closedForwardTube {n : ℕ} (x : Fin n → (Fin 4 → ℝ)) :
    ofRealConfig x ∈ ClosedForwardTube n := fun k => by
  rw [show imVec (ofRealConfig x k) = 0 by ext μ; simp [imVec, ofRealConfig, ofRealVec]]
  exact ⟨le_rfl, by simp [minkowskiQuad]⟩
lemma continuous_ofRealConfig (n : ℕ) : Continuous (ofRealConfig (n := n)) :=
  continuous_pi fun k => continuous_pi fun μ =>
    Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply k))
lemma closedForwardConeConfig_measurable (n : ℕ) :
    MeasurableSet (ClosedForwardConeConfig n) := by
  rw [show ClosedForwardConeConfig n =
      ⋂ k : Fin n, (fun p : Fin n → Momentum => p k) ⁻¹' Spacetime.WightmanTube.ClosedForwardCone by
    ext p; simp [ClosedForwardConeConfig]]
  exact MeasurableSet.iInter fun k =>
    isClosed_closedForwardCone.measurableSet.preimage (measurable_pi_apply k)

/-! ### Section 2: 1D Upper Half-Plane Real-Boundary Identity via Morera's Theorem -/

/-- Open upper half-plane `{ w : ℂ | 0 < w.im }`. -/
def upperHalfPlaneSet : Set ℂ := { w | 0 < w.im }

private lemma rectInt_zero_of_im_nonpos {G : ℂ → ℂ} {z w : ℂ}
    (hG0 : ∀ u : ℂ, u.im ≤ 0 → G u = 0) (hz : z.im ≤ 0) (hw : w.im ≤ 0) :
    Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G = 0 := by
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq,
    intervalIntegral.integral_congr (fun _ _ => hG0 _ (by simp [hz])),
    intervalIntegral.integral_congr (fun _ _ => hG0 _ (by simp [hw])),
    intervalIntegral.integral_congr (fun _ hy => hG0 _ (by simp; exact hy.2.trans (max_le hz hw))),
    intervalIntegral.integral_congr (fun _ hy => hG0 _ (by simp; exact hy.2.trans (max_le hz hw)))]
  simp

private lemma rectInt_zero_of_im_nonneg {G : ℂ → ℂ} {z w : ℂ} {U : Set ℂ}
    (hrect : Complex.Rectangle z w ⊆ U) (hcont : ContinuousOn G U)
    (hdiff : DifferentiableOn ℂ G upperHalfPlaneSet) (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G = 0 := by
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
  exact Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G z w
    (hcont.mono hrect) (hdiff.mono fun _ hu => lt_of_le_of_lt (le_min hz hw) hu.2.1)

private lemma rectInt_split_at_zero {G : ℂ → ℂ} {z w : ℂ}
    (hcont_w : ContinuousOn (fun y : ℝ => G (w.re + y * I)) (Set.uIcc z.im w.im))
    (hcont_z : ContinuousOn (fun y : ℝ => G (z.re + y * I)) (Set.uIcc z.im w.im))
    (h0_mem : (0 : ℝ) ∈ Set.uIcc z.im w.im)
    (hreal0 : ∀ x ∈ Set.uIcc z.re w.re, G (x + (0 : ℝ) * I) = 0) :
    Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G =
      (Complex.wedgeIntegral z (w.re + (0 : ℝ) * I) G +
        Complex.wedgeIntegral (w.re + (0 : ℝ) * I) z G) +
      (Complex.wedgeIntegral (z.re + (0 : ℝ) * I) w G +
        Complex.wedgeIntegral w (z.re + (0 : ℝ) * I) G) := by
  have hw1 : IntervalIntegrable (fun y : ℝ => G (w.re + y * I)) volume z.im 0 :=
    (hcont_w.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem)).intervalIntegrable
  have hw2 : IntervalIntegrable (fun y : ℝ => G (w.re + y * I)) volume 0 w.im :=
    (hcont_w.mono (Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc)).intervalIntegrable
  have hz1 : IntervalIntegrable (fun y : ℝ => G (z.re + y * I)) volume z.im 0 :=
    (hcont_z.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem)).intervalIntegrable
  have hz2 : IntervalIntegrable (fun y : ℝ => G (z.re + y * I)) volume 0 w.im :=
    (hcont_z.mono (Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc)).intervalIntegrable
  have hmid : (∫ x : ℝ in z.re..w.re, G (x + (0 : ℝ) * I)) = 0 := by
    rw [intervalIntegral.integral_congr hreal0]; simp
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq, Complex.wedgeIntegral_add_wedgeIntegral_eq,
    Complex.wedgeIntegral_add_wedgeIntegral_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_self, add_zero, Complex.add_im, Complex.mul_im, mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals hw1 hw2,
    ← intervalIntegral.integral_add_adjacent_intervals hz1 hz2, hmid]
  ring

/-- **1D Real-Boundary Identity Theorem (via Morera's Theorem):** If `g : ℂ → ℂ` is holomorphic on
`{w | 0 < w.im}`, continuous up to an open real interval `(a, b)`, and vanishes on `(a, b)`, then
`g = 0` identically on `{w | 0 < w.im}`. -/
theorem eqOn_zero_upperHalfPlane_of_real_interval_zero {g : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hdiff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hcont : ContinuousOn g (upperHalfPlaneSet ∪ { w : ℂ | w.im = 0 ∧ w.re ∈ Set.Ioo a b }))
    (hzero : ∀ t ∈ Set.Ioo a b, g (t : ℂ) = 0) :
    ∀ w ∈ upperHalfPlaneSet, g w = 0 := by
  let U : Set ℂ := { w : ℂ | w.re ∈ Set.Ioo a b }
  let G : ℂ → ℂ := fun w => if 0 < w.im then g w else 0
  have hU_open : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy r s hr hs hrs => by
    change (r • x + s • y).re ∈ Set.Ioo a b
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact convex_Ioo a b hx hy hr hs hrs
  have hG0 : ∀ u : ℂ, u.im ≤ 0 → G u = 0 := fun u hu => if_neg (not_lt.mpr hu)
  have hG_diff_pos : DifferentiableOn ℂ G upperHalfPlaneSet := hdiff.congr fun u hu => if_pos hu
  have hpos_open : IsOpen upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hG_cont : ContinuousOn G U := by
    intro w hw
    rcases lt_trichotomy (0 : ℝ) w.im with hpos | h0 | hneg
    · exact ((hdiff.continuousOn.continuousAt (hpos_open.mem_nhds hpos)).congr
        (Filter.eventually_of_mem (hpos_open.mem_nhds hpos) fun u hu => (if_pos hu).symm)).continuousWithinAt
    · have hw_im : w.im = 0 := h0.symm
      have hgw : g w = 0 := by rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [hw_im])]; exact hzero w.re hw
      rw [ContinuousWithinAt, hG0 w (le_of_eq hw_im), Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hcont w (Or.inr ⟨hw_im, hw⟩)) ε hε
      refine ⟨δ, hδ, fun u _ hu => ?_⟩
      by_cases hu_pos : 0 < u.im
      · simp only [G, if_pos hu_pos, ← hgw]; exact hball (Or.inl hu_pos) hu
      · simp [G, if_neg hu_pos, hε]
    · exact (continuousAt_const.congr (Filter.eventually_of_mem
        ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg) fun u hu => (hG0 u hu.le).symm)).continuousWithinAt
  have hG_cons : Complex.IsConservativeOn G U := by
    intro z w hrect; rw [← add_eq_zero_iff_eq_neg]
    rcases le_total 0 z.im with hz | hz <;> rcases le_total 0 w.im with hw | hw
    · exact rectInt_zero_of_im_nonneg hrect hG_cont hG_diff_pos hz hw
    · have h0_mem : (0 : ℝ) ∈ Set.uIcc z.im w.im := by rw [Set.uIcc_of_ge (hw.trans hz)]; exact ⟨hw, hz⟩
      have hsub1 : Complex.Rectangle z (w.re + (0 : ℝ) * I) ⊆ U := fun u hu =>
        hrect ⟨by simpa using hu.1, Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem (by simpa using hu.2)⟩
      have hcw : ContinuousOn (fun y : ℝ => G (w.re + y * I)) (Set.uIcc z.im w.im) :=
        hG_cont.comp (by fun_prop) fun y hy => hrect ⟨by simp, by simpa using hy⟩
      have hcz : ContinuousOn (fun y : ℝ => G (z.re + y * I)) (Set.uIcc z.im w.im) :=
        hG_cont.comp (by fun_prop) fun y hy => hrect ⟨by simp, by simpa using hy⟩
      rw [rectInt_split_at_zero hcw hcz h0_mem (fun _ _ => hG0 _ (by simp)),
        rectInt_zero_of_im_nonneg hsub1 hG_cont hG_diff_pos hz (by simp),
        rectInt_zero_of_im_nonpos hG0 (by simp) hw, add_zero]
    · have h0_mem : (0 : ℝ) ∈ Set.uIcc z.im w.im := by rw [Set.uIcc_of_le (hz.trans hw)]; exact ⟨hz, hw⟩
      have hsub2 : Complex.Rectangle (z.re + (0 : ℝ) * I) w ⊆ U := fun u hu =>
        hrect ⟨by simpa using hu.1, Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc (by simpa using hu.2)⟩
      have hcw : ContinuousOn (fun y : ℝ => G (w.re + y * I)) (Set.uIcc z.im w.im) :=
        hG_cont.comp (by fun_prop) fun y hy => hrect ⟨by simp, by simpa using hy⟩
      have hcz : ContinuousOn (fun y : ℝ => G (z.re + y * I)) (Set.uIcc z.im w.im) :=
        hG_cont.comp (by fun_prop) fun y hy => hrect ⟨by simp, by simpa using hy⟩
      rw [rectInt_split_at_zero hcw hcz h0_mem (fun _ _ => hG0 _ (by simp)),
        rectInt_zero_of_im_nonpos hG0 hz (by simp),
        rectInt_zero_of_im_nonneg hsub2 hG_cont hG_diff_pos (by simp) hw, zero_add]
    · exact rectInt_zero_of_im_nonpos hG0 hz hw
  have hG_an := ((Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU_open).mp
    ⟨hG_cons, hG_cont⟩).analyticOnNhd hU_open
  let c₀ : ℂ := ((a + b) / 2 : ℝ) - I
  have hG_zero_U := hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conv.isPreconnected
    (⟨by simp [c₀]; linarith, by simp [c₀]; linarith⟩ : c₀ ∈ U)
    (Filter.eventually_of_mem ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simp [c₀]))
      fun u hu => hG0 u hu.le)
  have hpos_conv : Convex ℝ upperHalfPlaneSet := fun x hx y hy r s hr hs hrs => by
    change 0 < (r • x + s • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases hr.eq_or_lt with rfl | hr'
    · rw [zero_add] at hrs; rw [zero_mul, zero_add, hrs, one_mul]; exact hy
    · rcases hs.eq_or_lt with rfl | hs'
      · rw [add_zero] at hrs; rw [zero_mul, add_zero, hrs, one_mul]; exact hx
      · exact add_pos (mul_pos hr' hx) (mul_pos hs' hy)
  let c₁ : ℂ := ((a + b) / 2 : ℝ) + I
  have hg_ev0 : g =ᶠ[𝓝 c₁] 0 := Filter.eventually_of_mem
    ((hU_open.inter hpos_open).mem_nhds ⟨⟨by simp [c₁]; linarith, by simp [c₁]; linarith⟩, by simp [upperHalfPlaneSet, c₁]⟩)
    fun u ⟨huU, hupos⟩ => by have h0 := hG_zero_U huU; rw [show G u = g u from if_pos hupos] at h0; exact h0
  exact (hdiff.analyticOnNhd hpos_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hpos_conv.isPreconnected (by simp [upperHalfPlaneSet, c₁]) hg_ev0

/-! ### Section 3: Multivariable Identity Theorems on Convex, Connected, and Tube Domains -/

/-- **Holomorphic Identity Theorem on Convex Open Domains:** Any Fréchet-holomorphic function
vanishing on a neighborhood of a point in an open convex subset of a complex normed space
vanishes identically on the entire domain. -/
theorem eqOn_zero_of_differentiableOn_convex_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {F : E → ℂ}
    (hF : DifferentiableOn ℂ F Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω) (hzero : ∀ᶠ z in 𝓝 z₀, F z = 0) :
    ∀ z ∈ Ω, F z = 0 := by
  intro z₁ hz₁
  let φ : ℂ → E := fun w => z₀ + w • (z₁ - z₀)
  have hφ_diff : Differentiable ℂ φ := (differentiable_const z₀).add (differentiable_id.smul_const _)
  have hseg : (fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆ φ ⁻¹' Ω := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩; change z₀ + (t : ℂ) • (z₁ - z₀) ∈ Ω
    rw [show z₀ + (t : ℂ) • (z₁ - z₀) = (1 - t) • z₀ + t • z₁ by
      rw [show (t : ℂ) • (z₁ - z₀) = t • (z₁ - z₀) from rfl, smul_sub, sub_smul, one_smul]; abel]
    exact hΩ_conv hz₀ hz₁ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  obtain ⟨δ, hδ_pos, hthick⟩ := (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open
    (hΩ_open.preimage hφ_diff.continuous) hseg
  let R : Set ℂ := Set.Ioo (-(δ / 2)) (1 + δ / 2) ×ℂ Set.Ioo (-(δ / 2)) (δ / 2)
  have hR_conv : Convex ℝ R := fun x hx y hy r s hr hs hrs => ⟨by
    change (r • x + s • y).re ∈ Set.Ioo _ _
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact convex_Ioo _ _ hx.1 hy.1 hr hs hrs, by
    change (r • x + s • y).im ∈ Set.Ioo _ _
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact convex_Ioo _ _ hx.2 hy.2 hr hs hrs⟩
  have hR_sub : R ⊆ φ ⁻¹' Ω := fun w hw => by
    apply hthick; rw [Metric.mem_thickening_iff]
    let t : ℝ := max 0 (min 1 w.re)
    refine ⟨(t : ℂ), ⟨t, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩, ?_⟩
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : |w.re - t| ≤ δ / 2 := by
      rw [abs_le]
      rcases le_total w.re 0 with h1 | h1
      · rw [show t = 0 by simp [t, min_eq_right (h1.trans zero_le_one), max_eq_left h1], sub_zero]
        exact ⟨by linarith [hw.1.1], by linarith⟩
      · rcases le_total w.re 1 with h2 | h2
        · rw [show t = w.re by simp [t, min_eq_right h2, max_eq_right h1], sub_self]
          exact ⟨by linarith, by linarith⟩
        · rw [show t = 1 by simp [t, min_eq_left h2]]; exact ⟨by linarith, by linarith [hw.1.2]⟩
    have hsq : (w.re - t) * (w.re - t) + w.im * w.im < δ ^ 2 := by
      have h1 : (w.re - t) * (w.re - t) ≤ (δ / 2) ^ 2 := by nlinarith [abs_le.mp hre]
      have h2 : w.im * w.im < (δ / 2) ^ 2 := by nlinarith [hw.2.1, hw.2.2]
      nlinarith
    simpa [Real.sqrt_sq hδ_pos.le] using
      Real.sqrt_lt_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hsq
  have h0_mem : (0 : ℂ) ∈ R := ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have h1_mem : (1 : ℂ) ∈ R := ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hev0 : (F ∘ φ) =ᶠ[𝓝 (0 : ℂ)] 0 :=
    (hφ_diff.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (show { z : E | F z = 0 } ∈ 𝓝 (φ 0) by rwa [show φ 0 = z₀ by simp [φ]])
  have hzero_R := ((hF.comp hφ_diff.differentiableOn hR_sub).analyticOnNhd
    (isOpen_Ioo.reProdIm isOpen_Ioo)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hR_conv.isPreconnected h0_mem hev0
  simpa [φ] using hzero_R h1_mem

/-- **Holomorphic Identity Theorem on Connected Open Domains:** Any Fréchet-holomorphic function
vanishing on a neighborhood of a point in a connected open subset of a complex normed space
vanishes identically on the entire domain. -/
theorem eqOn_zero_of_differentiableOn_connected_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {F : E → ℂ}
    (hF : DifferentiableOn ℂ F Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω) (hzero : ∀ᶠ z in 𝓝 z₀, F z = 0) :
    ∀ z ∈ Ω, F z = 0 := by
  let A : Set E := { z ∈ Ω | ∀ᶠ w in 𝓝 z, F w = 0 }
  let B : Set E := Ω \ A
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hz0⟩ =>
    Filter.inter_mem (hΩ_open.mem_nhds hzΩ) (eventually_eventually_nhds.mpr hz0)
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hzA⟩ => by
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hr_pos) fun w hw => ⟨hball hw, fun hwA => ?_⟩
    exact hzA ⟨hzΩ, Filter.eventually_of_mem (Metric.ball_mem_nhds z hr_pos)
      (eqOn_zero_of_differentiableOn_convex_open Metric.isOpen_ball (convex_ball z r)
        (hF.mono hball) hw hwA.2)⟩
  have hB_empty : ¬ (Ω ∩ B).Nonempty := fun hne => by
    obtain ⟨_, _, h1, h2⟩ := hΩ_conn A B hA_open hB_open
      (fun z hz => by by_cases h : z ∈ A; exact Or.inl h; exact Or.inr ⟨hz, h⟩)
      ⟨z₀, hz₀, hz₀, hzero⟩ hne
    exact h2.2 h1
  intro z hz
  have hzA : z ∈ A := by by_contra hnot; exact hB_empty ⟨z, hz, hz, hnot⟩
  exact hzA.2.self_of_nhds

private def flatConfig {n : ℕ} (v : Fin (n * 4) → ℂ) : Fin n → (Fin 4 → ℂ) :=
  fun k μ => v (finProdFinEquiv (k, μ))

private lemma polydisk_real_vanishing {m : ℕ} {G : (Fin m → ℂ) → ℂ} {x₀ : Fin m → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hdiff : DifferentiableOn ℂ G (Metric.ball (fun i => (x₀ i : ℂ)) δ))
    (hreal : ∀ x : Fin m → ℝ, (∀ i, |x i - x₀ i| < δ) → G (fun i => (x i : ℂ)) = 0) :
    ∀ v ∈ Metric.ball (fun i => (x₀ i : ℂ)) δ, G v = 0 := by
  have hstep : ∀ k : ℕ, k ≤ m → ∀ v ∈ Metric.ball (fun i => (x₀ i : ℂ)) δ,
      (∀ i : Fin m, k ≤ i.1 → (v i).im = 0) → G v = 0 := by
    intro k hk
    induction k with
    | zero =>
      intro v hv him
      rw [show v = fun i => ((v i).re : ℂ) from funext fun i => Complex.ext rfl (by simp [him i (Nat.zero_le _)])]
      refine hreal (fun i => (v i).re) fun i => ?_
      have hi := lt_of_le_of_lt (dist_le_pi_dist v (fun j => (x₀ j : ℂ)) i) (Metric.mem_ball.mp hv)
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply] at hi
      have := Real.lt_sq_of_sqrt_lt (by simpa using hi)
      exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (v i).im], by nlinarith [sq_nonneg (v i).im]⟩
    | succ k ih =>
      intro v hv him
      let idx : Fin m := ⟨k, hk⟩
      let h : ℂ → ℂ := fun w => G (Function.update v idx w)
      have hupd_mem : ∀ w ∈ Metric.ball (x₀ idx : ℂ) δ,
          Function.update v idx w ∈ Metric.ball (fun i => (x₀ i : ℂ)) δ := fun w hw => by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; by_cases hi : i = idx
        · subst hi; simpa using Metric.mem_ball.mp hw
        · rw [Function.update_of_ne hi]
          exact lt_of_le_of_lt (dist_le_pi_dist v (fun j => (x₀ j : ℂ)) i) (Metric.mem_ball.mp hv)
      have hupd_diff : Differentiable ℂ (fun w : ℂ => Function.update v idx w) :=
        differentiable_pi.mpr fun i => by
          by_cases hi : i = idx
          · subst hi; simp
          · simp [Function.update_of_ne hi, differentiable_const]
      have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ idx : ℂ), h w = 0 := by
        rw [Filter.frequently_iff]; intro s hs
        rcases mem_nhdsWithin.mp hs with ⟨t, ht_open, hx_mem, hsub⟩
        obtain ⟨r, hr_pos, hball_t⟩ := Metric.isOpen_iff.mp ht_open (x₀ idx : ℂ) hx_mem
        let ε : ℝ := min r δ / 2
        have hε_pos : 0 < ε := half_pos (lt_min hr_pos hδ)
        let w : ℂ := ((x₀ idx + ε : ℝ) : ℂ)
        have hw_ne : w ≠ (x₀ idx : ℂ) := fun heq => by
          have := congr_arg Complex.re heq; simp [w] at this; linarith
        have hw_dist : dist w (x₀ idx : ℂ) = ε := by rw [Complex.dist_eq]; simp [w, abs_of_pos hε_pos]
        have hw_t : w ∈ t := hball_t (by
          rw [Metric.mem_ball, hw_dist]
          exact lt_of_lt_of_le (half_lt_self (lt_min hr_pos hδ)) (min_le_left _ _))
        have hw_ball : w ∈ Metric.ball (x₀ idx : ℂ) δ := by
          rw [Metric.mem_ball, hw_dist]; exact lt_of_lt_of_le (half_lt_self (lt_min hr_pos hδ)) (min_le_right _ _)
        refine ⟨w, hsub ⟨hw_t, hw_ne⟩, ?_⟩
        refine ih (Nat.le_of_succ_le hk) (Function.update v idx w) (hupd_mem w hw_ball) fun i hi => ?_
        by_cases hEq : i = idx
        · subst hEq; simp [w]
        · rw [Function.update_of_ne hEq]
          exact him i (Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun h => hEq (Fin.ext h.symm))))
      have hh_zero := ((hdiff.comp hupd_diff.differentiableOn hupd_mem).analyticOnNhd
        Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (x₀ idx : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ) hfreq
      simpa [h, Function.update_eq_self] using
        hh_zero (lt_of_le_of_lt (dist_le_pi_dist v (fun j => (x₀ j : ℂ)) idx) (Metric.mem_ball.mp hv))
  exact fun v hv => hstep m le_rfl v hv (fun i hi => absurd i.2 (not_lt.mpr hi))

/-- **Real-Open Uniqueness Theorem on Connected Complex Domains:** If `F` is holomorphic on a
connected open domain `Ω ⊆ (ℂ⁴)^n` and vanishes on `ofRealConfig '' U` for a nonempty open real
set `U ⊆ (ℝ⁴)^n` with `ofRealConfig '' U ⊆ Ω`, then `F = 0` on all of `Ω`. -/
theorem eqOn_zero_of_differentiableOn_real_open {n : ℕ} {Ω : Set (Fin n → (Fin 4 → ℂ))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {F : (Fin n → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F Ω) {U : Set (Fin n → (Fin 4 → ℝ))} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) (hU_sub : ofRealConfig '' U ⊆ Ω)
    (hzero : ∀ ξ ∈ U, F (ofRealConfig ξ) = 0) :
    ∀ z ∈ Ω, F z = 0 := by
  rcases hU_ne with ⟨ξ₀, hξ₀⟩
  have hξ₀_Ω : ofRealConfig ξ₀ ∈ Ω := hU_sub ⟨ξ₀, hξ₀, rfl⟩
  obtain ⟨r₁, hr₁, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open (ofRealConfig ξ₀) hξ₀_Ω
  obtain ⟨r₂, hr₂, hball_U⟩ := Metric.isOpen_iff.mp hU_open ξ₀ hξ₀
  let δ : ℝ := min r₁ r₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  let x₀ : Fin (n * 4) → ℝ := fun i => ξ₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hflat_eq : flatConfig (fun i => (x₀ i : ℂ)) = ofRealConfig ξ₀ := by
    ext k μ; dsimp only [flatConfig, x₀, ofRealConfig, ofRealVec]; rw [Equiv.symm_apply_apply]
  have hflat_sub : Metric.ball (fun i => (x₀ i : ℂ)) δ ⊆ flatConfig ⁻¹' Ω := fun v hv => by
    apply hball_Ω; rw [Metric.mem_ball, ← hflat_eq, dist_pi_lt_iff hr₁]; intro k
    rw [dist_pi_lt_iff hr₁]; intro μ
    exact lt_of_lt_of_le (lt_of_le_of_lt
      (dist_le_pi_dist v (fun j => (x₀ j : ℂ)) (finProdFinEquiv (k, μ))) (Metric.mem_ball.mp hv)) (min_le_left _ _)
  have hflat_diff : Differentiable ℂ (flatConfig (n := n)) :=
    differentiable_pi.mpr fun k => differentiable_pi.mpr fun μ => differentiable_apply (finProdFinEquiv (k, μ))
  have hG_zero := polydisk_real_vanishing hδ (hF.comp hflat_diff.differentiableOn hflat_sub)
    (fun x hx => by
      let ξ : Fin n → (Fin 4 → ℝ) := fun k μ => x (finProdFinEquiv (k, μ))
      rw [Function.comp_apply, show flatConfig (fun i => (x i : ℂ)) = ofRealConfig ξ by
        ext k μ; rfl]
      refine hzero ξ (hball_U ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hr₂]; intro k; rw [dist_pi_lt_iff hr₂]; intro μ
      rw [Real.dist_eq]
      have hx' := lt_of_lt_of_le (hx (finProdFinEquiv (k, μ))) (min_le_right _ _)
      dsimp only [x₀] at hx'; rw [Equiv.symm_apply_apply] at hx'; exact hx')
  refine eqOn_zero_of_differentiableOn_connected_open hΩ_open hΩ_conn hF hξ₀_Ω ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (ofRealConfig ξ₀) hδ) fun z hz => ?_
  let v : Fin (n * 4) → ℂ := fun i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hv_flat : flatConfig v = z := by ext k μ; dsimp only [flatConfig, v]; rw [Equiv.symm_apply_apply]
  have hv_mem : v ∈ Metric.ball (fun i => (x₀ i : ℂ)) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i
    exact lt_of_le_of_lt ((dist_le_pi_dist (z (finProdFinEquiv.symm i).1)
      (ofRealConfig ξ₀ (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2).trans
      (dist_le_pi_dist z (ofRealConfig ξ₀) (finProdFinEquiv.symm i).1)) (Metric.mem_ball.mp hz)
  simpa [hv_flat] using hG_zero v hv_mem

/-- **Real-Boundary Identity Theorem on `ForwardTube n`:** If `F` is holomorphic on `ForwardTube n`,
continuous up to `ofRealConfig '' U` for a nonempty open `U ⊆ (ℝ⁴)^n`, and vanishes on `U`, then
`F = 0` identically on all of `ForwardTube n`. -/
theorem forwardTube_identity_of_real_open_zero {n : ℕ} {F : (Fin n → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ForwardTube n))
    {U : Set (Fin n → (Fin 4 → ℝ))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hcont : ContinuousOn F (Spacetime.WightmanTube.ForwardTube n ∪ ofRealConfig '' U))
    (hzero : ∀ x ∈ U, F (ofRealConfig x) = 0) :
    ∀ z ∈ Spacetime.WightmanTube.ForwardTube n, F z = 0 := by
  have hvanish_slice : ∀ x ∈ U, ∀ y : Fin n → (Fin 4 → ℝ), (∀ k, y k ∈ Spacetime.WightmanTube.ForwardCone) →
      F (ofRealConfig x + I • ofRealConfig y) = 0 := by
    intro x hx y hy
    obtain ⟨ε, hε_pos, hray⟩ := Metric.eventually_nhds_iff.mp
      (((show Continuous fun t : ℝ => x + t • y by fun_prop).continuousAt (x := 0)).preimage_mem_nhds
        (by simpa using hU_open.mem_nhds hx))
    let ψ : ℂ → (Fin n → (Fin 4 → ℂ)) := fun w => ofRealConfig x + w • ofRealConfig y
    have hψ_diff : Differentiable ℂ ψ := (differentiable_const _).add (differentiable_id.smul_const _)
    have hψ_pos : ∀ w ∈ upperHalfPlaneSet, ψ w ∈ Spacetime.WightmanTube.ForwardTube n := fun w hw k => by
      rw [show imVec (ψ w k) = w.im • y k by ext μ; simp [ψ, imVec, ofRealConfig, ofRealVec]]
      exact forwardCone_smul hw (hy k)
    have hψ_real : ∀ t ∈ Set.Ioo (-ε) ε, ψ (t : ℂ) = ofRealConfig (x + t • y) ∧ x + t • y ∈ U :=
      fun t ht => ⟨by ext k μ; simp [ψ, ofRealConfig, ofRealVec],
        hray (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)⟩
    have hψ_maps : Set.MapsTo ψ (upperHalfPlaneSet ∪ { w : ℂ | w.im = 0 ∧ w.re ∈ Set.Ioo (-ε) ε })
        (Spacetime.WightmanTube.ForwardTube n ∪ ofRealConfig '' U) := by
      rintro w (hw | ⟨hw0, hwre⟩)
      · exact Or.inl (hψ_pos w hw)
      · rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [hw0]), (hψ_real w.re hwre).1]
        exact Or.inr ⟨x + w.re • y, (hψ_real w.re hwre).2, rfl⟩
    have hg0 := eqOn_zero_upperHalfPlane_of_real_interval_zero (a := -ε) (b := ε) (by linarith)
      (hF.comp hψ_diff.differentiableOn hψ_pos) (hcont.comp hψ_diff.continuous.continuousOn hψ_maps)
      (fun t ht => by change F (ψ (t : ℂ)) = 0; rw [(hψ_real t ht).1]; exact hzero _ (hψ_real t ht).2)
    simpa [ψ] using hg0 I (by simp [upperHalfPlaneSet])
  rcases hU_ne with ⟨x₀, hx₀⟩
  let e₀ : Fin n → (Fin 4 → ℝ) := fun _ => ![1, 0, 0, 0]
  let z₀ : Fin n → (Fin 4 → ℂ) := ofRealConfig x₀ + I • ofRealConfig e₀
  have hz₀_tube : z₀ ∈ Spacetime.WightmanTube.ForwardTube n := fun k => by
    rw [show imVec (z₀ k) = e₀ k by ext μ; simp [z₀, imVec, ofRealConfig, ofRealVec]]
    exact ⟨by simp [e₀], by simp [e₀, minkowskiQuad]⟩
  have hre_cont : Continuous (fun z : Fin n → (Fin 4 → ℂ) => fun k => reVec (z k)) :=
    continuous_pi fun k => continuous_pi fun μ =>
      Complex.continuous_re.comp ((continuous_apply μ).comp (continuous_apply k))
  have hz₀_V : z₀ ∈ Spacetime.WightmanTube.ForwardTube n ∩ { z | (fun k => reVec (z k)) ∈ U } := ⟨hz₀_tube, by
    change (fun k => reVec (z₀ k)) ∈ U
    rw [show (fun k => reVec (z₀ k)) = x₀ by ext k μ; simp [z₀, reVec, ofRealConfig, ofRealVec]]; exact hx₀⟩
  refine eqOn_zero_of_differentiableOn_convex_open (isOpen_forwardTube n) (convex_forwardTube n)
    hF hz₀_tube (Filter.eventually_of_mem
      (((isOpen_forwardTube n).inter (hU_open.preimage hre_cont)).mem_nhds hz₀_V) fun z ⟨hz_tube, hz_re⟩ => ?_)
  rw [show z = ofRealConfig (fun k => reVec (z k)) + I • ofRealConfig (fun k => imVec (z k)) by
    ext k μ; apply Complex.ext <;> simp [ofRealConfig, ofRealVec, reVec, imVec]]
  exact hvanish_slice _ hz_re _ hz_tube

/-- **Global Real-Boundary Vanishing on `ClosedForwardTube n`:** If `F` is holomorphic on
`ForwardTube n`, continuous on `ClosedForwardTube n`, and vanishes on a nonempty open real set
`U ⊆ (ℝ⁴)^n`, then `F` vanishes identically on both `ForwardTube n` and all of `(ℝ⁴)^n`. -/
theorem forwardTube_real_boundary_eq_zero {n : ℕ} {F : (Fin n → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ForwardTube n))
    {U : Set (Fin n → (Fin 4 → ℝ))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hcont : ContinuousOn F (ClosedForwardTube n))
    (hzero : ∀ x ∈ U, F (ofRealConfig x) = 0) :
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube n, F z = 0) ∧ (∀ x : Fin n → (Fin 4 → ℝ), F (ofRealConfig x) = 0) := by
  have hsub : Spacetime.WightmanTube.ForwardTube n ∪ ofRealConfig '' U ⊆ ClosedForwardTube n :=
    Set.union_subset (forwardTube_subset_closedForwardTube n)
      (by rintro _ ⟨x, _, rfl⟩; exact ofRealConfig_mem_closedForwardTube x)
  have htube := forwardTube_identity_of_real_open_zero hF hU_open hU_ne (hcont.mono hsub) hzero
  refine ⟨htube, fun x => ?_⟩
  let e₀ : Fin n → (Fin 4 → ℝ) := fun _ => ![1, 0, 0, 0]
  let γ : ℝ → (Fin n → (Fin 4 → ℂ)) := fun t => ofRealConfig x + ((t : ℂ) * I) • ofRealConfig e₀
  have hγ_mem : ∀ t : ℝ, 0 < t → γ t ∈ Spacetime.WightmanTube.ForwardTube n := fun t ht k => by
    rw [show imVec (γ t k) = t • e₀ k by ext μ; simp [γ, imVec, ofRealConfig, ofRealVec]]
    exact forwardCone_smul ht ⟨by simp [e₀], by simp [e₀, minkowskiQuad]⟩
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[ClosedForwardTube n] (ofRealConfig x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [γ] using ((show Continuous γ by fun_prop).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) =>
        forwardTube_subset_closedForwardTube n (hγ_mem t ht)⟩
  exact tendsto_nhds_unique ((hcont (ofRealConfig x) (ofRealConfig_mem_closedForwardTube x)).tendsto.comp hγ_tend)
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) =>
      (htube (γ t) (hγ_mem t ht)).symm))

/-! ### Section 4: Path-Connectedness of `SL(2, ℂ)` and Connectedness of `ExtendedTube n` -/

private def sl2cUpper (c : ℂ) : SL2C := ⟨!![1, c; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
private def sl2cLower (c : ℂ) : SL2C := ⟨!![1, 0; c, 1], by rw [Matrix.det_fin_two]; simp⟩
private def sl2cRot (θ : ℝ) : SL2C :=
  ⟨!![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)], by
    rw [Matrix.det_fin_two]; simp; exact_mod_cast (by
      have := Real.cos_sq_add_sin_sq θ; nlinarith : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)⟩

private lemma joinedIn_sl2c_mul {A B : SL2C}
    (hA : JoinedIn (Set.univ : Set SL2C) 1 A) (hB : JoinedIn (Set.univ : Set SL2C) 1 B) :
    JoinedIn (Set.univ : Set SL2C) 1 (A * B) := by
  rcases hA with ⟨γ₁, _⟩; rcases hB with ⟨γ₂, _⟩
  exact ⟨⟨⟨fun t => γ₁ t * γ₂ t, Continuous.subtype_mk
    ((continuous_subtype_val.comp γ₁.continuous).mul (continuous_subtype_val.comp γ₂.continuous)) _⟩,
    by simp, by simp⟩, fun _ => trivial⟩

private lemma joinedIn_sl2c_upper (c : ℂ) : JoinedIn (Set.univ : Set SL2C) 1 (sl2cUpper c) :=
  ⟨⟨⟨fun t : unitInterval => sl2cUpper ((t : ℝ) * c), Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cUpper]),
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩, fun _ => trivial⟩
private lemma joinedIn_sl2c_lower (c : ℂ) : JoinedIn (Set.univ : Set SL2C) 1 (sl2cLower c) :=
  ⟨⟨⟨fun t : unitInterval => sl2cLower ((t : ℝ) * c), Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cLower]),
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩, fun _ => trivial⟩
private lemma joinedIn_sl2c_diag (w : ℂ) : JoinedIn (Set.univ : Set SL2C) 1 (sl2cDiagExp w) :=
  ⟨⟨⟨fun t : unitInterval => sl2cDiagExp ((t : ℝ) * w), Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
    by simp [sl2cDiagExp_zero], by simp⟩, fun _ => trivial⟩
private lemma joinedIn_sl2c_rot (θ : ℝ) : JoinedIn (Set.univ : Set SL2C) 1 (sl2cRot θ) :=
  ⟨⟨⟨fun t : unitInterval => sl2cRot ((t : ℝ) * θ), Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cRot]),
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩, fun _ => trivial⟩

private lemma joinedIn_sl2c_of_ne_zero {A : SL2C} (h00 : A.1 0 0 ≠ 0) :
    JoinedIn (Set.univ : Set SL2C) 1 A := by
  let w : ℂ := Complex.log (A.1 0 0)
  have ha : Complex.exp w = A.1 0 0 := Complex.exp_log h00
  have ha_inv : Complex.exp (-w) = (A.1 0 0)⁻¹ := by rw [Complex.exp_neg, ha]
  have hfac : A = sl2cLower (A.1 1 0 / A.1 0 0) * sl2cDiagExp w * sl2cUpper (A.1 0 1 / A.1 0 0) := by
    apply Subtype.ext
    change A.1 = (sl2cLower (A.1 1 0 / A.1 0 0)).1 * (sl2cDiagExp w).1 * (sl2cUpper (A.1 0 1 / A.1 0 0)).1
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      have := A.2; rwa [Matrix.det_fin_two] at this
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2cLower, sl2cDiagExp, sl2cUpper, ha, ha_inv, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [h00]
    · field_simp [h00]
    · field_simp [h00]; linear_combination hdet
  rw [hfac]
  exact joinedIn_sl2c_mul (joinedIn_sl2c_mul (joinedIn_sl2c_lower _) (joinedIn_sl2c_diag w))
    (joinedIn_sl2c_upper _)

/-- `SL(2, ℂ)` is path-connected. -/
theorem isPathConnected_sl2c : IsPathConnected (Set.univ : Set SL2C) := by
  refine ⟨1, trivial, fun A _ => ?_⟩
  by_cases h00 : A.1 0 0 ≠ 0
  · exact joinedIn_sl2c_of_ne_zero h00
  · push Not at h00
    have h10 : A.1 1 0 ≠ 0 := fun h10 => by
      have hdet := A.2; rw [Matrix.det_fin_two, h00, h10] at hdet; simp at hdet
    let S : SL2C := sl2cRot (Real.pi / 2)
    have hSA00 : (S * A).1 0 0 ≠ 0 := by
      change (S.1 * A.1) 0 0 ≠ 0; simp [S, sl2cRot, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
    have hSinv : sl2cRot (-(Real.pi / 2)) * S = 1 := by
      apply Subtype.ext; change (sl2cRot (-(Real.pi / 2))).1 * S.1 = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, sl2cRot, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show A = sl2cRot (-(Real.pi / 2)) * (S * A) by rw [← mul_assoc, hSinv, one_mul]]
    exact joinedIn_sl2c_mul (joinedIn_sl2c_rot _) (joinedIn_sl2c_of_ne_zero hSA00)

private lemma continuous_sl2cPair_act {n : ℕ} (w : Fin n → (Fin 4 → ℂ)) :
    Continuous fun p : SL2C × SL2C => complexLorentzActConfig (sl2cPairToComplexLorentz p) w := by
  refine continuous_pi fun k => continuous_pi fun μ => ?_
  change Continuous fun p : SL2C × SL2C => (Spacetime.WightmanTube.complexLorentzMat p.1 p.2 *ᵥ w k) μ
  simp only [Matrix.mulVec, dotProduct, Spacetime.WightmanTube.complexLorentzMat]
  refine continuous_finsetSum _ fun ν _ => Continuous.mul ?_ continuous_const
  have hmul : Continuous fun p : SL2C × SL2C => p.1.1 * pauliSigma ν * p.2.1ᵀ :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_transpose)
  unfold uncomplexMat
  fin_cases μ
  · exact (((continuous_apply_apply 0 0).comp hmul).add ((continuous_apply_apply 1 1).comp hmul)).div_const 2
  · exact (((continuous_apply_apply 0 1).comp hmul).add ((continuous_apply_apply 1 0).comp hmul)).div_const 2
  · exact (continuous_const.mul (((continuous_apply_apply 0 1).comp hmul).sub
      ((continuous_apply_apply 1 0).comp hmul))).div_const 2
  · exact (((continuous_apply_apply 0 0).comp hmul).sub ((continuous_apply_apply 1 1).comp hmul)).div_const 2

/-- The `n`-point extended tube `ExtendedTube n` is path-connected and connected. -/
theorem isConnected_extendedTube (n : ℕ) : IsConnected (Spacetime.WightmanTube.ExtendedTube n) := by
  rcases nonempty_forwardTube n with ⟨z₀, hz₀⟩
  have hpc : IsPathConnected (Spacetime.WightmanTube.ExtendedTube n) := by
    refine ⟨z₀, Spacetime.WightmanTube.forwardTube_subset_extendedTube n hz₀, fun z hz => ?_⟩
    rcases hz with ⟨A, B, hw⟩
    set w := complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z
    have h1 : JoinedIn (Spacetime.WightmanTube.ExtendedTube n) z₀ w :=
      (((convex_forwardTube n).isPathConnected (nonempty_forwardTube n)).joinedIn z₀ hz₀ w hw).mono
        (Spacetime.WightmanTube.forwardTube_subset_extendedTube n)
    obtain ⟨γA, _⟩ := isPathConnected_sl2c.joinedIn 1 trivial A⁻¹ trivial
    obtain ⟨γB, _⟩ := isPathConnected_sl2c.joinedIn 1 trivial B⁻¹ trivial
    have hz_eq : complexLorentzActConfig (sl2cPairToComplexLorentz (A⁻¹, B⁻¹)) w = z := by
      simp only [w, ← complexLorentzActConfig_mul, ← map_mul, Prod.mk_mul_mk, inv_mul_cancel]
      rw [show (1, 1) = (1 : SL2C × SL2C) from rfl, map_one, complexLorentzActConfig_one]
    have h2 : JoinedIn (Spacetime.WightmanTube.ExtendedTube n) w z := by
      refine ⟨⟨⟨fun t => complexLorentzActConfig (sl2cPairToComplexLorentz (γA t, γB t)) w,
        (continuous_sl2cPair_act w).comp (γA.continuous.prodMk γB.continuous)⟩, ?_, ?_⟩, fun t => ?_⟩
      · simp only [γA.source, γB.source]
        rw [show (1, 1) = (1 : SL2C × SL2C) from rfl, sl2cPairToComplexLorentz.map_one,
          complexLorentzActConfig_one]
      · simpa using hz_eq
      · exact extendedTube_sl2cPair_invariant (γA t) (γB t)
          (Spacetime.WightmanTube.forwardTube_subset_extendedTube n hw)
    exact h1.trans h2
  exact hpc.isConnected

/-- **Jost-Point Uniqueness Theorem on `ExtendedTube n`:** Any holomorphic function on
`ExtendedTube n` that vanishes at all Jost points vanishes identically on all of `ExtendedTube n`. -/
theorem extendedTube_identity_of_jost_zero {n : ℕ} {F : (Fin n → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ExtendedTube n))
    (hjost : ∀ ξ : Fin n → (Fin 4 → ℝ), IsJostPoint n ξ → F (ofRealConfig ξ) = 0) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube n, F z = 0 :=
  eqOn_zero_of_differentiableOn_real_open (isOpen_extendedTube n)
    (isConnected_extendedTube n).isPreconnected hF
    (isOpen_realPoints_extendedTube n) (nonempty_realPoints_extendedTube n)
    (by rintro _ ⟨ξ, hξ, rfl⟩; exact hξ)
    (fun ξ hξ => hjost ξ ((mem_extendedTube_iff_isJostPoint ξ).mp hξ))

end
end EverythingIsALie.Spacetime.Wightman
