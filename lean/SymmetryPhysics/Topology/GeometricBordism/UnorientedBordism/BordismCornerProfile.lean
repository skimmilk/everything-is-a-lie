/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismDoubleSlab

/-!
# 1D Smooth Inverse Helper, Seam Reparametrization, and Rounded-Corner Profile

Provides reusable 1D `C^∞` analysis for corner rounding and seam reparametrization:
1. `contDiffOn_inv_of_deriv_ne_zero`, `deriv_nonneg_of_monotoneOn`, and
   `continuousOn_inv_of_strictMonoOn`: 1D smooth inverse function theorem on open intervals.
2. `doubleKappa` and `doubleKappaInv`: smooth strictly decreasing diffeomorphism
   `(-doubleL - 1, doubleL + 1) → (0, 2)` matching `1 - s₁` on `[doubleL + 1/2, doubleL + 1)`,
   `1 + s₂` on `(-doubleL - 1, -doubleL - 1/2]`, and `doubleKappa 0 = 1`.
3. `cornerGAInv`, `cornerGBInv`, `curveU`, and `curveS`: smooth boundary parametrization of the
   rounded corner `smoothRise (u / doubleL) + smoothDecay s = 1`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. 1D Smooth Inverse Function Theorem -/

/-- 1D `C^∞` inverse function theorem on open subsets of `ℝ`. -/
lemma contDiffOn_inv_of_deriv_ne_zero {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (hf : ContDiffOn ℝ ∞ f s)
    (hderiv : ∀ x ∈ s, deriv f x ≠ 0) (hmaps : MapsTo g t s) (hright : RightInvOn g f t)
    (hcont : ContinuousOn g t) : ContDiffOn ℝ ∞ g t := by
  intro y hy; let x := g y; have hx : x ∈ s := hmaps hy
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hs.mem_nhds hx)
  have hd : HasDerivAt f (deriv f x) x := (hfx.differentiableAt (by simp)).hasDerivAt
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x) (hderiv x hx))
  have heq : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f x) := by ext; simp [e]
  have hf' : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) x := heq ▸ hd.hasFDerivAt
  have hinv_diff : ContDiffAt ℝ ∞ (hfx.localInverse hf' (by simp)) (f x) := hfx.to_localInverse hf' (by simp)
  have hev_left : ∀ᶠ z in 𝓝 x, hfx.localInverse hf' (by simp) (f z) = z :=
    (hfx.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  have hev_y : g =ᶠ[𝓝 y] hfx.localInverse hf' (by simp) := by
    filter_upwards [(hcont.continuousAt (ht.mem_nhds hy)).eventually hev_left, ht.mem_nhds hy] with y' hy'1 hy'2
    rw [hright hy'2] at hy'1; exact hy'1.symm
  exact ((hright hy ▸ hinv_diff).congr_of_eventuallyEq hev_y).contDiffWithinAt

lemma deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} {a b x : ℝ} (hmono : MonotoneOn f (Ioo a b))
    (hx : x ∈ Ioo a b) (hd : DifferentiableAt ℝ f x) : 0 ≤ deriv f x := by
  have hlim : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left (nhdsWithin_mono x fun _ h ↦ ne_of_gt h)
  refine ge_of_tendsto hlim ?_
  filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)) self_mem_nhdsWithin] with t ⟨ht, hgt⟩
  rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr (hmono hx ht hgt.le)) (sub_pos.mpr hgt).le

lemma continuousOn_inv_of_strictMonoOn {f g : ℝ → ℝ} {a b c d : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hmaps : MapsTo f (Ioo a b) (Ioo c d))
    (hgmaps : MapsTo g (Ioo c d) (Ioo a b)) (hright : RightInvOn g f (Ioo c d)) :
    ContinuousOn g (Ioo c d) := fun y hy ↦ by
  rw [continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds hy)]
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let x := g y; have hx : x ∈ Ioo a b := hgmaps hy
  let δ := min (ε / 2) (min ((x - a) / 2) ((b - x) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos (sub_pos.mpr hx.1)) (half_pos (sub_pos.mpr hx.2)))
  have hδ1 : δ ≤ (x - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (b - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hx1 : x - δ ∈ Ioo a b := ⟨by linarith, by linarith [hx.2]⟩
  have hx2 : x + δ ∈ Ioo a b := ⟨by linarith [hx.1], by linarith⟩
  have hlt1 : f (x - δ) < y := by rw [← hright hy]; exact hmono hx1 hx (by linarith)
  have hlt2 : y < f (x + δ) := by rw [← hright hy]; exact hmono hx hx2 (by linarith)
  refine ⟨min (y - f (x - δ)) (f (x + δ) - y), lt_min (by linarith) (by linarith), fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq] at hy' ⊢
  have h1 : f (x - δ) < y' := by linarith [(abs_lt.mp hy').1, min_le_left (y - f (x - δ)) (f (x + δ) - y)]
  have h2 : y' < f (x + δ) := by linarith [(abs_lt.mp hy').2, min_le_right (y - f (x - δ)) (f (x + δ) - y)]
  have hy'I : y' ∈ Ioo c d := ⟨lt_trans (hmaps hx1).1 h1, lt_trans h2 (hmaps hx2).2⟩
  have hga : x - δ < g y' := by
    by_contra h; push Not at h; have := hmono.monotoneOn (hgmaps hy'I) hx1 h; rw [hright hy'I] at this; linarith
  have hgb : g y' < x + δ := by
    by_contra h; push Not at h; have := hmono.monotoneOn hx2 (hgmaps hy'I) h; rw [hright hy'I] at this; linarith
  exact abs_lt.mpr ⟨by linarith [min_le_left (ε / 2) (min ((x - a) / 2) ((b - x) / 2))],
    by linarith [min_le_left (ε / 2) (min ((x - a) / 2) ((b - x) / 2))]⟩

/-! ### 2. Seam Reparametrization `doubleKappa` and `doubleKappaInv` -/

private lemma hasDerivAt_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have hi : HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) ((x ^ 2)⁻¹) x := by simpa only [neg_neg] using (hasDerivAt_inv hx.ne').fun_neg
  have hev : expNegInvGlue =ᶠ[𝓝 x] fun t : ℝ ↦ Real.exp (-(t⁻¹)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; have ht' : 0 < t := ht; simp [expNegInvGlue, not_le.mpr ht']
  have h := hi.exp.congr_of_eventuallyEq hev
  rw [show Real.exp (-(x⁻¹)) * (x ^ 2)⁻¹ = x⁻¹ ^ 2 * expNegInvGlue x by unfold expNegInvGlue; rw [if_neg (not_le.mpr hx), inv_pow]; ring] at h
  exact h

lemma deriv_smoothTransition_mem_Icc (x : ℝ) : deriv Real.smoothTransition x ∈ Icc 0 (6 * Real.exp 2) := by
  have hdiff : DifferentiableAt ℝ Real.smoothTransition x :=
    (Real.smoothTransition.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero x
  rcases le_or_gt x 0 with hx | hx
  · have h0 : deriv Real.smoothTransition x = 0 :=
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 x hx)).symm.trans <|
        ((hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr (fun _ ht ↦ Real.smoothTransition.zero_of_nonpos ht)
          (Real.smoothTransition.zero_of_nonpos hx)).derivWithin (uniqueDiffOn_Iic 0 x hx)
    rw [h0]; exact ⟨le_rfl, by positivity⟩
  rcases le_or_gt 1 x with hx1 | hx1
  · have h0 : deriv Real.smoothTransition x = 0 :=
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 x hx1)).symm.trans <|
        ((hasDerivWithinAt_const x (Ici 1) (1 : ℝ)).congr (fun _ ht ↦ Real.smoothTransition.one_of_one_le ht)
          (Real.smoothTransition.one_of_one_le hx1)).derivWithin (uniqueDiffOn_Ici 1 x hx1)
    rw [h0]; exact ⟨le_rfl, by positivity⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hgx := expNegInvGlue.pos_of_pos hx; have hg1 := expNegInvGlue.pos_of_pos h1x
  have hd1 := hasDerivAt_expNegInvGlue_pos hx
  have hd2 : HasDerivAt (fun t ↦ expNegInvGlue (1 - t)) (-((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x))) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h := (hasDerivAt_expNegInvGlue_pos h1x).comp x hsub
    rw [show (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * -1 = -((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)) by ring] at h
    exact h
  have hd : HasDerivAt Real.smoothTransition
      (((x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * (expNegInvGlue x * expNegInvGlue (1 - x))) / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
    have h := hd1.div (hd1.add hd2) (add_pos hgx hg1).ne'
    have heq : (x⁻¹ ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (x⁻¹ ^ 2 * expNegInvGlue x + -((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 =
        ((x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * (expNegInvGlue x * expNegInvGlue (1 - x))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by ring
    dsimp only [Pi.add_apply] at h; rw [heq] at h; exact h
  rw [hd.deriv]; refine ⟨by positivity, ?_⟩
  have hsq : ∀ t > 0, t⁻¹ ^ 2 * expNegInvGlue t ≤ 2 := fun t ht ↦ by
    have h := Real.sum_le_exp_of_nonneg (inv_nonneg.mpr ht.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one] at h
    unfold expNegInvGlue; rw [if_neg (not_le.mpr ht), Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith [inv_pos.mpr ht])
  have hbound : ∀ a b : ℝ, 0 < a → 0 < b → 1 / 2 ≤ b →
      ((a⁻¹ ^ 2 + b⁻¹ ^ 2) * (expNegInvGlue a * expNegInvGlue b)) / (expNegInvGlue a + expNegInvGlue b) ^ 2 ≤ 6 * Real.exp 2 := fun a b ha hb hb2 ↦ by
    have hga := expNegInvGlue.pos_of_pos ha; have hgb := expNegInvGlue.pos_of_pos hb
    have hb_inv : b⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hb]; linarith
    have hga1 : expNegInvGlue a ≤ 1 := by unfold expNegInvGlue; rw [if_neg (not_le.mpr ha)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr ha.le))
    have hge : Real.exp (-2) ≤ expNegInvGlue b := by unfold expNegInvGlue; rw [if_neg (not_le.mpr hb)]; exact Real.exp_le_exp.mpr (by linarith)
    have htop : (a⁻¹ ^ 2 + b⁻¹ ^ 2) * (expNegInvGlue a * expNegInvGlue b) ≤ 6 * expNegInvGlue b := by
      have h1 := hsq a ha; have h2 : b⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr hb.le]
      calc (a⁻¹ ^ 2 + b⁻¹ ^ 2) * (expNegInvGlue a * expNegInvGlue b)
          = (a⁻¹ ^ 2 * expNegInvGlue a) * expNegInvGlue b + b⁻¹ ^ 2 * expNegInvGlue a * expNegInvGlue b := by ring
        _ ≤ 2 * expNegInvGlue b + 4 * 1 * expNegInvGlue b := by gcongr
        _ = 6 * expNegInvGlue b := by ring
    have hden : Real.exp (-2) * expNegInvGlue b ≤ (expNegInvGlue a + expNegInvGlue b) ^ 2 := by nlinarith [hga, hgb, hge]
    rw [div_le_iff₀ (sq_pos_of_pos (add_pos hga hgb))]
    have hexp : 6 * Real.exp 2 * (Real.exp (-2) * expNegInvGlue b) = 6 * expNegInvGlue b := by rw [← mul_assoc, mul_assoc 6, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 2]
  rcases le_or_gt x (1 / 2) with hx2 | hx2
  · exact hbound x (1 - x) hx h1x (by linarith)
  · have h := hbound (1 - x) x h1x hx hx2.le
    rwa [show (((1 - x)⁻¹ ^ 2 + x⁻¹ ^ 2) * (expNegInvGlue (1 - x) * expNegInvGlue x)) / (expNegInvGlue (1 - x) + expNegInvGlue x) ^ 2 =
      ((x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * (expNegInvGlue x * expNegInvGlue (1 - x))) / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 by ring] at h

/-- Smooth seam reparametrization `(-L - 1, L + 1) → (0, 2)` matching `1 - s₁` for `lam ≥ L + 1/2`,
`1 + s₂` for `lam ≤ -L - 1/2`, and `doubleKappa 0 = 1`. -/
def doubleKappa (lam : ℝ) : ℝ :=
  (1 - lam) + doubleL * (2 * smoothStep (-doubleL - 1 / 2) (doubleL + 1 / 2) lam - 1)

lemma contDiff_doubleKappa : ContDiff ℝ ∞ doubleKappa :=
  (contDiff_const.sub contDiff_id).add (contDiff_const.mul ((contDiff_const.mul (contDiff_smoothStep _ _)).sub contDiff_const))
lemma doubleKappa_zero : doubleKappa 0 = 1 := by
  have hmid : ((-doubleL - 1 / 2) + (doubleL + 1 / 2)) / 2 = (0 : ℝ) := by ring
  unfold doubleKappa; rw [← hmid, smoothStep_midpoint (by norm_num [doubleL])]; ring
lemma doubleKappa_of_ge {lam : ℝ} (h : doubleL + 1 / 2 ≤ lam) : doubleKappa lam = 1 + doubleL - lam := by
  unfold doubleKappa; rw [smoothStep_eq_one (by norm_num [doubleL]) h]; ring
lemma doubleKappa_of_le {lam : ℝ} (h : lam ≤ -doubleL - 1 / 2) : doubleKappa lam = 1 - doubleL - lam := by
  unfold doubleKappa; rw [smoothStep_eq_zero (by norm_num [doubleL]) h]; ring

lemma deriv_doubleKappa_neg (lam : ℝ) : deriv doubleKappa lam < 0 := by
  let a := -doubleL - 1 / 2; let b := doubleL + 1 / 2
  have hab : 0 < b - a := by norm_num [a, b, doubleL]
  have hd_st : HasDerivAt (smoothStep a b) (deriv Real.smoothTransition ((lam - a) / (b - a)) * (b - a)⁻¹) lam := by
    have h1 : HasDerivAt (fun t ↦ (t - a) / (b - a)) (b - a)⁻¹ lam := by simpa [div_eq_mul_inv] using ((hasDerivAt_id lam).sub_const a).div_const (b - a)
    exact ((Real.smoothTransition.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero _).hasDerivAt.comp lam h1
  have hd : HasDerivAt doubleKappa (-1 + doubleL * (2 * (deriv Real.smoothTransition ((lam - a) / (b - a)) * (b - a)⁻¹))) lam :=
    (by simpa using (hasDerivAt_const lam (1 : ℝ)).fun_sub (hasDerivAt_id lam) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) lam).add
      (((hd_st.const_mul 2).sub_const 1).const_mul doubleL)
  rw [hd.deriv]; have hmem := deriv_smoothTransition_mem_Icc ((lam - a) / (b - a))
  have hexp2 : Real.exp 2 ≤ 16 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (1 / 2) ≤ 2 := by rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1; linarith
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos (1 / 2)]
    calc Real.exp 2 = ((Real.exp (1 / 2)) ^ 2) ^ 2 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      _ ≤ 4 ^ 2 := by nlinarith [sq_nonneg (Real.exp (1 / 2))]
      _ = 16 := by norm_num
  have hval : doubleL * (2 * (b - a)⁻¹) ≤ 1 / 128 := by norm_num [a, b, doubleL]
  nlinarith [hmem.1, hmem.2, inv_pos.mpr hab]

lemma strictAnti_doubleKappa : StrictAnti doubleKappa := strictAnti_of_deriv_neg deriv_doubleKappa_neg

lemma doubleKappa_mapsTo : MapsTo doubleKappa (Ioo (-doubleL - 1) (doubleL + 1)) (Ioo 0 2) := fun _ ⟨h1, h2⟩ ↦ by
  have hlo : doubleKappa (doubleL + 1) = 0 := by rw [doubleKappa_of_ge (by norm_num [doubleL])]; ring
  have hhi : doubleKappa (-doubleL - 1) = 2 := by rw [doubleKappa_of_le (by norm_num [doubleL])]; ring
  exact ⟨hlo ▸ strictAnti_doubleKappa h2, hhi ▸ strictAnti_doubleKappa h1⟩

def doubleKappaInv (t : ℝ) : ℝ := Function.invFun doubleKappa t

lemma doubleKappa_surj_Ioo : SurjOn doubleKappa (Ioo (-doubleL - 1) (doubleL + 1)) (Ioo 0 2) := fun y ⟨hy0, hy2⟩ ↦ by
  have hlo : doubleKappa (doubleL + 1) = 0 := by rw [doubleKappa_of_ge (by norm_num [doubleL])]; ring
  have hhi : doubleKappa (-doubleL - 1) = 2 := by rw [doubleKappa_of_le (by norm_num [doubleL])]; ring
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (a := -doubleL - 1) (b := doubleL + 1) (by norm_num [doubleL])
    contDiff_doubleKappa.continuous.continuousOn (by rw [hlo, hhi]; exact ⟨hy0.le, hy2.le⟩)
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ by rw [← h, hhi] at hfx; linarith,
    lt_of_le_of_ne hx.2 fun h ↦ by rw [h, hlo] at hfx; linarith⟩, hfx⟩

lemma doubleKappa_doubleKappaInv {t : ℝ} (ht : t ∈ Ioo 0 2) : doubleKappa (doubleKappaInv t) = t :=
  let ⟨x, _, hx⟩ := doubleKappa_surj_Ioo ht; Function.invFun_eq ⟨x, hx⟩
lemma doubleKappaInv_doubleKappa (lam : ℝ) : doubleKappaInv (doubleKappa lam) = lam :=
  strictAnti_doubleKappa.injective (Function.invFun_eq ⟨lam, rfl⟩)
lemma doubleKappaInv_mapsTo : MapsTo doubleKappaInv (Ioo 0 2) (Ioo (-doubleL - 1) (doubleL + 1)) := fun _ ht ↦ by
  obtain ⟨x, hx, rfl⟩ := doubleKappa_surj_Ioo ht; rwa [doubleKappaInv_doubleKappa]
lemma doubleKappaInv_one : doubleKappaInv 1 = 0 := by rw [← doubleKappa_zero, doubleKappaInv_doubleKappa]
lemma doubleKappaInv_strictAntiOn : StrictAntiOn doubleKappaInv (Ioo 0 2) := fun a ha b hb hab ↦ by
  by_contra hle; push Not at hle
  have := strictAnti_doubleKappa.antitone hle; rw [doubleKappa_doubleKappaInv ha, doubleKappa_doubleKappaInv hb] at this; linarith
lemma doubleKappaInv_nonneg_of_le_one {t : ℝ} (ht : t ∈ Ioo 0 2) (hle : t ≤ 1) : 0 ≤ doubleKappaInv t := by
  rw [← doubleKappaInv_one]; exact doubleKappaInv_strictAntiOn.antitoneOn ht (by norm_num) hle
lemma doubleKappaInv_nonpos_of_ge_one {t : ℝ} (ht : t ∈ Ioo 0 2) (hge : 1 ≤ t) : doubleKappaInv t ≤ 0 := by
  rw [← doubleKappaInv_one]; exact doubleKappaInv_strictAntiOn.antitoneOn (by norm_num) ht hge

lemma contDiffOn_doubleKappaInv : ContDiffOn ℝ ∞ doubleKappaInv (Ioo 0 2) := by
  have hneg : ContinuousOn (fun y ↦ doubleKappaInv (-y)) (Ioo (-2) 0) :=
    continuousOn_inv_of_strictMonoOn (f := fun x ↦ -doubleKappa x)
      (fun _ _ _ _ hab ↦ neg_lt_neg (strictAnti_doubleKappa hab))
      (fun _ hx ↦ ⟨neg_lt_neg (doubleKappa_mapsTo hx).2, neg_lt_zero.mpr (doubleKappa_mapsTo hx).1⟩)
      (fun _ hy ↦ doubleKappaInv_mapsTo ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (fun _ hy ↦ by dsimp only; rw [doubleKappa_doubleKappaInv ⟨by linarith [hy.2], by linarith [hy.1]⟩, neg_neg])
  exact contDiffOn_inv_of_deriv_ne_zero isOpen_Ioo isOpen_Ioo contDiff_doubleKappa.contDiffOn
    (fun x _ ↦ (deriv_doubleKappa_neg x).ne) doubleKappaInv_mapsTo (fun _ hy ↦ doubleKappa_doubleKappaInv hy)
    ((hneg.comp continuous_neg.continuousOn fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩).congr fun _ _ ↦ by simp)

/-! ### 3. Rounded-Corner Profile `curveU` and `curveS` -/

def cornerGA (u : ℝ) : ℝ := smoothDecayInv (1 - smoothRise (u / doubleL)) + u
def cornerGB (s : ℝ) : ℝ := s + doubleL * smoothRiseInv (1 - smoothDecay s)
lemma smoothDecayInv_one : smoothDecayInv 1 = 0 := by rw [← smoothDecay_zero, smoothDecayInv_smoothDecay (by norm_num)]
lemma smoothRiseInv_one : smoothRiseInv 1 = 1 := by unfold smoothRiseInv; rw [smoothDecayInv_one]; norm_num

private lemma smoothDecayInv_sub_rise_mono : MonotoneOn (fun t ↦ smoothDecayInv (1 - smoothRise (t / doubleL))) (Ioo 0 doubleL) := fun a ha b hb hab ↦ by
  have hrb : smoothRise (a / doubleL) ≤ smoothRise (b / doubleL) := by
    rcases le_or_gt (a / doubleL) (1 / 2) with h | h
    · rw [smoothRise_eq_zero_of_le h]; exact smoothRise_nonneg _
    · exact smoothRise_strictMonoOn.monotoneOn h (lt_of_lt_of_le h (div_le_div_of_nonneg_right hab doubleL_pos.le)) (div_le_div_of_nonneg_right hab doubleL_pos.le)
  have hya : 1 - smoothRise (a / doubleL) ∈ Ioo 0 (Real.exp 1) :=
    ⟨sub_pos.mpr (smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr ha.2)), lt_of_le_of_lt (by linarith [smoothRise_nonneg (a / doubleL)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hyb : 1 - smoothRise (b / doubleL) ∈ Ioo 0 (Real.exp 1) :=
    ⟨sub_pos.mpr (smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr hb.2)), lt_of_le_of_lt (by linarith [smoothRise_nonneg (b / doubleL)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  by_contra hlt; push Not at hlt
  have := smoothDecay_strictAntiOn (smoothDecayInv_lt_half hyb) (smoothDecayInv_lt_half hya) hlt
  rw [smoothDecay_smoothDecayInv hyb, smoothDecay_smoothDecayInv hya] at this; linarith

private lemma smoothRiseInv_sub_decay_mono : MonotoneOn (fun t ↦ doubleL * smoothRiseInv (1 - smoothDecay t)) (Ioo 0 1) := fun a ha b hb hab ↦ by
  have hdb : smoothDecay b ≤ smoothDecay a := by
    rcases le_or_gt (1 / 2) b with h | h
    · rw [smoothDecay_eq_zero_of_ge h]; exact smoothDecay_nonneg _
    · exact smoothDecay_strictAntiOn.antitoneOn (lt_of_le_of_lt hab h) h hab
  have hya : 1 - smoothDecay a ∈ Ioo 0 (Real.exp 1) := ⟨sub_pos.mpr (smoothDecay_lt_one_of_pos ha.1), lt_of_le_of_lt (by linarith [smoothDecay_nonneg a]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hyb : 1 - smoothDecay b ∈ Ioo 0 (Real.exp 1) := ⟨sub_pos.mpr (smoothDecay_lt_one_of_pos hb.1), lt_of_le_of_lt (by linarith [smoothDecay_nonneg b]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  refine mul_le_mul_of_nonneg_left ?_ doubleL_pos.le
  by_contra hlt; push Not at hlt
  have := smoothRise_strictMonoOn (smoothRiseInv_gt_half hyb) (smoothRiseInv_gt_half hya) hlt
  rw [smoothRise_smoothRiseInv hyb, smoothRise_smoothRiseInv hya] at this; linarith

private lemma cornerGA_contDiffOn : ContDiffOn ℝ ∞ cornerGA (Ioo 0 doubleL) := fun u hu ↦ by
  have h1 : 1 - smoothRise (u / doubleL) ∈ Ioo 0 (Real.exp 1) :=
    ⟨sub_pos.mpr (smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr hu.2)), lt_of_le_of_lt (by linarith [smoothRise_nonneg (u / doubleL)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hg : ContDiffAt ℝ ∞ (fun t ↦ 1 - smoothRise (t / doubleL)) u := contDiffAt_const.sub (contDiff_smoothRise.contDiffAt.comp u (contDiffAt_id.div_const _))
  exact (((contDiffOn_smoothDecayInv.contDiffAt (isOpen_Ioo.mem_nhds h1)).comp u hg).add contDiffAt_id).contDiffWithinAt

private lemma cornerGB_contDiffOn : ContDiffOn ℝ ∞ cornerGB (Ioo 0 1) := fun s hs ↦ by
  have h1 : 1 - smoothDecay s ∈ Ioo 0 (Real.exp 1) := ⟨sub_pos.mpr (smoothDecay_lt_one_of_pos hs.1), lt_of_le_of_lt (by linarith [smoothDecay_nonneg s]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hg : ContDiffAt ℝ ∞ (fun t ↦ 1 - smoothDecay t) s := contDiffAt_const.sub contDiff_smoothDecay.contDiffAt
  exact (contDiffAt_id.add (contDiffAt_const.mul ((contDiffOn_smoothRiseInv.contDiffAt (isOpen_Ioo.mem_nhds h1)).comp s hg))).contDiffWithinAt

private lemma cornerGA_strictMonoOn : StrictMonoOn cornerGA (Ioo 0 doubleL) := fun a ha b hb hab ↦ by
  unfold cornerGA; linarith [smoothDecayInv_sub_rise_mono ha hb hab.le]

private lemma cornerGB_strictMonoOn : StrictMonoOn cornerGB (Ioo 0 1) := fun a ha b hb hab ↦ by
  unfold cornerGB; linarith [smoothRiseInv_sub_decay_mono ha hb hab.le]

private lemma cornerGA_mapsTo : MapsTo cornerGA (Ioo 0 doubleL) (Ioo 0 (doubleL + 1 / 2)) := fun u hu ↦ by
  have h1 : 1 - smoothRise (u / doubleL) ∈ Ioo 0 (Real.exp 1) :=
    ⟨sub_pos.mpr (smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr hu.2)), lt_of_le_of_lt (by linarith [smoothRise_nonneg (u / doubleL)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  unfold cornerGA
  exact ⟨by linarith [smoothDecayInv_nonneg_of_le_one ⟨h1.1, by linarith [smoothRise_nonneg (u / doubleL)]⟩, hu.1], by linarith [smoothDecayInv_lt_half h1, hu.2]⟩

private lemma cornerGB_mapsTo : MapsTo cornerGB (Ioo 0 1) (Ioo (doubleL / 2) (doubleL + 1)) := fun s hs ↦ by
  have h1 : 1 - smoothDecay s ∈ Ioo 0 (Real.exp 1) := ⟨sub_pos.mpr (smoothDecay_lt_one_of_pos hs.1), lt_of_le_of_lt (by linarith [smoothDecay_nonneg s]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  unfold cornerGB
  exact ⟨by nlinarith [smoothRiseInv_gt_half h1, doubleL_pos, hs.1], by nlinarith [smoothRiseInv_le_one_of_le_one ⟨h1.1, by linarith [smoothDecay_nonneg s]⟩, doubleL_pos, hs.2]⟩

private lemma cornerGA_surj : SurjOn cornerGA (Ioo 0 doubleL) (Ioo 0 (doubleL + 1 / 2)) := fun y ⟨hy0, hy1⟩ ↦ by
  let ε := min (y / 2) (doubleL / 2)
  have hε : ε ∈ Ioo 0 doubleL := ⟨lt_min (half_pos hy0) (half_pos doubleL_pos), lt_of_le_of_lt (min_le_right _ _) (by linarith [doubleL_pos])⟩
  have hεA : cornerGA ε = ε := by unfold cornerGA; rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [min_le_right (y / 2) (doubleL / 2)])), sub_zero, smoothDecayInv_one, zero_add]
  let δ := min ((doubleL + 1 / 2 - y) / 4) (doubleL / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [doubleL_pos])
  have hδ_le : δ ≤ 1 / 4 := (min_le_right _ _).trans (by norm_num [doubleL])
  have hsB : 1 / 2 - δ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hdy : 1 - smoothDecay (1 / 2 - δ) ∈ Ioo 0 (Real.exp 1) := ⟨sub_pos.mpr (smoothDecay_lt_one_of_pos hsB.1), lt_of_le_of_lt (by linarith [smoothDecay_nonneg (1 / 2 - δ)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  let u₁ := doubleL * smoothRiseInv (1 - smoothDecay (1 / 2 - δ))
  have hu₁ : u₁ ∈ Ioo 0 doubleL := by
    have hgt := smoothRiseInv_gt_half hdy; have hsd := smoothDecay_pos_of_lt hsB.2
    have hlt1 : smoothRiseInv (1 - smoothDecay (1 / 2 - δ)) < 1 :=
      lt_of_le_of_ne (smoothRiseInv_le_one_of_le_one ⟨hdy.1, by linarith [smoothDecay_nonneg (1 / 2 - δ)]⟩)
        fun heq ↦ by have h1 := smoothRise_smoothRiseInv hdy; rw [heq, smoothRise_one] at h1; linarith
    exact ⟨mul_pos doubleL_pos (by linarith), by nlinarith [doubleL_pos]⟩
  let uB := max (doubleL - δ) u₁
  have huB : uB ∈ Ioo 0 doubleL := ⟨lt_of_lt_of_le hu₁.1 (le_max_right _ _), max_lt (by linarith) hu₁.2⟩
  have huB_ge : y ≤ cornerGA uB := by
    have h1 := smoothDecayInv_sub_rise_mono hu₁ huB (le_max_right _ _)
    have hval : smoothDecayInv (1 - smoothRise (u₁ / doubleL)) = 1 / 2 - δ := by
      rw [show u₁ / doubleL = smoothRiseInv (1 - smoothDecay (1 / 2 - δ)) by exact mul_div_cancel_left₀ _ doubleL_pos.ne',
        smoothRise_smoothRiseInv hdy, sub_sub_cancel, smoothDecayInv_smoothDecay hsB.2]
    unfold cornerGA; linarith [le_max_left (doubleL - δ) u₁, min_le_left ((doubleL + 1 / 2 - y) / 4) (doubleL / 4)]
  have hle : ε ≤ uB := by linarith [min_le_right (y / 2) (doubleL / 2), min_le_right ((doubleL + 1 / 2 - y) / 4) (doubleL / 4), le_max_left (doubleL - δ) u₁]
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hle (cornerGA_contDiffOn.continuousOn.mono fun t ht ↦ ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 huB.2⟩)
    ⟨by rw [hεA]; linarith [min_le_left (y / 2) (doubleL / 2)], huB_ge⟩
  exact ⟨u, ⟨lt_of_lt_of_le hε.1 hu.1, lt_of_le_of_lt hu.2 huB.2⟩, hfu⟩

private lemma cornerGB_surj : SurjOn cornerGB (Ioo 0 1) (Ioo (doubleL / 2) (doubleL + 1)) := fun y ⟨hy0, hy1⟩ ↦ by
  let δ := min ((y - doubleL / 2) / 4) (doubleL / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [doubleL_pos])
  have huA : doubleL / 2 + δ ∈ Ioo (doubleL / 2) doubleL := ⟨by linarith, by linarith [min_le_right ((y - doubleL / 2) / 4) (doubleL / 4)]⟩
  have hra : 1 - smoothRise ((doubleL / 2 + δ) / doubleL) ∈ Ioo 0 (Real.exp 1) :=
    ⟨sub_pos.mpr (smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr huA.2)), lt_of_le_of_lt (by linarith [smoothRise_nonneg ((doubleL / 2 + δ) / doubleL)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  let s₁ := smoothDecayInv (1 - smoothRise ((doubleL / 2 + δ) / doubleL))
  have hs₁ : s₁ ∈ Ioo (0 : ℝ) (1 / 2) := by
    have hpos : 0 < smoothRise ((doubleL / 2 + δ) / doubleL) := smoothRise_pos_of_gt ((lt_div_iff₀ doubleL_pos).mpr (by linarith [huA.1]))
    have hnn := smoothDecayInv_nonneg_of_le_one ⟨hra.1, by linarith [smoothRise_nonneg ((doubleL / 2 + δ) / doubleL)]⟩
    exact ⟨lt_of_le_of_ne hnn fun h0 ↦ by have h1 := smoothDecay_smoothDecayInv hra; change 0 = smoothDecayInv _ at h0; rw [← h0, smoothDecay_zero] at h1; linarith, smoothDecayInv_lt_half hra⟩
  let sA := min δ s₁
  have hsA : sA ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hδ hs₁.1, lt_of_le_of_lt (min_le_right _ _) (by linarith [hs₁.2])⟩
  have hsA_le : cornerGB sA ≤ y := by
    have h1 := smoothRiseInv_sub_decay_mono hsA ⟨hs₁.1, by linarith [hs₁.2]⟩ (min_le_right _ _)
    have hgt : 1 / 2 < (doubleL / 2 + δ) / doubleL := (lt_div_iff₀ doubleL_pos).mpr (by linarith [huA.1])
    have hval : doubleL * smoothRiseInv (1 - smoothDecay s₁) = doubleL / 2 + δ := by
      rw [smoothDecay_smoothDecayInv hra, sub_sub_cancel, smoothRiseInv_smoothRise hgt, mul_div_cancel₀ _ doubleL_pos.ne']
    unfold cornerGB; linarith [min_le_left δ s₁, min_le_left ((y - doubleL / 2) / 4) (doubleL / 4)]
  let sB := max (1 / 2) ((y - doubleL + 1) / 2)
  have hsB : sB ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hsB_ge : y ≤ cornerGB sB := by
    unfold cornerGB; rw [smoothDecay_eq_zero_of_ge (le_max_left _ _), sub_zero, smoothRiseInv_one, mul_one]; linarith [le_max_right (1 / 2) ((y - doubleL + 1) / 2)]
  have hle : sA ≤ sB := le_trans (min_le_right _ _) (le_trans hs₁.2.le (le_max_left _ _))
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hle (cornerGB_contDiffOn.continuousOn.mono fun t ht ↦ ⟨lt_of_lt_of_le hsA.1 ht.1, lt_of_le_of_lt ht.2 hsB.2⟩) ⟨hsA_le, hsB_ge⟩
  exact ⟨s, ⟨lt_of_lt_of_le hsA.1 hs.1, lt_of_le_of_lt hs.2 hsB.2⟩, hfs⟩

def cornerGAInv (lam : ℝ) : ℝ := if h : ∃ u ∈ Ioo 0 doubleL, cornerGA u = lam then h.choose else 0
def cornerGBInv (lam : ℝ) : ℝ := if h : ∃ s ∈ Ioo 0 1, cornerGB s = lam then h.choose else 0

lemma cornerGAInv_spec {lam : ℝ} (h : lam ∈ Ioo 0 (doubleL + 1 / 2)) :
    cornerGAInv lam ∈ Ioo 0 doubleL ∧ cornerGA (cornerGAInv lam) = lam := by
  have hex : ∃ u ∈ Ioo 0 doubleL, cornerGA u = lam := cornerGA_surj h
  unfold cornerGAInv; rw [dif_pos hex]; exact hex.choose_spec
lemma cornerGAInv_cornerGA {u : ℝ} (hu : u ∈ Ioo 0 doubleL) : cornerGAInv (cornerGA u) = u :=
  have ⟨h1, h2⟩ := cornerGAInv_spec (cornerGA_mapsTo hu); cornerGA_strictMonoOn.injOn h1 hu h2

lemma cornerGBInv_spec {lam : ℝ} (h : lam ∈ Ioo (doubleL / 2) (doubleL + 1)) :
    cornerGBInv lam ∈ Ioo 0 1 ∧ cornerGB (cornerGBInv lam) = lam := by
  have hex : ∃ s ∈ Ioo 0 1, cornerGB s = lam := cornerGB_surj h
  unfold cornerGBInv; rw [dif_pos hex]; exact hex.choose_spec
lemma cornerGBInv_cornerGB {s : ℝ} (hs : s ∈ Ioo 0 1) : cornerGBInv (cornerGB s) = s :=
  have ⟨h1, h2⟩ := cornerGBInv_spec (cornerGB_mapsTo hs); cornerGB_strictMonoOn.injOn h1 hs h2

lemma contDiffOn_cornerGAInv : ContDiffOn ℝ ∞ cornerGAInv (Ioo 0 (doubleL + 1 / 2)) :=
  contDiffOn_inv_of_deriv_ne_zero isOpen_Ioo isOpen_Ioo cornerGA_contDiffOn (fun u hu ↦ by
    have h1 : 1 - smoothRise (u / doubleL) ∈ Ioo 0 (Real.exp 1) :=
      ⟨sub_pos.mpr (smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr hu.2)), lt_of_le_of_lt (by linarith [smoothRise_nonneg (u / doubleL)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
    have hg : ContDiffAt ℝ ∞ (fun t ↦ 1 - smoothRise (t / doubleL)) u := contDiffAt_const.sub (contDiff_smoothRise.contDiffAt.comp u (contDiffAt_id.div_const _))
    have hcomp := (contDiffOn_smoothDecayInv.contDiffAt (isOpen_Ioo.mem_nhds h1)).comp u hg
    have hf : DifferentiableAt ℝ (fun t ↦ smoothDecayInv (1 - smoothRise (t / doubleL))) u :=
      (hcomp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
    have hd : deriv cornerGA u = deriv (fun t ↦ smoothDecayInv (1 - smoothRise (t / doubleL))) u + 1 := (hf.hasDerivAt.add (hasDerivAt_id u)).deriv
    have hpos : 0 < deriv cornerGA u := by linarith [hd, deriv_nonneg_of_monotoneOn smoothDecayInv_sub_rise_mono hu hf]
    exact hpos.ne')
    (fun _ h ↦ (cornerGAInv_spec h).1) (fun _ h ↦ (cornerGAInv_spec h).2)
    (continuousOn_inv_of_strictMonoOn cornerGA_strictMonoOn cornerGA_mapsTo (fun _ h ↦ (cornerGAInv_spec h).1) (fun _ h ↦ (cornerGAInv_spec h).2))

lemma contDiffOn_cornerGBInv : ContDiffOn ℝ ∞ cornerGBInv (Ioo (doubleL / 2) (doubleL + 1)) :=
  contDiffOn_inv_of_deriv_ne_zero isOpen_Ioo isOpen_Ioo cornerGB_contDiffOn (fun s hs ↦ by
    have h1 : 1 - smoothDecay s ∈ Ioo 0 (Real.exp 1) := ⟨sub_pos.mpr (smoothDecay_lt_one_of_pos hs.1), lt_of_le_of_lt (by linarith [smoothDecay_nonneg s]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
    have hg : ContDiffAt ℝ ∞ (fun t ↦ 1 - smoothDecay t) s := contDiffAt_const.sub contDiff_smoothDecay.contDiffAt
    have hf : DifferentiableAt ℝ (fun t ↦ doubleL * smoothRiseInv (1 - smoothDecay t)) s :=
      ((contDiffAt_const.mul ((contDiffOn_smoothRiseInv.contDiffAt (isOpen_Ioo.mem_nhds h1)).comp s hg)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
    have hd : deriv cornerGB s = 1 + deriv (fun t ↦ doubleL * smoothRiseInv (1 - smoothDecay t)) s := ((hasDerivAt_id s).add hf.hasDerivAt).deriv
    have hpos : 0 < deriv cornerGB s := by linarith [hd, deriv_nonneg_of_monotoneOn smoothRiseInv_sub_decay_mono hs hf]
    exact hpos.ne')
    (fun _ h ↦ (cornerGBInv_spec h).1) (fun _ h ↦ (cornerGBInv_spec h).2)
    (continuousOn_inv_of_strictMonoOn cornerGB_strictMonoOn cornerGB_mapsTo (fun _ h ↦ (cornerGBInv_spec h).1) (fun _ h ↦ (cornerGBInv_spec h).2))

/-- Rounded boundary profile `(curveS lam, curveU lam)` for `lam ∈ [0, doubleL + 1)`. -/
def curveU (lam : ℝ) : ℝ := if lam ≤ doubleL / 2 then lam else if lam < doubleL + 1 / 2 then cornerGAInv lam else doubleL
def curveS (lam : ℝ) : ℝ := lam - curveU lam

lemma curveU_eq_cornerGAInv {lam : ℝ} (h : lam ∈ Ioo 0 (doubleL + 1 / 2)) : curveU lam = cornerGAInv lam := by
  unfold curveU; split_ifs with h1
  · have hA : cornerGA lam = lam := by unfold cornerGA; rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith)), sub_zero, smoothDecayInv_one, zero_add]
    rw [← hA, cornerGAInv_cornerGA ⟨h.1, by linarith [doubleL_pos]⟩, hA]
  · rfl
  · exact absurd h.2 ‹_›

lemma curve_props {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < doubleL + 1) :
    0 ≤ curveS lam ∧ curveS lam < 1 ∧ 0 ≤ curveU lam ∧ curveU lam ≤ doubleL ∧
    smoothRise (curveU lam / doubleL) + smoothDecay (curveS lam) = 1 := by
  unfold curveS curveU; split_ifs with ha hb
  · rw [sub_self, smoothDecay_zero, smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith))]
    exact ⟨le_rfl, zero_lt_one, h0, by linarith [doubleL_pos], by norm_num⟩
  · have hsp := cornerGAInv_spec ⟨by linarith [doubleL_pos], hb⟩
    have hlt : 1 - smoothRise (cornerGAInv lam / doubleL) ∈ Ioo 0 (Real.exp 1) :=
      ⟨sub_pos.mpr (smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr hsp.1.2)), lt_of_le_of_lt (by linarith [smoothRise_nonneg (cornerGAInv lam / doubleL)]) (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
    have hsd : lam - cornerGAInv lam = smoothDecayInv (1 - smoothRise (cornerGAInv lam / doubleL)) := by have := hsp.2; unfold cornerGA at this; linarith
    rw [hsd, smoothDecay_smoothDecayInv hlt]
    exact ⟨smoothDecayInv_nonneg_of_le_one ⟨hlt.1, by linarith [smoothRise_nonneg (cornerGAInv lam / doubleL)]⟩, by linarith [smoothDecayInv_lt_half hlt], hsp.1.1.le, hsp.1.2.le, by ring⟩
  · rw [div_self doubleL_pos.ne', smoothRise_one, smoothDecay_eq_zero_of_ge (by linarith)]
    exact ⟨by linarith, by linarith, doubleL_pos.le, le_rfl, by norm_num⟩

lemma curve_unique {s u : ℝ} (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (huL : u ≤ doubleL)
    (heq : smoothRise (u / doubleL) + smoothDecay s = 1) : u = curveU (s + u) ∧ s = curveS (s + u) := by
  suffices hU : u = curveU (s + u) from ⟨hU, by unfold curveS; linarith⟩
  unfold curveU; split_ifs with ha hb
  · rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith)), zero_add] at heq
    have hs : s = 0 := by by_contra hne; linarith [smoothDecay_lt_one_of_pos (lt_of_le_of_ne hs0 (Ne.symm hne))]
    linarith
  · have huLt : u < doubleL := lt_of_le_of_ne huL fun h ↦ by
      rw [h, div_self doubleL_pos.ne', smoothRise_one] at heq
      have hge : 1 / 2 ≤ s := by by_contra hlt; push Not at hlt; linarith [smoothDecay_pos_of_lt hlt]
      linarith
    have hsLt : s < 1 / 2 := by by_contra hge; push Not at hge; rw [smoothDecay_eq_zero_of_ge hge, add_zero] at heq; linarith [smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr huLt)]
    have huPos : 0 < u := by by_contra hle; push Not at hle; rw [le_antisymm hle hu0, zero_div, smoothRise_eq_zero_of_le (by norm_num), zero_add] at heq; linarith [smoothDecay_lt_one_of_pos (by linarith : 0 < s)]
    have hA : cornerGA u = s + u := by unfold cornerGA; rw [show 1 - smoothRise (u / doubleL) = smoothDecay s by linarith, smoothDecayInv_smoothDecay hsLt]
    rw [← hA, cornerGAInv_cornerGA ⟨huPos, huLt⟩]
  · have hge : 1 / 2 ≤ s := by linarith
    rw [smoothDecay_eq_zero_of_ge hge, add_zero] at heq
    by_contra hne; linarith [smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr (lt_of_le_of_ne huL hne))]

lemma curveS_eq_cornerGBInv {lam : ℝ} (h : lam ∈ Ioo (doubleL / 2) (doubleL + 1)) : curveS lam = cornerGBInv lam := by
  have hp := curve_props (by linarith [doubleL_pos, h.1]) h.2
  have hsPos : 0 < curveS lam := by
    by_contra h0; push Not at h0; have hcs : curveS lam = 0 := le_antisymm h0 hp.1
    have hcu : curveU lam = lam := by unfold curveS at hcs; linarith
    have := hp.2.2.2.2; rw [hcs, smoothDecay_zero] at this
    have hgt : 1 / 2 < curveU lam / doubleL := (lt_div_iff₀ doubleL_pos).mpr (by rw [hcu]; linarith [h.1])
    linarith [smoothRise_pos_of_gt hgt]
  have hB : cornerGB (curveS lam) = lam := by
    have huGt : doubleL / 2 < curveU lam := by
      have := hp.2.2.2.2; by_contra hle; push Not at hle
      rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith)), zero_add] at this; linarith [smoothDecay_lt_one_of_pos hsPos]
    have hdiv : 1 / 2 < curveU lam / doubleL := (lt_div_iff₀ doubleL_pos).mpr (by linarith)
    unfold cornerGB
    rw [show 1 - smoothDecay (curveS lam) = smoothRise (curveU lam / doubleL) by linarith [hp.2.2.2.2],
      smoothRiseInv_smoothRise hdiv, mul_div_cancel₀ _ doubleL_pos.ne']
    unfold curveS; ring
  have h1 := cornerGBInv_cornerGB ⟨hsPos, hp.2.1⟩; rw [hB] at h1; exact h1.symm

lemma continuousOn_curveS : ContinuousOn curveS (Ico 0 (doubleL + 1)) := fun lam hlam ↦ by
  by_cases h0 : lam < doubleL / 2
  · exact (continuous_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h0)) fun t ht ↦ by
        unfold curveS curveU; rw [if_pos (le_of_lt ht), sub_self])
      (by unfold curveS curveU; rw [if_pos (le_of_lt h0), sub_self])
  · by_cases hA : lam < doubleL + 1 / 2
    · have hmem : lam ∈ Ioo 0 (doubleL + 1 / 2) := ⟨by linarith [doubleL_pos, not_lt.mp h0], hA⟩
      exact (continuous_id.continuousAt.sub (contDiffOn_cornerGAInv.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem))).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmem)) fun t ht ↦ by unfold curveS; rw [curveU_eq_cornerGAInv ht]; rfl)
        (by unfold curveS; rw [curveU_eq_cornerGAInv hmem]; rfl)
    · have hmem : lam ∈ Ioo (doubleL / 2) (doubleL + 1) := ⟨by linarith [doubleL_pos, not_lt.mp hA], hlam.2⟩
      exact (contDiffOn_cornerGBInv.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmem)) fun t ht ↦ curveS_eq_cornerGBInv ht)
        (curveS_eq_cornerGBInv hmem)

/-! ### 5. Collar Coordinate and Collar-Homotopy Helpers -/

section CollarHelpers

variable {d : ℕ} {N M : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]

lemma mkHalfClamped_mem_collar {x : N} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (x, mkHalfClamped s) ∈ collarOpen N := by
  change (mkHalfClamped s).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left hs0]; exact hs1

lemma mkHalfClamped_eq_of_eq {s : ℝ} {t : EuclideanHalfSpace 1} (h : s = t.1 0) :
    mkHalfClamped s = t := by
  ext i; rw [Subsingleton.elim i 0, mkHalfClamped_val_zero, h, max_eq_left t.2]

lemma collar_val_eq_of_snd (c : BoundaryCollar (𝓡 d) ∞ N M) {p : M} (hp : p ∈ c.target)
    {s : ℝ} (hs : ((c.symmVal ⟨p, hp⟩).1, mkHalfClamped s) ∈ collarOpen N)
    (heq : s = (c.symmVal ⟨p, hp⟩).2.1 0) :
    c.val ⟨((c.symmVal ⟨p, hp⟩).1, mkHalfClamped s), hs⟩ = p := by
  have hsub : (⟨((c.symmVal ⟨p, hp⟩).1, mkHalfClamped s), hs⟩ : collarOpen N) =
      ⟨c.symmVal ⟨p, hp⟩, c.symmVal_mem_collar ⟨p, hp⟩⟩ :=
    Subtype.ext (Prod.ext rfl (mkHalfClamped_eq_of_eq heq))
  rw [hsub]; exact c.val_symmVal ⟨p, hp⟩

lemma collar_val_eq_bdy (c : BoundaryCollar (𝓡 d) ∞ N M) {x y : N} {s : ℝ}
    (hs : (y, mkHalfClamped s) ∈ collarOpen N) (hx : y = x) (hs0 : s = 0) :
    c.val ⟨(y, mkHalfClamped s), hs⟩ = c.bdy x :=
  congrArg c.val (Subtype.ext (Prod.ext hx (mkHalfClamped_eq_of_eq (by rw [hs0]; rfl))))

private lemma convex_lt_one {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : a < 1) (hb : b < 1) :
    (1 - r) * a + r * b < 1 := by
  rcases eq_or_lt_of_le hr0 with rfl | hpos
  · linarith
  · nlinarith

/-- Linear homotopy along a boundary collar `c` between a collar-reparametrized map
`f ∘ (id × sFn)` and `f`, fixed on `∂M` and outside `s < 1/2`. -/
lemma exists_collarHomotopy [CompactSpace N] [T2Space M] {X : Type*} [TopologicalSpace X]
    (f : M → X) (hf : Continuous f) (c : BoundaryCollar (𝓡 d) ∞ N M) (sFn : ℝ → ℝ)
    (hsC : ContinuousOn sFn (Ico 0 1)) (hsR : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ sFn s ∧ sFn s < 1)
    (hsFar : ∀ s ∈ Ico (1 / 2 : ℝ) 1, sFn s = s) (hs0 : sFn 0 = 0) :
    ∃ H : Icc (0 : ℝ) 1 × M → X, Continuous H ∧
      (∀ p, H (⊥, p) = f (if hp : p ∈ c.target then c.val ⟨((c.symmVal ⟨p, hp⟩).1, mkHalfClamped (sFn ((c.symmVal ⟨p, hp⟩).2.1 0))),
        mkHalfClamped_mem_collar (hsR _ ⟨(c.symmVal ⟨p, hp⟩).2.2, c.symmVal_mem_collar ⟨p, hp⟩⟩).1 (hsR _ ⟨(c.symmVal ⟨p, hp⟩).2.2, c.symmVal_mem_collar ⟨p, hp⟩⟩).2⟩ else p)) ∧
      (∀ p, H (⊤, p) = f p) ∧ (∀ r x, H (r, c.bdy x) = f (c.bdy x)) := by
  let H : Icc (0 : ℝ) 1 × M → X := fun ⟨r, p⟩ ↦
    if hp : p ∈ c.target then
      let q := c.symmVal ⟨p, hp⟩; let sr := (1 - r.1) * sFn (q.2.1 0) + r.1 * q.2.1 0
      have hsr := hsR (q.2.1 0) ⟨q.2.2, c.symmVal_mem_collar ⟨p, hp⟩⟩
      f (c.val ⟨(q.1, mkHalfClamped sr), mkHalfClamped_mem_collar (by nlinarith [r.2.1, r.2.2, hsr.1, q.2.2]) (convex_lt_one r.2.1 r.2.2 hsr.2 (c.symmVal_mem_collar ⟨p, hp⟩))⟩)
    else f p
  refine ⟨H, continuous_iff_continuousAt.mpr fun ⟨r, p⟩ ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun r x ↦ ?_⟩
  · by_cases hp : p ∈ c.target
    · let U : Set (Icc (0 : ℝ) 1 × M) := univ ×ˢ c.target
      have hsym : Continuous (fun z : U ↦ c.symmVal ⟨z.1.2, z.2.2⟩) :=
        continuous_subtype_val.comp (c.toDiffeomorph.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk fun z ↦ z.2.2))
      have hsr_c : Continuous (fun z : U ↦ (1 - z.1.1.1) * sFn ((c.symmVal ⟨z.1.2, z.2.2⟩).2.1 0) + z.1.1.1 * (c.symmVal ⟨z.1.2, z.2.2⟩).2.1 0) :=
        ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).mul
          (hsC.comp_continuous (continuous_halfCoord.comp (continuous_snd.comp hsym)) fun z ↦ ⟨(c.symmVal ⟨z.1.2, z.2.2⟩).2.2, c.symmVal_mem_collar ⟨z.1.2, z.2.2⟩⟩)).add
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul (continuous_halfCoord.comp (continuous_snd.comp hsym)))
      exact (continuousOn_iff_continuous_domRestrict.mpr
        ((hf.comp (c.toDiffeomorph.continuous.subtype_val.comp (((continuous_fst.comp hsym).prodMk (continuous_mkHalfClamped.comp hsr_c)).subtype_mk fun z ↦ by
          have hsr := hsR _ ⟨(c.symmVal ⟨z.1.2, z.2.2⟩).2.2, c.symmVal_mem_collar ⟨z.1.2, z.2.2⟩⟩
          exact mkHalfClamped_mem_collar (by nlinarith [z.1.1.2.1, z.1.1.2.2, hsr.1, (c.symmVal ⟨z.1.2, z.2.2⟩).2.2])
            (convex_lt_one z.1.1.2.1 z.1.1.2.2 hsr.2 (c.symmVal_mem_collar ⟨z.1.2, z.2.2⟩))))).congr
            fun ⟨⟨_, _⟩, ⟨_, hp'⟩⟩ ↦ by dsimp only [Function.comp_apply, Set.domRestrict_apply, H]; rw [dif_pos hp']; rfl)).continuousAt
        ((isOpen_univ.prod c.targetOpen.isOpen).mem_nhds ⟨trivial, hp⟩)
    · have hfar : p ∈ collarFarOpen c := fun ⟨q, _, hq⟩ ↦ hp (hq ▸ c.val_mem_target q)
      exact (hf.comp continuous_snd).continuousAt.congr (Filter.eventually_of_mem ((isOpen_univ.prod (collarFarOpen c).isOpen).mem_nhds ⟨trivial, hfar⟩) fun ⟨_, p'⟩ ⟨_, hp'⟩ ↦ by
        dsimp only [Function.comp_apply, H]; split_ifs with hm
        · have hge : 1 / 2 ≤ (c.symmVal ⟨p', hm⟩).2.1 0 := le_of_not_ge fun hle ↦ hp' ⟨⟨c.symmVal ⟨p', hm⟩, c.symmVal_mem_collar ⟨p', hm⟩⟩, hle, c.val_symmVal ⟨p', hm⟩⟩
          exact (congrArg f (collar_val_eq_of_snd c hm _ (by rw [hsFar _ ⟨hge, c.symmVal_mem_collar ⟨p', hm⟩⟩]; ring))).symm
        · rfl)
  · dsimp only [H]; split_ifs with hm
    · exact congrArg f (congrArg c.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by change (1 - (0 : ℝ)) * _ + 0 * _ = _; ring)))))
    · rfl
  · dsimp only [H]; split_ifs with hm
    · exact congrArg f (collar_val_eq_of_snd c hm _ (by change (1 - (1 : ℝ)) * _ + 1 * _ = _; ring))
    · rfl
  · dsimp only [H]; rw [dif_pos (c.bdy_mem_target x)]
    exact congrArg f (collar_val_eq_bdy c _ (by rw [c.symmVal_bdy x]) (by rw [show (c.symmVal ⟨c.bdy x, c.bdy_mem_target x⟩).2.1 0 = 0 by rw [c.symmVal_bdy x]; rfl, hs0]; ring))

end CollarHelpers

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
