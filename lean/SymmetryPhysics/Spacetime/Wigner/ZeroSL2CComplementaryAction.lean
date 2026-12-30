/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CComplementarySpace

/-!
# Möbius Schwartz Action & Riesz Inner-Product Invariance for `SL(2, ℂ)` Complementary Series

Defines the `SL(2, ℂ)` Möbius action `compActSchwartz σ A f` on smooth compactly supported
functions vanishing near `sl2cPoleSet A`, and proves exact preservation of the Riesz inner product
`rieszEmbed_compAct_inner`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform Classical
noncomputable section

/-- Finite pole set `(mobiusDom A)ᶜ` of an `SL(2, ℂ)` Möbius transformation. -/
def sl2cPoleSet (A : SL2C) : Finset ℂ :=
  if A.1 1 0 = 0 then ∅ else {-(A.1 1 1) / A.1 1 0}

lemma mem_sl2cPoleSet_iff (A : SL2C) (z : ℂ) :
    z ∈ (sl2cPoleSet A : Set ℂ) ↔ z ∉ mobiusDom A := by
  by_cases hc : A.1 1 0 = 0
  · have hd : A.1 1 1 ≠ 0 := by
      have hdet := A.2; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    simp [sl2cPoleSet, hc, mobiusDom, mobiusDenom, hd]
  · simp only [sl2cPoleSet, hc, ↓reduceIte, Finset.coe_singleton, Set.mem_singleton_iff,
      mobiusDom, Set.mem_ofPred_eq, not_not, mobiusDenom]
    exact ⟨fun h => by rw [h, mul_div_cancel₀ _ hc]; ring,
      fun h => by field_simp [hc]; linear_combination h⟩

/-- Pointwise complementary-series `SL(2, ℂ)` action on functions `ℂ → ℂ`. -/
def compActFn (σ : ℝ) (A : SL2C) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ mobiusDom A⁻¹ then
    ((‖mobiusDenom A⁻¹ z‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f (mobiusAct A⁻¹ z)
  else 0

lemma compActFn_zero_near_inv_pole (σ : ℝ) (A : SL2C) {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    {p : ℂ} (hp : p ∉ mobiusDom A⁻¹) :
    ∃ U ∈ 𝓝 p, Set.EqOn (compActFn σ A f) 0 U := by
  have hdet : (A⁻¹).1 0 0 * (A⁻¹).1 1 1 - (A⁻¹).1 0 1 * (A⁻¹).1 1 0 = 1 := by
    have h := (A⁻¹).2; rwa [Matrix.det_fin_two] at h
  have hden0 : (A⁻¹).1 1 0 * p + (A⁻¹).1 1 1 = 0 := by simpa [mobiusDom, mobiusDenom] using hp
  have hnum_ne : (A⁻¹).1 0 0 * p + (A⁻¹).1 0 1 ≠ 0 := by
    intro h0
    have hc : (A⁻¹).1 1 0 ≠ 0 := by
      intro hc0; rw [hc0, zero_mul, zero_add] at hden0
      rw [hc0, hden0, mul_zero, mul_zero, sub_zero] at hdet; exact zero_ne_one hdet
    have hp_eq : p = -(A⁻¹).1 1 1 / (A⁻¹).1 1 0 := by
      field_simp [hc]; linear_combination hden0
    rw [hp_eq] at h0
    have h1 : (A⁻¹).1 0 0 * (-(A⁻¹).1 1 1) + (A⁻¹).1 0 1 * (A⁻¹).1 1 0 = 0 := by
      field_simp [hc] at h0; linear_combination h0
    have hzero : (0 : ℂ) = 1 := by linear_combination h1 + hdet
    exact zero_ne_one hzero
  obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R' : ℝ := max R 0 + 1
  have hnum_cont : Continuous (fun z : ℂ => (A⁻¹).1 0 0 * z + (A⁻¹).1 0 1) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hden_cont : Continuous (mobiusDenom A⁻¹) :=
    (continuous_const.mul continuous_id).add continuous_const
  let U := {z : ℂ | ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / 2 < ‖(A⁻¹).1 0 0 * z + (A⁻¹).1 0 1‖} ∩
    {z : ℂ | ‖mobiusDenom A⁻¹ z‖ < ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / (2 * R')}
  have hU_open : IsOpen U := (isOpen_lt continuous_const hnum_cont.norm).inter
    (isOpen_lt hden_cont.norm continuous_const)
  have hp_U : p ∈ U := ⟨show ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / 2 < ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ from
    half_lt_self (norm_pos_iff.mpr hnum_ne),
    show ‖mobiusDenom A⁻¹ p‖ < ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / (2 * R') by
      rw [mobiusDenom, hden0, norm_zero]; exact div_pos (norm_pos_iff.mpr hnum_ne) (by positivity)⟩
  refine ⟨U, hU_open.mem_nhds hp_U, fun z hz => ?_⟩
  by_cases hdom : z ∈ mobiusDom A⁻¹
  · have hden_pos : 0 < ‖mobiusDenom A⁻¹ z‖ := norm_pos_iff.mpr hdom
    have hgt : R' < ‖mobiusAct A⁻¹ z‖ := by
      rw [mobiusAct, norm_div, lt_div_iff₀ hden_pos]
      have hz1 : ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / 2 < ‖(A⁻¹).1 0 0 * z + (A⁻¹).1 0 1‖ := hz.1
      have hz2 : ‖mobiusDenom A⁻¹ z‖ < ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / (2 * R') := hz.2
      have h1 : R' * ‖mobiusDenom A⁻¹ z‖ < R' * (‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / (2 * R')) :=
        mul_lt_mul_of_pos_left hz2 (by positivity)
      have h2 : R' * (‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / (2 * R')) = ‖(A⁻¹).1 0 0 * p + (A⁻¹).1 0 1‖ / 2 := by
        field_simp [show R' ≠ 0 by positivity]
      linarith
    have hnot : mobiusAct A⁻¹ z ∉ tsupport f := fun hmem => by
      have h1 : ‖mobiusAct A⁻¹ z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      linarith [le_max_left R 0]
    simp only [compActFn, hdom, ↓reduceIte, Pi.zero_apply, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  · simp [compActFn, hdom]

lemma compActFn_hasCompactSupport (σ : ℝ) (A : SL2C) {f : 𝓢(ℂ, ℂ)}
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear (sl2cPoleSet A : Set ℂ) f) :
    HasCompactSupport (compActFn σ A f) := by
  by_cases hc : A.1 1 0 = 0
  · have hd : A.1 1 1 ≠ 0 := by
      have hdet := A.2; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    have ha : A.1 0 0 ≠ 0 := by
      have hdet := A.2; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact left_ne_zero_of_mul_eq_one hdet
    have hinv_c : (A⁻¹).1 1 0 = 0 := by simp [Matrix.adjugate_fin_two, hc]
    have hinv_a : (A⁻¹).1 0 0 = A.1 1 1 := by simp [Matrix.adjugate_fin_two]
    have hinv_d : (A⁻¹).1 1 1 = A.1 0 0 := by simp [Matrix.adjugate_fin_two]
    obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
    let M := (max R 0 * ‖A.1 0 0‖ + ‖(A⁻¹).1 0 1‖) / ‖A.1 1 1‖
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) M) fun z hz => ?_
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hdom : z ∈ mobiusDom A⁻¹ := by simp [mobiusDom, mobiusDenom, hinv_c, hinv_d, ha]
    have hnorm : R < ‖mobiusAct A⁻¹ z‖ := by
      rw [mobiusAct, mobiusDenom, hinv_c, hinv_a, hinv_d, zero_mul, zero_add, norm_div,
        lt_div_iff₀ (norm_pos_iff.mpr ha)]
      have h1 : ‖A.1 1 1‖ * M < ‖A.1 1 1 * z‖ := by
        rw [norm_mul]; exact mul_lt_mul_of_pos_left hgt (norm_pos_iff.mpr hd)
      have h2 : ‖A.1 1 1‖ * M = max R 0 * ‖A.1 0 0‖ + ‖(A⁻¹).1 0 1‖ := by
        dsimp only [M]; field_simp [norm_ne_zero_iff.mpr hd]
      have h3 := norm_add_le (A.1 1 1 * z + (A⁻¹).1 0 1) (-(A⁻¹).1 0 1)
      simp only [add_neg_cancel_right, norm_neg] at h3
      have h4 : R * ‖A.1 0 0‖ ≤ max R 0 * ‖A.1 0 0‖ := mul_le_mul_of_nonneg_right (le_max_left R 0) (norm_nonneg _)
      linarith
    have hnot : mobiusAct A⁻¹ z ∉ tsupport f := fun hm => by
      have : ‖mobiusAct A⁻¹ z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
      linarith
    exact hz (by simp [compActFn, hdom, image_eq_zero_of_notMem_tsupport hnot])
  · let p := -(A.1 1 1) / A.1 1 0
    have hp_mem : p ∈ (sl2cPoleSet A : Set ℂ) := by simp [sl2cPoleSet, hc, p]
    obtain ⟨U, hU_nhds, hU_zero⟩ := hf_van p hp_mem
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hinv_c : (A⁻¹).1 1 0 = -(A.1 1 0) := by simp [Matrix.adjugate_fin_two]
    have hinv_a : (A⁻¹).1 0 0 = A.1 1 1 := by simp [Matrix.adjugate_fin_two]
    have hinv_b : (A⁻¹).1 0 1 = -(A.1 0 1) := by simp [Matrix.adjugate_fin_two]
    have hinv_d : (A⁻¹).1 1 1 = A.1 0 0 := by simp [Matrix.adjugate_fin_two]
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have h := A.2; rwa [Matrix.det_fin_two] at h
    let M := (‖A.1 0 0‖ + (‖A.1 1 0‖ * δ)⁻¹) / ‖A.1 1 0‖ + 1
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) M) fun z hz => ?_
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hden_lb : (‖A.1 1 0‖ * δ)⁻¹ < ‖mobiusDenom A⁻¹ z‖ := by
      rw [mobiusDenom, hinv_c, hinv_d]
      have h1 : ‖A.1 1 0‖ * M < ‖-(A.1 1 0) * z‖ := by
        rw [norm_mul, norm_neg]; exact mul_lt_mul_of_pos_left hgt (norm_pos_iff.mpr hc)
      have h2 : ‖A.1 1 0‖ * M = ‖A.1 0 0‖ + (‖A.1 1 0‖ * δ)⁻¹ + ‖A.1 1 0‖ := by
        dsimp only [M]; field_simp [norm_ne_zero_iff.mpr hc]
      have h3 := norm_add_le (-(A.1 1 0) * z + A.1 0 0) (-(A.1 0 0))
      simp only [add_neg_cancel_right, norm_neg] at h3
      linarith [norm_pos_iff.mpr hc]
    have hdom : z ∈ mobiusDom A⁻¹ := norm_pos_iff.mp ((inv_pos.mpr (mul_pos (norm_pos_iff.mpr hc) hδ_pos)).trans hden_lb)
    have hdiff : mobiusAct A⁻¹ z - p = (A.1 1 0 * mobiusDenom A⁻¹ z)⁻¹ := by
      simp only [mobiusAct, mobiusDenom, hinv_a, hinv_b, hinv_c, hinv_d, p]
      have hne : -(A.1 1 0) * z + A.1 0 0 ≠ 0 := by simpa [mobiusDom, mobiusDenom, hinv_c, hinv_d] using hdom
      have hne' : -(z * A.1 1 0) + A.1 0 0 ≠ 0 := fun h0 => hne (by linear_combination h0)
      field_simp [hc, hne, hne']; linear_combination hdet
    have hdist : dist (mobiusAct A⁻¹ z) p < δ := by
      have hinv_lt : (‖mobiusDenom A⁻¹ z‖)⁻¹ < ‖A.1 1 0‖ * δ :=
        (inv_lt_comm₀ (mul_pos (norm_pos_iff.mpr hc) hδ_pos) (norm_pos_iff.mpr hdom)).mp hden_lb
      rw [dist_eq_norm, hdiff, norm_inv, norm_mul, mul_inv,
        inv_mul_lt_iff₀ (norm_pos_iff.mpr hc)]
      exact hinv_lt
    have hf0 : f (mobiusAct A⁻¹ z) = 0 := hU_zero (hδ_ball hdist)
    exact hz (by simp [compActFn, hdom, hf0])

lemma compActFn_contDiff (σ : ℝ) (A : SL2C) {f : 𝓢(ℂ, ℂ)} (hf_supp : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (compActFn σ A f) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hdom : z ∈ mobiusDom A⁻¹
  · have hopen : mobiusDom A⁻¹ ∈ 𝓝 z :=
      (isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)).mem_nhds hdom
    have heq : compActFn σ A f =ᶠ[𝓝 z] fun w =>
        ((‖mobiusDenom A⁻¹ w‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f (mobiusAct A⁻¹ w) :=
      Filter.eventually_of_mem hopen fun w hw => by simp only [compActFn, hw, ↓reduceIte]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hden_cdC : ContDiffAt ℂ (⊤ : ℕ∞) (mobiusDenom A⁻¹) z :=
      (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
    have hnum_cdC : ContDiffAt ℂ (⊤ : ℕ∞) (fun w : ℂ => (A⁻¹).1 0 0 * w + (A⁻¹).1 0 1) z :=
      (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
    have hact_cd : ContDiffAt ℝ (⊤ : ℕ∞) (mobiusAct A⁻¹) z := (hnum_cdC.div hden_cdC hdom).restrict_scalars ℝ
    have hden_cd : ContDiffAt ℝ (⊤ : ℕ∞) (mobiusDenom A⁻¹) z := hden_cdC.restrict_scalars ℝ
    have hnormsq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖mobiusDenom A⁻¹ w‖ ^ 2) z := by
      have : (fun w : ℂ => ‖mobiusDenom A⁻¹ w‖ ^ 2) = fun w => (mobiusDenom A⁻¹ w).re ^ 2 + (mobiusDenom A⁻¹ w).im ^ 2 := by
        funext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [this]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp z hden_cd).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp z hden_cd).pow 2)
    have hpow_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖mobiusDenom A⁻¹ w‖ ^ (-2 * (1 + σ))) z := by
      have hpos : 0 < ‖mobiusDenom A⁻¹ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdom)
      have heq_p : (fun w : ℂ => ‖mobiusDenom A⁻¹ w‖ ^ (-2 * (1 + σ))) =
          fun w => (‖mobiusDenom A⁻¹ w‖ ^ 2) ^ (-(1 + σ)) := by
        funext w; rw [← Real.rpow_natCast (‖mobiusDenom A⁻¹ w‖) 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [heq_p]
      exact contDiffAt_infty.mpr fun m =>
        (Real.contDiffAt_rpow_const (p := -(1 + σ)) (n := m) (Or.inl hpos.ne')).comp z
          (hnormsq_cd.of_le (WithTop.coe_le_coe.mpr le_top))
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hpow_cd).mul (f.smooth'.contDiffAt.comp z hact_cd)
  · obtain ⟨U, hU, hzero⟩ := compActFn_zero_near_inv_pole σ A hf_supp hdom
    exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem hU fun w hw => hzero hw)

/-- Packaged Schwartz-space action `compActSchwartz σ A f` for compactly supported `f` vanishing near `sl2cPoleSet A`. -/
def compActSchwartz (σ : ℝ) (A : SL2C) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear (sl2cPoleSet A : Set ℂ) f) : 𝓢(ℂ, ℂ) :=
  (compActFn_hasCompactSupport σ A hf_supp hf_van).toSchwartzMap (compActFn_contDiff σ A hf_supp)

lemma mobiusAct_sub (A : SL2C) {u v : ℂ} (hu : u ∈ mobiusDom A) (hv : v ∈ mobiusDom A) :
    mobiusAct A u - mobiusAct A v = (u - v) / (mobiusDenom A u * mobiusDenom A v) := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have h := A.2; rwa [Matrix.det_fin_two] at h
  have h1 : A.1 1 0 * u + A.1 1 1 ≠ 0 := hu
  have h1' : u * A.1 1 0 + A.1 1 1 ≠ 0 := by rwa [mul_comm]
  have h2 : A.1 1 0 * v + A.1 1 1 ≠ 0 := hv
  have h2' : v * A.1 1 0 + A.1 1 1 ≠ 0 := by rwa [mul_comm]
  simp only [mobiusAct, mobiusDenom]; field_simp [h1, h1', h2, h2']; linear_combination (u - v) * hdet

/-- Exact Riesz-kernel inner-product invariance under `SL(2, ℂ)` on compactly supported Schwartz functions
vanishing near `sl2cPoleSet A`. -/
theorem rieszEmbed_compAct_inner {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C)
    {f g : 𝓢(ℂ, ℂ)} (hf_supp : HasCompactSupport f) (hf_van : VanishesNear (sl2cPoleSet A : Set ℂ) f)
    (hg_supp : HasCompactSupport g) (hg_van : VanishesNear (sl2cPoleSet A : Set ℂ) g) :
    ⟪rieszEmbed σ hσ0 hσ1 (compActSchwartz σ A f hf_supp hf_van),
     rieszEmbed σ hσ0 hσ1 (compActSchwartz σ A g hg_supp hg_van)⟫_ℂ =
    ⟪rieszEmbed σ hσ0 hσ1 f, rieszEmbed σ hσ0 hσ1 g⟫_ℂ := by
  rw [rieszEmbed_inner, rieszEmbed_inner]
  have hdom_compl (B : SL2C) : (volume : Measure ℂ) (mobiusDom B)ᶜ = 0 := by
    have hset : (mobiusDom B)ᶜ = (sl2cPoleSet B : Set ℂ) := by ext z; exact (mem_sl2cPoleSet_iff B z).symm
    rw [hset]; exact (sl2cPoleSet B).finite_toSet.measure_zero volume
  have hchg (F : ℂ → ℂ) : ∫ z : ℂ, F z ∂volume =
      ∫ u : ℂ, (((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (mobiusAct A u) ∂volume := by
    have hdom_open : IsOpen (mobiusDom A) :=
      isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
    have hbij : Set.BijOn (mobiusAct A) (mobiusDom A) (mobiusDom A⁻¹) := by
      have hcancel (B : SL2C) {z : ℂ} (hz : z ∈ mobiusDom B) :
          mobiusAct B z ∈ mobiusDom B⁻¹ ∧ mobiusAct B⁻¹ (mobiusAct B z) = z := by
        have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by have h := B.2; rwa [Matrix.det_fin_two] at h
        have hne : B.1 1 0 * z + B.1 1 1 ≠ 0 := hz
        have hden : mobiusDenom B⁻¹ (mobiusAct B z) = (mobiusDenom B z)⁻¹ := by
          simp only [mobiusDenom, mobiusAct, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [hne]; linear_combination hdetB
        refine ⟨by rw [mobiusDom, Set.mem_ofPred_eq, hden]; exact inv_ne_zero hz, ?_⟩
        rw [mobiusAct, hden, div_inv_eq_mul]; simp only [mobiusAct, mobiusDenom, sl2c_inv_val,
          Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hne' : z * B.1 1 0 + B.1 1 1 ≠ 0 := by rwa [mul_comm]
        field_simp [hne, hne']; linear_combination z * hdetB
      exact ⟨fun _ hz => (hcancel A hz).1,
        fun _ hx _ hy h => by rw [← (hcancel A hx).2, ← (hcancel A hy).2, h],
        fun w hw => ⟨mobiusAct A⁻¹ w, by simpa using (hcancel A⁻¹ hw).1, by simpa using (hcancel A⁻¹ hw).2⟩⟩
    have hderiv (u : ℂ) (hu : u ∈ mobiusDom A) :
        HasFDerivWithinAt (mobiusAct A)
          ((ContinuousLinearMap.toSpanSingleton ℂ ((mobiusDenom A u) ^ 2)⁻¹).restrictScalars ℝ)
          (mobiusDom A) u := by
      have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have h := A.2; rwa [Matrix.det_fin_two] at h
      have hnum : HasDerivAt (fun x : ℂ => A.1 0 0 * x + A.1 0 1) (A.1 0 0) u := by
        simpa using ((hasDerivAt_id u).const_mul (A.1 0 0)).add_const (A.1 0 1)
      have hden : HasDerivAt (fun x : ℂ => A.1 1 0 * x + A.1 1 1) (A.1 1 0) u := by
        simpa using ((hasDerivAt_id u).const_mul (A.1 1 0)).add_const (A.1 1 1)
      have hdiv : HasDerivAt (mobiusAct A)
          ((A.1 0 0 * (A.1 1 0 * u + A.1 1 1) - (A.1 0 0 * u + A.1 0 1) * A.1 1 0) /
            (A.1 1 0 * u + A.1 1 1) ^ 2) u := hnum.div hden hu
      have hd : HasDerivAt (mobiusAct A) ((mobiusDenom A u) ^ 2)⁻¹ u := by
        convert hdiv using 1
        have hne : A.1 1 0 * u + A.1 1 1 ≠ 0 := hu
        simp only [mobiusDenom]; field_simp [hne]; linear_combination -hdet
      exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    calc ∫ z : ℂ, F z ∂volume
        = ∫ z in (Set.univ : Set ℂ), F z ∂volume := (setIntegral_univ).symm
      _ = ∫ z in mobiusDom A⁻¹, F z ∂volume := setIntegral_congr_set (MeasureTheory.ae_eq_univ.mpr (hdom_compl A⁻¹)).symm
      _ = ∫ z in mobiusAct A '' mobiusDom A, F z ∂volume := by rw [hbij.image_eq]
      _ = ∫ u in mobiusDom A, |((ContinuousLinearMap.toSpanSingleton ℂ ((mobiusDenom A u) ^ 2)⁻¹).restrictScalars ℝ).det| • F (mobiusAct A u) ∂volume :=
            integral_image_eq_integral_abs_det_fderiv_smul volume hdom_open.measurableSet hderiv hbij.injOn F
      _ = ∫ u in mobiusDom A, (((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (mobiusAct A u) ∂volume := by
            refine setIntegral_congr_fun hdom_open.measurableSet fun u _ => ?_
            rw [det_complex_mul_real, abs_of_nonneg (sq_nonneg _), norm_inv, norm_pow, inv_pow, Complex.real_smul, sq]
      _ = ∫ u in (Set.univ : Set ℂ), (((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (mobiusAct A u) ∂volume :=
            setIntegral_congr_set (MeasureTheory.ae_eq_univ.mpr (hdom_compl A))
      _ = ∫ u : ℂ, (((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (mobiusAct A u) ∂volume := setIntegral_univ
  rw [hchg]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (hdom_compl A)] with u hu
  have hu_dom : u ∈ mobiusDom A := by simpa using hu
  rw [hchg, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (hdom_compl A)] with v hv
  have hv_dom : v ∈ mobiusDom A := by simpa using hv
  have hcancel {x : ℂ} (hx : x ∈ mobiusDom A) :
      mobiusDenom A⁻¹ (mobiusAct A x) = (mobiusDenom A x)⁻¹ ∧
      mobiusAct A⁻¹ (mobiusAct A x) = x := by
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have h := A.2; rwa [Matrix.det_fin_two] at h
    have hne : A.1 1 0 * x + A.1 1 1 ≠ 0 := hx
    have hden : mobiusDenom A⁻¹ (mobiusAct A x) = (mobiusDenom A x)⁻¹ := by
      simp only [mobiusDenom, mobiusAct, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hne]; linear_combination hdet
    refine ⟨hden, ?_⟩
    rw [mobiusAct, hden, div_inv_eq_mul]; simp only [mobiusAct, mobiusDenom, sl2c_inv_val,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hne' : x * A.1 1 0 + A.1 1 1 ≠ 0 := by rwa [mul_comm]
    field_simp [hne, hne']; linear_combination x * hdet
  rcases hcancel hu_dom with ⟨hden_u, hact_u⟩
  rcases hcancel hv_dom with ⟨hden_v, hact_v⟩
  have hdom_u' : mobiusAct A u ∈ mobiusDom A⁻¹ := by rw [mobiusDom, Set.mem_ofPred_eq, hden_u]; exact inv_ne_zero hu_dom
  have hdom_v' : mobiusAct A v ∈ mobiusDom A⁻¹ := by rw [mobiusDom, Set.mem_ofPred_eq, hden_v]; exact inv_ne_zero hv_dom
  change _ * (_ * (((‖mobiusAct A u - mobiusAct A v‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) *
      star (compActFn σ A f (mobiusAct A u)) * compActFn σ A g (mobiusAct A v))) = _
  simp only [compActFn, hdom_u', hdom_v', ↓reduceIte, hden_u, hden_v, hact_u, hact_v,
    star_mul', Complex.star_def, Complex.conj_ofReal, mobiusAct_sub A hu_dom hv_dom]
  have hnu : 0 < ‖mobiusDenom A u‖ := norm_pos_iff.mpr hu_dom
  have hnv : 0 < ‖mobiusDenom A v‖ := norm_pos_iff.mpr hv_dom
  have hpow : (((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (((‖mobiusDenom A v‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) *
      ((‖(u - v) / (mobiusDenom A u * mobiusDenom A v)‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) *
      ((‖(mobiusDenom A u)⁻¹‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) *
      ((‖(mobiusDenom A v)⁻¹‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) =
      ((‖u - v‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_mul]; congr 1
    rw [norm_div, norm_mul, Real.div_rpow (norm_nonneg _) (mul_pos hnu hnv).le,
      Real.mul_rpow hnu.le hnv.le, norm_inv, norm_inv,
      Real.inv_rpow hnu.le, Real.inv_rpow hnv.le,
      show ‖mobiusDenom A u‖ ^ (-2 * (1 + σ)) = (‖mobiusDenom A u‖ ^ (2 * (1 + σ)))⁻¹ by
        rw [← Real.rpow_neg hnu.le]; ring_nf,
      show ‖mobiusDenom A v‖ ^ (-2 * (1 + σ)) = (‖mobiusDenom A v‖ ^ (2 * (1 + σ)))⁻¹ by
        rw [← Real.rpow_neg hnv.le]; ring_nf,
      inv_inv, inv_inv]
    have hcu : ((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2) * (‖mobiusDenom A u‖ ^ (-2 * (1 - σ)))⁻¹ *
        ‖mobiusDenom A u‖ ^ (2 * (1 + σ)) = 1 := by
      rw [← Real.rpow_neg hnu.le, ← Real.rpow_natCast (‖mobiusDenom A u‖) 2,
        ← Real.rpow_neg hnu.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnu.le,
        ← Real.rpow_add hnu, ← Real.rpow_add hnu]
      have : -((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) + -(-2 * (1 - σ)) + 2 * (1 + σ) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    have hcv : ((‖mobiusDenom A v‖ ^ 2)⁻¹ ^ 2) * (‖mobiusDenom A v‖ ^ (-2 * (1 - σ)))⁻¹ *
        ‖mobiusDenom A v‖ ^ (2 * (1 + σ)) = 1 := by
      rw [← Real.rpow_neg hnv.le, ← Real.rpow_natCast (‖mobiusDenom A v‖) 2,
        ← Real.rpow_neg hnv.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnv.le,
        ← Real.rpow_add hnv, ← Real.rpow_add hnv]
      have : -((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) + -(-2 * (1 - σ)) + 2 * (1 + σ) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    calc ((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2) * ((‖mobiusDenom A v‖ ^ 2)⁻¹ ^ 2) *
          (‖u - v‖ ^ (-2 * (1 - σ)) / (‖mobiusDenom A u‖ ^ (-2 * (1 - σ)) * ‖mobiusDenom A v‖ ^ (-2 * (1 - σ)))) *
          ‖mobiusDenom A u‖ ^ (2 * (1 + σ)) * ‖mobiusDenom A v‖ ^ (2 * (1 + σ))
        = ‖u - v‖ ^ (-2 * (1 - σ)) *
          (((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2) * (‖mobiusDenom A u‖ ^ (-2 * (1 - σ)))⁻¹ * ‖mobiusDenom A u‖ ^ (2 * (1 + σ))) *
          (((‖mobiusDenom A v‖ ^ 2)⁻¹ ^ 2) * (‖mobiusDenom A v‖ ^ (-2 * (1 - σ)))⁻¹ * ‖mobiusDenom A v‖ ^ (2 * (1 + σ))) := by
            rw [div_eq_mul_inv, mul_inv]; ring
      _ = ‖u - v‖ ^ (-2 * (1 - σ)) := by rw [hcu, hcv, mul_one, mul_one]
  calc _ = (((‖mobiusDenom A u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (((‖mobiusDenom A v‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) *
        ((‖(u - v) / (mobiusDenom A u * mobiusDenom A v)‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) *
        ((‖(mobiusDenom A u)⁻¹‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) *
        ((‖(mobiusDenom A v)⁻¹‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) *
        star (f u) * g v := by rw [Complex.star_def]; ring
    _ = ((‖u - v‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f u) * g v := by rw [hpow]

end
end SymmetryPhysics.Spacetime.Wigner
