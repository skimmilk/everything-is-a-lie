/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismNegSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric U-Turn `θ`-Bordism

For any `θ`-singular manifold `s` embedded inside the half-space `{x₀ ≥ 1} ⊂ ℝ^{n+k}`, this file
constructs an explicit collared `θ`-bordism `uTurnBordismPos` from
`s ⊔ (s.neg.shift (uTurnA 1 • e₀))` to `empty`.

The sweep rotates `s` through angle `β(u) ∈ [0, π]` in the `(e₀, e_{n+k})`-plane via
`planarSweep_smooth_imm_gauss`, lifting the `θ`-structure along `planarRot 0 (n + k) (β u) ∈ SO(N)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Symmetric turn profile `uTurnBeta`, `uTurnA`, `uTurnB` -/

section UTurnProfile

/-- Smooth symmetric transition from `0` (on `t ≤ 0`) to `1` (on `1 ≤ t`), satisfying
`symStep (1 - t) = 1 - symStep t`. -/
def symStep (t : ℝ) : ℝ := (Real.smoothTransition t + (1 - Real.smoothTransition (1 - t))) / 2

lemma contDiff_symStep : ContDiff ℝ ∞ symStep :=
  (Real.smoothTransition.contDiff.add
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))).div_const 2

lemma symStep_eq_zero {t : ℝ} (ht : t ≤ 0) : symStep t = 0 := by
  have h1 : Real.smoothTransition t = 0 := Real.smoothTransition.zero_of_nonpos ht
  have h2 : Real.smoothTransition (1 - t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [symStep, h1, h2]

lemma symStep_eq_one {t : ℝ} (ht : 1 ≤ t) : symStep t = 1 := by
  have h1 : Real.smoothTransition t = 1 := Real.smoothTransition.one_of_one_le ht
  have h2 : Real.smoothTransition (1 - t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [symStep, h1, h2]

lemma symStep_symm (t : ℝ) : symStep (1 - t) = 1 - symStep t := by
  simp only [symStep, sub_sub_cancel]; ring

lemma symStep_mono : Monotone symStep := fun a b hab => by
  have h1 := Real.smoothTransition.monotone hab
  have h2 := Real.smoothTransition.monotone (show 1 - b ≤ 1 - a by linarith)
  dsimp [symStep]; linarith

/-- Angle profile `β : ℝ → ℝ` turning smoothly and symmetrically from `0` (on `u ≤ 1/4`) to `π`
(on `u ≥ 3/4`). -/
def uTurnBeta (u : ℝ) : ℝ := Real.pi * symStep (2 * u - 1 / 2)

lemma contDiff_uTurnBeta : ContDiff ℝ ∞ uTurnBeta :=
  contDiff_const.mul (contDiff_symStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma uTurnBeta_eq_zero {u : ℝ} (hu : u ≤ 1 / 4) : uTurnBeta u = 0 := by
  rw [uTurnBeta, symStep_eq_zero (by linarith), mul_zero]

lemma uTurnBeta_eq_pi {u : ℝ} (hu : 3 / 4 ≤ u) : uTurnBeta u = Real.pi := by
  rw [uTurnBeta, symStep_eq_one (by linarith), mul_one]

lemma uTurnBeta_symm (u : ℝ) : uTurnBeta (1 - u) = Real.pi - uTurnBeta u := by
  have harg : 2 * (1 - u) - 1 / 2 = 1 - (2 * u - 1 / 2) := by ring
  rw [uTurnBeta, harg, symStep_symm]; dsimp [uTurnBeta]; ring

lemma uTurnBeta_mono : Monotone uTurnBeta := fun a b hab =>
  mul_le_mul_of_nonneg_left (symStep_mono (by linarith)) Real.pi_pos.le

lemma uTurnBeta_nonneg (u : ℝ) : 0 ≤ uTurnBeta u := by
  by_cases h : u ≤ 1 / 4
  · rw [uTurnBeta_eq_zero h]
  · rw [← uTurnBeta_eq_zero (show (1 / 4 : ℝ) ≤ 1 / 4 from le_refl _)]
    exact uTurnBeta_mono (le_of_lt (not_le.mp h))

lemma uTurnBeta_le_pi (u : ℝ) : uTurnBeta u ≤ Real.pi := by
  by_cases h : 3 / 4 ≤ u
  · rw [uTurnBeta_eq_pi h]
  · rw [← uTurnBeta_eq_pi (show (3 / 4 : ℝ) ≤ 3 / 4 from le_refl _)]
    exact uTurnBeta_mono (le_of_lt (not_le.mp h))

lemma deriv_uTurnBeta_nonneg (u : ℝ) : 0 ≤ deriv uTurnBeta u := uTurnBeta_mono.deriv_nonneg

lemma uTurnBeta_half : uTurnBeta (1 / 2) = Real.pi / 2 := by
  have h := uTurnBeta_symm (1 / 2)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1] at h; linarith

/-- Horizontal displacement `a(u) = -∫₀^u sin(β(t)) dt` of the U-turn sweep. -/
def uTurnA (u : ℝ) : ℝ := -∫ t in (0 : ℝ)..u, Real.sin (uTurnBeta t)

/-- Vertical displacement `b(u) = ∫₀^u cos(β(t)) dt` of the U-turn sweep. -/
def uTurnB (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, Real.cos (uTurnBeta t)

lemma hasDerivAt_uTurnA (u : ℝ) : HasDerivAt uTurnA (-Real.sin (uTurnBeta u)) u := by
  have hcont : Continuous (fun t => Real.sin (uTurnBeta t)) :=
    Real.continuous_sin.comp contDiff_uTurnBeta.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).neg

lemma hasDerivAt_uTurnB (u : ℝ) : HasDerivAt uTurnB (Real.cos (uTurnBeta u)) u := by
  have hcont : Continuous (fun t => Real.cos (uTurnBeta t)) :=
    Real.continuous_cos.comp contDiff_uTurnBeta.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma contDiff_uTurnA : ContDiff ℝ ∞ uTurnA := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_uTurnA u).differentiableAt, ?_⟩
  rw [show deriv uTurnA = fun u => -Real.sin (uTurnBeta u) from funext fun u => (hasDerivAt_uTurnA u).deriv]
  exact (Real.contDiff_sin.comp contDiff_uTurnBeta).neg

lemma contDiff_uTurnB : ContDiff ℝ ∞ uTurnB := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_uTurnB u).differentiableAt, ?_⟩
  rw [show deriv uTurnB = fun u => Real.cos (uTurnBeta u) from funext fun u => (hasDerivAt_uTurnB u).deriv]
  exact Real.contDiff_cos.comp contDiff_uTurnBeta

lemma uTurnA_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 4) : uTurnA u = 0 := by
  have hcongr : ∫ t in (0 : ℝ)..u, Real.sin (uTurnBeta t) = ∫ _ in (0 : ℝ)..u, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      have ht' : t ≤ 1 / 4 := by rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      rw [uTurnBeta_eq_zero ht', Real.sin_zero]
  simp [uTurnA, hcongr]

lemma uTurnB_eq_self_of_le {u : ℝ} (hu : u ≤ 1 / 4) : uTurnB u = u := by
  have hcongr : ∫ t in (0 : ℝ)..u, Real.cos (uTurnBeta t) = ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      have ht' : t ≤ 1 / 4 := by rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      rw [uTurnBeta_eq_zero ht', Real.cos_zero]
  simp [uTurnB, hcongr]

lemma uTurnB_symm (u : ℝ) : uTurnB (1 - u) = uTurnB u := by
  let g : ℝ → ℝ := fun t => uTurnB (1 - t) - uTurnB t
  have hg : ∀ t, HasDerivAt g 0 t := fun t => by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun x : ℝ => uTurnB (1 - x)) (Real.cos (uTurnBeta (1 - t)) * (-1)) t :=
      (hasDerivAt_uTurnB (1 - t)).comp t hlin
    have hsub : HasDerivAt g (Real.cos (uTurnBeta (1 - t)) * (-1) - Real.cos (uTurnBeta t)) t :=
      h1.fun_sub (hasDerivAt_uTurnB t)
    have h2 : Real.cos (uTurnBeta (1 - t)) * (-1) - Real.cos (uTurnBeta t) = 0 := by
      rw [uTurnBeta_symm, Real.cos_pi_sub]; ring
    rwa [h2] at hsub
  have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) u (1 / 2)
  have hhalf : g (1 / 2) = 0 := by dsimp [g]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  linarith [show g u = g (1 / 2) from h]

lemma uTurnB_eq_one_sub_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : uTurnB u = 1 - u := by
  rw [← uTurnB_symm, uTurnB_eq_self_of_le (by linarith)]

lemma uTurnA_eq_one_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : uTurnA u = uTurnA 1 := by
  have hcont : Continuous (fun t => Real.sin (uTurnBeta t)) :=
    Real.continuous_sin.comp contDiff_uTurnBeta.continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 1 u)
  have hzero : ∫ t in (1 : ℝ)..u, Real.sin (uTurnBeta t) = ∫ _ in (1 : ℝ)..u, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      have ht' : 3 / 4 ≤ t := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      rw [uTurnBeta_eq_pi ht', Real.sin_pi]
  simp only [uTurnA, ← hadd, hzero, intervalIntegral.integral_zero, add_zero]

lemma uTurnA_one_nonpos : uTurnA 1 ≤ 0 := by
  have hanti : Antitone uTurnA := antitone_of_deriv_nonpos (fun u => (hasDerivAt_uTurnA u).differentiableAt)
    fun u => by
      rw [(hasDerivAt_uTurnA u).deriv]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (uTurnBeta_nonneg u) (uTurnBeta_le_pi u))
  simpa [uTurnA] using hanti (show (0 : ℝ) ≤ 1 by norm_num)

lemma uTurnB_ge_quarter {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 3 / 4) : 1 / 4 ≤ uTurnB u := by
  have hmono : MonotoneOn uTurnB (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) contDiff_uTurnB.continuous.continuousOn
      (fun x _ => (hasDerivAt_uTurnB x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(hasDerivAt_uTurnB x).deriv]
        have hx' := interior_subset hx
        have hle : uTurnBeta x ≤ Real.pi / 2 := by rw [← uTurnBeta_half]; exact uTurnBeta_mono hx'.2
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [uTurnBeta_nonneg x, Real.pi_pos], hle⟩
  by_cases hmid : u ≤ 1 / 2
  · have := hmono (show (1 / 4 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) ⟨by linarith, hmid⟩ h1
    rwa [uTurnB_eq_self_of_le (le_refl _)] at this
  · rw [← uTurnB_symm]
    have := hmono (show (1 / 4 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) ⟨by linarith, by linarith⟩ (by linarith : (1 / 4 : ℝ) ≤ 1 - u)
    rwa [uTurnB_eq_self_of_le (le_refl _)] at this

lemma uTurnB_le_half (u : ℝ) : uTurnB u ≤ 1 / 2 := by
  by_cases hl : u ≤ 1 / 4
  · rw [uTurnB_eq_self_of_le hl]; linarith
  · by_cases hr : 3 / 4 ≤ u
    · rw [uTurnB_eq_one_sub_of_ge hr]; linarith
    · have hanti : AntitoneOn (fun t => uTurnB t - t) (Icc 0 (1 / 2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (contDiff_uTurnB.continuous.sub continuous_id).continuousOn
          (fun x _ => ((hasDerivAt_uTurnB x).fun_sub (hasDerivAt_id' x)).differentiableAt.differentiableWithinAt)
          fun x _ => by
            rw [((hasDerivAt_uTurnB x).fun_sub (hasDerivAt_id' x)).deriv]
            linarith [Real.cos_le_one (uTurnBeta x)]
      have h0 : uTurnB 0 - 0 = 0 := by simp [uTurnB]
      by_cases hmid : u ≤ 1 / 2
      · linarith [hanti ⟨le_refl _, by norm_num⟩ ⟨by linarith, hmid⟩ (by linarith : (0 : ℝ) ≤ u)]
      · rw [← uTurnB_symm]
        linarith [hanti ⟨le_refl _, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) ≤ 1 - u)]

/-- Geometric separation: when `r₁, r₂ ≥ 1` and `u₁ < u₂`, distinct slices of the U-turn sweep
cannot intersect in the `(e₀, e_{n+k})`-plane. -/
lemma uTurn_planar_ne {r₁ r₂ u₁ u₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hu : u₁ < u₂) :
    ¬ (r₁ * Real.cos (uTurnBeta u₁) + uTurnA u₁ = r₂ * Real.cos (uTurnBeta u₂) + uTurnA u₂ ∧
       r₁ * Real.sin (uTurnBeta u₁) + uTurnB u₁ = r₂ * Real.sin (uTurnBeta u₂) + uTurnB u₂) := by
  rintro ⟨hx, hy⟩
  set β₁ := uTurnBeta u₁; set β₂ := uTurnBeta u₂
  set βm := (β₁ + β₂) / 2; set Δ := (β₂ - β₁) / 2
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; linarith [uTurnBeta_mono hu.le]
  have hΔpi : Δ ≤ Real.pi / 2 := by dsimp [Δ]; linarith [uTurnBeta_nonneg u₁, uTurnBeta_le_pi u₂]
  let g : ℝ → ℝ := fun t => -Real.sin βm * uTurnA t + Real.cos βm * uTurnB t
  have hg : ∀ t, HasDerivAt g (Real.cos (uTurnBeta t - βm)) t := fun t => by
    have h1 : HasDerivAt g (-Real.sin βm * -Real.sin (uTurnBeta t) + Real.cos βm * Real.cos (uTurnBeta t)) t :=
      ((hasDerivAt_uTurnA t).const_mul (-Real.sin βm)).add ((hasDerivAt_uTurnB t).const_mul (Real.cos βm))
    have htrig : -Real.sin βm * -Real.sin (uTurnBeta t) + Real.cos βm * Real.cos (uTurnBeta t) =
        Real.cos (uTurnBeta t - βm) := by rw [Real.cos_sub]; ring
    rwa [htrig] at h1
  have hcomb : (r₁ + r₂) * Real.sin Δ + (g u₂ - g u₁) = 0 := by
    have hs1 : Real.sin Δ = Real.sin β₂ * Real.cos βm - Real.cos β₂ * Real.sin βm := by
      rw [← Real.sin_sub]; congr 1; dsimp [Δ, βm]; ring
    have hs2 : Real.sin Δ = -(Real.sin β₁ * Real.cos βm - Real.cos β₁ * Real.sin βm) := by
      rw [← Real.sin_sub, ← Real.sin_neg]; congr 1; dsimp [Δ, βm]; ring
    have hzero : -Real.sin βm * ((r₂ * Real.cos β₂ + uTurnA u₂) - (r₁ * Real.cos β₁ + uTurnA u₁)) +
        Real.cos βm * ((r₂ * Real.sin β₂ + uTurnB u₂) - (r₁ * Real.sin β₁ + uTurnB u₁)) = 0 := by
      rw [hx, hy]; ring
    dsimp [g]; linarith [show (r₁ + r₂) * Real.sin Δ = r₁ * Real.sin Δ + r₂ * Real.sin Δ by ring,
      show r₂ * Real.sin Δ = r₂ * (Real.sin β₂ * Real.cos βm - Real.cos β₂ * Real.sin βm) by rw [hs1],
      show r₁ * Real.sin Δ = r₁ * (-(Real.sin β₁ * Real.cos βm - Real.cos β₁ * Real.sin βm)) by rw [hs2]]
  have hg_mono : g u₁ ≤ g u₂ :=
    monotoneOn_of_deriv_nonneg (convex_Icc u₁ u₂)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg t).deriv]
        have ht' := interior_subset ht
        have hlo : β₁ ≤ uTurnBeta t := uTurnBeta_mono ht'.1
        have hhi : uTurnBeta t ≤ β₂ := uTurnBeta_mono ht'.2
        exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp [βm, Δ] at *; linarith, by dsimp [βm, Δ] at *; linarith⟩)
      ⟨le_refl _, hu.le⟩ ⟨hu.le, le_refl _⟩ hu.le
  rcases eq_or_lt_of_le hΔ0 with hΔeq | hΔpos
  · have hβeq : β₁ = β₂ := by dsimp [Δ] at hΔeq; linarith
    have hmono_sub : MonotoneOn (fun s => g s - s) (Icc u₁ u₂) :=
      monotoneOn_of_deriv_nonneg (convex_Icc u₁ u₂)
        (fun t _ => ((hg t).fun_sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt)
        (fun t _ => ((hg t).fun_sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt)
        fun t ht => by
          have ht' := interior_subset ht
          have hbt : uTurnBeta t = βm := by
            have hlo := uTurnBeta_mono ht'.1; have hhi := uTurnBeta_mono ht'.2; dsimp [βm]; linarith
          rw [((hg t).fun_sub (hasDerivAt_id' t)).deriv, hbt, sub_self, Real.cos_zero, sub_self]
    have hle := hmono_sub ⟨le_refl _, hu.le⟩ ⟨hu.le, le_refl _⟩ hu.le
    rw [← hΔeq, Real.sin_zero, mul_zero, zero_add] at hcomb; linarith
  · have hpos : 0 < (r₁ + r₂) * Real.sin Δ :=
      mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hΔpos (by linarith [Real.pi_pos]))
    linarith

end UTurnProfile

/-! ### 2. Left collar diffeomorphism and `uTurnBordismPos` -/

section UTurnBordism

private def uTurnLeftCollarDiffeo {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (W : Opens (ProdOpen M ⟨Set.Ioo (-(1 / 8 : ℝ)) (9 / 8), isOpen_Ioo⟩))
    (hW_iff : ∀ p : ProdOpen M ⟨Set.Ioo (-(1 / 8 : ℝ)) (9 / 8), isOpen_Ioo⟩,
      p ∈ W ↔ p.1.2.1 < 1 / 8 ∨ 7 / 8 < p.1.2.1) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      ((M ⊕ M) × (⟨Set.Ioo (-(1 / 8 : ℝ)) (1 / 8), isOpen_Ioo⟩ : Opens ℝ)) W ∞ where
  toEquiv :=
    { toFun := fun ⟨z, r⟩ =>
        match z with
        | .inl x => ⟨⟨(x, ⟨r.1, r.2.1, by linarith [r.2.2]⟩)⟩, (hW_iff _).mpr (Or.inl r.2.2)⟩
        | .inr x => ⟨⟨(x, ⟨1 - r.1, by linarith [r.2.2], by linarith [r.2.1]⟩)⟩,
            (hW_iff _).mpr (Or.inr (by linarith [r.2.2]))⟩
      invFun := fun ⟨⟨(x, u)⟩, hp⟩ =>
        if h : u.1 < 1 / 8 then (.inl x, ⟨u.1, u.2.1, h⟩)
        else
          have hu : 7 / 8 < u.1 := ((hW_iff _).mp hp).resolve_left h
          (.inr x, ⟨1 - u.1, by linarith [u.2.2], by linarith⟩)
      left_inv := fun ⟨z, r⟩ => by
        cases z with
        | inl x => dsimp only; rw [dif_pos r.2.2]
        | inr x =>
          have hnot : ¬ (1 - r.1 < 1 / 8) := by linarith [r.2.2]
          dsimp only; rw [dif_neg hnot]; exact Prod.ext rfl (Subtype.ext (by ring))
      right_inv := fun ⟨⟨(x, u)⟩, hp⟩ => by
        by_cases h : u.1 < 1 / 8
        · dsimp only; rw [dif_pos h]
        · dsimp only; rw [dif_neg h]; exact Subtype.ext (congrArg ProdOpen.mk (Prod.ext rfl (Subtype.ext (by ring)))) }
  contMDiff_toFun := by
    let I : Opens ℝ := ⟨Set.Ioo (-(1 / 8 : ℝ)) (9 / 8), isOpen_Ioo⟩
    refine contMDiff_opens_mk ?_
    rintro ⟨x | x, r⟩
    · refine ContMDiffAt.congr_of_eventuallyEq
        (f := fun q : (M ⊕ M) × (⟨Set.Ioo (-(1 / 8 : ℝ)) (1 / 8), isOpen_Ioo⟩ : Opens ℝ) =>
          (⟨(Sum.elim id (fun _ => x) q.1, ⟨q.2.1, q.2.2.1, by linarith [q.2.2.2]⟩)⟩ : ProdOpen M I)) ?_ ?_
      · have h1 : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun q : (M ⊕ M) × _ => Sum.elim id (fun _ => x) q.1) (.inl x, r) :=
          ((contMDiff_id.sumElim contMDiff_const).comp contMDiff_fst).contMDiffAt
        have h2 : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun q : (M ⊕ M) × (⟨Set.Ioo (-(1 / 8 : ℝ)) (1 / 8), isOpen_Ioo⟩ : Opens ℝ) =>
              (⟨q.2.1, q.2.2.1, by linarith [q.2.2.2]⟩ : I)) (.inl x, r) :=
          contMDiffAt_opens_mk (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt
        exact (ProdOpen.diffeo (n := n) (M := M) (I := I)).contMDiff.contMDiffAt.comp _ (h1.prodMk h2)
      · filter_upwards [(isOpen_range_inl.preimage continuous_fst).mem_nhds ⟨x, rfl⟩] with q hq
        rcases hq with ⟨a, ha⟩; cases q with | mk z s => dsimp at ha; subst ha; rfl
    · refine ContMDiffAt.congr_of_eventuallyEq
        (f := fun q : (M ⊕ M) × (⟨Set.Ioo (-(1 / 8 : ℝ)) (1 / 8), isOpen_Ioo⟩ : Opens ℝ) =>
          (⟨(Sum.elim (fun _ => x) id q.1, ⟨1 - q.2.1, by linarith [q.2.2.2], by linarith [q.2.2.1]⟩)⟩ : ProdOpen M I)) ?_ ?_
      · have h1 : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun q : (M ⊕ M) × _ => Sum.elim (fun _ => x) id q.1) (.inr x, r) :=
          ((contMDiff_const.sumElim contMDiff_id).comp contMDiff_fst).contMDiffAt
        have h2 : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun q : (M ⊕ M) × (⟨Set.Ioo (-(1 / 8 : ℝ)) (1 / 8), isOpen_Ioo⟩ : Opens ℝ) =>
              (⟨1 - q.2.1, by linarith [q.2.2.2], by linarith [q.2.2.1]⟩ : I)) (.inr x, r) :=
          contMDiffAt_opens_mk (contMDiff_const.sub (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffAt
        exact (ProdOpen.diffeo (n := n) (M := M) (I := I)).contMDiff.contMDiffAt.comp _ (h1.prodMk h2)
      · filter_upwards [(isOpen_range_inr.preimage continuous_fst).mem_nhds ⟨x, rfl⟩] with q hq
        rcases hq with ⟨a, ha⟩; cases q with | mk z s => dsimp at ha; subst ha; rfl
  contMDiff_invFun := by
    let I : Opens ℝ := ⟨Set.Ioo (-(1 / 8 : ℝ)) (9 / 8), isOpen_Ioo⟩
    let J : Opens ℝ := ⟨Set.Ioo (-(1 / 8 : ℝ)) (1 / 8), isOpen_Ioo⟩
    have hcont_u : Continuous (fun w : W => w.1.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp (ProdOpen.toProdHomeo.continuous.comp continuous_subtype_val))
    rintro ⟨⟨⟨x, u⟩⟩, hp⟩
    have hval : ContMDiffAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun w : W => w.1.1) ⟨⟨(x, u)⟩, hp⟩ :=
      (ProdOpen.diffeo (n := n) (M := M) (I := I)).symm.contMDiff.contMDiffAt.comp _ contMDiff_subtype_val.contMDiffAt
    have hfst : ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (fun w : W => w.1.1.1) ⟨⟨(x, u)⟩, hp⟩ :=
      contMDiff_fst.contMDiffAt.comp _ hval
    have hsnd : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun w : W => w.1.1.2.1) ⟨⟨(x, u)⟩, hp⟩ :=
      (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt.comp _ hval
    by_cases h : u.1 < 1 / 8
    · have hopen : IsOpen {w : W | w.1.1.2.1 < 1 / 8} := isOpen_lt hcont_u continuous_const
      refine ContMDiffAt.prodMk ?_ (contMDiffAt_opens_mk ?_)
      · refine ((ContMDiff.inl (I := 𝓡 n)).contMDiffAt.comp _ hfst).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds h] with ⟨⟨⟨a, v⟩⟩, hv⟩ hlt
        change (if h' : v.1 < 1 / 8 then (Sum.inl a, (⟨v.1, v.2.1, h'⟩ : J))
          else (Sum.inr a, (⟨1 - v.1, by linarith [v.2.2], by linarith [((hW_iff _).mp hv).resolve_left h']⟩ : J))).1 = Sum.inl a
        rw [dif_pos hlt]
      · refine hsnd.congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds h] with ⟨⟨⟨a, v⟩⟩, hv⟩ hlt
        change (if h' : v.1 < 1 / 8 then (Sum.inl a, (⟨v.1, v.2.1, h'⟩ : J))
          else (Sum.inr a, (⟨1 - v.1, by linarith [v.2.2], by linarith [((hW_iff _).mp hv).resolve_left h']⟩ : J))).2.1 = v.1
        rw [dif_pos hlt]
    · have hR : 7 / 8 < u.1 := ((hW_iff _).mp hp).resolve_left h
      have hopen : IsOpen {w : W | 7 / 8 < w.1.1.2.1} := isOpen_lt continuous_const hcont_u
      refine ContMDiffAt.prodMk ?_ (contMDiffAt_opens_mk ?_)
      · refine ((ContMDiff.inr (I := 𝓡 n)).contMDiffAt.comp _ hfst).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hR] with ⟨⟨⟨a, v⟩⟩, hv⟩ hgt
        have hnot : ¬ v.1 < 1 / 8 := by linarith
        change (if h' : v.1 < 1 / 8 then (Sum.inl a, (⟨v.1, v.2.1, h'⟩ : J))
          else (Sum.inr a, (⟨1 - v.1, by linarith [v.2.2], by linarith [((hW_iff _).mp hv).resolve_left h']⟩ : J))).1 = Sum.inr a
        rw [dif_neg hnot]
      · refine ((contMDiffAt_const (c := (1 : ℝ))).sub hsnd).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hR] with ⟨⟨⟨a, v⟩⟩, hv⟩ hgt
        have hnot : ¬ v.1 < 1 / 8 := by linarith
        change (if h' : v.1 < 1 / 8 then (Sum.inl a, (⟨v.1, v.2.1, h'⟩ : J))
          else (Sum.inr a, (⟨1 - v.1, by linarith [v.2.2], by linarith [((hW_iff _).mp hv).resolve_left h']⟩ : J))).2.1 = 1 - v.1
        rw [dif_neg hnot]

/-- Collared `θ`-bordism from `s ⊔ s.neg.shift (uTurnA 1 • e₀)` to `empty`, for any `s` lying in
`{x₀ ≥ 1} ⊂ ℝ^{n+k}`. -/
def uTurnBordismPos {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (hs : ∀ x : s.M, 1 ≤ (s.e x) ⟨0, hpos⟩) :
    ThetaBordism hN1
      (s.disjointSum ((s.neg hpos hN1).shift (uTurnA 1 • EuclideanSpace.single ⟨0, hpos⟩ 1))
        (fun x y heq => by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v ⟨0, hpos⟩) heq
          simp only [ThetaSingularManifold.shift, ThetaSingularManifold.neg, PiLp.add_apply,
            PiLp.smul_apply, PiLp.single_apply, reflectCoord_apply_eq, smul_eq_mul, mul_one, ite_true] at h0
          linarith [hs x, hs y, uTurnA_one_nonpos]))
      (ThetaSingularManifold.empty n k N hN θ X) := by
  let j0 : Fin (n + k) := ⟨0, hpos⟩
  let jN : Fin N := ⟨0, by omega⟩
  let lastN : Fin N := ⟨n + k, by omega⟩
  let hneN : jN ≠ lastN := fun h => by have := congrArg Fin.val h; dsimp [jN, lastN] at this; omega
  have hMx : ∃ Mx : ℝ, 1 ≤ Mx ∧ ∀ x : s.M, (s.e x) j0 ≤ Mx := by
    by_cases hne : Nonempty s.M
    · obtain ⟨x0, _, hx0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        ((EuclideanSpace.proj j0).continuous.comp s.e_smooth.continuous).continuousOn
      exact ⟨max ((s.e x0) j0) 1, le_max_right _ _, fun x => (hx0 (mem_univ x)).trans (le_max_left _ _)⟩
    · exact ⟨1, le_refl _, fun x => (hne ⟨x⟩).elim⟩
  let Mx : ℝ := hMx.choose
  have hMx1 : 1 ≤ Mx := hMx.choose_spec.1
  have hMx_le : ∀ x : s.M, (s.e x) j0 ≤ Mx := hMx.choose_spec.2
  let L : ℝ := Mx + 2
  let δ : ℝ := 1 / 8
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hδ_lt : 2 * δ < L := by dsimp [L, δ]; linarith
  let I : Opens ℝ := ⟨Set.Ioo (-(1 / 8 : ℝ)) (9 / 8), isOpen_Ioo⟩
  let E : ProdOpen s.M I → EuclideanSpace ℝ (Fin (n + k + 1)) :=
    fun p => planarSweepPsi j0 uTurnA uTurnB uTurnBeta (straightProdEmb s.e I p)
  have hV_ne : ∀ (x : s.M) (u : I), (s.e x) j0 * deriv uTurnBeta u.1 + 1 ≠ 0 := fun x u => by
    have hprod : 0 ≤ (s.e x) j0 * deriv uTurnBeta u.1 :=
      mul_nonneg (by linarith [hs x]) (deriv_uTurnBeta_nonneg u.1)
    linarith
  have hSw := planarSweep_smooth_imm_gauss s.e_smooth s.e_imm hN1 I j0
    contDiff_uTurnA contDiff_uTurnB contDiff_uTurnBeta
    (V := fun _ => (1 : ℝ))
    (fun u => by simpa using hasDerivAt_uTurnA u)
    (fun u => by simpa using hasDerivAt_uTurnB u) hV_ne
  have hE_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E := hSw.1
  have hE_imm : ∀ p, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p) := hSw.2.choose
  have hE_gauss := hSw.2.choose_spec
  have hE_last : ∀ p : ProdOpen s.M I, E p (Fin.last (n + k)) =
      (s.e p.1.1) j0 * Real.sin (uTurnBeta p.1.2.1) + uTurnB p.1.2.1 := fun p => by
    have hne : Fin.last (n + k) ≠ j0.castSucc := (Fin.castSucc_lt_last j0).ne'
    simp [E, planarSweepPsi, straightProdEmb, hne]
  have hE_left : ∀ (x : s.M) (u : I), u.1 ≤ 1 / 4 → E ⟨(x, u)⟩ = snocVec (n + k) (s.e x, u.1) := fun x u hu => by
    ext i; refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [hE_last, uTurnBeta_eq_zero hu, Real.sin_zero, mul_zero, zero_add, uTurnB_eq_self_of_le hu, snocVec_last]
    · by_cases ha : a = j0
      · subst ha; simp [E, planarSweepPsi, straightProdEmb, uTurnBeta_eq_zero hu, uTurnA_eq_zero_of_le hu]
      · have hne1 : a.castSucc ≠ j0.castSucc := fun h => ha (Fin.castSucc_injective _ h)
        have hne2 : a.castSucc ≠ Fin.last (n + k) := (Fin.castSucc_lt_last a).ne
        simp [E, planarSweepPsi, straightProdEmb, hne1, hne2]
  have hE_right : ∀ (x : s.M) (u : I), 3 / 4 ≤ u.1 →
      E ⟨(x, u)⟩ = snocVec (n + k) (((s.neg hpos hN1).shift (uTurnA 1 • EuclideanSpace.single j0 1)).e x, 1 - u.1) :=
    fun x u hu => by
      ext i; refine Fin.lastCases ?_ (fun a => ?_) i
      · rw [hE_last, uTurnBeta_eq_pi hu, Real.sin_pi, mul_zero, zero_add, uTurnB_eq_one_sub_of_ge hu, snocVec_last]
      · simp only [ThetaSingularManifold.shift, ThetaSingularManifold.neg, snocVec_castSucc,
          PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
        by_cases ha : a = j0
        · subst ha
          simp [E, planarSweepPsi, straightProdEmb, uTurnBeta_eq_pi hu, uTurnA_eq_one_of_ge hu, j0]
          exact snocVec_castSucc (s.e x) u.1 j0
        · have hne1 : a.castSucc ≠ j0.castSucc := fun h => ha (Fin.castSucc_injective _ h)
          have hne2 : a.castSucc ≠ Fin.last (n + k) := (Fin.castSucc_lt_last a).ne
          simp only [E, planarSweepPsi, straightProdEmb, hne1, hne2, ha, ↓reduceIte, mul_zero, add_zero, snocVec_castSucc]
          exact (reflectCoord_apply_ne ha (s.e x)).symm
  have hE_inj : Injective E := by
    rintro ⟨⟨x₁, u₁⟩⟩ ⟨⟨x₂, u₂⟩⟩ hEq
    have hEq_last : (s.e x₁) j0 * Real.sin (uTurnBeta u₁.1) + uTurnB u₁.1 =
        (s.e x₂) j0 * Real.sin (uTurnBeta u₂.1) + uTurnB u₂.1 := by
      simpa [hE_last] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) hEq
    have hEq_j0 : (s.e x₁) j0 * Real.cos (uTurnBeta u₁.1) + uTurnA u₁.1 =
        (s.e x₂) j0 * Real.cos (uTurnBeta u₂.1) + uTurnA u₂.1 := by
      simpa [E, planarSweepPsi, straightProdEmb] using
        congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v j0.castSucc) hEq
    have hu : u₁.1 = u₂.1 := by
      rcases lt_trichotomy u₁.1 u₂.1 with hlt | heq | hgt
      · exact absurd ⟨hEq_j0, hEq_last⟩ (uTurn_planar_ne (hs x₁) (hs x₂) hlt)
      · exact heq
      · exact absurd ⟨hEq_j0.symm, hEq_last.symm⟩ (uTurn_planar_ne (hs x₂) (hs x₁) hgt)
    have hu_sub : u₁ = u₂ := Subtype.ext hu; subst hu_sub
    have hx : x₁ = x₂ := s.e_inj (by
      ext a
      by_cases ha : a = j0
      · subst ha
        have hc : ((s.e x₁) j0 - (s.e x₂) j0) * Real.cos (uTurnBeta u₁.1) = 0 := by linarith
        have hs' : ((s.e x₁) j0 - (s.e x₂) j0) * Real.sin (uTurnBeta u₁.1) = 0 := by linarith
        have hsq : ((s.e x₁) j0 - (s.e x₂) j0) ^ 2 = 0 := by
          have h1 := Real.sin_sq_add_cos_sq (uTurnBeta u₁.1)
          nlinarith [sq_nonneg (((s.e x₁) j0 - (s.e x₂) j0) * Real.cos (uTurnBeta u₁.1)),
            sq_nonneg (((s.e x₁) j0 - (s.e x₂) j0) * Real.sin (uTurnBeta u₁.1))]
        linarith [sq_eq_zero_iff.mp hsq]
      · have hne1 : a.castSucc ≠ j0.castSucc := fun h => ha (Fin.castSucc_injective _ h)
        have hne2 : a.castSucc ≠ Fin.last (n + k) := (Fin.castSucc_lt_last a).ne
        simpa [E, planarSweepPsi, straightProdEmb, hne1, hne2] using
          congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v a.castSucc) hEq)
    subst hx; rfl
  have htau_le : ∀ p : ProdOpen s.M I, E p (Fin.last (n + k)) ≤ Mx + 1 / 2 := fun p => by
    rw [hE_last]
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (uTurnBeta_nonneg p.1.2.1) (uTurnBeta_le_pi p.1.2.1)
    have h1 : (s.e p.1.1) j0 * Real.sin (uTurnBeta p.1.2.1) ≤ Mx := by
      have := mul_le_mul_of_nonneg_right (hMx_le p.1.1) hsin_nn
      have := mul_le_mul_of_nonneg_left (Real.sin_le_one (uTurnBeta p.1.2.1)) (by linarith : (0 : ℝ) ≤ Mx)
      linarith
    linarith [uTurnB_le_half p.1.2.1]
  have htau_mid : ∀ (p : ProdOpen s.M I), 1 / 4 ≤ p.1.2.1 → p.1.2.1 ≤ 3 / 4 →
      1 / 4 ≤ E p (Fin.last (n + k)) := fun p h1 h2 => by
    rw [hE_last]
    have hprod : 0 ≤ (s.e p.1.1) j0 * Real.sin (uTurnBeta p.1.2.1) :=
      mul_nonneg (by linarith [hs p.1.1])
        (Real.sin_nonneg_of_nonneg_of_le_pi (uTurnBeta_nonneg _) (uTurnBeta_le_pi _))
    linarith [uTurnB_ge_quarter h1 h2]
  have htau_lt : ∀ p : ProdOpen s.M I, E p (Fin.last (n + k)) < δ ↔ p.1.2.1 < 1 / 8 ∨ 7 / 8 < p.1.2.1 := fun p => by
    by_cases h1 : p.1.2.1 ≤ 1 / 4
    · have hτ : E p (Fin.last (n + k)) = p.1.2.1 := by
        simpa [snocVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 h1)
      rw [hτ]; exact ⟨fun h => Or.inl (by dsimp [δ] at h; linarith), fun h => by dsimp [δ]; rcases h with h | h <;> linarith⟩
    · by_cases h2 : 3 / 4 ≤ p.1.2.1
      · have hτ : E p (Fin.last (n + k)) = 1 - p.1.2.1 := by
          simpa [snocVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 h2)
        rw [hτ]; exact ⟨fun h => Or.inr (by dsimp [δ] at h; linarith), fun h => by dsimp [δ]; rcases h with h | h <;> linarith⟩
      · have hge := htau_mid p (le_of_lt (not_le.mp h1)) (le_of_lt (not_le.mp h2))
        exact ⟨fun h => by dsimp [δ] at h; linarith, fun h => by rcases h with h | h <;> linarith⟩
  have htau_slab : ∀ p : ProdOpen s.M I,
      (0 ≤ E p (Fin.last (n + k)) ∧ E p (Fin.last (n + k)) ≤ L) ↔ 0 ≤ p.1.2.1 ∧ p.1.2.1 ≤ 1 := fun p => by
    have hupper : E p (Fin.last (n + k)) ≤ L := by dsimp [L]; linarith [htau_le p]
    by_cases h1 : p.1.2.1 ≤ 1 / 4
    · have hτ : E p (Fin.last (n + k)) = p.1.2.1 := by
        simpa [snocVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 h1)
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, hupper⟩⟩
    · by_cases h2 : 3 / 4 ≤ p.1.2.1
      · have hτ : E p (Fin.last (n + k)) = 1 - p.1.2.1 := by
          simpa [snocVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 h2)
        exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, hupper⟩⟩
      · have hge := htau_mid p (le_of_lt (not_le.mp h1)) (le_of_lt (not_le.mp h2))
        exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, hupper⟩⟩
  let Wleft : Opens (ProdOpen s.M I) :=
    ⟨{z : ProdOpen s.M I | E z (Fin.last (n + k)) < δ},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_smooth.continuous) continuous_const⟩
  let Wright : Opens (ProdOpen s.M I) :=
    ⟨{z : ProdOpen s.M I | L - δ < E z (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_smooth.continuous)⟩
  let leftC := uTurnLeftCollarDiffeo (n := n) (M := s.M) Wleft htau_lt
  let rightC : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (PEmpty × (⟨Set.Ioo (L - δ) (L + δ), isOpen_Ioo⟩ : Opens ℝ)) Wright ∞ :=
    { toEquiv :=
        { toFun := fun ⟨x, _⟩ => x.elim
          invFun := fun ⟨p, hp⟩ => by
            have hle := htau_le p; change L - δ < E p (Fin.last (n + k)) at hp; dsimp [L, δ] at hp; linarith
          left_inv := fun ⟨x, _⟩ => x.elim
          right_inv := fun ⟨p, hp⟩ => by
            have hle := htau_le p; change L - δ < E p (Fin.last (n + k)) at hp; dsimp [L, δ] at hp; linarith }
      contMDiff_toFun := fun ⟨x, _⟩ => x.elim
      contMDiff_invFun := fun ⟨p, hp⟩ => by
        have hle := htau_le p; change L - δ < E p (Fin.last (n + k)) at hp; dsimp [L, δ] at hp; linarith }
  let liftMap : C(ProdOpen s.M I, θ.B) :=
    ⟨fun p => SOEquivariantStructure.act (planarRot (N := N) jN lastN hneN (uTurnBeta p.1.2.1)) (s.lift.lift p.1.1),
      SOEquivariantStructure.continuous_act.comp
        (((continuous_planarRot jN lastN hneN).comp
          (contDiff_uTurnBeta.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp ProdOpen.toProdHomeo.continuous)))).prodMk
          (s.lift.lift.continuous.comp (continuous_fst.comp ProdOpen.toProdHomeo.continuous)))⟩
  exact
    { L := L, L_pos := hL_pos, δ := δ, δ_pos := hδ_pos, δ_lt := hδ_lt
      U := ProdOpen s.M I, E := E, E_smooth := hE_smooth, E_inj := hE_inj, E_imm := hE_imm
      tau_bounds := fun p => by
        refine ⟨?_, by dsimp [L, δ]; linarith [htau_le p]⟩
        by_cases h1 : p.1.2.1 ≤ 1 / 4
        · have hτ : E p (Fin.last (n + k)) = p.1.2.1 := by
            simpa [snocVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 h1)
          rw [hτ]; exact p.1.2.2.1
        · by_cases h2 : 3 / 4 ≤ p.1.2.1
          · have hτ : E p (Fin.last (n + k)) = 1 - p.1.2.1 := by
              simpa [snocVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 h2)
            rw [hτ]; dsimp [δ]; linarith [p.1.2.2.2]
          · linarith [htau_mid p (le_of_lt (not_le.mp h1)) (le_of_lt (not_le.mp h2)), show (0 : ℝ) < δ from hδ_pos]
      slab_compact := by
        have hEq : {p : ProdOpen s.M I | 0 ≤ E p (Fin.last (n + k)) ∧ E p (Fin.last (n + k)) ≤ L} =
            ProdOpen.toProdHomeo.symm '' ((Set.univ : Set s.M) ×ˢ {u : I | 0 ≤ u.1 ∧ u.1 ≤ 1}) := by
          ext p; simp only [mem_ofPred_eq, htau_slab, mem_image, mem_prod, mem_univ, true_and]
          exact ⟨fun h => ⟨p.1, h, rfl⟩, fun ⟨q, hq, hqp⟩ => hqp ▸ hq⟩
        rw [hEq]
        refine IsCompact.image (isCompact_univ.prod ?_) ProdOpen.toProdHomeo.symm.continuous
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hI : (Subtype.val : I → ℝ) '' {u : I | 0 ≤ u.1 ∧ u.1 ≤ 1} = Set.Icc 0 1 := by
          ext t; exact ⟨fun ⟨_, h, ht⟩ => ht ▸ h, fun h => ⟨⟨t, ⟨by linarith [h.1], by linarith [h.2]⟩⟩, h, rfl⟩⟩
        exact hI.symm ▸ isCompact_Icc
      F := ⟨fun p => s.f p.1.1, s.f.continuous.comp (continuous_fst.comp ProdOpen.toProdHomeo.continuous)⟩
      leftCollar := leftC, rightCollar := rightC
      leftCollar_E := fun z r => by
        have hr1 : -(1 / 8 : ℝ) < r.1 := r.2.1; have hr2 : r.1 < 1 / 8 := r.2.2
        cases z with
        | inl x => change E ⟨(x, ⟨r.1, hr1, by linarith⟩)⟩ = _; exact hE_left x ⟨r.1, hr1, by linarith⟩ (by linarith)
        | inr x =>
          change E ⟨(x, ⟨1 - r.1, by linarith, by linarith⟩)⟩ =
            snocVec (n + k) (((s.neg hpos hN1).shift (uTurnA 1 • EuclideanSpace.single j0 1)).e x, r.1)
          simpa [sub_sub_cancel] using hE_right x ⟨1 - r.1, by linarith, by linarith⟩ (by linarith)
      rightCollar_E := fun x _ => x.elim, leftCollar_F := fun z _ => by cases z <;> rfl
      rightCollar_F := fun x _ => x.elim
      lift := ⟨liftMap, fun p => by
        change θ.map (SOEquivariantStructure.act _ (s.lift.lift p.1.1)) = _
        rw [SOEquivariantStructure.map_act, s.lift.map_lift]; exact (hE_gauss p).symm⟩
      leftCollar_lift := fun z r => by
        have hr2 : r.1 < 1 / 8 := r.2.2
        cases z with
        | inl x =>
          change SOEquivariantStructure.act (planarRot (N := N) jN lastN hneN (uTurnBeta r.1)) (s.lift.lift x) = s.lift.lift x
          rw [uTurnBeta_eq_zero (by linarith), planarRot_zero, SOEquivariantStructure.one_act]
        | inr x =>
          change SOEquivariantStructure.act (planarRot (N := N) jN lastN hneN (uTurnBeta (1 - r.1))) (s.lift.lift x) = _
          rw [uTurnBeta_eq_pi (by linarith)]; rfl
      rightCollar_lift := fun x _ => x.elim }

end UTurnBordism

end SymmetryPhysics.Topology.GeometricBordism.Theta
