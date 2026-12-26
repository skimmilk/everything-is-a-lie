/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothArcLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Circle Parametrization and Equivalence with `SmoothSphere 1`

Constructs the standard `P`-periodic smooth parametrization `circleParam P : ℝ → SmoothSphere 1`,
exhibits local `C^∞` inverses on the four open semicircles via `Real.arctan`, and proves
`diffeo_smoothSphere_of_periodic`: every `PeriodicSmoothParam M` induces a `C^∞` diffeomorphism
`M ≃ₘ^∞ SmoothSphere 1`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Standard `P`-periodic angle parametrization `t ↦ (cos(2πt/P), sin(2πt/P))` of `S¹`. -/
def circleParam (P : ℝ) (t : ℝ) : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * t / P), Real.sin (2 * Real.pi * t / P)], by
    rw [Metric.mem_sphere, dist_zero_right]
    let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * t / P), Real.sin (2 * Real.pi * t / P)]
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg v]⟩

private lemma circleParam_shift_int {P : ℝ} (hP : 0 < P) (t : ℝ) (k : ℤ) :
    circleParam P (t + P * k) = circleParam P t := by
  apply Subtype.ext; ext i
  have harg : 2 * Real.pi * (t + P * k) / P = 2 * Real.pi * t / P + k * (2 * Real.pi) := by
    field_simp [hP.ne']
  fin_cases i
  · change Real.cos (2 * Real.pi * (t + P * k) / P) = Real.cos (2 * Real.pi * t / P)
    rw [harg, Real.cos_add_int_mul_two_pi]
  · change Real.sin (2 * Real.pi * (t + P * k) / P) = Real.sin (2 * Real.pi * t / P)
    rw [harg, Real.sin_add_int_mul_two_pi]

private lemma circleParam_injOn_Ico {P : ℝ} (hP : 0 < P) :
    InjOn (circleParam P) (Ico 0 P) := by
  intro s hs t ht hst
  have hcos : Real.cos (2 * Real.pi * s / P) = Real.cos (2 * Real.pi * t / P) :=
    congrArg (fun z : SmoothSphere 1 ↦ z.1 0) hst
  have hsin : Real.sin (2 * Real.pi * s / P) = Real.sin (2 * Real.pi * t / P) :=
    congrArg (fun z : SmoothSphere 1 ↦ z.1 1) hst
  let a := 2 * Real.pi * s / P
  let b := 2 * Real.pi * t / P
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (by positivity) hs.1) hP.le
  have ha1 : a < 2 * Real.pi := by dsimp only [a]; rw [div_lt_iff₀ hP]; nlinarith [hs.2]
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (by positivity) ht.1) hP.le
  have hb1 : b < 2 * Real.pi := by dsimp only [b]; rw [div_lt_iff₀ hP]; nlinarith [ht.2]
  have hab : a = b := by
    change Real.cos a = Real.cos b at hcos
    change Real.sin a = Real.sin b at hsin
    rcases Real.cos_eq_cos_iff.mp hcos with ⟨k, hk | hk⟩
    · have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith : (-1 : ℝ) < k)
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith : (k : ℝ) < 1)
      have hk0 : k = 0 := by omega
      subst hk0; simp at hk; linarith
    · have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith : (-1 : ℝ) < k)
      have h2 : k < (2 : ℤ) := by exact_mod_cast (by nlinarith : (k : ℝ) < 2)
      have hki : k = 0 ∨ k = 1 := by omega
      rcases hki with rfl | rfl
      · simp at hk; linarith
      · simp at hk
        have hsin' : Real.sin a = -Real.sin a := by
          calc Real.sin a = Real.sin b := hsin
            _ = Real.sin (2 * Real.pi - a) := by rw [hk]
            _ = -Real.sin a := Real.sin_two_pi_sub a
        have hsin0 : Real.sin a = 0 := by linarith
        rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
        have hm1 : (0 : ℤ) ≤ m := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ m)
        have hm2 : m < (2 : ℤ) := by exact_mod_cast (by nlinarith : (m : ℝ) < 2)
        have hmi : m = 0 ∨ m = 1 := by omega
        rcases hmi with rfl | rfl
        · simp at hm; linarith
        · simp at hm; linarith
  have hmul : 2 * Real.pi * s = 2 * Real.pi * t := by
    dsimp only [a, b] at hab
    have h := congrArg (· * P) hab
    rwa [div_mul_cancel₀ _ hP.ne', div_mul_cancel₀ _ hP.ne'] at h
  nlinarith

private lemma contMDiff_circleParam (P : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (circleParam P) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hraw : ContDiff ℝ ∞ (fun t : ℝ ↦
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * t / P), Real.sin (2 * Real.pi * t / P)]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * Real.pi * t / P) :=
      (contDiff_const.mul contDiff_id).div_const P
    fin_cases i
    · exact Real.contDiff_cos.comp hlin
    · exact Real.contDiff_sin.comp hlin
  exact hraw.contMDiff.codRestrict_sphere (n := 1) _

private lemma sphere_sq_add_sq (z : SmoothSphere 1) : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
  have hsq : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere z]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq

/-- Local `C^∞` inverse of `circleParam P` around every point of `SmoothSphere 1` via 4 `arctan` charts. -/
private lemma circleParam_localInv {P : ℝ} (hP : 0 < P) (z : SmoothSphere 1) :
    ∃ s : SmoothSphere 1 → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ s z ∧
      ∀ᶠ w in 𝓝 z, circleParam P (s w) = w := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hproj : ∀ i : Fin 2, ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hcoord : ∀ i : Fin 2, Continuous (fun w : SmoothSphere 1 ↦ w.1 i) := fun i ↦
    (hproj i).continuous.comp continuous_subtype_val
  have hcos_atan : ∀ (w : SmoothSphere 1), w.1 0 ≠ 0 →
      √(1 + (w.1 1 / w.1 0) ^ 2) = |w.1 0|⁻¹ := fun w hw ↦ by
    have h1 : 1 + (w.1 1 / w.1 0) ^ 2 = ((w.1 0) ^ 2)⁻¹ := by
      have hsq := sphere_sq_add_sq w; field_simp [hw]; linarith
    rw [h1, Real.sqrt_inv, Real.sqrt_sq_eq_abs]
  have hsin_atan : ∀ (w : SmoothSphere 1), w.1 1 ≠ 0 →
      √(1 + (w.1 0 / w.1 1) ^ 2) = |w.1 1|⁻¹ := fun w hw ↦ by
    have h1 : 1 + (w.1 0 / w.1 1) ^ 2 = ((w.1 1) ^ 2)⁻¹ := by
      have hsq := sphere_sq_add_sq w; field_simp [hw]; linarith
    rw [h1, Real.sqrt_inv, Real.sqrt_sq_eq_abs]
  have hnotboth : z.1 0 ≠ 0 ∨ z.1 1 ≠ 0 := by
    by_contra h; push Not at h; have := sphere_sq_add_sq z; rw [h.1, h.2] at this; norm_num at this
  rcases hnotboth with hx | hy
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ P * (Real.arctan (v 1 / v 0) + Real.pi) / (2 * Real.pi)
      have hf : ContDiffAt ℝ ∞ f z.1 :=
        (contDiffAt_const.mul ((Real.contDiff_arctan.contDiffAt.comp _
          ((hproj 1).contDiffAt.div (hproj 0).contDiffAt hx)).add contDiffAt_const)).div_const _
      refine ⟨f ∘ Subtype.val, hf.contMDiffAt.comp z (contMDiff_coe_sphere (m := ∞)).contMDiffAt, ?_⟩
      filter_upwards [(isOpen_lt (hcoord 0) continuous_const).mem_nhds hneg] with w (hw : w.1 0 < 0)
      apply Subtype.ext; ext i
      have harg : 2 * Real.pi * f w.1 / P = Real.arctan (w.1 1 / w.1 0) + Real.pi := by
        dsimp only [f]; field_simp [hP.ne', hpi]
      fin_cases i
      · change Real.cos (2 * Real.pi * f w.1 / P) = w.1 0
        rw [harg, Real.cos_add_pi, Real.cos_arctan, hcos_atan w hw.ne, abs_of_neg hw]; field_simp [hw.ne]
      · change Real.sin (2 * Real.pi * f w.1 / P) = w.1 1
        rw [harg, Real.sin_add_pi, Real.sin_arctan, hcos_atan w hw.ne, abs_of_neg hw]; field_simp [hw.ne]
    · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ P * Real.arctan (v 1 / v 0) / (2 * Real.pi)
      have hf : ContDiffAt ℝ ∞ f z.1 :=
        (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp _
          ((hproj 1).contDiffAt.div (hproj 0).contDiffAt hx))).div_const _
      refine ⟨f ∘ Subtype.val, hf.contMDiffAt.comp z (contMDiff_coe_sphere (m := ∞)).contMDiffAt, ?_⟩
      filter_upwards [(isOpen_lt continuous_const (hcoord 0)).mem_nhds hpos] with w (hw : 0 < w.1 0)
      apply Subtype.ext; ext i
      have harg : 2 * Real.pi * f w.1 / P = Real.arctan (w.1 1 / w.1 0) := by
        dsimp only [f]; field_simp [hP.ne', hpi]
      fin_cases i
      · change Real.cos (2 * Real.pi * f w.1 / P) = w.1 0
        rw [harg, Real.cos_arctan, hcos_atan w hw.ne', abs_of_pos hw]; field_simp [hw.ne']
      · change Real.sin (2 * Real.pi * f w.1 / P) = w.1 1
        rw [harg, Real.sin_arctan, hcos_atan w hw.ne', abs_of_pos hw]; field_simp [hw.ne']
  · rcases lt_or_gt_of_ne hy with hneg | hpos
    · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ P * (-(Real.arctan (v 0 / v 1) + Real.pi / 2)) / (2 * Real.pi)
      have hf : ContDiffAt ℝ ∞ f z.1 :=
        (contDiffAt_const.mul ((Real.contDiff_arctan.contDiffAt.comp _
          ((hproj 0).contDiffAt.div (hproj 1).contDiffAt hy)).add contDiffAt_const).neg).div_const _
      refine ⟨f ∘ Subtype.val, hf.contMDiffAt.comp z (contMDiff_coe_sphere (m := ∞)).contMDiffAt, ?_⟩
      filter_upwards [(isOpen_lt (hcoord 1) continuous_const).mem_nhds hneg] with w (hw : w.1 1 < 0)
      apply Subtype.ext; ext i
      have harg : 2 * Real.pi * f w.1 / P = -(Real.arctan (w.1 0 / w.1 1) + Real.pi / 2) := by
        dsimp only [f]; field_simp [hP.ne', hpi]
      fin_cases i
      · change Real.cos (2 * Real.pi * f w.1 / P) = w.1 0
        rw [harg, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_arctan, hsin_atan w hw.ne, abs_of_neg hw]
        field_simp [hw.ne]
      · change Real.sin (2 * Real.pi * f w.1 / P) = w.1 1
        rw [harg, Real.sin_neg, Real.sin_add_pi_div_two, Real.cos_arctan, hsin_atan w hw.ne, abs_of_neg hw]
        field_simp [hw.ne]
    · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ P * (Real.pi / 2 - Real.arctan (v 0 / v 1)) / (2 * Real.pi)
      have hf : ContDiffAt ℝ ∞ f z.1 :=
        (contDiffAt_const.mul (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp _
          ((hproj 0).contDiffAt.div (hproj 1).contDiffAt hy)))).div_const _
      refine ⟨f ∘ Subtype.val, hf.contMDiffAt.comp z (contMDiff_coe_sphere (m := ∞)).contMDiffAt, ?_⟩
      filter_upwards [(isOpen_lt continuous_const (hcoord 1)).mem_nhds hpos] with w (hw : 0 < w.1 1)
      apply Subtype.ext; ext i
      have harg : 2 * Real.pi * f w.1 / P = Real.pi / 2 - Real.arctan (w.1 0 / w.1 1) := by
        dsimp only [f]; field_simp [hP.ne', hpi]
      fin_cases i
      · change Real.cos (2 * Real.pi * f w.1 / P) = w.1 0
        rw [harg, Real.cos_pi_div_two_sub, Real.sin_arctan, hsin_atan w hw.ne', abs_of_pos hw]
        field_simp [hw.ne']
      · change Real.sin (2 * Real.pi * f w.1 / P) = w.1 1
        rw [harg, Real.sin_pi_div_two_sub, Real.cos_arctan, hsin_atan w hw.ne', abs_of_pos hw]
        field_simp [hw.ne']

/-- Any `PeriodicSmoothParam M` yields a `C^∞` diffeomorphism `M ≃ₘ^∞ SmoothSphere 1`. -/
def diffeo_smoothSphere_of_periodic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (α : PeriodicSmoothParam M) :
    Diffeomorph (𝓡 1) (𝓡 1) M (SmoothSphere 1) ∞ :=
  have hmod_mem : ∀ t : ℝ, t - α.P * ⌊t / α.P⌋ ∈ Ico 0 α.P := fun t ↦
    ⟨by have := (le_div_iff₀ α.hP).mp (Int.floor_le (t / α.P)); linarith,
     by have := (div_lt_iff₀ α.hP).mp (Int.lt_floor_add_one (t / α.P)); linarith⟩
  have hα_shift : ∀ (t : ℝ) (k : ℤ), α.toFun (t + α.P * k) = α.toFun t := fun t k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      have harg : t + α.P * ((n : ℤ) + 1 : ℤ) = (t + α.P * (n : ℤ)) + α.P := by push_cast; ring
      rw [harg, α.periodic, ih]
    | pred n ih =>
      have harg : (t + α.P * (-(n : ℤ) - 1 : ℤ)) + α.P = t + α.P * (-(n : ℤ) : ℤ) := by push_cast; ring
      have h1 := α.periodic (t + α.P * (-(n : ℤ) - 1 : ℤ))
      rw [harg] at h1
      exact h1.symm.trans ih
  have hex_M : ∀ w : M, ∃ t ∈ Ico 0 α.P, α.toFun t = w := fun w ↦ by
    obtain ⟨t, rfl⟩ := α.surjective w
    refine ⟨t - α.P * ⌊t / α.P⌋, hmod_mem t, ?_⟩
    have h1 := hα_shift (t - α.P * ⌊t / α.P⌋) ⌊t / α.P⌋
    rw [sub_add_cancel] at h1; exact h1.symm
  have hex_S : ∀ z : SmoothSphere 1, ∃ t ∈ Ico 0 α.P, circleParam α.P t = z := fun z ↦ by
    obtain ⟨s, _, hs⟩ := circleParam_localInv α.hP z
    have hsz : circleParam α.P (s z) = z := hs.self_of_nhds
    refine ⟨s z - α.P * ⌊s z / α.P⌋, hmod_mem (s z), ?_⟩
    have h1 := circleParam_shift_int α.hP (s z - α.P * ⌊s z / α.P⌋) ⌊s z / α.P⌋
    rw [sub_add_cancel, hsz] at h1; exact h1.symm
  let toF : M → SmoothSphere 1 := fun w ↦ circleParam α.P (hex_M w).choose
  let invF : SmoothSphere 1 → M := fun z ↦ α.toFun (hex_S z).choose
  have htoF_eq : ∀ t : ℝ, toF (α.toFun t) = circleParam α.P t := fun t ↦ by
    let t₀ := t - α.P * ⌊t / α.P⌋
    have hαt₀ : α.toFun t₀ = α.toFun t := by
      have h1 := hα_shift t₀ ⌊t / α.P⌋
      have hadd : t₀ + α.P * ⌊t / α.P⌋ = t := sub_add_cancel t _
      rw [hadd] at h1; exact h1.symm
    have hch : (hex_M (α.toFun t)).choose = t₀ :=
      α.injOn_Ico (hex_M (α.toFun t)).choose_spec.1 (hmod_mem t)
        ((hex_M (α.toFun t)).choose_spec.2.trans hαt₀.symm)
    dsimp only [toF]; rw [hch]
    have h2 := circleParam_shift_int α.hP t₀ ⌊t / α.P⌋
    have hadd : t₀ + α.P * ⌊t / α.P⌋ = t := sub_add_cancel t _
    rw [hadd] at h2; exact h2.symm
  have hinvF_eq : ∀ t : ℝ, invF (circleParam α.P t) = α.toFun t := fun t ↦ by
    let t₀ := t - α.P * ⌊t / α.P⌋
    have hct₀ : circleParam α.P t₀ = circleParam α.P t := by
      have h1 := circleParam_shift_int α.hP t₀ ⌊t / α.P⌋
      have hadd : t₀ + α.P * ⌊t / α.P⌋ = t := sub_add_cancel t _
      rw [hadd] at h1; exact h1.symm
    have hch : (hex_S (circleParam α.P t)).choose = t₀ :=
      circleParam_injOn_Ico α.hP (hex_S (circleParam α.P t)).choose_spec.1 (hmod_mem t)
        ((hex_S (circleParam α.P t)).choose_spec.2.trans hct₀.symm)
    dsimp only [invF]; rw [hch]
    have h2 := hα_shift t₀ ⌊t / α.P⌋
    have hadd : t₀ + α.P * ⌊t / α.P⌋ = t := sub_add_cancel t _
    rw [hadd] at h2; exact h2.symm
  { toFun := toF
    invFun := invF
    left_inv := fun w ↦ by obtain ⟨t, _, rfl⟩ := hex_M w; rw [htoF_eq, hinvF_eq]
    right_inv := fun z ↦ by obtain ⟨t, _, rfl⟩ := hex_S z; rw [hinvF_eq, htoF_eq]
    contMDiff_toFun := fun w ↦ by
      obtain ⟨t, _, rfl⟩ := hex_M w
      obtain ⟨s, hs_at, hs_ev⟩ := α.localInv t
      have hcomp : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (circleParam α.P ∘ s) (α.toFun t) :=
        (contMDiff_circleParam α.P).contMDiffAt.comp (α.toFun t) hs_at
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hs_ev] with x hx
      exact (congrArg toF hx.symm).trans (htoF_eq (s x))
    contMDiff_invFun := fun z ↦ by
      obtain ⟨s, hs_at, hs_ev⟩ := circleParam_localInv α.hP z
      have hcomp : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (α.toFun ∘ s) z :=
        α.contMDiff.contMDiffAt.comp z hs_at
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hs_ev] with w hw
      exact (congrArg invF hw.symm).trans (hinvF_eq (s w)) }

end SymmetryPhysics.Topology.GeometricBordism
