/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanTubeBridge

/-!
# Interacting 2-Point Holomorphic Kernel and BHW Extension on `ExtendedTube2D 1`

Constructs the unconditional interacting 2-point holomorphic Wightman kernel and its
Bargmann–Hall–Wightman analytic continuation for `phi4R2HDSchwinger` (`m > 0, lam ≥ 0`):

1. **Interacting 2-Point Holomorphic Kernel (`dirHDTwoPointKernel`,
   `dirHDTwoPointKernel_differentiableOn`, `dirHDTwoPointKernel_lorentzBoost_invariant`,
   `dirHDTwoPointKernel_so2_invariant`):**
   defines `K(w) := ∫ coneExpKernel w z ∂ν_W` on `euclidTube2D`, proves it is holomorphic and
   `SO⁺(1, 1)`- and `SO(2)`-invariant on `euclidTube2D`.
2. **2-Point BHW Extension (`dirHDTwoPointKernelExt`, `dirHDTwoPointKernelExt_differentiableOn`,
   `dirHDTwoPointKernelExt_pt_invariant`, `spacelike_mem_extendedTube2D_one`):**
   extends `K` to `ExtendedTube2D 1` with `SO(2, ℂ)` and `PT` (`K_ext(-w) = K_ext(w)`) invariance,
   covering every 1+1D spacelike point `(i t, a)` with `t² < a²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section WightmanKernel2

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- **Unconditional Interacting 2-Point Wightman Kernel** on the open forward tube `euclidTube2D`:
`K(w) := ∫ coneExpKernel w z ∂(dirHDWightmanMeasure2 hm hlam)`. -/
def dirHDTwoPointKernel (w : ℂ × ℂ) : ℂ :=
  ∫ z, coneExpKernel w z ∂(dirHDWightmanMeasure2 hm hlam)

theorem dirHDTwoPointKernel_integrable {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    Integrable (coneExpKernel w) (dirHDWightmanMeasure2 hm hlam) := by
  have hδ : 0 < w.1.re - |w.2.im| := sub_pos.mpr hw
  refine (dirHDWightmanMeasure2_integrable_exp_neg hm hlam hδ).mono'
    (by unfold coneExpKernel; fun_prop : Continuous _).aestronglyMeasurable
    ((dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => ?_)
  unfold coneExpKernel; rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-w.1 * (z.re : ℂ) + I * w.2 * (z.im : ℂ)).re = -w.1.re * z.re - w.2.im * z.im := by
    simp [Complex.add_re, Complex.mul_re]; ring
  rw [hre]
  have h1 : -(w.2.im * z.im) ≤ |w.2.im| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
  have h2 : |w.2.im| * |z.im| ≤ |w.2.im| * z.re := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  nlinarith

theorem dirHDTwoPointKernel_differentiableOn :
    DifferentiableOn ℂ (dirHDTwoPointKernel hm hlam) euclidTube2D := by
  intro w₀ hw₀
  let δ : ℝ := (w₀.1.re - |w₀.2.im|) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hw₀)
  let ν := dirHDWightmanMeasure2 hm hlam
  let ν_δ : Measure ℂ := ν.withDensity fun z => ENNReal.ofReal (Real.exp (-δ * z.re))
  have hfin_δ : IsFiniteMeasure ν_δ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi := (dirHDWightmanMeasure2_integrable_exp_neg hm hlam hδ).2
    rw [HasFiniteIntegral] at hi
    exact (lintegral_congr fun z => (Real.enorm_eq_ofReal (Real.exp_pos _).le).symm).trans_lt hi⟩
  let D_δ : DirHDNPointSpectralData 1 :=
    { ν := ν_δ.map (fun z : ℂ => fun _ : Fin 1 => z)
      isFinite := Measure.isFiniteMeasure_map _ _
      coneSupp := by
        have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) :=
          measurable_pi_lambda _ fun _ => measurable_id
        have hms : MeasurableSet {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} := by
          rw [show {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} =
              ⋂ k : Fin 1, {p : Fin 1 → ℂ | |(p k).im| ≤ (p k).re} by ext; simp]
          exact MeasurableSet.iInter fun k => measurableSet_le
            ((Complex.continuous_im.comp (continuous_apply k)).abs.measurable)
            (Complex.continuous_re.comp (continuous_apply k)).measurable
        have hcone_δ : ∀ᵐ z ∂ν_δ, |z.im| ≤ z.re :=
          (withDensity_absolutelyContinuous _ _).ae_le (dirHDWightmanMeasure2_ae_cone hm hlam)
        exact (ae_map_iff hm1.aemeasurable hms).mpr (hcone_δ.mono fun z hz _ => hz)
      ρ := fun _ => 1
      ρ_meas := aestronglyMeasurable_const
      ρ_bound := 1
      ρ_bound_nonneg := zero_le_one
      ρ_le := ae_of_all _ fun _ => by simp }
  have hshift_eq (w : ℂ × ℂ) : dirHDTwoPointKernel hm hlam w =
      dirHDNPointLaplaceTube D_δ (fun _ => (w.1 - (δ : ℂ), w.2)) := by
    unfold dirHDTwoPointKernel dirHDNPointLaplaceTube D_δ; dsimp only
    have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) :=
      measurable_pi_lambda _ fun _ => measurable_id
    rw [integral_map hm1.aemeasurable (by
      simp only [one_mul]
      exact (Finset.measurable_prod Finset.univ fun k _ => by unfold coneExpKernel; fun_prop).aestronglyMeasurable)]
    simp only [one_mul, Fin.prod_univ_one]
    have hm_δ : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-δ * z.re))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hm_δ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp]
    unfold coneExpKernel; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hw₀_shift : (fun _ : Fin 1 => (w₀.1 - (δ : ℂ), w₀.2)) ∈ ForwardTube2D 1 := fun _ => by
    change |w₀.2.im| < (w₀.1 - (δ : ℂ)).re
    simp only [Complex.sub_re, Complex.ofReal_re]; dsimp only [δ]
    linarith [show |w₀.2.im| < w₀.1.re from hw₀]
  have hmap_diff : DifferentiableAt ℂ (fun w : ℂ × ℂ => fun _ : Fin 1 => (w.1 - (δ : ℂ), w.2)) w₀ :=
    differentiableAt_pi.mpr fun _ =>
      (differentiableAt_fst.sub (differentiableAt_const _)).prodMk differentiableAt_snd
  have hd_tube : DifferentiableAt ℂ (dirHDNPointLaplaceTube D_δ) (fun _ : Fin 1 => (w₀.1 - (δ : ℂ), w₀.2)) :=
    (dirHDNPointLaplaceTube_differentiableOn D_δ).differentiableAt
      ((isOpen_forwardTube2D 1).mem_nhds hw₀_shift)
  have hd : DifferentiableAt ℂ (fun w : ℂ × ℂ => dirHDNPointLaplaceTube D_δ (fun _ => (w.1 - (δ : ℂ), w.2))) w₀ :=
    DifferentiableAt.comp (f := fun w : ℂ × ℂ => fun _ : Fin 1 => (w.1 - (δ : ℂ), w.2))
      (g := dirHDNPointLaplaceTube D_δ) w₀ hd_tube hmap_diff
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall hshift_eq)).differentiableWithinAt

theorem dirHDTwoPointKernel_lorentzBoost_invariant (β : ℝ) (w : ℂ × ℂ) :
    dirHDTwoPointKernel hm hlam (lorentzBoost2D β w) = dirHDTwoPointKernel hm hlam w := by
  unfold dirHDTwoPointKernel
  have hmap := dirHDWightmanMeasure2_map_minkMomBoost hm hlam β
  conv_rhs => rw [← hmap]
  rw [integral_map (measurable_minkMomBoost β).aemeasurable
    (by unfold coneExpKernel; fun_prop : Continuous _).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun z => coneExpKernel_lorentzBoost2D β w z)

theorem dirHDTwoPointKernel_so2_invariant (θ : ℝ) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D)
    (hθ : rot2DC (θ : ℂ) w ∈ euclidTube2D) :
    dirHDTwoPointKernel hm hlam (rot2DC (θ : ℂ) w) = dirHDTwoPointKernel hm hlam w := by
  obtain ⟨γ', hrot_eq, hseg⟩ := bhw2D_fiber_segment (m := 1) (ζ := fun _ => w) (fun _ => hw)
    (γ := (θ : ℂ)) (fun _ => hθ)
  have hrot_pt : rot2DC γ' w = rot2DC (θ : ℂ) w := congr_fun hrot_eq 0
  rw [← hrot_pt]
  let F : Set ℂ := {α : ℂ | rot2DC α w ∈ euclidTube2D}
  have hF_open : IsOpen F :=
    isOpen_euclidTube2D.preimage ((continuous_apply 0).comp (rot2DCVec_differentiable_angle 1 (fun _ => w)).continuous)
  let K : Set ℂ := (fun t : ℝ => (t : ℂ) * γ') '' Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hK_sub : K ⊆ F := by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht 0
  obtain ⟨r, hr, hth⟩ := hK_compact.exists_thickening_subset_open hF_open hK_sub
  let U : Set ℂ := ⋃ x ∈ K, Metric.ball x r
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hU_sub : U ⊆ F := Set.iUnion₂_subset fun x hx z hz => hth (Metric.mem_thickening_iff.mpr ⟨x, hx, hz⟩)
  have hU_conv : Convex ℝ U := by
    rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases Set.mem_iUnion₂.mp hz₁ with ⟨_, ⟨t₁, ht₁, rfl⟩, h1⟩
    rcases Set.mem_iUnion₂.mp hz₂ with ⟨_, ⟨t₂, ht₂, rfl⟩, h2⟩
    refine Set.mem_iUnion₂.mpr ⟨((a * t₁ + b * t₂ : ℝ) : ℂ) * γ',
      ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2 ⊢
    have hrew : a • z₁ + b • z₂ - ((a * t₁ + b * t₂ : ℝ) : ℂ) * γ' =
        a • (z₁ - (t₁ : ℂ) * γ') + b • (z₂ - (t₂ : ℂ) * γ') := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hrew]
    calc ‖a • (z₁ - (t₁ : ℂ) * γ') + b • (z₂ - (t₂ : ℂ) * γ')‖
        ≤ ‖a • (z₁ - (t₁ : ℂ) * γ')‖ + ‖b • (z₂ - (t₂ : ℂ) * γ')‖ := norm_add_le _ _
      _ = a * ‖z₁ - (t₁ : ℂ) * γ'‖ + b * ‖z₂ - (t₂ : ℂ) * γ'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simpa using h2
          · nlinarith
      _ = r := by nlinarith
  let g : ℂ → ℂ := fun α => dirHDTwoPointKernel hm hlam (rot2DC α w)
  have hg_diff : DifferentiableOn ℂ g U := fun α hα => by
    have hrot_d : DifferentiableAt ℂ (fun β : ℂ => rot2DC β w) α := by
      unfold rot2DC; fun_prop
    exact (((dirHDTwoPointKernel_differentiableOn hm hlam).differentiableAt
      (isOpen_euclidTube2D.mem_nhds (hU_sub hα))).comp α hrot_d).differentiableWithinAt
  have h0_mem : (0 : ℂ) ∈ U :=
    Set.mem_iUnion₂.mpr ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, Metric.mem_ball_self hr⟩
  have hγ'_mem : γ' ∈ U :=
    Set.mem_iUnion₂.mpr ⟨γ', ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, Metric.mem_ball_self hr⟩
  have hfreq : ∃ᶠ α in 𝓝[≠] (0 : ℂ), g α = dirHDTwoPointKernel hm hlam w := by
    rw [Filter.frequently_iff]; intro V hV
    rw [nhdsWithin, Filter.mem_inf_principal] at hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    let β : ℝ := min (ε / 2) (r / 2)
    have hβ : 0 < β := lt_min (half_pos hε) (half_pos hr)
    refine ⟨I * (β : ℂ), hball ?_ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')),
      dirHDTwoPointKernel_lorentzBoost_invariant hm hlam β w⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact (hg_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := dirHDTwoPointKernel hm hlam w)) hU_conv.isPreconnected h0_mem hfreq hγ'_mem

/-- **Unconditional Interacting 2-Point BHW Analytic Continuation** on `ExtendedTube2D 1`. -/
def dirHDTwoPointKernelExt (w : ℂ × ℂ) : ℂ :=
  bhwExtend2D (fun ζ : Fin 1 → ℂ × ℂ => dirHDTwoPointKernel hm hlam (ζ 0)) (fun _ => w)

private lemma dirHDTwoPointKernel_tube1_diff :
    DifferentiableOn ℂ (fun ζ : Fin 1 → ℂ × ℂ => dirHDTwoPointKernel hm hlam (ζ 0)) (ForwardTube2D 1) :=
  (dirHDTwoPointKernel_differentiableOn hm hlam).comp (differentiable_apply 0).differentiableOn fun _ hζ => hζ 0

private lemma dirHDTwoPointKernel_tube1_so2 (θ : ℝ) (ζ : Fin 1 → ℂ × ℂ)
    (hζ : ζ ∈ ForwardTube2D 1) (hθ : rot2DCVec 1 (θ : ℂ) ζ ∈ ForwardTube2D 1) :
    dirHDTwoPointKernel hm hlam ((rot2DCVec 1 (θ : ℂ) ζ) 0) = dirHDTwoPointKernel hm hlam (ζ 0) :=
  dirHDTwoPointKernel_so2_invariant hm hlam θ (hζ 0) (hθ 0)

theorem dirHDTwoPointKernelExt_eq_on_tube {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    dirHDTwoPointKernelExt hm hlam w = dirHDTwoPointKernel hm hlam w :=
  bhwExtend2D_eq_on_tube (dirHDTwoPointKernel_tube1_diff hm hlam)
    (dirHDTwoPointKernel_tube1_so2 hm hlam) (fun _ => hw)

theorem dirHDTwoPointKernelExt_differentiableOn :
    DifferentiableOn ℂ (dirHDTwoPointKernelExt hm hlam)
      {w : ℂ × ℂ | (fun _ : Fin 1 => w) ∈ ExtendedTube2D 1} :=
  (bhwExtend2D_differentiableOn (dirHDTwoPointKernel_tube1_diff hm hlam)
    (dirHDTwoPointKernel_tube1_so2 hm hlam)).comp
      (differentiable_pi.mpr fun _ => differentiable_id).differentiableOn fun _ hw => hw

theorem dirHDTwoPointKernelExt_pt_invariant {w : ℂ × ℂ}
    (hw : (fun _ : Fin 1 => w) ∈ ExtendedTube2D 1) :
    dirHDTwoPointKernelExt hm hlam (-w) = dirHDTwoPointKernelExt hm hlam w := by
  unfold dirHDTwoPointKernelExt
  rw [show (fun _ : Fin 1 => -w) = -(fun _ : Fin 1 => w) from rfl]
  exact bhwExtend2D_pt_invariant (dirHDTwoPointKernel_tube1_diff hm hlam)
    (dirHDTwoPointKernel_tube1_so2 hm hlam) hw

/-- Every 1+1D spacelike Minkowski separation `(i t, a)` with `t² < a²` lies in `ExtendedTube2D 1`. -/
theorem spacelike_mem_extendedTube2D_one {t a : ℝ} (h : t ^ 2 < a ^ 2) :
    (fun _ : Fin 1 => (I * (t : ℂ), (a : ℂ))) ∈ ExtendedTube2D 1 := by
  have habs : |t| < |a| := by rwa [sq_lt_sq] at h
  rcases lt_or_gt_of_ne (show a ≠ 0 by intro h0; subst h0; nlinarith [sq_nonneg t]) with ha | ha
  · have hneg : |-t| < -a := by rw [abs_neg]; rwa [abs_of_neg ha] at habs
    have hmem := jostPoint2D_mem_extendedTube2D (m := 1) (ξ := fun _ => (-t, -a)) fun _ => hneg
    have hpi := rot2DCVec_mem_extendedTube2D (Real.pi : ℂ) hmem
    convert hpi using 1
    funext _; simp [rot2DCVec, rot2DC_pi, jostToMink2D]
  · rw [abs_of_pos ha] at habs
    exact jostPoint2D_mem_extendedTube2D (m := 1) (ξ := fun _ => (t, a)) fun _ => habs

end WightmanKernel2

end

end SymmetryPhysics.QFT2D.Phi42D
