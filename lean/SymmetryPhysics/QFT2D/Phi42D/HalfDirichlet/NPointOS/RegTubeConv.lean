/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Liouville
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.MultivarIdentity
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.SchwingerConv

/-!
# Double-Mollified Tube `regTubeConv` and Exact Commutativity on `ForwardTube2D k`

For `ε₁, ε₂ ∈ (0, 1]`, defines the mollifier-convolved tube function
`regTubeConv hm hlam k hε₁ hε₂ ζ = ∫ x, (∏ i, ρ_{ε₂}(x i)) * regTube_ε₁ (regTubeShift ε₂ x ζ)`
on `ForwardTube2D k`, proves joint `ℂ`-holomorphy on `ForwardTube2D k`, proves its exact Euclidean
Schwinger evaluation on `(ρ_{ε₁} * ρ_{ε₂})`-convolved tuples, and deduces exact commutativity
`regTubeConv hm hlam k hε₁ hε₂ ζ = regTubeConv hm hlam k hε₂ hε₁ ζ` for all `ζ ∈ ForwardTube2D k`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Tube Shift and Margin Preservation -/

/-- Complex difference-variable shift induced by Euclidean mollifier coordinates `x : Fin (k + 1) → ℝ × ℝ`. -/
def regTubeShift {k : ℕ} (ε : ℝ) (x : Fin (k + 1) → ℝ × ℝ) (ζ : Fin k → ℂ × ℂ) : Fin k → ℂ × ℂ :=
  fun j => ((ζ j).1 + ((ε + (x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
            (ζ j).2 + (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ))

lemma tubeToLC_regTubeShift {k : ℕ} (ε : ℝ) (x : Fin (k + 1) → ℝ × ℝ) (ζ : Fin k → ℂ × ℂ) (ι : LCIdx k) :
    tubeToLC (regTubeShift ε x ζ) ι = tubeToLC ζ ι + regShiftLC ε x ι := by
  rcases ι with ⟨j, b⟩
  cases b <;> simp only [tubeToLC, regTubeShift, regShiftLC, Bool.false_eq_true, ↓reduceIte] <;> ring

lemma regTubeShift_mem_forwardTube {k : ℕ} {ε : ℝ} {x : Fin (k + 1) → ℝ × ℝ}
    (hx : ∀ i, |(x i).1| ≤ ε / 2) {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    regTubeShift ε x ζ ∈ ForwardTube2D k := fun j => by
  have h1 : |(x j.succ).1| ≤ ε / 2 := hx j.succ
  have h2 : |(x j.castSucc).1| ≤ ε / 2 := hx j.castSucc
  have hre : (regTubeShift ε x ζ j).1.re = (ζ j).1.re + (ε + (x j.succ).1 - (x j.castSucc).1) := by
    simp [regTubeShift]
  have him : (regTubeShift ε x ζ j).2.im = (ζ j).2.im := by
    simp [regTubeShift]
  change |(regTubeShift ε x ζ j).2.im| < (regTubeShift ε x ζ j).1.re
  rw [hre, him]
  have hnn : 0 ≤ ε + (x j.succ).1 - (x j.castSucc).1 := by
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have hζj : |(ζ j).2.im| < (ζ j).1.re := hζ j
  linarith

lemma regTubeShift_margin_ge {k : ℕ} {ε : ℝ} {x : Fin (k + 1) → ℝ × ℝ}
    (hx : ∀ i, |(x i).1| ≤ ε / 2) (ζ : Fin k → ℂ × ℂ) (j : Fin k) :
    (ζ j).1.re - |(ζ j).2.im| ≤ (regTubeShift ε x ζ j).1.re - |(regTubeShift ε x ζ j).2.im| := by
  have hre : (regTubeShift ε x ζ j).1.re = (ζ j).1.re + (ε + (x j.succ).1 - (x j.castSucc).1) := by
    simp [regTubeShift]
  have him : (regTubeShift ε x ζ j).2.im = (ζ j).2.im := by
    simp [regTubeShift]
  rw [hre, him]
  linarith [(abs_le.mp (hx j.succ)).1, (abs_le.mp (hx j.castSucc)).2]

lemma regTubeShift_continuous {k : ℕ} (ε : ℝ) :
    Continuous (fun p : (Fin (k + 1) → ℝ × ℝ) × (Fin k → ℂ × ℂ) => regTubeShift ε p.1 p.2) :=
  continuous_pi fun j =>
    ((continuous_fst.comp ((continuous_apply j).comp continuous_snd)).add
      (Complex.continuous_ofReal.comp ((continuous_const.add
        (continuous_fst.comp ((continuous_apply j.succ).comp continuous_fst))).sub
        (continuous_fst.comp ((continuous_apply j.castSucc).comp continuous_fst))))).prodMk
    ((continuous_snd.comp ((continuous_apply j).comp continuous_snd)).add
      (Complex.continuous_ofReal.comp ((continuous_snd.comp ((continuous_apply j.succ).comp continuous_fst)).sub
        (continuous_snd.comp ((continuous_apply j.castSucc).comp continuous_fst)))))

lemma regTubeShift_hasFDerivAt {k : ℕ} (ε : ℝ) (x : Fin (k + 1) → ℝ × ℝ) (ζ : Fin k → ℂ × ℂ) :
    HasFDerivAt (fun η : Fin k → ℂ × ℂ => regTubeShift ε x η)
      (ContinuousLinearMap.id ℂ (Fin k → ℂ × ℂ)) ζ := by
  let c : Fin k → ℂ × ℂ := fun j =>
    (((ε + (x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ), (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ))
  have heq : (fun η : Fin k → ℂ × ℂ => regTubeShift ε x η) = fun η => η + c := by
    funext η j; rfl
  rw [heq]
  simpa using (hasFDerivAt_id (𝕜 := ℂ) ζ).add (hasFDerivAt_const c ζ)

/-! ### 2. Double-Mollified Tube `regTubeConv` -/

section RegTubeConvSection

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Double-mollified holomorphic tube function `∫ x, (∏ i, ρ_{ε₂}(x i)) * regTube_ε₁(regTubeShift ε₂ x ζ)`. -/
def regTubeConv (k : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (ζ : Fin k → ℂ × ℂ) : ℂ :=
  ∫ x : Fin (k + 1) → ℝ × ℝ,
    (∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)) *
      regTube hm hlam k ε₁ hε₁ (regTubeShift ε₂ x ζ)

private lemma norm_fderiv_le_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {a : E} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (Metric.ball a R)) (hbd : ∀ w ∈ Metric.ball a R, ‖F w‖ ≤ M)
    {η : E} (hη : η ∈ Metric.closedBall a (R / 2)) :
    ‖fderiv ℂ F η‖ ≤ M / (R / 4) := by
  have hR4 : 0 < R / 4 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hR4.le) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := (((‖v‖⁻¹ : ℝ) : ℂ)) • v
    have hun : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    let g : ℂ → ℂ := fun t => F (η + t • u)
    have hmap : ∀ t ∈ Metric.closedBall (0 : ℂ) (R / 4), η + t • u ∈ Metric.ball a R := fun t ht => by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖η - a‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hη
      have h2 : ‖t‖ ≤ R / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      have heq : η + t • u - a = (η - a) + t • u := by abel
      rw [heq]
      calc ‖(η - a) + t • u‖ ≤ ‖η - a‖ + ‖t • u‖ := norm_add_le _ _
        _ = ‖η - a‖ + ‖t‖ * 1 := by rw [norm_smul, hun]
        _ < R := by linarith
    have hg_diff : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) (R / 4)) := by
      have hcl : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (R / 4)) := fun t ht =>
        ((hF.differentiableAt (Metric.isOpen_ball.mem_nhds (hmap t ht))).comp t
          ((differentiableAt_const η).add (differentiableAt_id.smul_const u))).differentiableWithinAt
      exact ⟨hcl.mono Metric.ball_subset_closedBall,
        by rw [closure_ball (0 : ℂ) hR4.ne']; exact hcl.continuousOn⟩
    have hderiv_bd : ‖deriv g 0‖ ≤ M / (R / 4) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR4 hg_diff
        fun t ht => hbd _ (hmap t (Metric.sphere_subset_closedBall ht))
    have hη_ball : η ∈ Metric.ball a R := by
      simpa using hmap 0 (Metric.mem_closedBall_self hR4.le)
    have hline : HasDerivAt (fun t : ℂ => η + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add η
    have hF_at : HasFDerivAt F (fderiv ℂ F η) (η + (0 : ℂ) • u) := by
      simpa using (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hη_ball)).hasFDerivAt
    have hdg : deriv g 0 = fderiv ℂ F η u := (hF_at.comp_hasDerivAt 0 hline).deriv
    rw [hdg] at hderiv_bd
    have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by
      dsimp only [u]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hvn.ne', Complex.ofReal_one, one_smul]
    conv_lhs => rw [hv_eq]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvn.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hderiv_bd hvn.le

/-- Joint `ℂ`-holomorphy of `regTubeConv` on `ForwardTube2D k`. -/
theorem regTubeConv_differentiableOn (k : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂ : 0 < ε₂) :
    DifferentiableOn ℂ (regTubeConv hm hlam k hε₁ hε₂) (ForwardTube2D k) := fun ζ₀ hζ₀ => by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_forwardTube2D k) ζ₀ hζ₀
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball_sub : Metric.ball ζ₀ r ⊆ ForwardTube2D k := hball
  let K : Set (Fin (k + 1) → ℝ × ℝ) := Set.univ.pi fun _ => tsupport (gevreyScaledBump ε₂ hε₂).fn.toFun
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => (gevreyScaledBump ε₂ hε₂).fn.hasCompactSupport
  have hK_abs : ∀ x ∈ K, ∀ i : Fin (k + 1), |(x i).1| ≤ ε₂ / 2 := fun x hx i => by
    have hsub : tsupport (gevreyScaledBump ε₂ hε₂).fn.toFun ⊆
        Set.Icc (-(ε₂ / 2)) (ε₂ / 2) ×ˢ Set.Icc (-(ε₂ / 2)) (ε₂ / 2) :=
      closure_minimal (fun y hy => ⟨abs_le.mp (gevreyScaledBump_abs_le_half hε₂ hy).1,
        abs_le.mp (gevreyScaledBump_abs_le_half hε₂ hy).2⟩) (isClosed_Icc.prod isClosed_Icc)
    exact abs_le.mpr (hsub (hx i (Set.mem_univ i))).1
  have hmap_ball : ∀ x ∈ K, ∀ η ∈ Metric.ball ζ₀ r, regTubeShift ε₂ x η ∈ ForwardTube2D k :=
    fun x hx η hη => regTubeShift_mem_forwardTube (hK_abs x hx) (hball_sub hη)
  have hmap_cball : ∀ p ∈ K ×ˢ Metric.closedBall ζ₀ (3 * r / 4), regTubeShift ε₂ p.1 p.2 ∈ ForwardTube2D k :=
    fun p hp => hmap_ball p.1 hp.1 p.2 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp.2) (by linarith)))
  have hW_cont : ContinuousOn (fun p : (Fin (k + 1) → ℝ × ℝ) × (Fin k → ℂ × ℂ) =>
      regTube hm hlam k ε₁ hε₁ (regTubeShift ε₂ p.1 p.2)) (K ×ˢ Metric.closedBall ζ₀ (3 * r / 4)) :=
    (regTube_differentiableOn hm hlam k hε₁ hε₁1).continuousOn.comp
      (regTubeShift_continuous ε₂).continuousOn hmap_cball
  obtain ⟨M₀, hM₀⟩ := (hK_comp.prod (isCompact_closedBall ζ₀ (3 * r / 4))).exists_bound_of_continuousOn hW_cont
  let M' : ℝ := max M₀ 0 / ((3 * r / 4) / 4)
  have hdf_bd : ∀ x ∈ K, ∀ η ∈ Metric.ball ζ₀ (3 * r / 8),
      ‖fderiv ℂ (regTube hm hlam k ε₁ hε₁) (regTubeShift ε₂ x η)‖ ≤ M' := fun x hx η hη => by
    let G : (Fin k → ℂ × ℂ) → ℂ := fun w => regTube hm hlam k ε₁ hε₁ (regTubeShift ε₂ x w)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball ζ₀ (3 * r / 4)) := fun w hw =>
      ((regTube_differentiableOn hm hlam k hε₁ hε₁1).differentiableAt
        ((isOpen_forwardTube2D k).mem_nhds (hmap_cball (x, w) ⟨hx, Metric.ball_subset_closedBall hw⟩))).comp w
        (regTubeShift_hasFDerivAt ε₂ x w).differentiableAt |>.differentiableWithinAt
    have hG_fderiv : fderiv ℂ G η = fderiv ℂ (regTube hm hlam k ε₁ hε₁) (regTubeShift ε₂ x η) := by
      have hda := (regTube_differentiableOn hm hlam k hε₁ hε₁1).differentiableAt
        ((isOpen_forwardTube2D k).mem_nhds (hmap_cball (x, η) ⟨hx,
          Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hη).le.trans (by linarith))⟩))
      have hcomp : HasFDerivAt G (fderiv ℂ (regTube hm hlam k ε₁ hε₁) (regTubeShift ε₂ x η)) η := by
        simpa only [G, Function.comp_def, ContinuousLinearMap.comp_id] using
          hda.hasFDerivAt.comp η (regTubeShift_hasFDerivAt ε₂ x η)
      exact hcomp.fderiv
    rw [← hG_fderiv]
    exact norm_fderiv_le_of_ball (by linarith) (le_max_right M₀ 0) hG_diff
      (fun w hw => (hM₀ (x, w) ⟨hx, Metric.ball_subset_closedBall hw⟩).trans (le_max_left _ _))
      (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hη).le.trans (by linarith)))
  let δ' : ℝ := 3 * r / 8
  have hδ' : 0 < δ' := by dsimp only [δ']; linarith
  let F : (Fin k → ℂ × ℂ) → (Fin (k + 1) → ℝ × ℝ) → ℂ := fun η x =>
    (∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)) *
      regTube hm hlam k ε₁ hε₁ (regTubeShift ε₂ x η)
  let F' : (Fin k → ℂ × ℂ) → (Fin (k + 1) → ℝ × ℝ) → (Fin k → ℂ × ℂ) →L[ℂ] ℂ := fun η x =>
    (∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)) •
      fderiv ℂ (regTube hm hlam k ε₁ hε₁) (regTubeShift ε₂ x η)
  let bound : (Fin (k + 1) → ℝ × ℝ) → ℝ := fun x =>
    (∏ i : Fin (k + 1), |(gevreyScaledBump ε₂ hε₂).fn.toFun (x i)|) * M'
  have hbd_int : Integrable bound volume :=
    (Integrable.fintype_prod fun _ : Fin (k + 1) =>
      (gevreyScaledBump ε₂ hε₂).fn.continuous.abs.integrable_of_hasCompactSupport
        ((gevreyScaledBump ε₂ hε₂).fn.hasCompactSupport.comp_left abs_zero)).mul_const M'
  have hF_meas (η : Fin k → ℂ × ℂ) (hη : η ∈ Metric.ball ζ₀ δ') : AEStronglyMeasurable (F η) volume := by
    have hcont_on : ContinuousOn (F η) K :=
      (continuous_finsetProd Finset.univ fun i _ =>
        Complex.continuous_ofReal.comp ((gevreyScaledBump ε₂ hε₂).fn.continuous.comp (continuous_apply i))).continuousOn.mul
      ((regTube_differentiableOn hm hlam k hε₁ hε₁1).continuousOn.comp
        ((regTubeShift_continuous ε₂).comp (continuous_id.prodMk continuous_const)).continuousOn
        fun x hx => hmap_ball x hx η (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hη) (by dsimp only [δ']; linarith))))
    have hind : F η = K.indicator (F η) := funext fun x => by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have : ∃ i, x i ∉ tsupport (gevreyScaledBump ε₂ hε₂).fn.toFun := by
          by_contra hall; push Not at hall; exact hx fun i _ => hall i
        rcases this with ⟨i, hi⟩
        dsimp only [F]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi]), zero_mul]
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hK_comp.isClosed.measurableSet).mpr
      (hcont_on.aestronglyMeasurable hK_comp.isClosed.measurableSet)
  have hF_int0 : Integrable (F ζ₀) volume := by
    have hcont_on : ContinuousOn (F ζ₀) K :=
      (continuous_finsetProd Finset.univ fun i _ =>
        Complex.continuous_ofReal.comp ((gevreyScaledBump ε₂ hε₂).fn.continuous.comp (continuous_apply i))).continuousOn.mul
      ((regTube_differentiableOn hm hlam k hε₁ hε₁1).continuousOn.comp
        ((regTubeShift_continuous ε₂).comp (continuous_id.prodMk continuous_const)).continuousOn
        fun x hx => hmap_ball x hx ζ₀ (Metric.mem_ball_self hr))
    obtain ⟨B0, hB0⟩ := hK_comp.exists_bound_of_continuousOn hcont_on
    have hion : IntegrableOn (F ζ₀) K volume :=
      (integrableOn_const (hs := hK_comp.measure_lt_top.ne) (C := max B0 0)).mono'
        (hcont_on.aestronglyMeasurable hK_comp.isClosed.measurableSet)
        ((ae_restrict_iff' hK_comp.isClosed.measurableSet).mpr (ae_of_all _ fun x hx =>
          (hB0 x hx).trans (le_max_left _ _)))
    refine (hion.integrable_indicator hK_comp.isClosed.measurableSet).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      have : ∃ i, x i ∉ tsupport (gevreyScaledBump ε₂ hε₂).fn.toFun := by
        by_contra hall; push Not at hall; exact hx fun i _ => hall i
      rcases this with ⟨i, hi⟩
      dsimp only [F]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi]), zero_mul]
  have hF'_meas : AEStronglyMeasurable (F' ζ₀) volume := by
    let p1 (j : Fin k) : (Fin k → ℂ × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) j)
    let p2 (j : Fin k) : (Fin k → ℂ × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) j)
    let e1 (j : Fin k) : Fin k → ℂ × ℂ := Pi.single j (1, 0)
    let e2 (j : Fin k) : Fin k → ℂ × ℂ := Pi.single j (0, 1)
    have hdecomp (x : Fin (k + 1) → ℝ × ℝ) :
        F' ζ₀ x = ∑ j : Fin k, ((F' ζ₀ x (e1 j)) • p1 j + (F' ζ₀ x (e2 j)) • p2 j) := by
      ext v
      have hv : v = ∑ j : Fin k, ((v j).1 • e1 j + (v j).2 • e2 j) := by
        funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [e1, e2]
        · intro j _ hj; simp [e1, e2, Pi.single_eq_of_ne hj.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      conv_lhs => rw [hv]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_smul, map_smul]
      change (v j).1 * (F' ζ₀ x) (e1 j) + (v j).2 * (F' ζ₀ x) (e2 j) =
        (F' ζ₀ x) (e1 j) * (v j).1 + (F' ζ₀ x) (e2 j) * (v j).2
      ring
    have hdir_meas (v : Fin k → ℂ × ℂ) : AEStronglyMeasurable (fun x => F' ζ₀ x v) volume := by
      obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / δ')
      let seq (n : ℕ) (x : Fin (k + 1) → ℝ × ℝ) : ℂ :=
        (((n + N + 1 : ℕ) : ℝ) : ℂ) * (F (ζ₀ + ((((n + N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • v) x - F ζ₀ x)
      have hseq_meas (n : ℕ) : AEStronglyMeasurable (seq n) volume := by
        have hstep_mem : ζ₀ + ((((n + N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • v ∈ Metric.ball ζ₀ δ' := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
          have hlt : ‖v‖ / δ' < ((n + N + 1 : ℕ) : ℝ) := by
            have : (N : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by push_cast; linarith
            linarith
          have hmul := (div_lt_iff₀ hδ').mp hlt
          rw [inv_mul_eq_div, div_lt_iff₀ hpos]; linarith
        exact ((hF_meas _ hstep_mem).sub (hF_meas ζ₀ (Metric.mem_ball_self hδ'))).const_mul _
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ K
      · have hda := (regTube_differentiableOn hm hlam k hε₁ hε₁1).differentiableAt
          ((isOpen_forwardTube2D k).mem_nhds (hmap_ball x hx ζ₀ (Metric.mem_ball_self hr)))
        have hhd_x : HasFDerivAt (fun w => F w x) (F' ζ₀ x) ζ₀ := by
          simpa using (hda.hasFDerivAt.comp ζ₀ (regTubeShift_hasFDerivAt ε₂ x ζ₀)).const_mul _
        have hline : HasDerivAt (fun t : ℂ => F (ζ₀ + t • v) x) (F' ζ₀ x v) 0 := by
          have hl : HasDerivAt (fun t : ℂ => ζ₀ + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add ζ₀
          have hhd0 : HasFDerivAt (fun w => F w x) (F' ζ₀ x) (ζ₀ + (0 : ℂ) • v) := by simpa using hhd_x
          exact hhd0.comp_hasDerivAt 0 hl
        have htend := (hasDerivAt_iff_tendsto_slope.mp hline).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)))
            (Eventually.of_forall fun n => by
              change (((1 : ℝ) / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ) ≠ 0
              rw [Complex.ofReal_ne_zero]; positivity))
        refine htend.congr fun n => ?_
        dsimp only [Function.comp_apply, slope, seq, vsub_eq_sub, smul_eq_mul]
        rw [zero_smul, add_zero, sub_zero]
        have heq_n : (1 : ℝ) / (((n + N : ℕ) : ℝ) + 1) = (((n + N + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; rw [one_div]
        have hinv : (((((n + N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))⁻¹ = (((n + N + 1 : ℕ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, inv_inv]
        rw [heq_n, hinv]
      · have : ∃ i, x i ∉ tsupport (gevreyScaledBump ε₂ hε₂).fn.toFun := by
          by_contra hall; push Not at hall; exact hx fun i _ => hall i
        rcases this with ⟨i, hi⟩
        have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x j) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
        have hseq0 : (fun n => seq n x) = fun _ => (0 : ℂ) := funext fun n => by simp [seq, F, h0c]
        have hlim0 : F' ζ₀ x v = 0 := by simp [F', h0c]
        rw [hseq0, hlim0]; exact tendsto_const_nhds
    have hfeq : F' ζ₀ = fun x => ∑ j : Fin k, ((F' ζ₀ x (e1 j)) • p1 j + (F' ζ₀ x (e2 j)) • p2 j) :=
      funext hdecomp
    rw [hfeq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
      ((hdir_meas (e1 j)).smul_const (p1 j)).add ((hdir_meas (e2 j)).smul_const (p2 j))
  have hhd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := F) (F' := F')
    (s := Metric.ball ζ₀ δ') (hs := Metric.ball_mem_nhds ζ₀ hδ')
    (Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ hδ') hF_meas)
    hF_int0 hF'_meas
    (ae_of_all _ fun x η hη => by
      by_cases hx : x ∈ K
      · rw [norm_smul, norm_prod]
        have hpn : (∏ i : Fin (k + 1), ‖((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)‖) =
            ∏ i : Fin (k + 1), |(gevreyScaledBump ε₂ hε₂).fn.toFun (x i)| :=
          Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
        rw [hpn]
        exact mul_le_mul_of_nonneg_left (hdf_bd x hx η hη) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      · have : ∃ i, x i ∉ tsupport (gevreyScaledBump ε₂ hε₂).fn.toFun := by
          by_contra hall; push Not at hall; exact hx fun i _ => hall i
        rcases this with ⟨i, hi⟩
        have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x j) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
        have h0r : (∏ j : Fin (k + 1), |(gevreyScaledBump ε₂ hε₂).fn.toFun (x j)|) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
        simp [F', bound, h0c, h0r])
    hbd_int
    (ae_of_all _ fun x η hη => by
      by_cases hx : x ∈ K
      · have hW_da : DifferentiableAt ℂ (regTube hm hlam k ε₁ hε₁) (regTubeShift ε₂ x η) :=
          (regTube_differentiableOn hm hlam k hε₁ hε₁1).differentiableAt
            ((isOpen_forwardTube2D k).mem_nhds
              (hmap_ball x hx η (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hη) (by dsimp only [δ']; linarith)))))
        have hcomp : HasFDerivAt (fun w => regTube hm hlam k ε₁ hε₁ (regTubeShift ε₂ x w))
            (fderiv ℂ (regTube hm hlam k ε₁ hε₁) (regTubeShift ε₂ x η)) η := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
            hW_da.hasFDerivAt.comp η (regTubeShift_hasFDerivAt ε₂ x η)
        exact hcomp.const_mul _
      · have : ∃ i, x i ∉ tsupport (gevreyScaledBump ε₂ hε₂).fn.toFun := by
          by_contra hall; push Not at hall; exact hx fun i _ => hall i
        rcases this with ⟨i, hi⟩
        have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x j) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
        have hF0 : (fun w => F w x) = fun _ => (0 : ℂ) := funext fun w => by simp [F, h0c]
        have hF'0 : F' η x = 0 := by ext w; simp [F', h0c]
        rw [hF0, hF'0]; exact hasFDerivAt_const (0 : ℂ) η)
  exact hhd.differentiableAt.differentiableWithinAt

/-- Exact Euclidean Schwinger evaluation of `regTubeConv` on `(ρ_{ε₁} * ρ_{ε₂})`-convolved tuples. -/
theorem regTubeConv_euclid (k : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂ : 0 < ε₂) (τ : Fin k → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin k → ℝ) :
    regTubeConv hm hlam k hε₁ hε₂ (fun j => ((τ j : ℂ), (y j : ℂ))) =
      (phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i : Fin (k + 1) =>
        ((gevreyScaledBump ε₁ hε₁).fn.conv (gevreyScaledBump ε₂ hε₂).fn).translate
          ((i.1 : ℝ) * (ε₁ + ε₂) + ∑ j : Fin k, (if j.1 < i.1 then τ j else 0),
            ∑ j : Fin k, (if j.1 < i.1 then y j else 0))) : ℂ) := by
  let a (i : Fin (k + 1)) : ℝ × ℝ :=
    ((i.1 : ℝ) * (ε₁ + ε₂) + ∑ j : Fin k, (if j.1 < i.1 then τ j else 0),
     ∑ j : Fin k, (if j.1 < i.1 then y j else 0))
  have hconv := phi4R2HDSchwinger_conv_eq_integral hm hlam
    (fun i : Fin (k + 1) => (gevreyScaledBump ε₁ hε₁).fn.translate (a i))
    (fun _ : Fin (k + 1) => (gevreyScaledBump ε₂ hε₂).fn)
  have htr_conv : (fun i : Fin (k + 1) =>
      ((gevreyScaledBump ε₁ hε₁).fn.translate (a i)).conv (gevreyScaledBump ε₂ hε₂).fn) =
      fun i : Fin (k + 1) => ((gevreyScaledBump ε₁ hε₁).fn.conv (gevreyScaledBump ε₂ hε₂).fn).translate (a i) :=
    funext fun i => TestFnR2.conv_translate_left _ _ (a i)
  rw [htr_conv] at hconv
  rw [← hconv]
  have hcast : ((∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (gevreyScaledBump ε₂ hε₂).fn.toFun (x i)) *
        phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => ((gevreyScaledBump ε₁ hε₁).fn.translate (a i)).translate (x i)) : ℝ) : ℂ) =
      ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)) *
        (phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => ((gevreyScaledBump ε₁ hε₁).fn.translate (a i)).translate (x i)) : ℂ) := by
    change Complex.ofRealCLM (∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (gevreyScaledBump ε₂ hε₂).fn.toFun (x i)) *
        phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => ((gevreyScaledBump ε₁ hε₁).fn.translate (a i)).translate (x i))) = _
    rw [← Complex.ofRealCLM.integral_comp_comm]
    · exact integral_congr_ae (ae_of_all _ fun x => by simp [Complex.ofRealCLM_apply])
    · exact ((continuous_finsetProd Finset.univ fun i _ =>
          (gevreyScaledBump ε₂ hε₂).fn.continuous.comp (continuous_apply i)).mul
        (phi4R2HDSchwinger_translate_continuous hm hlam fun i => (gevreyScaledBump ε₁ hε₁).fn.translate (a i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_univ_pi fun _ => (gevreyScaledBump ε₂ hε₂).fn.hasCompactSupport)
          fun x hx i _ => subset_tsupport _ fun h0 => hx (by
            change (∏ j : Fin (k + 1), (gevreyScaledBump ε₂ hε₂).fn.toFun (x j)) * _ = 0
            rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]))
  rw [hcast]
  unfold regTubeConv
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump ε₂ hε₂).fn.toFun (x i) ≠ 0
  · let τ' (j : Fin k) : ℝ := τ j + (ε₂ + (x j.succ).1 - (x j.castSucc).1)
    let y' (j : Fin k) : ℝ := y j + ((x j.succ).2 - (x j.castSucc).2)
    have hτ' (j : Fin k) : 0 < τ' j := by
      have h1 := (abs_le.mp (gevreyScaledBump_abs_le_half hε₂ (hx j.succ)).1).1
      have h2 := (abs_le.mp (gevreyScaledBump_abs_le_half hε₂ (hx j.castSucc)).1).2
      dsimp only [τ']; linarith [hτ j]
    have harg : regTubeShift ε₂ x (fun j => ((τ j : ℂ), (y j : ℂ))) = fun j => ((τ' j : ℂ), (y' j : ℂ)) := by
      funext j; simp only [regTubeShift, τ', y']; apply Prod.ext <;> push_cast <;> ring
    dsimp only
    rw [harg, regTube_euclid hm hlam k hε₁ hε₁1 τ' hτ' y']
    refine congr_arg (fun r : ℝ => (∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)) * (r : ℂ)) ?_
    have htele1 (i : Fin (k + 1)) :
        (∑ j : Fin k, if j.1 < i.1 then (ε₂ + (x j.succ).1 - (x j.castSucc).1) else 0) =
          (i.1 : ℝ) * ε₂ + (x i).1 - (x 0).1 := by
      rcases i with ⟨n, hn⟩
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : n < k := by omega
        have hstep : (∑ j : Fin k, if j.1 < n + 1 then (ε₂ + (x j.succ).1 - (x j.castSucc).1) else 0) =
            (∑ j : Fin k, if j.1 < n then (ε₂ + (x j.succ).1 - (x j.castSucc).1) else 0) +
              (ε₂ + (x ⟨n + 1, hn⟩).1 - (x ⟨n, by omega⟩).1) := by
          let j₀ : Fin k := ⟨n, hlt⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have h1 : (if j₀.1 < n + 1 then (ε₂ + (x j₀.succ).1 - (x j₀.castSucc).1) else 0) =
              ε₂ + (x ⟨n + 1, hn⟩).1 - (x ⟨n, by omega⟩).1 := by simp [j₀]
          have h2 : (if j₀.1 < n then (ε₂ + (x j₀.succ).1 - (x j₀.castSucc).1) else 0) = 0 := by simp [j₀]
          rw [h1, h2, zero_add, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j.1 ≠ n := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hiff : (j.1 < n + 1) ↔ (j.1 < n) := by omega
          simp [hiff]
        rw [hstep, ih (by omega)]; push_cast; ring
    have htele2 (i : Fin (k + 1)) :
        (∑ j : Fin k, if j.1 < i.1 then ((x j.succ).2 - (x j.castSucc).2) else 0) =
          (x i).2 - (x 0).2 := by
      rcases i with ⟨n, hn⟩
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : n < k := by omega
        have hstep : (∑ j : Fin k, if j.1 < n + 1 then ((x j.succ).2 - (x j.castSucc).2) else 0) =
            (∑ j : Fin k, if j.1 < n then ((x j.succ).2 - (x j.castSucc).2) else 0) +
              ((x ⟨n + 1, hn⟩).2 - (x ⟨n, by omega⟩).2) := by
          let j₀ : Fin k := ⟨n, hlt⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have h1 : (if j₀.1 < n + 1 then ((x j₀.succ).2 - (x j₀.castSucc).2) else 0) =
              (x ⟨n + 1, hn⟩).2 - (x ⟨n, by omega⟩).2 := by simp [j₀]
          have h2 : (if j₀.1 < n then ((x j₀.succ).2 - (x j₀.castSucc).2) else 0) = 0 := by simp [j₀]
          rw [h1, h2, zero_add, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j.1 ≠ n := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hiff : (j.1 < n + 1) ↔ (j.1 < n) := by omega
          simp [hiff]
        rw [hstep, ih (by omega)]; ring
    have hsh := phi4R2HDSchwinger_translate hm hlam (-(x 0)) (k + 1)
      (fun i : Fin (k + 1) => ((gevreyScaledBump ε₁ hε₁).fn.translate (a i)).translate (x i))
    rw [← hsh]
    refine congr_arg (phi4R2HDSchwinger m hm lam hlam (k + 1)) (funext fun i => ?_)
    ext z
    simp only [TestFnR2.translate_toFun, Prod.fst_neg, Prod.snd_neg, a, τ', y']
    have hs1 : (∑ j : Fin k, if j.1 < i.1 then τ j + (ε₂ + (x j.succ).1 - (x j.castSucc).1) else 0) =
        (∑ j : Fin k, if j.1 < i.1 then τ j else 0) + ((i.1 : ℝ) * ε₂ + (x i).1 - (x 0).1) := by
      rw [← htele1 i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hs2 : (∑ j : Fin k, if j.1 < i.1 then y j + ((x j.succ).2 - (x j.castSucc).2) else 0) =
        (∑ j : Fin k, if j.1 < i.1 then y j else 0) + ((x i).2 - (x 0).2) := by
      rw [← htele2 i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hs1, hs2]; congr 1; ext <;> ring
  · push Not at hx; rcases hx with ⟨i, hi⟩
    have h0 : (∏ j : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x j) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [h0]

/-- **Euclidean Uniqueness Principle on `ForwardTube2D k`:** two holomorphic functions on
`ForwardTube2D k` that agree on all real Euclidean configurations `(τ, y)` with `τ > 0`
agree identically on all of `ForwardTube2D k`. -/
theorem forwardTube_eqOn_of_euclid {k : ℕ} {F G : (Fin k → ℂ × ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (ForwardTube2D k))
    (hG : DifferentiableOn ℂ G (ForwardTube2D k))
    (heq : ∀ (τ : Fin k → ℝ), (∀ j, 0 < τ j) → ∀ (y : Fin k → ℝ),
      F (fun j => ((τ j : ℂ), (y j : ℂ))) = G (fun j => ((τ j : ℂ), (y j : ℂ))))
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    F ζ = G ζ := by
  have hF' : DifferentiableOn ℂ (fun w : LCIdx k → ℂ => F (lcToTube w)) (RightPolytube (LCIdx k)) := fun w hw =>
    (hF.differentiableAt ((isOpen_forwardTube2D k).mem_nhds (lcToTube_mem_forwardTube hw))).comp w
      (differentiable_lcToTube k w) |>.differentiableWithinAt
  have hG' : DifferentiableOn ℂ (fun w : LCIdx k → ℂ => G (lcToTube w)) (RightPolytube (LCIdx k)) := fun w hw =>
    (hG.differentiableAt ((isOpen_forwardTube2D k).mem_nhds (lcToTube_mem_forwardTube hw))).comp w
      (differentiable_lcToTube k w) |>.differentiableWithinAt
  have hconv_rp : Convex ℝ (RightPolytube (LCIdx k)) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ι => by
    change 0 < ((a • w₁ + b • w₂) ι).re
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hw₂ ι
    · have h1 : 0 < a * (w₁ ι).re := mul_pos ha' (hw₁ ι)
      have h2 : 0 ≤ b * (w₂ ι).re := mul_nonneg hb (hw₂ ι).le
      linarith
  have hres := lc_eqOn_of_realBox isOpen_rightPolytube hconv_rp hF' hG'
    (τ₀ := fun _ => (1 : ℝ)) (y₀ := fun _ => (0 : ℝ)) (δ := (1 / 2 : ℝ)) (by norm_num)
    (fun ι => by
      rcases ι with ⟨j, b⟩
      cases b <;> simp [tubeToLC])
    (fun τ y hty => by
      have hτ : ∀ j, 0 < τ j := fun j => by linarith [(abs_lt.mp (hty j).1).1]
      simpa only [lcToTube_tubeToLC] using heq τ hτ y)
    (tubeToLC_mem_rightPolytube hζ)
  simpa only [lcToTube_tubeToLC] using hres

/-- **Exact Mollifier Commutativity on ALL of `ForwardTube2D k`:**
`regTubeConv hm hlam k hε₁ hε₂ ζ = regTubeConv hm hlam k hε₂ hε₁ ζ` for all `ε₁, ε₂ ∈ (0, 1]`
and all `ζ ∈ ForwardTube2D k`. -/
theorem regTubeConv_comm (k : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1) {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    regTubeConv hm hlam k hε₁ hε₂ ζ = regTubeConv hm hlam k hε₂ hε₁ ζ :=
  forwardTube_eqOn_of_euclid
    (regTubeConv_differentiableOn hm hlam k hε₁ hε₁1 hε₂)
    (regTubeConv_differentiableOn hm hlam k hε₂ hε₂1 hε₁)
    (fun τ hτ y => by
      rw [regTubeConv_euclid hm hlam k hε₁ hε₁1 hε₂ τ hτ y,
        regTubeConv_euclid hm hlam k hε₂ hε₂1 hε₁ τ hτ y]
      congr 2; funext i
      rw [TestFnR2.conv_comm, add_comm ε₁ ε₂])
    hζ

end RegTubeConvSection

end

end SymmetryPhysics.QFT2D.Phi42D
