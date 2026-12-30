/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidTimeDiff4D

/-!
# Regularized Momentum Matching for Compactly-Supported `euclidLaplaceFT`

Proves `regMomDist4D_eval_euclidLaplaceFT`: for compactly-supported `H : SchwartzConfig m`
supported in `{ξ | (∀ j, δ ≤ ξ j 0) ∧ ‖ξ‖ ≤ R}` (`δ > 0`) and all `0 < ε ≤ 1`,
`regMomDist4D E m hε hε1 (euclidLaplaceFT m H ...)` equals
`∫ ξ, H ξ * regTube4D E m ε hε (fun j => (ξ j 0 : ℂ)) (fun j a => ξ j a.succ)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical Matrix

noncomputable section

private lemma continuous_mul_regTube4D_of_compact (E : OS1975SchwingerSystem4D) {m : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (H : SchwartzConfig m) {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ ξ, H ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      H (joinTimeSpace4D m q.1 q.2) * regTube4D E m ε hε (fun j => (q.1 j : ℂ)) q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, y₀⟩
  by_cases hq : ∀ j : Fin m, δ / 2 < τ₀ j
  · have hmem : (fun j : Fin m => (τ₀ j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by
      simp only [Complex.ofReal_re]; linarith [hq j]
    let f_map : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) → (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) :=
      fun q => (fun j => (q.1 j : ℂ), q.2)
    have hf_cont : Continuous f_map :=
      (continuous_pi fun j => Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).prodMk continuous_snd
    have hjoint : ContinuousAt (fun p : (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) => regTube4D E m ε hε p.1 p.2)
        (f_map (τ₀, y₀)) :=
      (regTube4D_continuousOn_joint E m hε hε1).continuousAt
        ((isOpen_rightPolytube.prod isOpen_univ).mem_nhds ⟨hmem, trivial⟩)
    have htube_ca : ContinuousAt (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
        regTube4D E m ε hε (f_map q).1 (f_map q).2) (τ₀, y₀) :=
      ContinuousAt.comp (g := fun p : (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) => regTube4D E m ε hε p.1 p.2)
        hjoint hf_cont.continuousAt
    exact (H.continuous.comp (splitTimeSpace4D m).symm.continuous).continuousAt.mul htube_ca
  · push Not at hq; obtain ⟨j₀, hj₀⟩ := hq
    have hopen0 : IsOpen {p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) | p.1 j₀ < δ} :=
      isOpen_lt ((continuous_apply j₀).comp continuous_fst) continuous_const
    have hev : (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
        H (joinTimeSpace4D m p.1 p.2) * regTube4D E m ε hε (fun j => (p.1 j : ℂ)) p.2) =ᶠ[𝓝 (τ₀, y₀)]
        fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen0.mem_nhds (by show τ₀ j₀ < δ; linarith)) fun p hp => by
        rw [Set.mem_ofPred_eq] at hp; dsimp only
        have hH0 : H (joinTimeSpace4D m p.1 p.2) = 0 := by
          by_contra hne; have := hsupp _ hne j₀; rw [joinTimeSpace4D_apply_zero] at this; linarith
        rw [hH0, zero_mul]
    exact continuousAt_const.congr hev.symm

private lemma integrable_mul_regTube4D_of_compact (E : OS1975SchwingerSystem4D) {m : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (H : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ)
    (hR : ∀ ξ, H ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, H ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      H (joinTimeSpace4D m q.1 q.2) * regTube4D E m ε hε (fun j => (q.1 j : ℂ)) q.2)
      (volume.prod volume) := by
  have hcont := continuous_mul_regTube4D_of_compact E hε hε1 H hδ hsupp
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Fin m → ℝ) R).prod
    (isCompact_closedBall (0 : Fin m → Fin 3 → ℝ) R)).exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max B 0
  have hM_nn : 0 ≤ M := le_max_right B 0
  have hdom : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      Set.indicator (Metric.closedBall (0 : Fin m → ℝ) R) (fun _ => M) q.1 *
        Set.indicator (Metric.closedBall (0 : Fin m → Fin 3 → ℝ) R) (fun _ => (1 : ℝ)) q.2)
      (volume.prod volume) :=
    ((integrableOn_const (hs := (isCompact_closedBall (0 : Fin m → ℝ) R).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall).mul_prod
      ((integrableOn_const (hs := (isCompact_closedBall (0 : Fin m → Fin 3 → ℝ) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨τ, y⟩ => ?_)
  dsimp only
  by_cases hH0 : H (joinTimeSpace4D m τ y) = 0
  · simp only [hH0, zero_mul, norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => hM_nn) _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · have hR_xy := hR _ hH0
    have hτ_mem : τ ∈ Metric.closedBall (0 : Fin m → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_).trans hR_xy
      rw [← joinTimeSpace4D_apply_zero τ y j]
      exact (norm_le_pi_norm (joinTimeSpace4D m τ y j) 0).trans (norm_le_pi_norm (joinTimeSpace4D m τ y) j)
    have hy_mem : y ∈ Metric.closedBall (0 : Fin m → Fin 3 → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_).trans hR_xy
      rw [← joinTimeSpace4D_apply_succ τ y j a]
      exact (norm_le_pi_norm (joinTimeSpace4D m τ y j) a.succ).trans (norm_le_pi_norm (joinTimeSpace4D m τ y) j)
    rw [Set.indicator_of_mem hτ_mem, Set.indicator_of_mem hy_mem, mul_one]
    exact (hB (τ, y) ⟨hτ_mem, hy_mem⟩).trans (le_max_left B 0)

/-- **Exact Regularized Momentum Matching for Compactly-Supported `euclidLaplaceFT`:**
for `0 < ε ≤ 1`, `regMomDist4D E m hε hε1 (euclidLaplaceFT m H ...)` equals
`∫ ξ, H ξ * regTube4D E m ε hε (fun j => (ξ j 0 : ℂ)) (fun j a => ξ j a.succ)`. -/
theorem regMomDist4D_eval_euclidLaplaceFT (E : OS1975SchwingerSystem4D) {m : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (H : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
    (hR : ∀ ξ, H ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, H ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    regMomDist4D E m hε hε1 (euclidLaplaceFT m H hδ hR0 hR hsupp) =
      ∫ ξ : Fin m → Momentum, H ξ *
        regTube4D E m ε hε (fun j => (ξ j 0 : ℂ)) (fun j a => ξ j a.succ) := by
  let P := regTubeP E m
  have htgP : Function.HasTemperateGrowth (fun ξ : Fin m → Momentum => ∏ j : Fin m, (1 + (ξ j 0 : ℂ)) ^ (P + 2)) := by
    have hfun : (fun ξ : Fin m → Momentum => ∏ j : Fin m, (1 + (ξ j 0 : ℂ)) ^ (P + 2)) =
        fun ξ => ((List.finRange m).map fun j => (1 + (ξ j 0 : ℂ)) ^ (P + 2)).prod :=
      funext fun ξ => (list_finRange_prod_eq _).symm
    rw [hfun]; exact hasTemperateGrowth_list_timePow m P (List.finRange m)
  let HP : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (fun ξ => ∏ j : Fin m, (1 + (ξ j 0 : ℂ)) ^ (P + 2)) H
  have hHPR : ∀ ξ, HP ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne =>
    hR ξ fun h0 => hne (by dsimp only [HP]; rw [SchwartzMap.smulLeftCLM_apply_apply htgP, smul_eq_mul, h0, mul_zero])
  obtain ⟨M_ft, hM_ft_nn, hFT_decay⟩ := spatialFT4DCLE_sliceSpace4D_decay HP
  have hspInv (E_vec : Fin m → ℝ) (hE : ∀ j : Fin m, 0 ≤ E_vec j) (y : Fin m → Fin 3 → ℝ) :
      spatialInvFT4D m (timeDiffOp4D m P (euclidLaplaceFT m H hδ hR0 hR hsupp)) E_vec y =
        ∫ τ : Fin m → ℝ, HP (joinTimeSpace4D m τ y) * Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (E_vec j : ℂ)) := by
    unfold spatialInvFT4D
    have heq_p (p_sp : Fin m → Fin 3 → ℝ) :
        timeDiffOp4D m P (euclidLaplaceFT m H hδ hR0 hR hsupp) (joinTimeSpace4D m E_vec p_sp) =
          ∫ τ : Fin m → ℝ, Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (E_vec j : ℂ)) *
            spatialFT4DCLE m (sliceSpace4D HP τ) p_sp := by
      rw [timeDiffOp4D_euclidLaplaceFT_on_open P H hδ hR0 hR hsupp _ fun j => by
        rw [joinTimeSpace4D_apply_zero]; linarith [hE j]]
      have hmp := (measurePreserving_splitTimeSpace4D m).symm (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv
      rw [← hmp.integral_comp']
      have hint_joint : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
          (∏ j : Fin m, (1 + ((splitTimeSpace4D m).symm q j 0 : ℂ)) ^ (P + 2)) *
            H ((splitTimeSpace4D m).symm q) *
            Complex.exp (euclidPhase m ((splitTimeSpace4D m).symm q) (joinTimeSpace4D m E_vec p_sp)))
          (volume.prod volume) := by
        change Integrable ((fun ξ => (∏ j : Fin m, (1 + (ξ j 0 : ℂ)) ^ (P + 2)) * H ξ *
          Complex.exp (euclidPhase m ξ (joinTimeSpace4D m E_vec p_sp))) ∘ (splitTimeSpace4D m).symm) _
        refine (hmp.integrable_comp_emb (splitTimeSpace4D m).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr ?_
        have hcont : Continuous (fun ξ : Fin m → Momentum =>
            (∏ j : Fin m, (1 + (ξ j 0 : ℂ)) ^ (P + 2)) * H ξ *
              Complex.exp (euclidPhase m ξ (joinTimeSpace4D m E_vec p_sp))) :=
          ((continuous_finsetProd _ fun j _ => (continuous_const.add (Complex.continuous_ofReal.comp
            ((continuous_apply 0).comp (continuous_apply j)))).pow (P + 2)).mul H.continuous).mul
            (Complex.continuous_exp.comp (continuous_euclidPhase_fixed _))
        exact hcont.integrable_of_hasCompactSupport ((hasCompactSupport_of_norm_le hR).mono fun ξ hξ h0 => hξ (by simp [h0]))
      change (∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
          (∏ j : Fin m, (1 + ((splitTimeSpace4D m).symm q j 0 : ℂ)) ^ (P + 2)) *
            H ((splitTimeSpace4D m).symm q) *
            Complex.exp (euclidPhase m ((splitTimeSpace4D m).symm q) (joinTimeSpace4D m E_vec p_sp))
          ∂(volume.prod volume)) = _
      rw [MeasureTheory.integral_prod _ hint_joint]
      refine integral_congr_ae (ae_of_all _ fun τ => ?_)
      dsimp only; rw [spatialFT4DCLE_apply, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y' => ?_)
      dsimp only; rw [sliceSpace4D_apply]; dsimp only [HP]
      rw [SchwartzMap.smulLeftCLM_apply_apply htgP, smul_eq_mul,
        euclidPhase_apply, sub_eq_add_neg, Complex.exp_add]
      have harg : (-(I * ∑ j : Fin m, ∑ a : Fin 3, ((joinTimeSpace4D m τ y' j a.succ : ℝ) : ℂ) *
          (joinTimeSpace4D m E_vec p_sp j a.succ : ℂ))) =
          -I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y' j a : ℝ) : ℂ) := by
        simp only [joinTimeSpace4D_apply_succ, Complex.ofReal_mul]
        rw [neg_mul]; congr 2; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
      simp only [joinTimeSpace4D_apply_zero, harg]; ring
    simp_rw [heq_p, ← integral_mul_const]
    have hcont_ft : Continuous (fun q : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
        Complex.exp (-∑ j : Fin m, (q.2 j : ℂ) * (E_vec j : ℂ)) *
          spatialFT4DCLE m (sliceSpace4D HP q.2) q.1 *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((q.1 j a * y j a : ℝ) : ℂ))) := by
      have hft_joint : Continuous (fun q : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
          spatialFT4DCLE m (sliceSpace4D HP q.2) q.1) := by
        have hrew : (fun q : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) => spatialFT4DCLE m (sliceSpace4D HP q.2) q.1) =
            fun q => ∫ y' : Fin m → Fin 3 → ℝ, HP (joinTimeSpace4D m q.2 y') *
              Complex.exp (-I * ∑ j : Fin m, ∑ a : Fin 3, ((q.1 j a * y' j a : ℝ) : ℂ)) :=
          funext fun q => by
            rw [spatialFT4DCLE_apply]; refine integral_congr_ae (ae_of_all _ fun _ => rfl)
        rw [hrew]
        refine MeasureTheory.continuous_of_dominated (bound := fun y' : Fin m → Fin 3 → ℝ =>
            Set.indicator (Metric.closedBall (0 : Fin m → Fin 3 → ℝ) R) (fun _ => SchwartzMap.seminorm ℂ 0 0 HP) y') ?_ ?_ ?_ ?_
        · intro q; exact ((HP.continuous.comp ((splitTimeSpace4D m).symm.continuous.comp
            (continuous_const.prodMk continuous_id))).mul (by fun_prop)).aestronglyMeasurable
        · intro q; refine ae_of_all _ fun y' => ?_
          by_cases hy' : y' ∈ Metric.closedBall (0 : Fin m → Fin 3 → ℝ) R
          · rw [Set.indicator_of_mem hy', norm_mul, Complex.norm_exp]
            have hre : (-I * ∑ j : Fin m, ∑ a : Fin 3, ((q.1 j a * y' j a : ℝ) : ℂ)).re = 0 := by
              rw [neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.im_sum]; simp [Finset.sum_eq_zero]
            rw [hre, Real.exp_zero, mul_one]
            simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 HP (joinTimeSpace4D m q.2 y')
          · rw [Set.indicator_of_notMem hy']
            have h0 : HP (joinTimeSpace4D m q.2 y') = 0 := by
              by_contra hne
              have hy_le : ‖y'‖ ≤ ‖joinTimeSpace4D m q.2 y'‖ :=
                (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
                  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
                    (norm_le_pi_norm (joinTimeSpace4D m q.2 y' j) a.succ).trans (norm_le_pi_norm (joinTimeSpace4D m q.2 y') j)
              exact hy' (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_le.trans (hHPR _ hne))
            simp [h0]
        · exact (integrableOn_const (hs := (isCompact_closedBall (0 : Fin m → Fin 3 → ℝ) R).measure_lt_top.ne)).integrable_indicator
            measurableSet_closedBall
        · refine ae_of_all _ fun y' => ?_
          exact (HP.continuous.comp ((splitTimeSpace4D m).symm.continuous.comp (continuous_snd.prodMk continuous_const))).mul
            (by fun_prop)
      exact ((by fun_prop : Continuous fun q : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
        Complex.exp (-∑ j : Fin m, (q.2 j : ℂ) * (E_vec j : ℂ))).mul hft_joint).mul (by fun_prop)
    have hint_fub : Integrable (fun q : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
        Complex.exp (-∑ j : Fin m, (q.2 j : ℂ) * (E_vec j : ℂ)) *
          spatialFT4DCLE m (sliceSpace4D HP q.2) q.1 *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((q.1 j a * y j a : ℝ) : ℂ)))
        (volume.prod volume) := by
      have hdom : Integrable (fun q : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
          (M_ft * (1 + ‖q.1‖)⁻¹ ^ (6 * m)) *
            Set.indicator (Metric.closedBall (0 : Fin m → ℝ) R) (fun _ => (1 : ℝ)) q.2) (volume.prod volume) :=
        ((integrable_inv_one_add_norm_pow_six_mul m).const_mul M_ft).mul_prod
          ((integrableOn_const (hs := (isCompact_closedBall (0 : Fin m → ℝ) R).measure_lt_top.ne)).integrable_indicator
            measurableSet_closedBall)
      refine hdom.mono' hcont_ft.aestronglyMeasurable (ae_of_all _ fun ⟨p_sp, τ⟩ => ?_)
      dsimp only
      by_cases hτ : τ ∈ Metric.closedBall (0 : Fin m → ℝ) R
      · rw [Set.indicator_of_mem hτ, mul_one, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
        have hre2 : (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)).re = 0 := by
          rw [Complex.I_mul_re, Complex.im_sum]; simp [Finset.sum_eq_zero]
        rw [hre2, Real.exp_zero, mul_one]
        by_cases hslice0 : sliceSpace4D HP τ = 0
        · rw [hslice0, map_zero]; simp; positivity
        · have hτ_pos : ∀ j : Fin m, 0 ≤ τ j := by
            have hex : ∃ y₀, HP (joinTimeSpace4D m τ y₀) ≠ 0 := by
              by_contra hall; push Not at hall; exact hslice0 (by ext y₀; exact hall y₀)
            obtain ⟨y₀, hy₀⟩ := hex
            have hH0 : H (joinTimeSpace4D m τ y₀) ≠ 0 := fun h0 => hy₀ (by
              dsimp only [HP]; rw [SchwartzMap.smulLeftCLM_apply_apply htgP, smul_eq_mul, h0, mul_zero])
            intro j; exact le_trans hδ.le (hsupp _ hH0 j)
          have hre1 : (-∑ j : Fin m, (τ j : ℂ) * (E_vec j : ℂ)).re ≤ 0 := by
            rw [Complex.neg_re, Complex.re_sum, neg_nonpos]
            exact Finset.sum_nonneg fun j _ => by simpa [Complex.mul_re] using mul_nonneg (hτ_pos j) (hE j)
          exact (mul_le_mul (Real.exp_le_one_iff.mpr hre1) (hFT_decay τ p_sp) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [Set.indicator_of_notMem hτ, mul_zero]
        have hslice0 : sliceSpace4D HP τ = 0 := by
          ext y₀; by_contra hne
          change HP (joinTimeSpace4D m τ y₀) ≠ 0 at hne
          have hτ_le : ‖τ‖ ≤ ‖joinTimeSpace4D m τ y₀‖ :=
            (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
              (norm_le_pi_norm (joinTimeSpace4D m τ y₀ j) 0).trans (norm_le_pi_norm (joinTimeSpace4D m τ y₀) j)
          exact hτ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hτ_le.trans (hHPR _ hne))
        rw [hslice0, map_zero]; simp
    rw [MeasureTheory.integral_integral_swap hint_fub, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only
    have hmul : (∫ p_sp : Fin m → Fin 3 → ℝ,
        Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (E_vec j : ℂ)) *
          spatialFT4DCLE m (sliceSpace4D HP τ) p_sp *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) =
        Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (E_vec j : ℂ)) *
          ∫ p_sp : Fin m → Fin 3 → ℝ,
            spatialFT4DCLE m (sliceSpace4D HP τ) p_sp *
              Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun _ => by ring)
    rw [hmul, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ : ℂ), mul_assoc,
      spatialFT4DCLE_inversion (sliceSpace4D HP τ) y, mul_comm, sliceSpace4D_apply]
  rw [regMomDist4D_apply, MeasureTheory.integral_prod_symm _ (integrable_regMomDist4D_integrand_pub E m hε hε1 _)]
  have hmp := (measurePreserving_splitTimeSpace4D m).symm (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv
  rw [← hmp.integral_comp']
  have hint_rhs := integrable_mul_regTube4D_of_compact E hε hε1 H hδ hR hsupp
  change _ = ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      H (joinTimeSpace4D m q.1 q.2) * regTube4D E m ε hε (fun j => (q.1 j : ℂ)) q.2 ∂(volume.prod volume)
  rw [MeasureTheory.integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have heq_E : (∫ E_vec : Fin m → ℝ,
      regDensity4D E m ε hε E_vec y *
        spatialInvFT4D m (timeDiffOp4D m P (euclidLaplaceFT m H hδ hR0 hR hsupp)) E_vec y) =
      ∫ E_vec : Fin m → ℝ, ∫ τ : Fin m → ℝ,
        regDensity4D E m ε hε E_vec y * HP (joinTimeSpace4D m τ y) *
          Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (E_vec j : ℂ)) := by
    refine integral_congr_ae (ae_of_all _ fun E_vec => ?_)
    dsimp only
    by_cases hE : ∀ j : Fin m, 0 ≤ E_vec j
    · rw [hspInv E_vec hE y, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun _ => by ring)
    · push Not at hE; rcases hE with ⟨j₀, hj₀⟩
      rw [regDensity4D_eq_zero_of_neg E m hε hε1 hj₀ y, zero_mul]
      simp_rw [zero_mul, integral_zero]
  rw [heq_E]
  have hint_Eτ : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
      regDensity4D E m ε hε q.1 y * HP (joinTimeSpace4D m q.2 y) *
        Complex.exp (-∑ j : Fin m, (q.2 j : ℂ) * (q.1 j : ℂ))) (volume.prod volume) := by
    obtain ⟨C_d, hC_d_nn, hC_d⟩ := norm_regDensity4D_le E m
    obtain ⟨C_e, hC_e_nn, hC_e⟩ := one_add_abs_pow_mul_exp_neg_le hδ (regTubeM E m + 3)
    let M_d : ℝ := C_d * ε⁻¹ ^ regTubeN E m * (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * C_e ^ m
    have hMd_nn : 0 ≤ M_d := mul_nonneg (mul_nonneg (mul_nonneg hC_d_nn (by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity)) (pow_nonneg hC_e_nn m)
    have hdom : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        (M_d * ∏ j : Fin m, (1 + |q.1 j|)⁻¹ ^ 2) *
          Set.indicator (Metric.closedBall (0 : Fin m → ℝ) R) (fun _ => SchwartzMap.seminorm ℂ 0 0 HP) q.2)
        (volume.prod volume) :=
      ((Integrable.fintype_prod fun _ : Fin m => integrable_inv_one_add_abs_sq).const_mul M_d).mul_prod
        ((integrableOn_const (hs := (isCompact_closedBall (0 : Fin m → ℝ) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall)
    have hmeas : AEStronglyMeasurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        regDensity4D E m ε hε q.1 y * HP (joinTimeSpace4D m q.2 y) *
          Complex.exp (-∑ j : Fin m, (q.2 j : ℂ) * (q.1 j : ℂ))) (volume.prod volume) :=
      (((continuous_regDensity4D E m hε hε1).comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable.mul
        (HP.continuous.comp ((splitTimeSpace4D m).symm.continuous.comp (continuous_snd.prodMk continuous_const))).aestronglyMeasurable).mul
        (by fun_prop : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
          Complex.exp (-∑ j : Fin m, (q.2 j : ℂ) * (q.1 j : ℂ))).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun ⟨E_vec, τ⟩ => ?_)
    dsimp only
    by_cases hE : ∀ j : Fin m, 0 ≤ E_vec j
    · by_cases hHP0 : HP (joinTimeSpace4D m τ y) = 0
      · rw [hHP0, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg hMd_nn (Finset.prod_nonneg fun _ _ => by positivity))
          (Set.indicator_nonneg (fun _ _ => apply_nonneg _ _) _)
      · have hτ_mem : τ ∈ Metric.closedBall (0 : Fin m → ℝ) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
            (norm_le_pi_norm (joinTimeSpace4D m τ y j) 0).trans (norm_le_pi_norm (joinTimeSpace4D m τ y) j)).trans (hHPR _ hHP0)
        have hH0 : H (joinTimeSpace4D m τ y) ≠ 0 := fun h0 => hHP0 (by
          dsimp only [HP]; rw [SchwartzMap.smulLeftCLM_apply_apply htgP, smul_eq_mul, h0, mul_zero])
        rw [Set.indicator_of_mem hτ_mem, norm_mul, norm_mul, Complex.norm_exp]
        have hre : (-∑ j : Fin m, (τ j : ℂ) * (E_vec j : ℂ)).re ≤ -δ * ∑ j : Fin m, E_vec j := by
          rw [Complex.neg_re, Complex.re_sum, neg_mul, Finset.mul_sum, neg_le_neg_iff]
          exact Finset.sum_le_sum fun j _ => by
            simpa [Complex.mul_re, joinTimeSpace4D_apply_zero] using
              mul_le_mul_of_nonneg_right (hsupp _ hH0 j) (hE j)
        have hexp_prod : Real.exp (-δ * ∑ j : Fin m, E_vec j) = ∏ j : Fin m, Real.exp (-δ * E_vec j) := by
          rw [Finset.mul_sum, Real.exp_sum]
        have hprod_dec : (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) * (∏ j : Fin m, Real.exp (-δ * E_vec j)) ≤
            C_e ^ m * ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2 := by
          rw [← Finset.prod_mul_distrib]
          calc ∏ j : Fin m, ((1 + |E_vec j|) ^ (regTubeM E m + 1) * Real.exp (-δ * E_vec j))
              ≤ ∏ j : Fin m, (C_e * (1 + |E_vec j|)⁻¹ ^ 2) :=
                Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
                  have h1 := hC_e (E_vec j) (by linarith [hE j])
                  have hpos : (0 : ℝ) < (1 + |E_vec j|) ^ 2 := by positivity
                  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
                  have hpow : (1 + |E_vec j|) ^ (regTubeM E m + 1) * Real.exp (-δ * E_vec j) * (1 + |E_vec j|) ^ 2 =
                      (1 + |E_vec j|) ^ (regTubeM E m + 3) * Real.exp (-δ * E_vec j) := by
                    rw [show regTubeM E m + 3 = (regTubeM E m + 1) + 2 from rfl, pow_add]; ring
                  rwa [hpow]
            _ = C_e ^ m * ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2 := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hHP_le : ‖HP (joinTimeSpace4D m τ y)‖ ≤ SchwartzMap.seminorm ℂ 0 0 HP := by
          simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 HP (joinTimeSpace4D m τ y)
        have h1 := hC_d hε hε1 E_vec y
        have h2 := Real.exp_le_exp.mpr hre
        calc ‖regDensity4D E m ε hε E_vec y‖ * ‖HP (joinTimeSpace4D m τ y)‖ * Real.exp _
            ≤ ((C_d * ε⁻¹ ^ regTubeN E m * ∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
                ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
              SchwartzMap.seminorm ℂ 0 0 HP * Real.exp (-δ * ∑ j : Fin m, E_vec j) :=
              mul_le_mul (mul_le_mul h1 hHP_le (norm_nonneg _) (by positivity)) h2 (Real.exp_pos _).le (by positivity)
          _ = (C_d * ε⁻¹ ^ regTubeN E m * (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * SchwartzMap.seminorm ℂ 0 0 HP) *
              ((∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) * ∏ j : Fin m, Real.exp (-δ * E_vec j)) := by
              rw [hexp_prod]; ring
          _ ≤ (C_d * ε⁻¹ ^ regTubeN E m * (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * SchwartzMap.seminorm ℂ 0 0 HP) *
              (C_e ^ m * ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hprod_dec (by positivity)
          _ = (M_d * ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2) * SchwartzMap.seminorm ℂ 0 0 HP := by
              dsimp only [M_d]; ring
    · push Not at hE; rcases hE with ⟨j₀, hj₀⟩
      rw [regDensity4D_eq_zero_of_neg E m hε hε1 hj₀ y, zero_mul, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hMd_nn (Finset.prod_nonneg fun _ _ => by positivity))
        (Set.indicator_nonneg (fun _ _ => apply_nonneg _ _) _)
  rw [MeasureTheory.integral_integral_swap hint_Eτ]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  by_cases hH0 : H (joinTimeSpace4D m τ y) = 0
  · have hHP0 : HP (joinTimeSpace4D m τ y) = 0 := by
      dsimp only [HP]; rw [SchwartzMap.smulLeftCLM_apply_apply htgP, smul_eq_mul, hH0, mul_zero]
    simp_rw [hH0, hHP0, mul_zero, zero_mul, integral_zero]
  · have hτ_pos : ∀ j : Fin m, 0 < τ j := fun j => lt_of_lt_of_le hδ (hsupp _ hH0 j)
    rw [regTube4D_eq_laplace_regDensity4D E m hε hε1 (real_mem_rightPolytube hτ_pos) y, ← mul_assoc,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun E_vec => ?_)
    dsimp only [HP]; rw [SchwartzMap.smulLeftCLM_apply_apply htgP, smul_eq_mul]
    simp only [joinTimeSpace4D_apply_zero]; ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
