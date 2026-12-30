/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidCompactBounds4D

/-!
# Compactly-Supported Positive-Time Euclidean-to-Tube Matching

Proves `schwingerDiff4D_eq_integral_tubeLaplace_compact`: for every compactly-supported
positive-time `G : SchwartzConfig m`,
`schwingerDiff4D E m G = ∫ ξ, G ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)`,
by combining `norm_osMomDist4D_regMult4DCLM_sub_le` and `uniform_seminorm_euclidWave_sliceSpace4D`
with `regMomDist4D_eval_euclidLaplaceFT`, `regMomDist4D_eval_of_eqOn_halfSpace`, and
`integral_mul_tubeLaplace_euclidWick_slice`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

private lemma integrable_compact_prod_mul {m : ℕ} (G : SchwartzConfig m) {δ R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0)
    (F : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) → ℂ)
    (hF_cont : ContinuousOn F ({q | ∀ j, δ ≤ q.1 j} ∩ Metric.closedBall 0 R)) :
    Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      G (joinTimeSpace4D m q.1 q.2) * F q) (volume.prod volume) := by
  let K : Set ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) := {q | ∀ j, δ ≤ q.1 j} ∩ Metric.closedBall 0 R
  have hS_closed : IsClosed {q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) | ∀ j, δ ≤ q.1 j} := by
    rw [show {q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) | ∀ j, δ ≤ q.1 j} = ⋂ j : Fin m, {q | δ ≤ q.1 j} by ext; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp continuous_fst)
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).inter_left hS_closed
  have hcont : ContinuousOn (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      G (joinTimeSpace4D m q.1 q.2) * F q) K :=
    (G.continuous.comp (splitTimeSpace4D m).symm.continuous).continuousOn.mul hF_cont
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have hind : (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => G (joinTimeSpace4D m q.1 q.2) * F q) =
      K.indicator (fun q => G (joinTimeSpace4D m q.1 q.2) * F q) := funext fun q => by
    by_cases hq : q ∈ K
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]; by_contra hne
      have hGne : G (joinTimeSpace4D m q.1 q.2) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
      exact hq ⟨fun j => by simpa [joinTimeSpace4D_apply_zero] using hsupp _ hGne j, by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle := hR _ hGne
        exact max_le
          ((pi_norm_le_iff_of_nonneg hR0).mpr fun j => by
            simpa [joinTimeSpace4D_apply_zero] using
              ((norm_le_pi_norm (joinTimeSpace4D m q.1 q.2 j) 0).trans (norm_le_pi_norm _ j)).trans hle)
          ((pi_norm_le_iff_of_nonneg hR0).mpr fun j => (pi_norm_le_iff_of_nonneg hR0).mpr fun a => by
            simpa [joinTimeSpace4D_apply_succ] using
              ((norm_le_pi_norm (joinTimeSpace4D m q.1 q.2 j) a.succ).trans (norm_le_pi_norm _ j)).trans hle)⟩
  rw [hind]
  exact ((integrableOn_const (C := max B 0) (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas).mono'
    ((aestronglyMeasurable_indicator_iff hK_meas).mpr (hcont.aestronglyMeasurable hK_meas)) (ae_of_all _ fun q => by
      by_cases hq : q ∈ K
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]; exact (hB q hq).trans (le_max_left B 0)
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, norm_zero])

private lemma realMemRightPolytube {m : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Fin m → ℝ}
    (hτ : ∀ j : Fin m, δ ≤ τ j) : (fun j : Fin m => (τ j : ℂ)) ∈ RightPolytube (Fin m) :=
  fun j => by simpa using lt_of_lt_of_le hδ (hτ j)

private lemma euclidCompact_reg_eq_tau_integral (E : OS1975SchwingerSystem4D) {m : ℕ}
    (G : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let f₁ : (Fin m → ℝ) → ℂ := fun τ =>
      if hτ : ∀ j : Fin m, δ ≤ τ j then
        osMomDist4D E m (regMult4DCLM m hε
          (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (realMemRightPolytube hδ hτ) (sliceSpace4D G τ)))
      else 0
    osMomDist4D E m (regMult4DCLM m hε (euclidLaplaceFT m G hδ hR0 hR hsupp)) =
        ∫ τ : Fin m → ℝ, f₁ τ ∧
      Integrable f₁ volume := by
  intro f₁
  have hmap_reg : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      ((fun j : Fin m => (q.1 j : ℂ)), q.2)) :=
    (continuous_pi fun j => Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).prodMk
      continuous_snd
  have hcont_reg : ContinuousOn (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      regTube4D E m ε hε (fun j => (q.1 j : ℂ)) q.2)
      ({q | ∀ j, δ ≤ q.1 j} ∩ Metric.closedBall 0 R) :=
    ((regTube4D_continuousOn_joint E m hε hε1).comp hmap_reg.continuousOn fun q hq =>
      ⟨realMemRightPolytube hδ hq.1, trivial⟩).congr fun _ _ => rfl
  have hint_reg : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      G (joinTimeSpace4D m q.1 q.2) * regTube4D E m ε hε (fun j => (q.1 j : ℂ)) q.2)
      (volume.prod volume) :=
    integrable_compact_prod_mul G hR0 hR hsupp _ hcont_reg
  have hf1_eq : f₁ = fun τ => ∫ y : Fin m → Fin 3 → ℝ,
      G (joinTimeSpace4D m τ y) * regTube4D E m ε hε (fun j => (τ j : ℂ)) y := funext fun τ => by
    dsimp only [f₁]; split_ifs with hτ
    · rw [osMomDist4D_regMult4DCLM E m hε hε1]
      have hU_open : IsOpen {p : Fin m → Momentum | ∀ j : Fin m, -1 < p j 0} := by
        rw [show {p : Fin m → Momentum | ∀ j : Fin m, -1 < p j 0} = ⋂ j : Fin m, {p | -1 < p j 0} by ext; simp]
        exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply j))
      exact regMomDist4D_eval_of_eqOn_halfSpace E m hε hε1 (realMemRightPolytube hδ hτ)
        (sliceSpace4D G τ) hU_open (fun p hp j => by linarith [hp j]) fun p hp => by
          rw [euclidWaveSchwartz_apply, halfSpaceCutoff_eq_one fun j => (hp j).le, one_mul, mul_comm]
    · exact (integral_eq_zero_of_ae (ae_of_all _ fun y => by
        dsimp only [Pi.zero_apply]
        have h0 : G (joinTimeSpace4D m τ y) = 0 := by
          by_contra hne; exact hτ fun j => by simpa [joinTimeSpace4D_apply_zero] using hsupp _ hne j
        rw [h0, zero_mul])).symm
  refine ⟨?_, by rw [hf1_eq]; exact hint_reg.integral_prod_left⟩
  rw [osMomDist4D_regMult4DCLM E m hε hε1, regMomDist4D_eval_euclidLaplaceFT E hε hε1 G hδ hR0 hR hsupp, hf1_eq]
  let e := (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv.symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_splitTimeSpace4D m).symm (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv
  rw [← hmp.integral_comp']
  have hrew : (∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      G (e q) * regTube4D E m ε hε (fun j => ((e q) j 0 : ℂ)) (fun j a => (e q) j a.succ) ∂(volume.prod volume)) =
      ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
        G (joinTimeSpace4D m q.1 q.2) * regTube4D E m ε hε (fun j => (q.1 j : ℂ)) q.2 ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun ⟨τ, y⟩ => ?_)
    have he_eq : e (τ, y) = joinTimeSpace4D m τ y := rfl
    dsimp only; rw [he_eq]
    refine congrArg (G (joinTimeSpace4D m τ y) * ·) ?_
    exact congrArg₂ (regTube4D E m ε hε) (funext fun j => by simp [joinTimeSpace4D_apply_zero])
      (funext fun j => funext fun a => by simp [joinTimeSpace4D_apply_succ])
  rw [hrew, MeasureTheory.integral_prod _ hint_reg]

/-- **Compactly-Supported Euclidean-to-Tube Matching:**
For compactly-supported positive-time `G : SchwartzConfig m`,
`schwingerDiff4D E m G = ∫ ξ, G ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)`. -/
theorem schwingerDiff4D_eq_integral_tubeLaplace_compact (E : OS1975SchwingerSystem4D) {m : ℕ}
    (G : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    schwingerDiff4D E m ⟨G, mem_zeroAtDiffCoincidences_of_posTime fun ξ hξ j => lt_of_lt_of_le hδ (hsupp ξ hξ j)⟩ =
      ∫ ξ : Fin m → Momentum,
        G ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ) := by
  let ψG : SchwartzConfig m := euclidLaplaceFT m G hδ hR0 hR hsupp
  obtain ⟨C_d, S_d, hCd_nn, hCd⟩ := norm_osMomDist4D_regMult4DCLM_sub_le E m
  choose M_w hMw_nn hMw using fun kl : ℕ × ℕ =>
    uniform_seminorm_euclidWave_sliceSpace4D G hδ hR0 kl.1 kl.2
  let M_tot : ℝ := ∑ kl ∈ S_d, M_w kl
  have hint_tub : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      G (joinTimeSpace4D m q.1 q.2) *
        tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m q.1 q.2)))
      (volume.prod volume) :=
    integrable_compact_prod_mul G hR0 hR hsupp _ <|
      (differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp
        ((continuous_euclidWickOfDiff m).comp (splitTimeSpace4D m).symm.continuous).continuousOn fun q hq =>
          euclidWickOfDiff_mem_forwardTube fun j => by
            simpa [joinTimeSpace4D_apply_zero] using lt_of_lt_of_le hδ (hq.1 j)
  let f₂ (τ : Fin m → ℝ) : ℂ :=
    if hτ : ∀ j : Fin m, δ ≤ τ j then
      osMomDist4D E m (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (realMemRightPolytube hδ hτ) (sliceSpace4D G τ))
    else 0
  have hf2_eq : f₂ = fun τ => ∫ y : Fin m → Fin 3 → ℝ,
      G (joinTimeSpace4D m τ y) *
        tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ y)) := funext fun τ => by
    dsimp only [f₂]; split_ifs with hτ
    · exact (integral_mul_tubeLaplace_euclidWick_slice E m τ (fun j => lt_of_lt_of_le hδ (hτ j))
        (sliceSpace4D G τ)).symm
    · exact (integral_eq_zero_of_ae (ae_of_all _ fun y => by
        dsimp only [Pi.zero_apply]
        have h0 : G (joinTimeSpace4D m τ y) = 0 := by
          by_contra hne; exact hτ fun j => by simpa [joinTimeSpace4D_apply_zero] using hsupp _ hne j
        rw [h0, zero_mul])).symm
  have hlim_rhs : ∫ τ : Fin m → ℝ, f₂ τ =
      ∫ ξ : Fin m → Momentum, G ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ) := by
    let e := (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv.symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (measurePreserving_splitTimeSpace4D m).symm (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv
    rw [← hmp.integral_comp', hf2_eq]
    exact (MeasureTheory.integral_prod _ hint_tub).symm
  rw [schwingerDiff4D_eq_osMomDist4D_euclidLaplaceFT E G hδ hR0 hR hsupp, ← hlim_rhs]
  refine eq_of_forall_dist_le fun η hη => ?_
  let K_τ : Set (Fin m → ℝ) := Metric.closedBall 0 R
  have hKτ_meas : MeasurableSet K_τ := isClosed_closedBall.measurableSet
  have hKτ_fin : volume K_τ ≠ ⊤ := (isCompact_closedBall (0 : Fin m → ℝ) R).measure_lt_top.ne
  let C_lhs : ℝ := C_d * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2
    (SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψG)
  let C_rhs : ℝ := C_d * M_tot * (volume K_τ).toReal
  have hClhs_nn : 0 ≤ C_lhs := mul_nonneg hCd_nn (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
  have hCrhs_nn : 0 ≤ C_rhs := mul_nonneg (mul_nonneg hCd_nn (Finset.sum_nonneg fun _ _ => hMw_nn _)) ENNReal.toReal_nonneg
  let ε : ℝ := min 1 (η / (C_lhs + C_rhs + 1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hη (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_le : ε ≤ η / (C_lhs + C_rhs + 1) := min_le_right _ _
  obtain ⟨heps_eq, hf1_int⟩ := euclidCompact_reg_eq_tau_integral E G hδ hR0 hR hsupp hε hε1
  let f₁ (τ : Fin m → ℝ) : ℂ :=
    if hτ : ∀ j : Fin m, δ ≤ τ j then
      osMomDist4D E m (regMult4DCLM m hε
        (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (realMemRightPolytube hδ hτ) (sliceSpace4D G τ)))
    else 0
  rw [dist_eq_norm]
  have htri : ‖osMomDist4D E m ψG - ∫ τ : Fin m → ℝ, f₂ τ‖ ≤
      ‖osMomDist4D E m (regMult4DCLM m hε ψG) - osMomDist4D E m ψG‖ +
      ‖(∫ τ : Fin m → ℝ, f₁ τ) - ∫ τ : Fin m → ℝ, f₂ τ‖ := by
    rw [← heps_eq]
    have hsub : osMomDist4D E m ψG - ∫ τ, f₂ τ = -(osMomDist4D E m (regMult4DCLM m hε ψG) - osMomDist4D E m ψG) +
        (osMomDist4D E m (regMult4DCLM m hε ψG) - ∫ τ, f₂ τ) := by ring
    rw [hsub]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  have hbd1 : ‖osMomDist4D E m (regMult4DCLM m hε ψG) - osMomDist4D E m ψG‖ ≤ ε * C_lhs := by
    dsimp only [C_lhs]; rw [← mul_assoc]; exact hCd hε hε1 ψG
  have hf2_int : Integrable f₂ volume := by rw [hf2_eq]; exact hint_tub.integral_prod_left
  have hbd2 : ‖(∫ τ : Fin m → ℝ, f₁ τ) - ∫ τ : Fin m → ℝ, f₂ τ‖ ≤ ε * C_rhs := by
    rw [← integral_sub hf1_int hf2_int]
    have hdom_int : Integrable (K_τ.indicator fun _ : Fin m → ℝ => ε * C_d * M_tot) volume :=
      (integrableOn_const (C := ε * C_d * M_tot) (hs := hKτ_fin)).integrable_indicator hKτ_meas
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_int (ae_of_all _ fun τ => ?_)).trans_eq ?_)
    · dsimp only
      by_cases hτ_mem : τ ∈ K_τ
      · rw [Set.indicator_of_mem hτ_mem]
        have hτR : ‖τ‖ ≤ R := by simpa [K_τ, Metric.mem_closedBall, dist_zero_right] using hτ_mem
        dsimp only [f₁, f₂]
        split_ifs with hτ
        · refine (hCd hε hε1 _).trans ?_
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kl _ => hMw kl τ hτ hτR) (mul_nonneg hε.le hCd_nn)
        · rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hε.le hCd_nn) (Finset.sum_nonneg fun _ _ => hMw_nn _)
      · rw [Set.indicator_of_notMem hτ_mem]
        have hsl0 : sliceSpace4D G τ = 0 := by
          ext y; change G (joinTimeSpace4D m τ y) = 0
          by_contra hne; apply hτ_mem; rw [Metric.mem_closedBall, dist_zero_right]
          exact (pi_norm_le_iff_of_nonneg hR0).mpr fun j => by
            simpa [joinTimeSpace4D_apply_zero] using
              ((norm_le_pi_norm (joinTimeSpace4D m τ y j) 0).trans (norm_le_pi_norm _ j)).trans (hR _ hne)
        have hf0 : f₁ τ = 0 ∧ f₂ τ = 0 := by
          dsimp only [f₁, f₂]
          split_ifs with hτ
          · have hew0 : euclidWaveSchwartz m (fun j => (τ j : ℂ)) (realMemRightPolytube hδ hτ) (sliceSpace4D G τ) = 0 := by
              rw [hsl0]; ext p; rw [euclidWaveSchwartz_apply, map_zero]; simp
            rw [hew0, map_zero, map_zero]; exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        change ‖f₁ τ - f₂ τ‖ ≤ 0
        rw [hf0.1, hf0.2, sub_self, norm_zero]
    · rw [integral_indicator_const _ hKτ_meas, smul_eq_mul, Measure.real_def]
      dsimp only [C_rhs]; ring
  calc ‖osMomDist4D E m ψG - ∫ τ : Fin m → ℝ, f₂ τ‖ ≤ ε * C_lhs + ε * C_rhs := htri.trans (add_le_add hbd1 hbd2)
    _ = ε * (C_lhs + C_rhs) := by ring
    _ ≤ (η / (C_lhs + C_rhs + 1)) * (C_lhs + C_rhs + 1) := by nlinarith
    _ = η := div_mul_cancel₀ η (by linarith)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
