/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.GevreyTimeLaplace1D

/-!
# Half-Space Density of Compactly-Supported Euclidean Laplace–Fourier Transforms

Proves the universal uniqueness/density criterion on `HalfSpaceConfig m`:
```lean
theorem halfSpace_dist_eq_zero_of_euclidLaplaceFT_eq_zero {m : ℕ}
    (L : SchwartzConfig m →L[ℂ] ℂ)
    (hsuppL : ∀ ψ : SchwartzConfig m, Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m) → L ψ = 0)
    (heq : ∀ (G : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
      (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0),
      L (euclidLaplaceFT m G hδ hR0 hR hsupp) = 0) :
    ∀ ψ : SchwartzConfig m, L ψ = 0
```
by approximating every `euclidWaveSchwartz m (fun j => (τ₀ j : ℂ)) _ g` via spatial ball cutoffs
`cutBallSpace4D m R * g` and time-mollified `timeMollify4D τ₀ r`, then applying
`halfSpace_dist_eq_of_euclidWave_eq`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical Matrix

noncomputable section

/-! ### Spatial Ball Cutoff `cutBallSpace4D` and Continuity of `euclidWaveSchwartz` -/

private def cutBallSpace4D (m R : ℕ) (y : Fin m → Fin 3 → ℝ) : ℂ :=
  cutBall4D m R (joinTimeSpace4D m 0 y)

private lemma norm_iteratedFDeriv_cutBallSpace4D_le (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y : Fin m → Fin 3 → ℝ),
      ‖iteratedFDeriv ℝ n (cutBallSpace4D m R) y‖ ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := norm_iteratedFDeriv_cutBall4D_le m n
  let ι : (Fin m → Fin 3 → ℝ) →L[ℝ] (Fin m → Momentum) :=
    (splitTimeSpace4D m).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ))
  have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun μ => ?_
    refine Fin.cases ?_ (fun a => ?_) μ
    · simp [ι, splitTimeSpace4D]
    · exact (norm_le_pi_norm (z j) a).trans (norm_le_pi_norm z j)
  refine ⟨C, hC_nn, fun R y => ?_⟩
  have hfun : cutBallSpace4D m R = cutBall4D m R ∘ ⇑ι := funext fun z => by
    change cutBall4D m R (joinTimeSpace4D m 0 z) = cutBall4D m R (ι z); congr 1
  rw [hfun, ι.iteratedFDeriv_comp_right (contDiff_cutBall4D m R) y (by exact_mod_cast le_top)]
  refine ((iteratedFDeriv ℝ n (cutBall4D m R) (ι y)).norm_compContinuousLinearMap_le _).trans ?_
  have hp : ∏ _i : Fin n, ‖ι‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hι_norm
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans (hC R (ι y))

private lemma hasTemperateGrowth_cutBallSpace4D (m R : ℕ) :
    Function.HasTemperateGrowth (cutBallSpace4D m R) := by
  let ι : (Fin m → Fin 3 → ℝ) →L[ℝ] (Fin m → Momentum) :=
    (splitTimeSpace4D m).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ))
  refine ⟨(contDiff_cutBall4D m R).comp ι.contDiff, fun n => ?_⟩
  obtain ⟨C, _, hC⟩ := norm_iteratedFDeriv_cutBallSpace4D_le m n
  exact ⟨0, C, fun y => by simpa using hC R y⟩

private lemma cutBallSpace4D_eq_zero_of_norm_gt {m R : ℕ} {y : Fin m → Fin 3 → ℝ}
    (hy : 2 * (2 : ℝ) ^ R < ‖y‖) : cutBallSpace4D m R y = 0 := by
  unfold cutBallSpace4D
  refine cutBall4D_eq_zero ?_
  have h1 : ‖y‖ ^ 2 ≤ normSqConfig4D m (joinTimeSpace4D m 0 y) := by
    have hny : ‖y‖ ≤ ‖joinTimeSpace4D m 0 y‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => by
          rw [← joinTimeSpace4D_apply_succ 0 y j a]
          exact (norm_le_pi_norm (joinTimeSpace4D m 0 y j) a.succ).trans (norm_le_pi_norm (joinTimeSpace4D m 0 y) j)
    exact (pow_le_pow_left₀ (norm_nonneg y) hny 2).trans (norm_sq_le_normSqConfig4D m _)
  have h2 : (2 * (2 : ℝ) ^ R) ^ 2 = 4 * (4 : ℝ) ^ R := by
    rw [mul_pow, ← pow_mul, mul_comm R 2, pow_mul]; norm_num
  have h3 : (2 * (2 : ℝ) ^ R) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hy.le 2
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) R]

private lemma tendsto_cutBallSpace4D_smul (m : ℕ) (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) :
    Tendsto (fun R : ℕ => SchwartzMap.smulLeftCLM ℂ (cutBallSpace4D m R) g) atTop (𝓝 g) := by
  rw [(schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ).tendsto_nhds _ _]
  intro ⟨k, N⟩ r hr
  choose C_cb hC_cb_nn hC_cb using fun i => norm_iteratedFDeriv_cutBallSpace4D_le m i
  let A_tot : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((if i = 0 then 1 else 0) + C_cb i) *
    SchwartzMap.seminorm ℂ (k + 1) (N - i) g
  have hA_nn : 0 ≤ A_tot := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith [hC_cb_nn i])) (apply_nonneg _ _)
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, (A_tot + 1) / (2 : ℝ) ^ R₀ * (4 * ((m : ℝ) + 1)) < r := by
    have hlim : Tendsto (fun R : ℕ => (A_tot + 1) / (2 : ℝ) ^ R * (4 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℕ => ((1 / 2 : ℝ) ^ R)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 := (h0.const_mul (A_tot + 1)).mul_const (4 * ((m : ℝ) + 1))
      simpa [div_eq_mul_inv, inv_pow, one_div] using h1
    exact ((tendsto_order.mp hlim).2 r hr).exists
  refine Filter.eventually_atTop.mpr ⟨R₀, fun R hR => ?_⟩
  have hle : SchwartzMap.seminorm ℂ k N (SchwartzMap.smulLeftCLM ℂ (cutBallSpace4D m R) g - g) ≤
      (A_tot + 1) / (2 : ℝ) ^ R * (4 * ((m : ℝ) + 1)) := by
    refine SchwartzMap.seminorm_le_bound ℂ k N _ (by positivity) fun y => ?_
    by_cases hy : normSqConfig4D m (joinTimeSpace4D m 0 y) < (4 : ℝ) ^ R
    · have hopen : IsOpen {z : Fin m → Fin 3 → ℝ | normSqConfig4D m (joinTimeSpace4D m 0 z) < (4 : ℝ) ^ R} :=
        isOpen_lt ((contDiff_normSqConfig4D m).continuous.comp
          ((splitTimeSpace4D m).symm.continuous.comp (continuous_const.prodMk continuous_id))) continuous_const
      have hev : (⇑(SchwartzMap.smulLeftCLM ℂ (cutBallSpace4D m R) g - g) : (Fin m → Fin 3 → ℝ) → ℂ) =ᶠ[𝓝 y]
          fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => by
          rw [Set.mem_ofPred_eq] at hz
          rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBallSpace4D m R), smul_eq_mul,
            cutBallSpace4D, cutBall4D_eq_one hz.le, one_mul, sub_self]
      rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]; positivity
    · push Not at hy
      have hny : (2 : ℝ) ^ R ≤ (4 * ((m : ℝ) + 1)) * ‖y‖ := by
        have h1 : normSqConfig4D m (joinTimeSpace4D m 0 y) ≤ (4 * ((m : ℝ) + 1)) * ‖joinTimeSpace4D m 0 y‖ ^ 2 :=
          normSqConfig4D_le_norm_sq m (joinTimeSpace4D m 0 y)
        have hnorm_eq : ‖joinTimeSpace4D m 0 y‖ ≤ ‖y‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun j =>
            (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun μ => by
              refine Fin.cases ?_ (fun a => ?_) μ
              · simp [joinTimeSpace4D_apply_zero]
              · rw [joinTimeSpace4D_apply_succ]; exact (norm_le_pi_norm (y j) a).trans (norm_le_pi_norm y j)
        have hsq : ((2 : ℝ) ^ R) ^ 2 ≤ ((4 * ((m : ℝ) + 1)) * ‖y‖) ^ 2 := by
          have h4 : ((2 : ℝ) ^ R) ^ 2 = (4 : ℝ) ^ R := by rw [← pow_mul, mul_comm R 2, pow_mul]; norm_num
          rw [h4, mul_pow]
          have hm1 : 4 * ((m : ℝ) + 1) ≤ (4 * ((m : ℝ) + 1)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have h2 := mul_le_mul hm1 (pow_le_pow_left₀ (norm_nonneg _) hnorm_eq 2) (sq_nonneg _) (by positivity)
          linarith
        have h0a : 0 ≤ (2 : ℝ) ^ R := by positivity
        have h0b : 0 ≤ (4 * ((m : ℝ) + 1)) * ‖y‖ := by positivity
        nlinarith
      have hdiff_eq : (⇑(SchwartzMap.smulLeftCLM ℂ (cutBallSpace4D m R) g - g) : (Fin m → Fin 3 → ℝ) → ℂ) =
          fun z => (cutBallSpace4D m R z - 1) * g z := funext fun z => by
        rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBallSpace4D m R), smul_eq_mul]; ring
      rw [hdiff_eq]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
        ((hasTemperateGrowth_cutBallSpace4D m R).1.sub (contDiff_const (c := (1 : ℂ)))) (g.smooth ⊤) y (WithTop.coe_le_coe.mpr le_top)
      have hmul_big : ‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ N (fun z => (cutBallSpace4D m R z - 1) * g z) y‖ ≤ A_tot := by
        refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg y) (k + 1))).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hdi : ‖iteratedFDeriv ℝ i (fun z => cutBallSpace4D m R z - 1) y‖ ≤ (if i = 0 then 1 else 0) + C_cb i := by
          by_cases hi0 : i = 0
          · subst hi0; simp only [↓reduceIte, norm_iteratedFDeriv_zero]
            have h0 := hC_cb 0 R y; rw [norm_iteratedFDeriv_zero] at h0
            exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
          · simp only [if_neg hi0, zero_add]
            have h1 : iteratedFDeriv ℝ i (fun _ : Fin m → Fin 3 → ℝ => (1 : ℂ)) y = 0 := by
              rw [iteratedFDeriv_const_of_ne hi0 (1 : ℂ), Pi.zero_apply]
            have h2 := iteratedFDeriv_sub_apply (f := cutBallSpace4D m R) (g := fun _ => (1 : ℂ))
              ((hasTemperateGrowth_cutBallSpace4D m R).1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              (contDiffAt_const (c := (1 : ℂ))) (x := y) (i := i)
            change ‖iteratedFDeriv ℝ i (cutBallSpace4D m R - fun _ => (1 : ℂ)) y‖ ≤ _
            rw [h2, h1, sub_zero]; exact hC_cb i R y
        have hgi := SchwartzMap.le_seminorm ℂ (k + 1) (N - i) g y
        calc ‖y‖ ^ (k + 1) * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => cutBallSpace4D m R z - 1) y‖ *
                ‖iteratedFDeriv ℝ (N - i) (⇑g) y‖)
            = (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => cutBallSpace4D m R z - 1) y‖ *
                (‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (N - i) (⇑g) y‖) := by ring
          _ ≤ (N.choose i : ℝ) * ((if i = 0 then 1 else 0) + C_cb i) * SchwartzMap.seminorm ℂ (k + 1) (N - i) g :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdi (Nat.cast_nonneg _)) hgi (by positivity)
                (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith [hC_cb_nn i]))
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      have hpos_m : (0 : ℝ) < 4 * ((m : ℝ) + 1) := by positivity
      have hny_pos : (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) ≤ ‖y‖ := (div_le_iff₀ hpos_m).mpr (by linarith)
      have hdiv_pos : 0 < (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) := div_pos hpos2 hpos_m
      have hfin : (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) *
            (‖y‖ ^ k * ‖iteratedFDeriv ℝ N (fun z => (cutBallSpace4D m R z - 1) * g z) y‖) ≤ A_tot + 1 := by
        calc (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) * (‖y‖ ^ k * _)
            ≤ ‖y‖ * (‖y‖ ^ k * _) := mul_le_mul_of_nonneg_right hny_pos (by positivity)
          _ = ‖y‖ ^ (k + 1) * _ := by rw [pow_succ]; ring
          _ ≤ A_tot := hmul_big
          _ ≤ A_tot + 1 := by linarith
      exact ((le_div_iff₀' hdiv_pos).mpr hfin).trans_eq (by field_simp)
  have hmono : (2 : ℝ) ^ R₀ ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hR
  have hdec : (A_tot + 1) / (2 : ℝ) ^ R * (4 * ((m : ℝ) + 1)) ≤ (A_tot + 1) / (2 : ℝ) ^ R₀ * (4 * ((m : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hmono) (by positivity)
  exact lt_of_le_of_lt (hle.trans hdec) hR₀

private lemma continuous_euclidWaveSchwartz {m : ℕ} (w : Fin m → ℂ) (hw : w ∈ RightPolytube (Fin m)) :
    Continuous (fun g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ => euclidWaveSchwartz m w hw g) := by
  let L : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ →ₗ[ℂ] SchwartzConfig m :=
    { toFun := fun h => euclidWaveSchwartz m w hw ((spatialFT4DCLE m).symm h)
      map_add' := fun h₁ h₂ => by
        ext p; simp [euclidWaveSchwartz_apply, ContinuousLinearEquiv.apply_symm_apply, mul_add]
      map_smul' := fun c h => by
        ext p; simp [euclidWaveSchwartz_apply, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]; ring }
  have hL_cont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ)
      (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ) L fun ⟨k, N⟩ => ?_
    let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
    choose A_i d_i hAi_nn hAi using fun i => norm_iteratedFDeriv_halfSpaceCutoff_mul_exp w i
    let D : ℕ := k + (Finset.range (N + 1)).sup d_i
    choose C_t hCt_nn hCt using fun j : Fin m => one_add_abs_pow_mul_exp_neg_le (hw j) D
    let C_exp : ℝ := ∏ j : Fin m, C_t j
    have hCexp_nn : 0 ≤ C_exp := Finset.prod_nonneg fun j _ => hCt_nn j
    let s : Finset (ℕ × ℕ) := (Finset.range (D + 1)) ×ˢ (Finset.range (N + 1))
    let C_tot : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * A_i i * C_exp * ‖projSp‖ ^ (N - i) *
      ∑ j ∈ Finset.range (D + 1), (D.choose j : ℝ)
    have hCtot_nn : 0 ≤ C_tot := Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAi_nn i)) hCexp_nn) (by positivity))
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    refine ⟨s, ⟨C_tot, hCtot_nn⟩, fun h => ?_⟩
    change SchwartzMap.seminorm ℂ k N (L h) ≤ C_tot * (s.sup (schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ)) h
    let S_h : ℝ := (s.sup (schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ)) h
    have hS_nn : 0 ≤ S_h := apply_nonneg _ h
    refine SchwartzMap.seminorm_le_bound ℂ k N (L h) (mul_nonneg hCtot_nn hS_nn) fun p => ?_
    have hL_eq : (⇑(L h) : (Fin m → Momentum) → ℂ) =
        fun q => (halfSpaceCutoff m q * Complex.exp (timeExpPhaseCLM w q)) * (⇑h ∘ ⇑projSp) q := funext fun q => by
      change euclidWaveSchwartz m w hw ((spatialFT4DCLE m).symm h) q = _
      rw [euclidWaveSchwartz_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
    by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
    · rw [hL_eq]
      have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun q => halfSpaceCutoff m q * Complex.exp (timeExpPhaseCLM w q)) :=
        (hasTemperateGrowth_halfSpaceCutoff m).1.mul (contDiff_cexp_real.comp (timeExpPhaseCLM w).contDiff)
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞)) hcd1 ((h.smooth ⊤).comp projSp.contDiff) p
        (WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg p) (by linarith : ‖p‖ ≤ 1 + ‖p‖) k) hleib (norm_nonneg _) (by positivity)).trans ?_
      rw [Finset.mul_sum]; dsimp only [C_tot]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hkd : k + d_i i ≤ D := Nat.add_le_add_left (Finset.le_sup hi) k
      have hpow_D : (1 + ‖p‖) ^ k * (1 + ‖p‖) ^ (d_i i) ≤ (1 + ‖projSp p‖) ^ D * ∏ j : Fin m, (1 + |p j 0|) ^ D := by
        rw [← pow_add, show (1 + ‖projSp p‖) ^ D * ∏ j : Fin m, (1 + |p j 0|) ^ D =
          ((1 + ‖projSp p‖) * ∏ j : Fin m, (1 + |p j 0|)) ^ D by rw [mul_pow, Finset.prod_pow]]
        exact (pow_le_pow_right₀ (by linarith [norm_nonneg p]) hkd).trans
          (pow_le_pow_left₀ (by positivity) (norm_one_add_le_space_prod_time p) D)
      have htime_D : (∏ j : Fin m, (1 + |p j 0|) ^ D) * Real.exp (-∑ j : Fin m, (w j).re * p j 0) ≤ C_exp := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
          simpa [neg_mul] using hCt j (p j 0) (hp j)
      have hsp_D : (1 + ‖projSp p‖) ^ D * ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖ ≤
          ‖projSp‖ ^ (N - i) * (∑ j ∈ Finset.range (D + 1), (D.choose j : ℝ)) * S_h := by
        have hcomp : ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖ ≤
            ‖iteratedFDeriv ℝ (N - i) (⇑h) (projSp p)‖ * ‖projSp‖ ^ (N - i) := by
          rw [projSp.iteratedFDeriv_comp_right (h.smooth ⊤) p (WithTop.coe_le_coe.mpr le_top)]
          exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
            (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        have hbin : (1 + ‖projSp p‖) ^ D * ‖iteratedFDeriv ℝ (N - i) (⇑h) (projSp p)‖ ≤
            (∑ j ∈ Finset.range (D + 1), (D.choose j : ℝ)) * S_h := by
          rw [show (1 + ‖projSp p‖) ^ D = (‖projSp p‖ + 1) ^ D by ring, add_pow, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [one_pow, mul_one, mul_comm (‖projSp p‖ ^ j), mul_assoc]
          have hmem : (j, N - i) ∈ s := Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr (by omega)⟩
          have hsem : SchwartzMap.seminorm ℂ j (N - i) h ≤ S_h :=
            (Finset.le_sup (f := schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ) hmem) h
          exact mul_le_mul_of_nonneg_left ((SchwartzMap.le_seminorm ℂ j (N - i) h (projSp p)).trans hsem) (Nat.cast_nonneg _)
        calc (1 + ‖projSp p‖) ^ D * ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖
            ≤ (1 + ‖projSp p‖) ^ D * (‖iteratedFDeriv ℝ (N - i) (⇑h) (projSp p)‖ * ‖projSp‖ ^ (N - i)) :=
              mul_le_mul_of_nonneg_left hcomp (by positivity)
          _ = ‖projSp‖ ^ (N - i) * ((1 + ‖projSp p‖) ^ D * ‖iteratedFDeriv ℝ (N - i) (⇑h) (projSp p)‖) := by ring
          _ ≤ ‖projSp‖ ^ (N - i) * ((∑ j ∈ Finset.range (D + 1), (D.choose j : ℝ)) * S_h) :=
              mul_le_mul_of_nonneg_left hbin (by positivity)
          _ = _ := by ring
      calc (1 + ‖p‖) ^ k * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => halfSpaceCutoff m q * Complex.exp (timeExpPhaseCLM w q)) p‖ *
              ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖)
          ≤ (1 + ‖p‖) ^ k * ((N.choose i : ℝ) * (A_i i * (1 + ‖p‖) ^ (d_i i) * Real.exp (-∑ j : Fin m, (w j).re * p j 0)) *
              ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hAi i p) (Nat.cast_nonneg _)) (norm_nonneg _)) (by positivity)
        _ = (N.choose i : ℝ) * A_i i * ((1 + ‖p‖) ^ k * (1 + ‖p‖) ^ (d_i i)) * Real.exp (-∑ j : Fin m, (w j).re * p j 0) *
              ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖ := by ring
        _ ≤ (N.choose i : ℝ) * A_i i * ((1 + ‖projSp p‖) ^ D * ∏ j : Fin m, (1 + |p j 0|) ^ D) *
              Real.exp (-∑ j : Fin m, (w j).re * p j 0) * ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_D (mul_nonneg (Nat.cast_nonneg _) (hAi_nn i))) (Real.exp_pos _).le) (norm_nonneg _)
        _ = (N.choose i : ℝ) * A_i i * ((∏ j : Fin m, (1 + |p j 0|) ^ D) * Real.exp (-∑ j : Fin m, (w j).re * p j 0)) *
              ((1 + ‖projSp p‖) ^ D * ‖iteratedFDeriv ℝ (N - i) (⇑h ∘ ⇑projSp) p‖) := by ring
        _ ≤ (N.choose i : ℝ) * A_i i * C_exp *
              (‖projSp‖ ^ (N - i) * (∑ j ∈ Finset.range (D + 1), (D.choose j : ℝ)) * S_h) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htime_D (mul_nonneg (Nat.cast_nonneg _) (hAi_nn i))) hsp_D
              (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAi_nn i)) hCexp_nn)
        _ = _ := by ring
    · push Not at hp; obtain ⟨j₀, hj₀⟩ := hp
      have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
        isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
      have hev : (⇑(L h) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
          rw [Set.mem_ofPred_eq] at hq; rw [hL_eq]; dsimp only
          rw [halfSpaceCutoff_eq_zero_of_le (j₀ := j₀) (by linarith), zero_mul, zero_mul]
      rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg hCtot_nn hS_nn
  have hcomp : (fun g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ => euclidWaveSchwartz m w hw g) =
      fun g => L (spatialFT4DCLE m g) := funext fun g => by
    change euclidWaveSchwartz m w hw g = euclidWaveSchwartz m w hw ((spatialFT4DCLE m).symm (spatialFT4DCLE m g))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp]; exact hL_cont.comp (spatialFT4DCLE m).continuous

/-! ### Universal Half-Space Uniqueness Criterion from Compactly-Supported `euclidLaplaceFT` -/

/-- **Universal Half-Space Uniqueness from Compactly-Supported `euclidLaplaceFT`:**
if a continuous linear functional `L : SchwartzConfig m →L[ℂ] ℂ` is supported in
`HalfSpaceConfig m = {p | ∀ j, 0 ≤ p j 0}` and vanishes on `euclidLaplaceFT m G` for all
compactly-supported `G` supported in `{ξ | (∀ j, δ ≤ ξ j 0) ∧ ‖ξ‖ ≤ R}` (`δ > 0`),
then `L = 0` on ALL of `SchwartzConfig m`. -/
theorem halfSpace_dist_eq_zero_of_euclidLaplaceFT_eq_zero {m : ℕ}
    (L : SchwartzConfig m →L[ℂ] ℂ)
    (hsuppL : ∀ ψ : SchwartzConfig m, Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m) → L ψ = 0)
    (heq : ∀ (G : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
      (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0),
      L (euclidLaplaceFT m G hδ hR0 hR hsupp) = 0) :
    ∀ ψ : SchwartzConfig m, L ψ = 0 := by
  have hL0 : L = 0 := by
    refine halfSpace_dist_eq_of_euclidWave_eq hsuppL (fun _ _ => rfl) fun τ₀ hτ₀ g => ?_
    simp only [zero_apply]
    let w : Fin m → ℂ := fun j => (τ₀ j : ℂ)
    have hw : w ∈ RightPolytube (Fin m) := fun j => by simpa [w] using hτ₀ j
    -- Step 1: reduce to compactly-supported spatial `g` via `cutBallSpace4D m R * g → g`!
    have hcomp_case (g₀ : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) {R₀ : ℝ} (hR₀0 : 0 ≤ R₀)
        (hg₀ : ∀ y, g₀ y ≠ 0 → ‖y‖ ≤ R₀) :
        L (euclidWaveSchwartz m w hw g₀) = 0 := by
      -- Pick `δ > 0` with `∀ j, 2 * δ ≤ τ₀ j`!
      obtain ⟨δ, hδ, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin m, 2 * δ ≤ τ₀ j := by
        by_cases hm0 : m = 0
        · exact ⟨1, zero_lt_one, fun j => (hm0 ▸ j).elim0⟩
        · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
            Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm0))
          let τ_min : ℝ := Finset.univ.inf' hne τ₀
          have hmin_pos : 0 < τ_min := (Finset.lt_inf'_iff hne).mpr fun j _ => hτ₀ j
          refine ⟨τ_min / 2, half_pos hmin_pos, fun j => ?_⟩
          have hle : τ_min ≤ τ₀ j := Finset.inf'_le τ₀ (Finset.mem_univ j)
          linarith
      let r₀ : ℝ := min 1 δ
      have hr₀_pos : 0 < r₀ := lt_min zero_lt_one hδ
      let I : Type := { t : ℝ // 0 < t }
      let lF : Filter I := comap Subtype.val (𝓝[>] (0 : ℝ))
      have hne : NeBot lF := by
        refine comap_neBot fun s hs => ?_
        rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hs with ⟨b, hb, hsub⟩
        exact ⟨⟨b / 2, half_pos hb⟩, hsub ⟨half_pos hb, half_lt_self hb⟩⟩
      let ψ_w : SchwartzConfig m := euclidWaveSchwartz m w hw g₀
      have hχ_def (e : I) (he : e.1 ≤ r₀) :
          ∃ χ : SchwartzConfig m, L χ = 0 ∧ ∀ p : Fin m → Momentum, χ p = gevreyLaplaceProd m e.1 p * ψ_w p := by
        have heδ : e.1 ≤ δ := he.trans (min_le_right _ _)
        let R_tot : ℝ := max (‖τ₀‖ + 1) R₀
        have hR_tot_nn : 0 ≤ R_tot := le_trans hR₀0 (le_max_right _ _)
        have hG_R : ∀ ξ, timeMollify4D τ₀ e.1 g₀ ξ ≠ 0 → ‖ξ‖ ≤ R_tot := fun ξ hne => by
          have hprod_ne : (∏ j : Fin m, (gevreyScaled1D e.1 (ξ j 0 - τ₀ j) : ℂ)) ≠ 0 := fun h0 => hne (by
            change (∏ j, (gevreyScaled1D e.1 (ξ j 0 - τ₀ j) : ℂ)) * _ = 0; rw [h0, zero_mul])
          have hg_ne : g₀ (fun j a => ξ j a.succ) ≠ 0 := fun h0 => hne (by
            change _ * g₀ (fun j a => ξ j a.succ) = 0; rw [h0, mul_zero])
          refine (pi_norm_le_iff_of_nonneg hR_tot_nn).mpr fun j => (pi_norm_le_iff_of_nonneg hR_tot_nn).mpr fun μ => ?_
          refine Fin.cases ?_ (fun a => ?_) μ
          · rw [Real.norm_eq_abs]
            have hj_lt : |ξ j 0 - τ₀ j| < e.1 / 2 := by
              by_contra hge; push Not at hge
              exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [gevreyScaled1D_eq_zero_of_abs_ge e.2 hge]))
            have hτj : |τ₀ j| ≤ ‖τ₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm τ₀ j
            have hsub := abs_sub_abs_le_abs_sub (ξ j 0) (τ₀ j)
            have he1 : e.1 ≤ 1 := he.trans (min_le_left _ _)
            linarith [le_max_left (‖τ₀‖ + 1) R₀]
          · exact (((norm_le_pi_norm (fun b : Fin 3 => ξ j b.succ) a).trans
              (norm_le_pi_norm (fun (i : Fin m) (b : Fin 3) => ξ i b.succ) j)).trans (hg₀ _ hg_ne)).trans (le_max_right _ _)
        have hG_δ : ∀ ξ, timeMollify4D τ₀ e.1 g₀ ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0 := fun ξ hne j => by
          have hprod_ne : (∏ j : Fin m, (gevreyScaled1D e.1 (ξ j 0 - τ₀ j) : ℂ)) ≠ 0 := fun h0 => hne (by
            change (∏ j, (gevreyScaled1D e.1 (ξ j 0 - τ₀ j) : ℂ)) * _ = 0; rw [h0, zero_mul])
          have hj_lt : |ξ j 0 - τ₀ j| < e.1 / 2 := by
            by_contra hge; push Not at hge
            exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [gevreyScaled1D_eq_zero_of_abs_ge e.2 hge]))
          have hneg := neg_le_abs (ξ j 0 - τ₀ j)
          linarith [hδ_le j]
        refine ⟨euclidLaplaceFT m (timeMollify4D τ₀ e.1 g₀) hδ hR_tot_nn hG_R hG_δ,
          heq _ hδ hR_tot_nn hG_R hG_δ, fun p => ?_⟩
        rw [euclidLaplaceFT_apply, euclidLaplaceRaw_timeMollify4D τ₀ e.2 g₀ hg₀ p]
        dsimp only [ψ_w]; rw [euclidWaveSchwartz_apply]; ring
      let χ (e : I) : SchwartzConfig m := if he : e.1 ≤ r₀ then (hχ_def e he).choose else ψ_w
      have hχ_tendsto : Tendsto χ lF (𝓝 ψ_w) := by
        rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
        intro ⟨k, N⟩ r hr
        choose M_w hMw_nn hMw using fun K n =>
          weighted_deriv_bound_halfSpaceExp_mul_space w hδ.le (fun j => by simp only [w, Complex.ofReal_re]; linarith [hδ_le j])
            (spatialFT4DCLE m g₀) K n
        let C_bnd : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          (if i = 0 then (m : ℝ) * M_w (k + 1) N else (m : ℝ) ^ i * M_w k (N - i))
        have hC_nn : 0 ≤ C_bnd := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (hMw_nn _ _)
          · exact mul_nonneg (by positivity) (hMw_nn _ _))
        let δ₁ : ℝ := min r₀ (r / (C_bnd + 1))
        have hδ₁_pos : 0 < δ₁ := lt_min hr₀_pos (div_pos hr (by linarith))
        refine Filter.mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsGT hδ₁_pos)) fun ⟨ε, hε⟩ hε_mem => ?_
        have he₀ : ε ≤ r₀ := hε_mem.2.le.trans (min_le_left _ _)
        have he1 : ε ≤ 1 := he₀.trans (min_le_left _ _)
        have heδ : ε ≤ δ := he₀.trans (min_le_right _ _)
        have her : ε < r / (C_bnd + 1) := lt_of_lt_of_le hε_mem.2 (min_le_right _ _)
        have hχ_pt : ∀ p, (χ ⟨ε, hε⟩ - ψ_w) p = (gevreyLaplaceProd m ε p - 1) * ψ_w p := fun p => by
          rw [sub_apply]; dsimp only [χ]; rw [dif_pos he₀, (hχ_def ⟨ε, hε⟩ he₀).choose_spec.2 p]; ring
        have hle : SchwartzMap.seminorm ℂ k N (χ ⟨ε, hε⟩ - ψ_w) ≤ ε * C_bnd := by
          refine SchwartzMap.seminorm_le_bound ℂ k N _ (mul_nonneg hε.le hC_nn) fun p => ?_
          by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
          · have hdiff_eq : (⇑(χ ⟨ε, hε⟩ - ψ_w) : (Fin m → Momentum) → ℂ) =
                fun q => (gevreyLaplaceProd m ε q - 1) * ψ_w q := funext hχ_pt
            rw [hdiff_eq]
            have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
              ((contDiff_gevreyLaplaceProd m ε).sub (contDiff_const (c := (1 : ℂ)))) (ψ_w.smooth ⊤) p (WithTop.coe_le_coe.mpr le_top)
            have hexp_le : Real.exp ((ε / 2) * ∑ j : Fin m, |p j 0|) ≤ Real.exp (δ * ∑ j : Fin m, |p j 0|) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) k)).trans ?_
            rw [Finset.mul_sum]; dsimp only [C_bnd]; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi0 : i = 0
            · subst hi0; simp only [↓reduceIte, Nat.sub_zero, norm_iteratedFDeriv_zero]
              have h0 := (norm_gevreyLaplaceProd_sub_one_le (m := m) hε p).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (norm_nonneg p))
              have hpk1 : ‖p‖ ^ k * ‖p‖ ≤ (1 + ‖p‖) ^ (k + 1) := by
                rw [← pow_succ]; exact pow_le_pow_left₀ (norm_nonneg p) (by linarith) (k + 1)
              have hψ_bd := hMw (k + 1) N p hp
              calc ‖p‖ ^ k * ((N.choose 0 : ℝ) * ‖gevreyLaplaceProd m ε p - 1‖ * ‖iteratedFDeriv ℝ N (⇑ψ_w) p‖)
                  ≤ ‖p‖ ^ k * ((N.choose 0 : ℝ) * ((m : ℝ) * ε * Real.exp (δ * ∑ j : Fin m, |p j 0|) * ‖p‖) *
                      ‖iteratedFDeriv ℝ N (⇑ψ_w) p‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
                _ = ε * ((N.choose 0 : ℝ) * (m : ℝ)) *
                      (‖p‖ ^ k * ‖p‖ * ‖iteratedFDeriv ℝ N (⇑ψ_w) p‖ * Real.exp (δ * ∑ j : Fin m, |p j 0|)) := by ring
                _ ≤ ε * ((N.choose 0 : ℝ) * (m : ℝ)) * M_w (k + 1) N :=
                    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hpk1 (norm_nonneg _)) (Real.exp_pos _).le).trans hψ_bd) (by positivity)
                _ = _ := by ring
            · simp only [if_neg hi0]
              have hsub_d : iteratedFDeriv ℝ i (fun q => gevreyLaplaceProd m ε q - 1) p =
                  iteratedFDeriv ℝ i (gevreyLaplaceProd m ε) p := by
                have h1 : iteratedFDeriv ℝ i (fun _ : Fin m → Momentum => (1 : ℂ)) p = 0 := by
                  rw [iteratedFDeriv_const_of_ne hi0 (1 : ℂ), Pi.zero_apply]
                have h2 := iteratedFDeriv_sub_apply (f := gevreyLaplaceProd m ε) (g := fun _ => (1 : ℂ))
                  ((contDiff_gevreyLaplaceProd m ε).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
                  (contDiffAt_const (c := (1 : ℂ))) (x := p) (i := i)
                change iteratedFDeriv ℝ i (gevreyLaplaceProd m ε - fun _ => (1 : ℂ)) p = _
                rw [h2, h1, sub_zero]
              have hi_bd := norm_iteratedFDeriv_gevreyLaplaceProd_le (m := m) hε i p
              rw [mul_pow] at hi_bd
              have hε_pow : ε ^ i ≤ ε :=
                (pow_le_pow_of_le_one hε.le he1 (Nat.one_le_iff_ne_zero.mpr hi0)).trans_eq (pow_one ε)
              have hi_bd2 : ‖iteratedFDeriv ℝ i (fun q => gevreyLaplaceProd m ε q - 1) p‖ ≤
                  (m : ℝ) ^ i * ε * Real.exp (δ * ∑ j : Fin m, |p j 0|) := by
                rw [hsub_d]
                exact hi_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hε_pow (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ i))
                  hexp_le (Real.exp_pos _).le (by positivity))
              have hpk : ‖p‖ ^ k ≤ (1 + ‖p‖) ^ k := pow_le_pow_left₀ (norm_nonneg p) (by linarith) k
              have hψ_bd := hMw k (N - i) p hp
              calc ‖p‖ ^ k * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => gevreyLaplaceProd m ε q - 1) p‖ *
                      ‖iteratedFDeriv ℝ (N - i) (⇑ψ_w) p‖)
                  ≤ ‖p‖ ^ k * ((N.choose i : ℝ) * ((m : ℝ) ^ i * ε * Real.exp (δ * ∑ j : Fin m, |p j 0|)) *
                      ‖iteratedFDeriv ℝ (N - i) (⇑ψ_w) p‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hi_bd2 (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
                _ = ε * ((N.choose i : ℝ) * (m : ℝ) ^ i) *
                      (‖p‖ ^ k * ‖iteratedFDeriv ℝ (N - i) (⇑ψ_w) p‖ * Real.exp (δ * ∑ j : Fin m, |p j 0|)) := by ring
                _ ≤ ε * ((N.choose i : ℝ) * (m : ℝ) ^ i) * M_w k (N - i) :=
                    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hpk (norm_nonneg _)) (Real.exp_pos _).le).trans hψ_bd) (by positivity)
                _ = _ := by ring
          · push Not at hp; obtain ⟨j₀, hj₀⟩ := hp
            have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
              isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
            have hev : (⇑(χ ⟨ε, hε⟩ - ψ_w) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
              Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
                rw [Set.mem_ofPred_eq] at hq; rw [hχ_pt q]; dsimp only [ψ_w]
                rw [euclidWaveSchwartz_apply, halfSpaceCutoff_eq_zero_of_le (j₀ := j₀) (by linarith), zero_mul, zero_mul, mul_zero]
            rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
            exact mul_nonneg hε.le hC_nn
        calc SchwartzMap.seminorm ℂ k N (χ ⟨ε, hε⟩ - ψ_w) ≤ ε * C_bnd := hle
          _ < (r / (C_bnd + 1)) * (C_bnd + 1) := by nlinarith
          _ = r := div_mul_cancel₀ r (by linarith)
      have hlim1 : Tendsto (fun e : I => L (χ e)) lF (𝓝 (L ψ_w)) := (L.continuous.tendsto ψ_w).comp hχ_tendsto
      have hlim2 : Tendsto (fun e : I => L (χ e)) lF (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        refine Filter.mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsGT hr₀_pos)) fun ⟨ε, hε⟩ hε_mem => ?_
        rw [Set.mem_ofPred_eq]; dsimp only [χ]; rw [dif_pos hε_mem.2.le, (hχ_def ⟨ε, hε⟩ hε_mem.2.le).choose_spec.1]
      have _ : NeBot lF := hne
      exact tendsto_nhds_unique hlim1 hlim2
    -- Step 2: approximate general `g` by `cutBallSpace4D m R * g → g` as `R → ∞`!
    have hlim_R : Tendsto (fun R : ℕ => L (euclidWaveSchwartz m w hw (SchwartzMap.smulLeftCLM ℂ (cutBallSpace4D m R) g)))
        atTop (𝓝 (L (euclidWaveSchwartz m w hw g))) :=
      ((L.continuous.comp (continuous_euclidWaveSchwartz w hw)).tendsto g).comp (tendsto_cutBallSpace4D_smul m g)
    have hzero_R (R : ℕ) : L (euclidWaveSchwartz m w hw (SchwartzMap.smulLeftCLM ℂ (cutBallSpace4D m R) g)) = 0 :=
      hcomp_case (SchwartzMap.smulLeftCLM ℂ (cutBallSpace4D m R) g) (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ R)
        fun y hne => by
          by_contra hgt; push Not at hgt
          exact hne (by
            rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBallSpace4D m R), smul_eq_mul,
              cutBallSpace4D_eq_zero_of_norm_gt hgt, zero_mul])
    simp_rw [hzero_R] at hlim_R
    exact tendsto_nhds_unique hlim_R tendsto_const_nhds
  intro ψ; rw [hL0]; rfl

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
