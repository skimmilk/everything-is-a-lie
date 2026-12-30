/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.DeconvolutionTubeSymm4D

/-!
# Regularization Convolution Consistency (`regMomDist4D_regMult4DCLM_symm`)

Proves that for any two regularization scales `ε₁, ε₂ ∈ (0, 1]` and ALL `ψ : SchwartzConfig m`:
```lean
regMomDist4D E m hε₁ hε₁1 (regMult4DCLM m hε₂ ψ) =
regMomDist4D E m hε₂ hε₂1 (regMult4DCLM m hε₁ ψ)
```
by evaluating `regMomDist4D E m hε₁ hε₁1 (regMult4DCLM m hε₂ (euclidWaveSchwartz m τ g))` via
`timeDiffOp4D_eval_integral_on_open` and Fubini, applying `regTube4D_conv_symm`, and upgrading from
all `(τ, g)` to all `ψ : SchwartzConfig m` via `halfSpace_dist_eq_of_euclidWave_eq`.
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
open scoped BigOperators Classical

noncomputable section

/-- Exact evaluation of `regMomDist4D E m hε₁ hε₁1 (regMult4DCLM m hε₂ (euclidWaveSchwartz m τ g))`
as the spatial pairing against the `regBumpWeight m ε₂`-convolved `regTube4D E m ε₁`! -/
theorem regMomDist4D_regMult4DCLM_euclidWave (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂)
    (τ : Fin m → ℝ) (hτ : ∀ j, 0 < τ j) (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) :
    regMomDist4D E m hε₁ hε₁1
        (regMult4DCLM m hε₂ (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (real_mem_rightPolytube hτ) g)) =
      ∫ y : Fin m → Fin 3 → ℝ, g y *
        ∫ u : Fin (m + 1) → Momentum,
          (regBumpWeight m ε₂ u : ℂ) *
            regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) (y + shiftedDeltaY u) := by
  let ψ : SchwartzConfig m :=
    regMult4DCLM m hε₂ (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (real_mem_rightPolytube hτ) g)
  let U : Set (Fin m → Momentum) := {p : Fin m → Momentum | ∀ j : Fin m, -1 < p j 0}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ j : Fin m, {p : Fin m → Momentum | -1 < p j 0} := by ext p; simp [U]
    rw [heq]; exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply j))
  have ha_cont : Continuous (fun u : Fin (m + 1) → Momentum => shiftedTau ε₂ τ u) := by
    refine continuous_pi fun j => ?_; unfold shiftedTau; fun_prop
  have hdy_cont : Continuous (fun u : Fin (m + 1) → Momentum => shiftedDeltaY u) := by
    refine continuous_pi fun j => continuous_pi fun b => ?_; unfold shiftedDeltaY; fun_prop
  let c (u : Fin (m + 1) → Momentum) (p_sp : Fin m → Fin 3 → ℝ) : ℂ :=
    spatialFT4DCLE m g p_sp * Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * shiftedDeltaY u j b : ℝ) : ℂ))
  have hc_cont (p_sp : Fin m → Fin 3 → ℝ) : Continuous (fun u => c u p_sp) := by
    refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun b _ => Complex.continuous_ofReal.comp ?_)))
    exact continuous_const.mul ((continuous_apply b).comp ((continuous_apply j).comp hdy_cont))
  have hψ_eq : ∀ p ∈ U, ψ p = ∫ u : Fin (m + 1) → Momentum,
      (regBumpWeight m ε₂ u : ℂ) * c u (fun j b => p j b.succ) *
        Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p j 0 : ℂ)) := fun p hp => by
    dsimp only [ψ]
    rw [regMult4DCLM_apply, euclidWaveSchwartz_apply, halfSpaceCutoff_eq_one (fun j => (hp j).le),
      one_mul, one_mul, regMult4D, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only [c]
    have hexp : Complex.exp (regMultPhase m ε₂ u p) * Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ)) =
        Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p j b.succ * shiftedDeltaY u j b : ℝ) : ℂ)) *
        Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p j 0 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [regMultPhase_apply]
      have h1 : -(∑ j : Fin m, ((ε₂ + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ)) +
          -(∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ)) =
          -∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p j 0 : ℂ) := by
        rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; simp only [shiftedTau]; push_cast; ring
      have h2 : ∑ j : Fin m, ∑ b : Fin 3, ((u j.succ b.succ - u j.castSucc b.succ : ℝ) : ℂ) * (p j b.succ : ℂ) =
          ∑ j : Fin m, ∑ b : Fin 3, ((p j b.succ * shiftedDeltaY u j b : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [shiftedDeltaY]; push_cast; ring
      rw [h2]; linear_combination h1
    calc (regBumpWeight m ε₂ u : ℂ) * Complex.exp (regMultPhase m ε₂ u p) *
          (Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ)) * spatialFT4DCLE m g fun j a => p j a.succ)
        = (regBumpWeight m ε₂ u : ℂ) * spatialFT4DCLE m g (fun j a => p j a.succ) *
          (Complex.exp (regMultPhase m ε₂ u p) * Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ))) := by ring
      _ = _ := by rw [hexp]; ring
  have hTD := timeDiffOp4D_eval_integral_on_open (regTubeP E m) hε₂ hU_open (shiftedTau ε₂ τ) ha_cont c hc_cont hψ_eq
  let M_u : ℝ := ∏ j : Fin m, (1 + |τ j| + 2 * ε₂) ^ (regTubeP E m + 2)
  have hMu_nn : 0 ≤ M_u := Finset.prod_nonneg fun _ _ => by positivity
  have hMu_pr (u : Fin (m + 1) → Momentum) (hu : ‖u‖ ≤ ε₂ / 2) :
      ∏ j : Fin m, ‖(1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)‖ ≤ M_u := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg
      (by linarith [shiftedTau_pos hτ hu j])]
    have h1 := abs_le.mp (show |u j.succ 0| ≤ ε₂ / 2 by
      simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.succ) 0).trans (norm_le_pi_norm u j.succ)).trans hu)
    have h2 := abs_le.mp (show |u j.castSucc 0| ≤ ε₂ / 2 by
      simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.castSucc) 0).trans (norm_le_pi_norm u j.castSucc)).trans hu)
    unfold shiftedTau; linarith [le_abs_self (τ j)]
  -- Step 1: Compute `spatialInvFT4D` on `E_vec ≥ 0` by Fubini between `p_sp` and `u`.
  have hinv_ft (E_vec : Fin m → ℝ) (hnn : ∀ j, 0 ≤ E_vec j) (y : Fin m → Fin 3 → ℝ) :
      spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) E_vec y =
        ∫ u : Fin (m + 1) → Momentum,
          (regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) * g (y - shiftedDeltaY u) := by
    unfold spatialInvFT4D
    have hrew : (∫ p_sp : Fin m → Fin 3 → ℝ,
        timeDiffOp4D m (regTubeP E m) ψ (joinTimeSpace4D m E_vec p_sp) *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) =
        ∫ p_sp : Fin m → Fin 3 → ℝ, ∫ u : Fin (m + 1) → Momentum,
          (regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) *
            (spatialFT4DCLE m (transSpaceSchwartz m (shiftedDeltaY u) g) p_sp *
              Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) := by
      refine integral_congr_ae (ae_of_all _ fun p_sp => ?_)
      dsimp only
      have hmem : joinTimeSpace4D m E_vec p_sp ∈ U := fun j => by
        show -1 < joinTimeSpace4D m E_vec p_sp j 0
        change -1 < E_vec j; linarith [hnn j]
      rw [hTD _ hmem, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      have hsp : (fun j b => joinTimeSpace4D m E_vec p_sp j b.succ) = p_sp := rfl
      have ht0 : ∀ j, joinTimeSpace4D m E_vec p_sp j 0 = E_vec j := fun _ => rfl
      simp_rw [hsp, ht0, spatialFT4DCLE_transSpaceSchwartz, c]; ring
    rw [hrew]
    have hint_fub : Integrable (Function.uncurry fun (p_sp : Fin m → Fin 3 → ℝ) (u : Fin (m + 1) → Momentum) =>
        (regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
          Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) *
          (spatialFT4DCLE m (transSpaceSchwartz m (shiftedDeltaY u) g) p_sp *
            Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))))
        (volume.prod volume) := by
      have hcont_j : Continuous (Function.uncurry fun (p_sp : Fin m → Fin 3 → ℝ) (u : Fin (m + 1) → Momentum) =>
          (regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) *
            (spatialFT4DCLE m (transSpaceSchwartz m (shiftedDeltaY u) g) p_sp *
              Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)))) := by
        have heq : (Function.uncurry fun (p_sp : Fin m → Fin 3 → ℝ) (u : Fin (m + 1) → Momentum) =>
            (regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
              Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) *
              (spatialFT4DCLE m (transSpaceSchwartz m (shiftedDeltaY u) g) p_sp *
                Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)))) =
            fun q => (regBumpWeight m ε₂ q.2 : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ q.2 j : ℂ)) ^ (regTubeP E m + 2)) *
              Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ q.2 j : ℂ) * (E_vec j : ℂ)) *
              (spatialFT4DCLE m g q.1 *
                Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((q.1 j b * shiftedDeltaY q.2 j b : ℝ) : ℂ)) *
                Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((q.1 j a * y j a : ℝ) : ℂ))) :=
          funext fun q => by simp [Function.uncurry, spatialFT4DCLE_transSpaceSchwartz]
        rw [heq]
        refine ((((Complex.continuous_ofReal.comp ((regBumpWeight_continuous ε₂).comp continuous_snd)).mul
          (continuous_finsetProd _ fun j _ => (continuous_const.add (Complex.continuous_ofReal.comp
            (((continuous_apply j).comp ha_cont).comp continuous_snd))).pow _)).mul
          (Complex.continuous_exp.comp (Continuous.neg (continuous_finsetSum _ fun j _ =>
            (Complex.continuous_ofReal.comp (((continuous_apply j).comp ha_cont).comp continuous_snd)).mul continuous_const)))).mul ?_)
        refine (((spatialFT4DCLE m g).continuous.comp continuous_fst).mul ?_).mul ?_
        · refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
            continuous_finsetSum _ fun b _ => Complex.continuous_ofReal.comp
              (((continuous_apply b).comp ((continuous_apply j).comp continuous_fst)).mul
                ((continuous_apply b).comp ((continuous_apply j).comp (hdy_cont.comp continuous_snd))))))
        · fun_prop
      have hft_int : Integrable (fun p_sp : Fin m → Fin 3 → ℝ => ‖spatialFT4DCLE m g p_sp‖) volume := by
        let C_ft : ℝ := (2 : ℝ) ^ (6 * m) *
          (SchwartzMap.seminorm ℂ 0 0 (spatialFT4DCLE m g) + SchwartzMap.seminorm ℂ (6 * m) 0 (spatialFT4DCLE m g))
        refine ((integrable_inv_one_add_norm_pow_six_mul m).const_mul C_ft).mono'
          (spatialFT4DCLE m g).continuous.norm.aestronglyMeasurable (ae_of_all _ fun p_sp => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _), inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact norm_schwartz_space_decay (spatialFT4DCLE m g) (6 * m) p_sp
      have hdom : Integrable (fun q : (Fin m → Fin 3 → ℝ) × (Fin (m + 1) → Momentum) =>
          ‖spatialFT4DCLE m g q.1‖ * (M_u * regBumpWeight m ε₂ q.2)) (volume.prod volume) :=
        Integrable.mul_prod (f := fun p_sp => ‖spatialFT4DCLE m g p_sp‖)
          (g := fun u => M_u * regBumpWeight m ε₂ u)
          hft_int ((regBumpWeight_integrable hε₂).const_mul M_u)
      refine hdom.mono' hcont_j.aestronglyMeasurable (ae_of_all _ fun ⟨p_sp, u⟩ => ?_)
      dsimp only [Function.uncurry]
      by_cases hu : ‖u‖ ≤ ε₂ / 2
      · rw [spatialFT4DCLE_transSpaceSchwartz, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (regBumpWeight_nonneg hε₂ u), norm_prod]
        have he1 : ‖Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * shiftedDeltaY u j b : ℝ) : ℂ))‖ = 1 := by
          rw [show -I * ∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * shiftedDeltaY u j b : ℝ) : ℂ) =
              ((-(∑ j : Fin m, ∑ b : Fin 3, p_sp j b * shiftedDeltaY u j b) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have he2 : ‖Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))‖ = 1 := by
          rw [show I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ) =
              ((∑ j : Fin m, ∑ a : Fin 3, p_sp j a * y j a : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have he0 : ‖Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ))‖ ≤ 1 := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum]
          refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ => ?_))
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact mul_nonneg (shiftedTau_pos hτ hu j).le (hnn j)
        rw [he1, he2, mul_one, mul_one]
        have h1 := mul_le_mul (hMu_pr u hu) he0 (norm_nonneg _) (by positivity)
        rw [mul_one] at h1
        calc regBumpWeight m ε₂ u * (∏ j : Fin m, ‖(1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)‖) *
              ‖Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ))‖ * ‖spatialFT4DCLE m g p_sp‖
            = regBumpWeight m ε₂ u * ((∏ j : Fin m, ‖(1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)‖) *
              ‖Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ))‖) * ‖spatialFT4DCLE m g p_sp‖ := by ring
          _ ≤ regBumpWeight m ε₂ u * M_u * ‖spatialFT4DCLE m g p_sp‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (regBumpWeight_nonneg hε₂ u)) (norm_nonneg _)
          _ = ‖spatialFT4DCLE m g p_sp‖ * (M_u * regBumpWeight m ε₂ u) := by ring
      · push Not at hu
        rw [regBumpWeight_eq_zero_of_norm_ge hε₂ hu.le]; simp
    rw [MeasureTheory.integral_integral_swap hint_fub, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [integral_const_mul]
    have hinv := spatialFT4DCLE_inversion (transSpaceSchwartz m (shiftedDeltaY u) g) y
    have hg_tr : transSpaceSchwartz m (shiftedDeltaY u) g y = g (y - shiftedDeltaY u) := rfl
    rw [hg_tr] at hinv
    calc (((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ : ℂ) *
          ((regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) *
            ∫ p_sp : Fin m → Fin 3 → ℝ, spatialFT4DCLE m (transSpaceSchwartz m (shiftedDeltaY u) g) p_sp *
              Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)))
        = (regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) *
          ((((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ : ℂ) *
            ∫ p_sp : Fin m → Fin 3 → ℝ, spatialFT4DCLE m (transSpaceSchwartz m (shiftedDeltaY u) g) p_sp *
              Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hinv]
  -- Step 2: Plug `hinv_ft` into `regMomDist4D_apply` and swap `∫ (E_vec, y)` with `∫ u`.
  rw [regMomDist4D_apply]
  have houter : (∫ p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      regDensity4D E m ε₁ hε₁ p.1 p.2 * spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) p.1 p.2
      ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))) =
      ∫ p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ), (∫ u : Fin (m + 1) → Momentum,
        regDensity4D E m ε₁ hε₁ p.1 p.2 *
          ((regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p.1 j : ℂ)) * g (p.2 - shiftedDeltaY u)))
      ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := by
    refine integral_congr_ae (ae_of_all _ fun ⟨E_vec, y⟩ => ?_)
    dsimp only
    by_cases hnn : ∀ j, 0 ≤ E_vec j
    · rw [hinv_ft E_vec hnn y, ← integral_const_mul]
    · push Not at hnn; rcases hnn with ⟨j₀, hj₀⟩
      rw [regDensity4D_eq_zero_of_neg E m hε₁ hε₁1 hj₀ y, zero_mul]; simp
  change (∫ p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      regDensity4D E m ε₁ hε₁ p.1 p.2 * spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) p.1 p.2
      ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))) = _
  rw [houter]
  let K_y : ℕ := m * regTubeQ E m + 6 * m
  have hint_joint : Integrable (Function.uncurry fun (p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) (u : Fin (m + 1) → Momentum) =>
      regDensity4D E m ε₁ hε₁ p.1 p.2 *
        ((regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
          Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p.1 j : ℂ)) * g (p.2 - shiftedDeltaY u)))
      (((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))).prod volume) := by
    obtain ⟨C_d, hCd_nn, hCd⟩ := norm_regDensity4D_le E m
    let C_g : ℝ := (1 + ε₂) ^ K_y * (2 : ℝ) ^ K_y * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ K_y 0 g)
    have hCg_nn : 0 ≤ C_g := mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    have hE_int : Integrable (fun E_vec : Fin m → ℝ =>
        ∏ j : Fin m, ((1 + |E_vec j|) ^ (regTubeM E m + 1) * Real.exp (-(τ j) * |E_vec j|))) volume := by
      have hE_j (j : Fin m) : Integrable (fun t : ℝ =>
          (1 + |t|) ^ (regTubeM E m + 1) * Real.exp (-(τ j) * |t|)) volume := by
        obtain ⟨C_j, _, hCj⟩ := one_add_abs_pow_mul_exp_neg_le (hτ j) (regTubeM E m + 3)
        refine (integrable_inv_one_add_abs_sq.const_mul C_j).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
        have hpos : (0 : ℝ) < 1 + |t| := by positivity
        have h1 := hCj |t| (by linarith [abs_nonneg t])
        rw [abs_abs] at h1
        calc (1 + |t|) ^ (regTubeM E m + 1) * Real.exp (-τ j * |t|)
            = ((1 + |t|) ^ (regTubeM E m + 3) * Real.exp (-τ j * |t|)) * (1 + |t|)⁻¹ ^ 2 := by
              rw [show regTubeM E m + 3 = (regTubeM E m + 1) + 2 by omega,
                pow_add (1 + |t|) (regTubeM E m + 1) 2, inv_pow]; field_simp [hpos.ne']
          _ ≤ C_j * (1 + |t|)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by simpa [neg_mul] using h1) (by positivity)
      exact Integrable.fintype_prod hE_j
    have hdom_Ey : Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
        (∏ j : Fin m, ((1 + |p.1 j|) ^ (regTubeM E m + 1) * Real.exp (-(τ j) * |p.1 j|))) *
          (1 + ‖p.2‖)⁻¹ ^ (6 * m)) (volume.prod volume) :=
      Integrable.mul_prod
        (f := fun E_vec : Fin m → ℝ => ∏ j : Fin m, ((1 + |E_vec j|) ^ (regTubeM E m + 1) * Real.exp (-(τ j) * |E_vec j|)))
        (g := fun y : Fin m → Fin 3 → ℝ => (1 + ‖y‖)⁻¹ ^ (6 * m)) hE_int (integrable_inv_one_add_norm_pow_six_mul m)
    have hdom : Integrable (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin (m + 1) → Momentum) =>
        ((∏ j : Fin m, ((1 + |q.1.1 j|) ^ (regTubeM E m + 1) * Real.exp (-(τ j) * |q.1.1 j|))) *
          (1 + ‖q.1.2‖)⁻¹ ^ (6 * m)) * (C_d * ε₁⁻¹ ^ regTubeN E m * M_u * C_g * regBumpWeight m ε₂ q.2))
        ((volume.prod volume).prod volume) :=
      Integrable.mul_prod
        (f := fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
          (∏ j : Fin m, ((1 + |p.1 j|) ^ (regTubeM E m + 1) * Real.exp (-(τ j) * |p.1 j|))) * (1 + ‖p.2‖)⁻¹ ^ (6 * m))
        (g := fun u => C_d * ε₁⁻¹ ^ regTubeN E m * M_u * C_g * regBumpWeight m ε₂ u)
        hdom_Ey ((regBumpWeight_integrable hε₂).const_mul _)
    have hcont_joint : Continuous (Function.uncurry fun (p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) (u : Fin (m + 1) → Momentum) =>
        regDensity4D E m ε₁ hε₁ p.1 p.2 *
          ((regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p.1 j : ℂ)) * g (p.2 - shiftedDeltaY u))) := by
      refine ((continuous_regDensity4D E m hε₁ hε₁1).comp continuous_fst).mul ?_
      refine ((((Complex.continuous_ofReal.comp ((regBumpWeight_continuous ε₂).comp continuous_snd)).mul
        (continuous_finsetProd _ fun j _ => (continuous_const.add (Complex.continuous_ofReal.comp
          (((continuous_apply j).comp ha_cont).comp continuous_snd))).pow _)).mul
        (Complex.continuous_exp.comp (Continuous.neg (continuous_finsetSum _ fun j _ =>
          (Complex.continuous_ofReal.comp (((continuous_apply j).comp ha_cont).comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_fst.comp continuous_fst))))))).mul ?_)
      exact g.continuous.comp ((continuous_snd.comp continuous_fst).sub (hdy_cont.comp continuous_snd))
    refine hdom.mono' hcont_joint.aestronglyMeasurable (ae_of_all _ fun ⟨⟨E_vec, y⟩, u⟩ => ?_)
    dsimp only [Function.uncurry]
    by_cases hu : ‖u‖ ≤ ε₂ / 2
    · by_cases hnn : ∀ j, 0 ≤ E_vec j
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (regBumpWeight_nonneg hε₂ u), norm_prod]
        have hd_bd := hCd hε₁ hε₁1 E_vec y
        have hexp_bd : ‖Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ))‖ ≤
            ∏ j : Fin m, Real.exp (-(τ j) * |E_vec j|) := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib, ← Real.exp_sum]
          refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ => ?_)
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_of_nonneg (hnn j)]
          nlinarith [shiftedTau_ge τ hu j, hnn j]
        have hg_bd : ‖g (y - shiftedDeltaY u)‖ ≤ C_g * (1 + ‖y‖)⁻¹ ^ K_y := by
          have hy_le : 1 + ‖y‖ ≤ (1 + ε₂) * (1 + ‖y - shiftedDeltaY u‖) := by
            have htri : ‖y‖ ≤ ‖y - shiftedDeltaY u‖ + ‖shiftedDeltaY u‖ := by
              simpa using norm_add_le (y - shiftedDeltaY u) (shiftedDeltaY u)
            nlinarith [norm_nonneg (y - shiftedDeltaY u), norm_shiftedDeltaY_le hε₂ hu]
          have hpos_y : (0 : ℝ) < (1 + ‖y‖) ^ K_y := by positivity
          rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos_y]
          calc ‖g (y - shiftedDeltaY u)‖ * (1 + ‖y‖) ^ K_y
              ≤ ‖g (y - shiftedDeltaY u)‖ * ((1 + ε₂) * (1 + ‖y - shiftedDeltaY u‖)) ^ K_y :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy_le _) (norm_nonneg _)
            _ = (1 + ε₂) ^ K_y * ((1 + ‖y - shiftedDeltaY u‖) ^ K_y * ‖g (y - shiftedDeltaY u)‖) := by rw [mul_pow]; ring
            _ ≤ C_g := by
                dsimp only [C_g]; rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (norm_schwartz_space_decay g K_y (y - shiftedDeltaY u)) (by positivity)
        have hy_prod : (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * (1 + ‖y‖)⁻¹ ^ K_y ≤ (1 + ‖y‖)⁻¹ ^ (6 * m) := by
          have h1 : ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m ≤ (1 + ‖y‖) ^ (m * regTubeQ E m) := by
            calc ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m
                ≤ ∏ _j : Fin m, (1 + ‖y‖) ^ regTubeQ E m := Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
                  pow_le_pow_left₀ (by positivity) (by linarith [norm_le_pi_norm y j]) _
              _ = (1 + ‖y‖) ^ (m * regTubeQ E m) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
          have hpos_y : (0 : ℝ) < 1 + ‖y‖ := by positivity
          calc (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * (1 + ‖y‖)⁻¹ ^ K_y
              ≤ (1 + ‖y‖) ^ (m * regTubeQ E m) * (1 + ‖y‖)⁻¹ ^ K_y := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 + ‖y‖)⁻¹ ^ (6 * m) := by
                dsimp only [K_y]; rw [pow_add ((1 + ‖y‖)⁻¹), ← mul_assoc, ← mul_pow,
                  mul_inv_cancel₀ hpos_y.ne', one_pow, one_mul]
        have hstep1 := mul_le_mul hd_bd (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMu_pr u hu)
          (regBumpWeight_nonneg hε₂ u)) hexp_bd (norm_nonneg _) (mul_nonneg (regBumpWeight_nonneg hε₂ u) hMu_nn))
          hg_bd (norm_nonneg _) (mul_nonneg (mul_nonneg (regBumpWeight_nonneg hε₂ u) hMu_nn)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
          (mul_nonneg (mul_nonneg (mul_nonneg (regBumpWeight_nonneg hε₂ u)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg hCd_nn (by positivity))
            (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => by positivity))
        refine hstep1.trans ?_
        have hE_comb : (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) * (∏ j : Fin m, Real.exp (-τ j * |E_vec j|)) =
            ∏ j : Fin m, ((1 + |E_vec j|) ^ (regTubeM E m + 1) * Real.exp (-τ j * |E_vec j|)) :=
          (Finset.prod_mul_distrib).symm
        have hrearr :
            (C_d * ε₁⁻¹ ^ regTubeN E m * (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
              (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m)) *
            (regBumpWeight m ε₂ u * M_u * (∏ j : Fin m, Real.exp (-τ j * |E_vec j|)) * (C_g * (1 + ‖y‖)⁻¹ ^ K_y)) =
            ((∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) * (∏ j : Fin m, Real.exp (-τ j * |E_vec j|))) *
            ((∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * (1 + ‖y‖)⁻¹ ^ K_y) *
            (C_d * ε₁⁻¹ ^ regTubeN E m * M_u * C_g * regBumpWeight m ε₂ u) := by ring
        rw [hrearr, hE_comb]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_prod (Finset.prod_nonneg fun _ _ => by positivity))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd_nn (by positivity)) hMu_nn) hCg_nn)
            (regBumpWeight_nonneg hε₂ u))
      · push Not at hnn; rcases hnn with ⟨j₀, hj₀⟩
        rw [regDensity4D_eq_zero_of_neg E m hε₁ hε₁1 hj₀ y, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd_nn (by positivity)) hMu_nn) hCg_nn)
            (regBumpWeight_nonneg hε₂ u))
    · push Not at hu
      rw [regBumpWeight_eq_zero_of_norm_ge hε₂ hu.le]; simp
  rw [MeasureTheory.integral_integral_swap hint_joint]
  -- Step 3: Evaluate the inner `(E_vec, y)` integral for a.e. `u`, then swap `∫ u` and `∫ y`!
  have hae_u : ∀ᵐ u : Fin (m + 1) → Momentum ∂volume,
      (∫ p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
        regDensity4D E m ε₁ hε₁ p.1 p.2 *
          ((regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p.1 j : ℂ)) * g (p.2 - shiftedDeltaY u))
        ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))) =
      ∫ y : Fin m → Fin 3 → ℝ, g y * ((regBumpWeight m ε₂ u : ℂ) *
        regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) (y + shiftedDeltaY u)) := by
    filter_upwards [hint_joint.swap.prod_right_ae] with u hu_int
    by_cases hu : ‖u‖ ≤ ε₂ / 2
    · have hu_int' : Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
          regDensity4D E m ε₁ hε₁ p.1 p.2 *
            ((regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
              Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (p.1 j : ℂ)) * g (p.2 - shiftedDeltaY u)))
          ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := hu_int
      rw [MeasureTheory.integral_prod_symm _ hu_int']
      have hw_mem : (fun j : Fin m => (shiftedTau ε₂ τ u j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by
        simpa using shiftedTau_pos hτ hu j
      have hy_eq : (∫ y : Fin m → Fin 3 → ℝ, ∫ E_vec : Fin m → ℝ,
          regDensity4D E m ε₁ hε₁ E_vec y *
            ((regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (shiftedTau ε₂ τ u j : ℂ)) ^ (regTubeP E m + 2)) *
              Complex.exp (-∑ j : Fin m, (shiftedTau ε₂ τ u j : ℂ) * (E_vec j : ℂ)) * g (y - shiftedDeltaY u))) =
          ∫ y : Fin m → Fin 3 → ℝ, g (y - shiftedDeltaY u) * ((regBumpWeight m ε₂ u : ℂ) *
            regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) y) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [regTube4D_eq_laplace_regDensity4D E m hε₁ hε₁1 hw_mem y, ← integral_const_mul, ← integral_const_mul,
          ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun E_vec => ?_); ring
      rw [hy_eq]
      have hsh := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (Fin m → Fin 3 → ℝ)))
        (fun y : Fin m → Fin 3 → ℝ => g y * ((regBumpWeight m ε₂ u : ℂ) *
          regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) (y + shiftedDeltaY u))) (shiftedDeltaY u)
      rw [← hsh]; refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only; rw [sub_add_cancel]
    · push Not at hu
      rw [regBumpWeight_eq_zero_of_norm_ge hε₂ hu.le]; simp
  rw [integral_congr_ae hae_u]
  -- Swap `∫ u` and `∫ y`!
  have hint_uy : Integrable (Function.uncurry fun (u : Fin (m + 1) → Momentum) (y : Fin m → Fin 3 → ℝ) =>
      g y * ((regBumpWeight m ε₂ u : ℂ) *
        regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) (y + shiftedDeltaY u)))
      (volume.prod volume) := by
    let C_t : ℝ := regTubeC E m * ε₁⁻¹ ^ regTubeN E m *
      (∏ j : Fin m, ((1 + (|τ j| + 2 * ε₂)) ^ regTubeP E m * (1 + (τ j)⁻¹) ^ regTubeM E m)) *
      (1 + ε₂) ^ (m * regTubeQ E m)
    have hCt_nn : 0 ≤ C_t :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith [regTubeC_ge_one E m]) (by positivity))
        (Finset.prod_nonneg fun j _ => mul_nonneg (by positivity)
          (pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (hτ j).le)) _))) (by positivity)
    let C_g' : ℝ := (2 : ℝ) ^ K_y * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ K_y 0 g)
    have hCg'_nn : 0 ≤ C_g' := mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    have hdom_uy : Integrable (fun q : (Fin (m + 1) → Momentum) × (Fin m → Fin 3 → ℝ) =>
        (C_t * C_g' * regBumpWeight m ε₂ q.1) * (1 + ‖q.2‖)⁻¹ ^ (6 * m)) (volume.prod volume) :=
      Integrable.mul_prod (f := fun u => C_t * C_g' * regBumpWeight m ε₂ u)
        (g := fun y => (1 + ‖y‖)⁻¹ ^ (6 * m))
        ((regBumpWeight_integrable hε₂).const_mul _) (integrable_inv_one_add_norm_pow_six_mul m)
    have hmeas_uy : AEStronglyMeasurable (Function.uncurry fun (u : Fin (m + 1) → Momentum) (y : Fin m → Fin 3 → ℝ) =>
        g y * ((regBumpWeight m ε₂ u : ℂ) *
          regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) (y + shiftedDeltaY u)))
        (volume.prod volume) :=
      ((g.continuous.comp continuous_snd).mul
        (continuous_regBumpWeight_mul_regTube4D E m hε₁ hε₁1 hε₂ hτ)).aestronglyMeasurable
    refine hdom_uy.mono' hmeas_uy (ae_of_all _ fun ⟨u, y⟩ => ?_)
    dsimp only [Function.uncurry]
    by_cases hu : ‖u‖ ≤ ε₂ / 2
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (regBumpWeight_nonneg hε₂ u)]
      have hw_mem : (fun j : Fin m => (shiftedTau ε₂ τ u j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by
        simpa using shiftedTau_pos hτ hu j
      have ht_bd : ‖regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) (y + shiftedDeltaY u)‖ ≤
          C_t * (1 + ‖y‖) ^ (m * regTubeQ E m) := by
        refine (norm_regTube4D_le_params E m hε₁ hε₁1 hw_mem (y + shiftedDeltaY u)).trans ?_
        have hprod_le : (∏ j : Fin m, ((1 + ‖(shiftedTau ε₂ τ u j : ℂ)‖) ^ regTubeP E m *
            (1 + ((shiftedTau ε₂ τ u j : ℂ).re)⁻¹) ^ regTubeM E m * (1 + ‖(y + shiftedDeltaY u) j‖) ^ regTubeQ E m)) ≤
            (∏ j : Fin m, ((1 + (|τ j| + 2 * ε₂)) ^ regTubeP E m * (1 + (τ j)⁻¹) ^ regTubeM E m)) *
            ((1 + ε₂) ^ (m * regTubeQ E m) * (1 + ‖y‖) ^ (m * regTubeQ E m)) := by
          rw [Finset.prod_mul_distrib]
          refine mul_le_mul (Finset.prod_le_prod (fun j _ => by
            have hre_nn : 0 ≤ ((shiftedTau ε₂ τ u j : ℂ).re)⁻¹ := inv_nonneg.mpr (by simpa using (shiftedTau_pos hτ hu j).le)
            exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) fun j _ => ?_) ?_
            (Finset.prod_nonneg fun _ _ => by positivity)
            (Finset.prod_nonneg fun j _ => mul_nonneg (by positivity)
              (pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (hτ j).le)) _))
          · have h1 : ‖(shiftedTau ε₂ τ u j : ℂ)‖ ≤ |τ j| + 2 * ε₂ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (shiftedTau_pos hτ hu j).le]
              have ha := abs_le.mp (show |u j.succ 0| ≤ ε₂ / 2 by
                simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.succ) 0).trans (norm_le_pi_norm u j.succ)).trans hu)
              have hb := abs_le.mp (show |u j.castSucc 0| ≤ ε₂ / 2 by
                simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.castSucc) 0).trans (norm_le_pi_norm u j.castSucc)).trans hu)
              unfold shiftedTau; linarith [le_abs_self (τ j)]
            have hre_nn : 0 ≤ ((shiftedTau ε₂ τ u j : ℂ).re)⁻¹ := inv_nonneg.mpr (by simpa using (shiftedTau_pos hτ hu j).le)
            have h2 : ((shiftedTau ε₂ τ u j : ℂ).re)⁻¹ ≤ (τ j)⁻¹ := by
              rw [Complex.ofReal_re]; exact inv_anti₀ (hτ j) (shiftedTau_ge τ hu j)
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
              (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _) (by positivity)
          · calc ∏ j : Fin m, (1 + ‖(y + shiftedDeltaY u) j‖) ^ regTubeQ E m
                ≤ ∏ _j : Fin m, ((1 + ε₂) * (1 + ‖y‖)) ^ regTubeQ E m :=
                  Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (by positivity) (by
                    have htri : ‖(y + shiftedDeltaY u) j‖ ≤ ‖y‖ + ε₂ :=
                      ((norm_add_le (y j) (shiftedDeltaY u j)).trans (add_le_add (norm_le_pi_norm y j)
                        ((norm_le_pi_norm (shiftedDeltaY u) j).trans (norm_shiftedDeltaY_le hε₂ hu))))
                    nlinarith [norm_nonneg y]) _
              _ = ((1 + ε₂) * (1 + ‖y‖)) ^ (m * regTubeQ E m) := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (regTubeQ E m) m]
              _ = (1 + ε₂) ^ (m * regTubeQ E m) * (1 + ‖y‖) ^ (m * regTubeQ E m) := mul_pow _ _ _
        calc regTubeC E m * ε₁⁻¹ ^ regTubeN E m * _
            ≤ regTubeC E m * ε₁⁻¹ ^ regTubeN E m * _ :=
              mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (by linarith [regTubeC_ge_one E m]) (by positivity))
          _ = C_t * (1 + ‖y‖) ^ (m * regTubeQ E m) := by dsimp only [C_t]; ring
      have hg_bd : ‖g y‖ ≤ C_g' * (1 + ‖y‖)⁻¹ ^ K_y := by
        have hpos_y : (0 : ℝ) < (1 + ‖y‖) ^ K_y := by positivity
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos_y, mul_comm]
        exact norm_schwartz_space_decay g K_y y
      have hpos_y : (0 : ℝ) < 1 + ‖y‖ := by positivity
      have hcancel : (1 + ‖y‖)⁻¹ ^ K_y * (1 + ‖y‖) ^ (m * regTubeQ E m) = (1 + ‖y‖)⁻¹ ^ (6 * m) := by
        dsimp only [K_y]; rw [pow_add ((1 + ‖y‖)⁻¹), mul_comm ((1 + ‖y‖)⁻¹ ^ _), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hpos_y.ne', one_pow, mul_one]
      have hprod := mul_le_mul hg_bd (mul_le_mul_of_nonneg_left ht_bd (regBumpWeight_nonneg hε₂ u))
        (mul_nonneg (regBumpWeight_nonneg hε₂ u) (norm_nonneg _)) (mul_nonneg hCg'_nn (by positivity))
      exact hprod.trans_eq (by
        calc C_g' * (1 + ‖y‖)⁻¹ ^ K_y * (regBumpWeight m ε₂ u * (C_t * (1 + ‖y‖) ^ (m * regTubeQ E m)))
            = (C_t * C_g' * regBumpWeight m ε₂ u) * ((1 + ‖y‖)⁻¹ ^ K_y * (1 + ‖y‖) ^ (m * regTubeQ E m)) := by ring
          _ = (C_t * C_g' * regBumpWeight m ε₂ u) * (1 + ‖y‖)⁻¹ ^ (6 * m) := by rw [hcancel])
    · push Not at hu
      rw [regBumpWeight_eq_zero_of_norm_ge hε₂ hu.le]; simp
  rw [MeasureTheory.integral_integral_swap hint_uy]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_const_mul]

/-- **Exact Regularization Convolution Consistency:**
for ALL `ε₁, ε₂ ∈ (0, 1]` and ALL `ψ : SchwartzConfig m`,
`regMomDist4D E m hε₁ hε₁1 (regMult4DCLM m hε₂ ψ) = regMomDist4D E m hε₂ hε₂1 (regMult4DCLM m hε₁ ψ)`. -/
theorem regMomDist4D_regMult4DCLM_symm (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (ψ : SchwartzConfig m) :
    regMomDist4D E m hε₁ hε₁1 (regMult4DCLM m hε₂ ψ) =
    regMomDist4D E m hε₂ hε₂1 (regMult4DCLM m hε₁ ψ) := by
  let T₁ : SchwartzConfig m →L[ℂ] ℂ := (regMomDist4D E m hε₁ hε₁1).comp (regMult4DCLM m hε₂)
  let T₂ : SchwartzConfig m →L[ℂ] ℂ := (regMomDist4D E m hε₂ hε₂1).comp (regMult4DCLM m hε₁)
  have hsupp (εa εb : ℝ) (hεa : 0 < εa) (hεa1 : εa ≤ 1) (hεb : 0 < εb) (χ : SchwartzConfig m)
      (hdisj : Disjoint (tsupport (χ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m)) :
      regMomDist4D E m hεa hεa1 (regMult4DCLM m hεb χ) = 0 := by
    refine regMomDist4D_eq_zero_of_disjoint_halfSpace E m hεa hεa1 ?_
    refine hdisj.mono_left (closure_mono fun p hp => ?_)
    intro h0; exact hp (by rw [regMult4DCLM_apply, h0, mul_zero])
  have heq := halfSpace_dist_eq_of_euclidWave_eq (T₁ := T₁) (T₂ := T₂)
    (hsupp ε₁ ε₂ hε₁ hε₁1 hε₂) (hsupp ε₂ ε₁ hε₂ hε₂1 hε₁) fun τ hτ g => by
      dsimp only [T₁, T₂, ContinuousLinearMap.comp_apply]
      rw [regMomDist4D_regMult4DCLM_euclidWave E m hε₁ hε₁1 hε₂ τ hτ g,
        regMomDist4D_regMult4DCLM_euclidWave E m hε₂ hε₂1 hε₁ τ hτ g]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [regTube4D_conv_symm E m hε₁ hε₁1 hε₂ hε₂1 τ hτ y]
  exact congrArg (fun L => L ψ) heq

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
