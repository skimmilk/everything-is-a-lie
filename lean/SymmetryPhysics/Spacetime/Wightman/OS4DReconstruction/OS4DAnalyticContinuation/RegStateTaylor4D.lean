/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.RegStateShift4D
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.RegTubeBase
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.MultivarIdentity

/-!
# Local Multivariate Time Taylor Series for Regularized 4D OS States

Constructs the multivariate power series `regStateTaylorAt4D` in `w : Fin d → ℂ` around every
Euclidean time point `τ₀ ∈ (0, ∞)^d` (for fixed spatial shifts `y ∈ (ℝ³)^d`) and proves:

1. `regStateTaylorAt4D_differentiableOn_and_bound`: joint `ℂ`-Fréchet holomorphy and quantitative
   polydisc norm bound on `{w | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j}`.
2. `regStateTaylorAt4D_continuousOn_joint`: joint continuity in `(w, y)` on
   `{w | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j} ×ˢ Set.univ`.
3. `regStateTaylorAt4D_eq_realBox`: exact agreement with `regStateVec4D` on an open real box
   around `τ₀` via 1D `taylor_mean_remainder_bound` along straight rays.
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
open scoped InnerProductSpace BigOperators

noncomputable section

/-- Multi-index time Taylor series for `regStateVec4D` centered at `τ₀ ∈ (0, ∞)^d`. -/
def regStateTaylorAt4D (E : OS1975SchwingerSystem4D) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j) (y : Fin d → Fin 3 → ℝ) (w : Fin d → ℂ) :
    OSHilbert1975 E :=
  ∑' α : Fin d → ℕ,
    (∏ j : Fin d, (w j - (τ₀ j : ℂ)) ^ (α j)) •
      ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ •
        regStateVec4D E d ε hε α τ₀ hτ₀ y)

/-- **Joint Holomorphy and Quantitative Norm Bound of `regStateTaylorAt4D`:**
for every `d : ℕ`, there exist `C_d ≥ 1` and `N_d D_d Q_d : ℕ` (independent of `ε, τ₀, y`)
such that `regStateTaylorAt4D` is `ℂ`-differentiable on the open polydisc
`{w | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j}` with the explicit quantitative bound. -/
theorem regStateTaylorAt4D_differentiableOn_and_bound (E : OS1975SchwingerSystem4D) (d : ℕ) :
    ∃ (C_d : ℝ) (N_d D_d Q_d : ℕ), 1 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
        (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j) (y : Fin d → Fin 3 → ℝ),
        DifferentiableOn ℂ (regStateTaylorAt4D E d ε hε τ₀ hτ₀ y)
          {w : Fin d → ℂ | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j} ∧
        (∀ w : Fin d → ℂ, (∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j) →
          Summable (fun α : Fin d → ℕ =>
            (∏ j : Fin d, (w j - (τ₀ j : ℂ)) ^ (α j)) •
              ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ y)) ∧
          ‖regStateTaylorAt4D E d ε hε τ₀ hτ₀ y w‖ ≤
            (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + τ₀ j + ‖y j‖) ^ Q_d) *
              ∏ j : Fin d, ((2 : ℝ) ^ (D_d * (D_d + 1) / 2) *
                (1 - ‖w j - (τ₀ j : ℂ)‖ / τ₀ j)⁻¹ ^ (D_d + 1))) := by
  obtain ⟨C_d, N_d, D_d, Q_d, hCd1, hbd⟩ := norm_regStateVec4D_deriv_le E d
  refine ⟨C_d, N_d, D_d, Q_d, hCd1, fun {ε} hε hε1 τ₀ hτ₀ y => ?_⟩
  let M : ℝ := C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + τ₀ j + ‖y j‖) ^ Q_d
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j, norm_nonneg (y j)]) _)
  have hc (α : Fin d → ℕ) :
      ‖((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹) • regStateVec4D E d ε hε α τ₀ hτ₀ y‖ ≤
        M * (1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j) := by
    rw [norm_smul, norm_inv, norm_prod]
    have hfac_eq : ∏ j : Fin d, ‖((α j).factorial : ℂ)‖ = ∏ j : Fin d, ((α j).factorial : ℝ) :=
      Finset.prod_congr rfl fun j _ => Complex.norm_natCast _
    have hfac_pos : 0 < ∏ j : Fin d, ((α j).factorial : ℝ) :=
      Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hst := hbd hε hε1 α τ₀ hτ₀ y
    rw [hfac_eq]
    have hprod_split : (∏ j : Fin d, ((α j).factorial : ℝ) / (τ₀ j) ^ (α j)) =
        (∏ j : Fin d, ((α j).factorial : ℝ)) * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [div_eq_mul_inv, inv_pow]
    change (∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ * ‖osEmbed1975 E (regStatePoly4D ε hε d α τ₀ hτ₀ y)‖ ≤ _
    refine (mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hfac_pos.le)).trans_eq ?_
    rw [hprod_split]
    dsimp only [M]
    field_simp [hfac_pos.ne']
  exact multiPowerSeries_differentiableOn_and_bound (fun j => (τ₀ j : ℂ)) τ₀ hτ₀ _ M hM_nn D_d hc

/-- **Joint Continuity of `regStateTaylorAt4D` in `(w, y)`:**
for every `ε ∈ (0, 1]` and `τ₀ ∈ (0, ∞)^d`, `(w, y) ↦ regStateTaylorAt4D E d ε hε τ₀ hτ₀ y w`
is continuous on `{w | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j} ×ˢ Set.univ`. -/
theorem regStateTaylorAt4D_continuousOn_joint (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j) :
    ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) =>
        regStateTaylorAt4D E d ε hε τ₀ hτ₀ p.2 p.1)
      ({w : Fin d → ℂ | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j} ×ˢ Set.univ) := by
  obtain ⟨C_d, N_d, D_d, Q_d, hCd1, hbd⟩ := norm_regStateVec4D_deriv_le E d
  intro ⟨w₀, y₀⟩ ⟨hw₀, _⟩
  let ρ : Fin d → ℝ := fun j => (‖w₀ j - (τ₀ j : ℂ)‖ + τ₀ j) / (2 * τ₀ j)
  have hρ0 (j : Fin d) : 0 ≤ ρ j := div_nonneg (by linarith [norm_nonneg (w₀ j - (τ₀ j : ℂ)), hτ₀ j]) (by linarith [hτ₀ j])
  have hρ1 (j : Fin d) : ρ j < 1 := (div_lt_one (by linarith [hτ₀ j])).mpr (by linarith [hw₀ j])
  let U : Set ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ)) :=
    {w : Fin d → ℂ | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < ρ j * τ₀ j} ×ˢ
      {y : Fin d → Fin 3 → ℝ | ∀ j, ‖y j‖ < ‖y₀ j‖ + 1}
  have hU_open : IsOpen U := by
    refine IsOpen.prod ?_ ?_
    · have heq : {w : Fin d → ℂ | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < ρ j * τ₀ j} =
          ⋂ j : Fin d, {w : Fin d → ℂ | ‖w j - (τ₀ j : ℂ)‖ < ρ j * τ₀ j} := by ext w; simp
      rw [heq]; exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (((continuous_apply j).sub continuous_const).norm) continuous_const
    · have heq : {y : Fin d → Fin 3 → ℝ | ∀ j, ‖y j‖ < ‖y₀ j‖ + 1} =
          ⋂ j : Fin d, {y : Fin d → Fin 3 → ℝ | ‖y j‖ < ‖y₀ j‖ + 1} := by ext y; simp
      rw [heq]; exact isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j).norm) continuous_const
  have hmemU : (w₀, y₀) ∈ U := by
    refine ⟨fun j => ?_, fun j => by linarith⟩
    have hr : ρ j * τ₀ j = (‖w₀ j - (τ₀ j : ℂ)‖ + τ₀ j) / 2 := by
      dsimp only [ρ]; field_simp [(hτ₀ j).ne']
    rw [hr]; linarith [hw₀ j]
  let M_y : ℝ := C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + τ₀ j + (‖y₀ j‖ + 1)) ^ Q_d
  have hMy_nn : 0 ≤ M_y := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j, norm_nonneg (y₀ j)]) _)
  let u : (Fin d → ℕ) → ℝ := fun α =>
    M_y * ((1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d * ∏ j : Fin d, (ρ j) ^ (α j))
  have hu_sum : Summable u := (summable_and_tsum_multiIdx_poly_pow D_d ρ hρ0 hρ1).1.mul_left M_y
  have hcont_term (α : Fin d → ℕ) : ContinuousOn
      (fun p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) =>
        (∏ j : Fin d, (p.1 j - (τ₀ j : ℂ)) ^ (α j)) •
          ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ p.2)) U := by
    refine Continuous.continuousOn ?_
    refine (continuous_finsetProd _ fun j _ =>
      (((continuous_apply j).comp (continuous_fst : Continuous (Prod.fst : ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ)) → (Fin d → ℂ)))).sub continuous_const).pow (α j)).smul ?_
    exact (continuous_const : Continuous fun _ : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) =>
      (∏ j : Fin d, ((α j).factorial : ℂ))⁻¹).smul ((continuous_regStateVec4D_space E d hε α τ₀ hτ₀).comp
      (continuous_snd : Continuous (Prod.snd : ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ)) → (Fin d → Fin 3 → ℝ))))
  have hbound (α : Fin d → ℕ) (p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ)) (hp : p ∈ U) :
      ‖(∏ j : Fin d, (p.1 j - (τ₀ j : ℂ)) ^ (α j)) •
        ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ p.2)‖ ≤ u α := by
    rw [norm_smul, norm_smul, norm_inv, norm_prod, norm_prod]
    have hfac_eq : ∏ j : Fin d, ‖((α j).factorial : ℂ)‖ = ∏ j : Fin d, ((α j).factorial : ℝ) :=
      Finset.prod_congr rfl fun j _ => Complex.norm_natCast _
    have hfac_pos : 0 < ∏ j : Fin d, ((α j).factorial : ℝ) :=
      Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hfac_eq]
    have hst : ‖regStateVec4D E d ε hε α τ₀ hτ₀ p.2‖ ≤
        C_d * ε⁻¹ ^ N_d * (∏ j : Fin d, ((α j).factorial : ℝ) / (τ₀ j) ^ (α j)) *
          (1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d * ∏ j : Fin d, (1 + τ₀ j + ‖p.2 j‖) ^ Q_d :=
      hbd hε hε1 α τ₀ hτ₀ p.2
    have hy_prod : (∏ j : Fin d, (1 + τ₀ j + ‖p.2 j‖) ^ Q_d) ≤
        ∏ j : Fin d, (1 + τ₀ j + (‖y₀ j‖ + 1)) ^ Q_d :=
      Finset.prod_le_prod (fun j _ => pow_nonneg (by linarith [hτ₀ j, norm_nonneg (p.2 j)]) _) fun j _ =>
        pow_le_pow_left₀ (by linarith [hτ₀ j, norm_nonneg (p.2 j)]) (by linarith [hp.2 j]) _
    have hw_prod : (∏ j : Fin d, ‖(p.1 j - (τ₀ j : ℂ)) ^ (α j)‖) ≤
        ∏ j : Fin d, (ρ j * τ₀ j) ^ (α j) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hp.1 j).le _
    have hprod_cancel : (∏ j : Fin d, (ρ j * τ₀ j) ^ (α j)) * (∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j)) =
        ∏ j : Fin d, (ρ j) ^ (α j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [← mul_pow, mul_inv_cancel_right₀ (hτ₀ j).ne']
    have hdiv_split : (∏ j : Fin d, ((α j).factorial : ℝ) / (τ₀ j) ^ (α j)) =
        (∏ j : Fin d, ((α j).factorial : ℝ)) * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [div_eq_mul_inv, inv_pow]
    have hcoef : (∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ * ‖regStateVec4D E d ε hε α τ₀ hτ₀ p.2‖ ≤
        M_y * (1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j) := by
      have h1 := mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hfac_pos.le)
      rw [hdiv_split] at h1
      have h2 : (∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ *
          (C_d * ε⁻¹ ^ N_d * ((∏ j : Fin d, ((α j).factorial : ℝ)) * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j)) *
            (1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d * ∏ j : Fin d, (1 + τ₀ j + ‖p.2 j‖) ^ Q_d) =
          (C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + τ₀ j + ‖p.2 j‖) ^ Q_d) *
            (1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j) := by
        field_simp [hfac_pos.ne']
      rw [h2] at h1
      refine h1.trans ?_
      dsimp only [M_y]
      have hnn1 : 0 ≤ (1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d := by positivity
      have hnn2 : 0 ≤ ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j) :=
        Finset.prod_nonneg fun j _ => pow_nonneg (inv_nonneg.mpr (hτ₀ j).le) _
      have hnn0 : 0 ≤ C_d * ε⁻¹ ^ N_d := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_prod hnn0) hnn1) hnn2
    calc (∏ j : Fin d, ‖(p.1 j - (τ₀ j : ℂ)) ^ (α j)‖) *
          ((∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ * ‖regStateVec4D E d ε hε α τ₀ hτ₀ p.2‖)
        ≤ (∏ j : Fin d, (ρ j * τ₀ j) ^ (α j)) *
            (M_y * (1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j)) :=
          mul_le_mul hw_prod hcoef (mul_nonneg (inv_nonneg.mpr hfac_pos.le) (norm_nonneg _))
            (Finset.prod_nonneg fun j _ => pow_nonneg (mul_nonneg (hρ0 j) (hτ₀ j).le) _)
      _ = M_y * ((1 + (∑ j : Fin d, (α j : ℝ))) ^ D_d *
            ((∏ j : Fin d, (ρ j * τ₀ j) ^ (α j)) * ∏ j : Fin d, (τ₀ j)⁻¹ ^ (α j))) := by ring
      _ = u α := by rw [hprod_cancel]
  have hcontU : ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) =>
      ∑' α : Fin d → ℕ, (∏ j : Fin d, (p.1 j - (τ₀ j : ℂ)) ^ (α j)) •
        ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ p.2)) U :=
    continuousOn_tsum hcont_term hu_sum hbound
  exact (hcontU.continuousAt (hU_open.mem_nhds hmemU)).continuousWithinAt

/-- **Local Real-Slice Taylor Agreement:**
for every `τ₀ ∈ (0, ∞)^d`, `y ∈ (ℝ³)^d`, and `ε ∈ (0, 1]`, there exists `δ > 0` such that on the
real box `|τ j - τ₀ j| < δ`, `regStateTaylorAt4D` agrees identically with `regStateVec4D`. -/
theorem regStateTaylorAt4D_eq_realBox (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j)
    (y : Fin d → Fin 3 → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ τ : Fin d → ℝ, (∀ j, |τ j - τ₀ j| < δ) →
        ∃ hτ : ∀ j, 0 < τ j,
          regStateTaylorAt4D E d ε hε τ₀ hτ₀ y (fun j => (τ j : ℂ)) =
            regStateVec4D E d ε hε 0 τ hτ y := by
  obtain ⟨C_d, N_d, D_d, Q_d, hCd1, hbd⟩ := norm_regStateVec4D_deriv_le E d
  obtain ⟨_, _, _, _, _, htd⟩ := regStateTaylorAt4D_differentiableOn_and_bound E d
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun τ _ => ⟨fun j => j.elim0, ?_⟩⟩
    unfold regStateTaylorAt4D
    rw [tsum_fintype]
    have huniq : (Finset.univ : Finset (Fin 0 → ℕ)) = {0} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext j; exact j.elim0
    rw [huniq]
    simp only [Finset.sum_singleton, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    rfl
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0))
    let τ_min : ℝ := Finset.univ.inf' hne τ₀
    have hτmin_pos : 0 < τ_min := (Finset.lt_inf'_iff _).mpr fun j _ => hτ₀ j
    let δ : ℝ := τ_min / (8 * (d : ℝ) + 8)
    have hδ : 0 < δ := div_pos hτmin_pos (by positivity)
    refine ⟨δ, hδ, fun τ hbox => ?_⟩
    have hτmin_le (j : Fin d) : τ_min ≤ τ₀ j := Finset.inf'_le _ (Finset.mem_univ j)
    have hδ_lt_quarter (j : Fin d) : δ < τ₀ j / 4 := by
      calc δ = τ_min / (8 * (d : ℝ) + 8) := rfl
        _ < τ_min / 4 := div_lt_div_of_pos_left hτmin_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
        _ ≤ τ₀ j / 4 := by linarith [hτmin_le j]
    have hτ_pos (j : Fin d) : 0 < τ j := by
      have h1 := (abs_lt.mp (hbox j)).1; linarith [hδ_lt_quarter j, hτ₀ j]
    refine ⟨hτ_pos, ?_⟩
    let Δτ : Fin d → ℝ := fun j => τ j - τ₀ j
    have hray_pos : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ), ∀ j : Fin d, τ₀ j / 2 < τ₀ j + s * Δτ j := by
      intro s hs j
      have hsb : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hmul : |s * Δτ j| < τ₀ j / 2 := by
        rw [abs_mul]
        calc |s| * |Δτ j| ≤ 2 * |Δτ j| := mul_le_mul_of_nonneg_right hsb.le (abs_nonneg _)
          _ < 2 * (τ₀ j / 4) := mul_lt_mul_of_pos_left ((hbox j).trans (hδ_lt_quarter j)) zero_lt_two
          _ = τ₀ j / 2 := by ring
      linarith [(abs_lt.mp hmul).1]
    let sliceSet (N : ℕ) : Finset (Fin d → ℕ) :=
      (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter fun α => (∑ j : Fin d, α j) = N
    have hmem_slice (N : ℕ) (α : Fin d → ℕ) : α ∈ sliceSet N ↔ (∑ j : Fin d, α j) = N := by
      simp only [sliceSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
      intro hsum j
      have hle : α j ≤ ∑ j' : Fin d, α j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let g (N : ℕ) (s : ℝ) : OSHilbert1975 E :=
      if h : ∀ j, 0 < τ₀ j + s * Δτ j then
        ∑ α ∈ sliceSet N,
          (((N.factorial : ℂ) / ∏ j : Fin d, ((α j).factorial : ℂ)) * ∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
            regStateVec4D E d ε hε α (fun j => τ₀ j + s * Δτ j) h y
      else 0
    have hchain (N : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) :
        HasDerivAt (g N) (g (N + 1) s) s := by
      have hs_pos : ∀ j, 0 < τ₀ j + s * Δτ j := fun j => lt_trans (half_pos (hτ₀ j)) (hray_pos s hs j)
      have hterm (α : Fin d → ℕ) :
          HasDerivAt
            (fun t : ℝ => (((N.factorial : ℂ) / ∏ j : Fin d, ((α j).factorial : ℂ)) *
                ∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
              if h : ∀ j, 0 < τ₀ j + t * Δτ j then
                regStateVec4D E d ε hε α (fun j => τ₀ j + t * Δτ j) h y
              else 0)
            ((((N.factorial : ℂ) / ∏ j : Fin d, ((α j).factorial : ℂ)) * ∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
              ∑ j : Fin d, (Δτ j : ℂ) •
                regStateVec4D E d ε hε (Function.update α j (α j + 1)) (fun j => τ₀ j + s * Δτ j) hs_pos y) s :=
        HasDerivAt.const_smul
          (((N.factorial : ℂ) / ∏ j : Fin d, ((α j).factorial : ℂ)) * ∏ j : Fin d, (Δτ j : ℂ) ^ (α j))
          (hasDerivAt_regStateVec4D_ray E d hε α τ₀ Δτ y hs_pos)
      have hsum_d := HasDerivAt.fun_sum fun α (_ : α ∈ sliceSet N) => hterm α
      have hev : g N =ᶠ[𝓝 s] fun t => ∑ α ∈ sliceSet N,
          (((N.factorial : ℂ) / ∏ j : Fin d, ((α j).factorial : ℂ)) * ∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
            if h : ∀ j, 0 < τ₀ j + t * Δτ j then
              regStateVec4D E d ε hε α (fun j => τ₀ j + t * Δτ j) h y
            else 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        have ht_pos : ∀ j, 0 < τ₀ j + t * Δτ j := fun j => lt_trans (half_pos (hτ₀ j)) (hray_pos t ht j)
        simp only [g, dif_pos ht_pos]
      refine (hsum_d.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [g, dif_pos hs_pos, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hreidx (j : Fin d) :
          ∑ α ∈ sliceSet N,
            ((((N.factorial : ℂ) / ∏ j' : Fin d, ((α j').factorial : ℂ)) * ∏ j' : Fin d, (Δτ j' : ℂ) ^ (α j')) * (Δτ j : ℂ)) •
              regStateVec4D E d ε hε (Function.update α j (α j + 1)) (fun k => τ₀ k + s * Δτ k) hs_pos y =
          ∑ β ∈ sliceSet (N + 1),
            ((((N.factorial : ℂ) * (β j : ℂ)) / ∏ j' : Fin d, ((β j').factorial : ℂ)) *
              ∏ j' : Fin d, (Δτ j' : ℂ) ^ (β j')) •
              regStateVec4D E d ε hε β (fun k => τ₀ k + s * Δτ k) hs_pos y := by
        rw [← Finset.sum_filter_add_sum_filter_not (sliceSet (N + 1)) (fun β : Fin d → ℕ => 0 < β j)]
        have hzero_part : ∑ β ∈ (sliceSet (N + 1)).filter (fun β => ¬ 0 < β j),
            ((((N.factorial : ℂ) * (β j : ℂ)) / ∏ j' : Fin d, ((β j').factorial : ℂ)) *
              ∏ j' : Fin d, (Δτ j' : ℂ) ^ (β j')) •
              regStateVec4D E d ε hε β (fun k => τ₀ k + s * Δτ k) hs_pos y = 0 :=
          Finset.sum_eq_zero fun β hβ => by
            have h0 : β j = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hβ).2
            simp [h0]
        rw [hzero_part, add_zero]
        refine Finset.sum_nbij' (fun α => Function.update α j (α j + 1))
          (fun β => Function.update β j (β j - 1)) ?_ ?_ ?_ ?_ ?_
        · intro α hα
          rw [Finset.mem_filter, hmem_slice]; rw [hmem_slice] at hα
          refine ⟨?_, by simp⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          have hr : ∑ x ∈ Finset.univ.erase j, Function.update α j (α j + 1) x = ∑ x ∈ Finset.univ.erase j, α x :=
            Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
          rw [hr, ← hα, ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]; omega
        · intro β hβ
          rcases Finset.mem_filter.mp hβ with ⟨hβS, hβpos⟩
          rw [hmem_slice] at hβS ⊢
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          have hr : ∑ x ∈ Finset.univ.erase j, Function.update β j (β j - 1) x = ∑ x ∈ Finset.univ.erase j, β x :=
            Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
          rw [hr]; have htot := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j); omega
        · intro α _; ext j'; by_cases h : j' = j <;> simp [h]
        · intro β hβ
          have hβpos : 0 < β j := (Finset.mem_filter.mp hβ).2
          ext j'; by_cases h : j' = j
          · subst h; simp; omega
          · simp [h]
        · intro α _
          congr 1
          have hfac : (∏ j' : Fin d, ((Function.update α j (α j + 1) j').factorial : ℂ)) =
              ((α j + 1 : ℕ) : ℂ) * ∏ j' : Fin d, ((α j').factorial : ℂ) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase Finset.univ (fun j' => ((α j').factorial : ℂ)) (Finset.mem_univ j),
                Function.update_self, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
            congr 2; exact Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
          have hpow : (∏ j' : Fin d, (Δτ j' : ℂ) ^ (Function.update α j (α j + 1) j')) =
              (∏ j' : Fin d, (Δτ j' : ℂ) ^ (α j')) * (Δτ j : ℂ) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase Finset.univ (fun j' => (Δτ j' : ℂ) ^ (α j')) (Finset.mem_univ j),
                Function.update_self, pow_succ]
            have hr : ∏ x ∈ Finset.univ.erase j, (Δτ x : ℂ) ^ (Function.update α j (α j + 1) x) =
                ∏ x ∈ Finset.univ.erase j, (Δτ x : ℂ) ^ (α x) :=
              Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
            rw [hr]; ring
          have hne1 : ((α j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α j)
          have hne2 : (∏ j' : Fin d, ((α j').factorial : ℂ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun x _ => by exact_mod_cast (Nat.factorial_pos _).ne'
          simp only [Function.update_self, hfac, hpow]
          field_simp [hne1, hne2]
      simp_rw [hreidx]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have hsumβ : ∑ j : Fin d, (β j : ℂ) = ((N + 1 : ℕ) : ℂ) := by
        rw [← Nat.cast_sum, (hmem_slice (N + 1) β).mp hβ]
      have hfact : ((N + 1).factorial : ℂ) = ((N + 1 : ℕ) : ℂ) * (N.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hsumβ, hfact]; ring
    obtain ⟨hiter, hcd⟩ := iteratedDerivWithin_Icc_of_chain g (by norm_num) (by norm_num) hchain
    have hg0_0 : g 0 0 = regStateVec4D E d ε hε 0 τ₀ hτ₀ y := by
      have hs0 : sliceSet 0 = {0} := by
        ext α; rw [hmem_slice, Finset.mem_singleton]
        constructor
        · intro h0; ext j
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h0.le)
        · intro h0; subst h0; simp
      have h0 : (fun j : Fin d => τ₀ j + 0 * Δτ j) = τ₀ := by ext j; ring
      have h0_pos : ∀ j, 0 < τ₀ j + 0 * Δτ j := fun j => by rw [zero_mul, add_zero]; exact hτ₀ j
      dsimp only [g]
      rw [dif_pos h0_pos, hs0]
      simp only [Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, Pi.zero_apply,
        Finset.prod_const_one, div_one, pow_zero, mul_one, one_smul]
      congr 1
    have hg0_1 : g 0 1 = regStateVec4D E d ε hε 0 τ hτ_pos y := by
      have hs0 : sliceSet 0 = {0} := by
        ext α; rw [hmem_slice, Finset.mem_singleton]
        constructor
        · intro h0; ext j
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h0.le)
        · intro h0; subst h0; simp
      have h1 : (fun j : Fin d => τ₀ j + 1 * Δτ j) = τ := by ext j; dsimp [Δτ]; ring
      have h1_pos : ∀ j, 0 < τ₀ j + 1 * Δτ j := fun j => by rw [show τ₀ j + 1 * Δτ j = τ j by dsimp [Δτ]; ring]; exact hτ_pos j
      dsimp only [g]
      rw [dif_pos h1_pos, hs0]
      simp only [Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, Pi.zero_apply,
        Finset.prod_const_one, div_one, pow_zero, mul_one, one_smul]
      congr 1
    -- Bound the `K`-th Taylor remainder on `[0, 1]`:
    let M_ray : ℝ := C_d * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + 2 * τ₀ j + ‖y j‖) ^ Q_d
    have hMray_nn : 0 ≤ M_ray := mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j, norm_nonneg (y j)]) _)
    have hrem_bd (K : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        ‖iteratedDerivWithin (K + 1) (g 0) (Set.Icc 0 1) s‖ ≤
          ((K + 1).factorial : ℝ) * M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (K + 1) := by
      rw [hiter (K + 1) s hs]
      have hsI : s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_pos : ∀ j, 0 < τ₀ j + s * Δτ j := fun j => lt_trans (half_pos (hτ₀ j)) (hray_pos s hsI j)
      simp only [g, dif_pos hs_pos]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le (α : Fin d → ℕ) (hα : α ∈ sliceSet (K + 1)) :
          ‖((((K + 1).factorial : ℂ) / ∏ j : Fin d, ((α j).factorial : ℂ)) * ∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
              regStateVec4D E d ε hε α (fun j => τ₀ j + s * Δτ j) hs_pos y‖ ≤
            ((K + 1).factorial : ℝ) * M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d *
              ∏ j : Fin d, (2 * δ / τ₀ j) ^ (α j) := by
        rw [norm_smul, norm_mul, norm_div, norm_prod, norm_prod]
        have hfac_eq : ∏ j : Fin d, ‖((α j).factorial : ℂ)‖ = ∏ j : Fin d, ((α j).factorial : ℝ) :=
          Finset.prod_congr rfl fun j _ => Complex.norm_natCast _
        have hfac_pos : 0 < ∏ j : Fin d, ((α j).factorial : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hsumα : ∑ j : Fin d, (α j : ℝ) = ((K + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, (hmem_slice (K + 1) α).mp hα]
        have hst := hbd hε hε1 α (fun j => τ₀ j + s * Δτ j) hs_pos y
        rw [hsumα] at hst
        have hprod_tau : (∏ j : Fin d, (1 + (τ₀ j + s * Δτ j) + ‖y j‖) ^ Q_d) ≤
            ∏ j : Fin d, (1 + 2 * τ₀ j + ‖y j‖) ^ Q_d :=
          Finset.prod_le_prod (fun j _ => pow_nonneg (by linarith [hs_pos j, norm_nonneg (y j)]) _) fun j _ => by
            have hle : τ₀ j + s * Δτ j ≤ 2 * τ₀ j := by
              have h1 : |s * Δτ j| ≤ τ₀ j := by
                rw [abs_mul]; have hsb : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
                calc |s| * |Δτ j| ≤ 1 * (τ₀ j / 4) := mul_le_mul hsb ((hbox j).trans (hδ_lt_quarter j)).le (abs_nonneg _) zero_le_one
                  _ ≤ τ₀ j := by linarith [hτ₀ j]
              linarith [(abs_le.mp h1).2]
            exact pow_le_pow_left₀ (by linarith [hs_pos j, norm_nonneg (y j)]) (by linarith) _
        have hprod_ratio : (∏ j : Fin d, ‖(Δτ j : ℂ) ^ (α j)‖) *
            (∏ j : Fin d, ((α j).factorial : ℝ) / (τ₀ j + s * Δτ j) ^ (α j)) ≤
            (∏ j : Fin d, ((α j).factorial : ℝ)) * ∏ j : Fin d, (2 * δ / τ₀ j) ^ (α j) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod (fun j _ => mul_nonneg (norm_nonneg _) (by have := hs_pos j; positivity)) fun j _ => ?_
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |Δτ j| / (τ₀ j + s * Δτ j) ≤ 2 * δ / τ₀ j := by
            have hlow : τ₀ j / 2 < τ₀ j + s * Δτ j := hray_pos s hsI j
            calc |Δτ j| / (τ₀ j + s * Δτ j) ≤ δ / (τ₀ j / 2) :=
                  div_le_div₀ hδ.le (hbox j).le (half_pos (hτ₀ j)) hlow.le
              _ = 2 * δ / τ₀ j := by ring
          have hpow := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hs_pos j).le) h1 (α j)
          rw [div_pow] at hpow
          calc |Δτ j| ^ (α j) * (((α j).factorial : ℝ) / (τ₀ j + s * Δτ j) ^ (α j))
              = ((α j).factorial : ℝ) * (|Δτ j| ^ (α j) / (τ₀ j + s * Δτ j) ^ (α j)) := by ring
            _ ≤ ((α j).factorial : ℝ) * (2 * δ / τ₀ j) ^ (α j) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        rw [Complex.norm_natCast, hfac_eq]
        have h1 : (((K + 1).factorial : ℝ) / ∏ j : Fin d, ((α j).factorial : ℝ)) *
            (∏ j : Fin d, ‖(Δτ j : ℂ) ^ (α j)‖) * ‖regStateVec4D E d ε hε α (fun j => τ₀ j + s * Δτ j) hs_pos y‖ ≤
            (((K + 1).factorial : ℝ) / ∏ j : Fin d, ((α j).factorial : ℝ)) *
            ((∏ j : Fin d, ‖(Δτ j : ℂ) ^ (α j)‖) * (∏ j : Fin d, ((α j).factorial : ℝ) / (τ₀ j + s * Δτ j) ^ (α j))) *
            (C_d * ε⁻¹ ^ N_d * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * ∏ j : Fin d, (1 + 2 * τ₀ j + ‖y j‖) ^ Q_d) := by
          have hst' : ‖regStateVec4D E d ε hε α (fun j => τ₀ j + s * Δτ j) hs_pos y‖ ≤
              (∏ j : Fin d, ((α j).factorial : ℝ) / (τ₀ j + s * Δτ j) ^ (α j)) *
              (C_d * ε⁻¹ ^ N_d * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * ∏ j : Fin d, (1 + 2 * τ₀ j + ‖y j‖) ^ Q_d) := by
            have hst1 : ‖regStateVec4D E d ε hε α (fun j => τ₀ j + s * Δτ j) hs_pos y‖ ≤
                C_d * ε⁻¹ ^ N_d * (∏ j : Fin d, ((α j).factorial : ℝ) / (τ₀ j + s * Δτ j) ^ (α j)) *
                (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * ∏ j : Fin d, (1 + 2 * τ₀ j + ‖y j‖) ^ Q_d :=
              hst.trans (mul_le_mul_of_nonneg_left hprod_tau (by
                have := Finset.prod_nonneg (s := Finset.univ) fun j _ => div_nonneg (Nat.cast_nonneg (α j).factorial) (pow_nonneg (hs_pos j).le (α j))
                positivity))
            exact hst1.trans_eq (by ring)
          have hpref_nn : 0 ≤ (((K + 1).factorial : ℝ) / ∏ j : Fin d, ((α j).factorial : ℝ)) *
              ∏ j : Fin d, ‖(Δτ j : ℂ) ^ (α j)‖ :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) hfac_pos.le) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          calc _ ≤ _ := mul_le_mul_of_nonneg_left hst' hpref_nn
            _ = _ := by ring
        refine h1.trans ?_
        have h2 : (((K + 1).factorial : ℝ) / ∏ j : Fin d, ((α j).factorial : ℝ)) *
            ((∏ j : Fin d, ((α j).factorial : ℝ)) * ∏ j : Fin d, (2 * δ / τ₀ j) ^ (α j)) *
            (C_d * ε⁻¹ ^ N_d * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * ∏ j : Fin d, (1 + 2 * τ₀ j + ‖y j‖) ^ Q_d) =
            ((K + 1).factorial : ℝ) * M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d *
            ∏ j : Fin d, (2 * δ / τ₀ j) ^ (α j) := by
          dsimp only [M_ray]; field_simp [hfac_pos.ne']
        rw [← h2]
        have hnn_r : 0 ≤ C_d * ε⁻¹ ^ N_d * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * ∏ j : Fin d, (1 + 2 * τ₀ j + ‖y j‖) ^ Q_d :=
          mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ₀ j, norm_nonneg (y j)]) _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ratio (div_nonneg (Nat.cast_nonneg _) hfac_pos.le)) hnn_r
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hslice_eq : (∑ α ∈ sliceSet (K + 1), ∏ j : Fin d, (2 * δ / τ₀ j) ^ (α j)) ≤
          (∑ j : Fin d, 2 * δ / τ₀ j) ^ (K + 1) := by
        have h1 := sum_sliceSet_prod_le (fun j : Fin d => 2 * δ / τ₀ j) (fun j => div_nonneg (by positivity) (hτ₀ j).le) (K + 1)
        refine (Finset.sum_congr ?_ fun _ _ => rfl).trans_le h1
        ext α; simp only [sliceSet, Finset.mem_filter, Fintype.mem_piFinset]
      refine hslice_eq.trans ?_
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => div_nonneg (by positivity) (hτ₀ j).le) ?_ (K + 1)
      have hterm_s (j : Fin d) : 2 * δ / τ₀ j ≤ 1 / (2 * (d : ℝ)) := by
        have h1 : 2 * δ / τ₀ j ≤ 2 * δ / τ_min := div_le_div_of_nonneg_left (by positivity) hτmin_pos (hτmin_le j)
        have h2 : 2 * δ / τ_min = 1 / (4 * (d : ℝ) + 4) := by dsimp only [δ]; field_simp [hτmin_pos.ne']; ring
        rw [h2] at h1
        have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
        exact h1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
      calc ∑ j : Fin d, 2 * δ / τ₀ j ≤ ∑ _j : Fin d, (1 / (2 * (d : ℝ))) := Finset.sum_le_sum fun j _ => hterm_s j
        _ = (d : ℝ) * (1 / (2 * (d : ℝ))) := by simp
        _ = 1 / 2 := by have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0; field_simp [hd_ne]
    -- Apply `taylor_mean_remainder_bound` and pass to `K → ∞`!
    have hrem_tendsto : Tendsto (fun K : ℕ => regStateVec4D E d ε hε 0 τ hτ_pos y -
        ∑ N ∈ Finset.range (K + 1), ∑ α ∈ sliceSet N,
          (∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
            ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ y)) atTop (𝓝 0) := by
      have hpoly (K : ℕ) : taylorWithinEval (g 0) K (Set.Icc 0 1) 0 1 =
          ∑ N ∈ Finset.range (K + 1), ∑ α ∈ sliceSet N,
            (∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
              ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ y) := by
        rw [taylor_within_apply]
        have h0_pos : ∀ j, 0 < τ₀ j + 0 * Δτ j := fun j => by rw [zero_mul, add_zero]; exact hτ₀ j
        have h0_eq : (fun j : Fin d => τ₀ j + 0 * Δτ j) = τ₀ := by ext j; ring
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [hiter N 0 ⟨le_rfl, zero_le_one⟩, sub_zero, one_pow, mul_one]
        dsimp only [g]
        rw [dif_pos h0_pos, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hrv : regStateVec4D E d ε hε α (fun j => τ₀ j + 0 * Δτ j) h0_pos y =
            regStateVec4D E d ε hε α τ₀ hτ₀ y := by congr 1
        rw [hrv, ← Complex.coe_smul, smul_smul, smul_smul]
        congr 1
        have hN_ne : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
        push_cast; field_simp [hN_ne]
      have hbound_K (K : ℕ) :
          ‖regStateVec4D E d ε hε 0 τ hτ_pos y -
            ∑ N ∈ Finset.range (K + 1), ∑ α ∈ sliceSet N,
              (∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
                ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ y)‖ ≤
          M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ (D_d + 1) * (1 / 2 : ℝ) ^ (K + 1) := by
        rw [← hg0_1, ← hpoly K]
        have htb := taylor_mean_remainder_bound (f := g 0) (a := 0) (b := 1) (x := 1) (n := K)
          (C := ((K + 1).factorial : ℝ) * M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (K + 1))
          zero_le_one (hcd (K + 1)) ⟨zero_le_one, le_rfl⟩ (fun y hy => hrem_bd K y hy)
        have hne : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
        have hfac : ((K + 1).factorial : ℝ) / (K.factorial : ℝ) = ((K + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _ hne]
        simp only [sub_zero, one_pow, mul_one] at htb
        refine htb.trans ?_
        rw [show ((K + 1).factorial : ℝ) * M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (K + 1) / (K.factorial : ℝ) =
            (((K + 1).factorial : ℝ) / (K.factorial : ℝ)) * (M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (K + 1)) by ring,
          hfac]
        have hle1 : ((K + 1 : ℕ) : ℝ) ≤ 1 + ((K + 1 : ℕ) : ℝ) := by linarith
        calc ((K + 1 : ℕ) : ℝ) * (M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (K + 1))
            ≤ (1 + ((K + 1 : ℕ) : ℝ)) * (M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ D_d * (1 / 2 : ℝ) ^ (K + 1)) :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ (D_d + 1) * (1 / 2 : ℝ) ^ (K + 1) := by rw [pow_succ]; ring
      have hmaj_0 : Tendsto (fun K : ℕ => M_ray * (1 + ((K + 1 : ℕ) : ℝ)) ^ (D_d + 1) * (1 / 2 : ℝ) ^ (K + 1)) atTop (𝓝 0) := by
        have hsum := (summable_and_tsum_one_add_pow_mul_pow_le (D_d + 1) (ρ := 1 / 2) (by norm_num) (by norm_num)).1
        have ht0 := (hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul M_ray
        rw [mul_zero] at ht0
        exact ht0.congr fun K => by dsimp only [Function.comp_apply]; ring
      exact squeeze_zero_norm hbound_K hmaj_0
    have hsum_tendsto : Tendsto (fun K : ℕ => ∑ N ∈ Finset.range (K + 1), ∑ α ∈ sliceSet N,
        (∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
          ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ y))
        atTop (𝓝 (regStateVec4D E d ε hε 0 τ hτ_pos y)) := by
      have h1 := (tendsto_const_nhds (x := regStateVec4D E d ε hε 0 τ hτ_pos y)).sub hrem_tendsto
      rw [sub_zero] at h1
      exact h1.congr fun K => sub_sub_cancel _ _
    have htsum_tendsto : Tendsto (fun K : ℕ => ∑ N ∈ Finset.range (K + 1), ∑ α ∈ sliceSet N,
        (∏ j : Fin d, (Δτ j : ℂ) ^ (α j)) •
          ((∏ j : Fin d, ((α j).factorial : ℂ))⁻¹ • regStateVec4D E d ε hε α τ₀ hτ₀ y))
        atTop (𝓝 (regStateTaylorAt4D E d ε hε τ₀ hτ₀ y (fun j => (τ j : ℂ)))) := by
      have hw_in : ∀ j : Fin d, ‖(τ j : ℂ) - (τ₀ j : ℂ)‖ < τ₀ j := fun j => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hbox j).trans ((hδ_lt_quarter j).trans (by linarith [hτ₀ j]))
      have hsumm := ((htd hε hε1 τ₀ hτ₀ y).2 (fun j => (τ j : ℂ)) hw_in).1
      have ht := (tendsto_sum_degree_slices hsumm).comp (tendsto_add_atTop_nat 1)
      have hΔ_eq (j : Fin d) : (τ j : ℂ) - (τ₀ j : ℂ) = (Δτ j : ℂ) := by dsimp [Δτ]; push_cast; ring
      refine ht.congr fun K => Finset.sum_congr rfl fun N _ => Finset.sum_congr (by ext α; simp only [sliceSet, Finset.mem_filter, Fintype.mem_piFinset]) fun α _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [hΔ_eq j]
    exact tendsto_nhds_unique htsum_tendsto hsum_tendsto

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
