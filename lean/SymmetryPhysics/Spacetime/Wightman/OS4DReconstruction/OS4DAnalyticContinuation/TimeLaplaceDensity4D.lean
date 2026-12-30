/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.RegStateTube4D

/-!
# Multi-Variable Time Inverse Laplace Density on `RightPolytube (Fin m)`

Applies the general finite-index polytube inverse Laplace theory (`PolytubeLaplaceBase`) to the
damped regularized 4D tube `regTubeDamped4D`, producing for every `E : OS1975SchwingerSystem4D`,
`m : ℕ`, and `ε ∈ (0, 1]` a continuous, half-space-supported, polynomially bounded density
`regDensity4D E m ε hε (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) : ℂ` with:

1. `regDensity4D_eq_zero_of_neg`: exact orthant support `E_vec ∈ [0, ∞)^m`.
2. `norm_regDensity4D_le`: uniform `ε`-independent polynomial exponents in `(E_vec, y)` and
   fixed `ε⁻¹ ^ N_m` growth.
3. `continuous_regDensity4D`: joint continuity in `(E_vec, y)`.
4. `regTube4D_eq_laplace_regDensity4D`: exact Laplace reproduction of `regTube4D E m ε hε w y`
   on all of `RightPolytube (Fin m)`.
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

/-- Canonical tube growth parameters `(C_m, N_m, P_m, M_m, Q_m)` extracted from `norm_regTube4D_le`
(depending ONLY on `E` and `m`, independent of `ε ∈ (0, 1]`). -/
def regTubeC (E : OS1975SchwingerSystem4D) (m : ℕ) : ℝ :=
  (norm_regTube4D_le E m).choose

def regTubeN (E : OS1975SchwingerSystem4D) (m : ℕ) : ℕ :=
  (norm_regTube4D_le E m).choose_spec.choose

def regTubeP (E : OS1975SchwingerSystem4D) (m : ℕ) : ℕ :=
  (norm_regTube4D_le E m).choose_spec.choose_spec.choose

def regTubeM (E : OS1975SchwingerSystem4D) (m : ℕ) : ℕ :=
  (norm_regTube4D_le E m).choose_spec.choose_spec.choose_spec.choose

def regTubeQ (E : OS1975SchwingerSystem4D) (m : ℕ) : ℕ :=
  (norm_regTube4D_le E m).choose_spec.choose_spec.choose_spec.choose_spec.choose

lemma regTubeC_ge_one (E : OS1975SchwingerSystem4D) (m : ℕ) : 1 ≤ regTubeC E m :=
  (norm_regTube4D_le E m).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1

lemma norm_regTube4D_le_params (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {w : Fin m → ℂ} (hw : w ∈ RightPolytube (Fin m)) (y : Fin m → Fin 3 → ℝ) :
    ‖regTube4D E m ε hε w y‖ ≤
      regTubeC E m * ε⁻¹ ^ regTubeN E m *
        ∏ j : Fin m, ((1 + ‖w j‖) ^ regTubeP E m * (1 + ((w j).re)⁻¹) ^ regTubeM E m *
          (1 + ‖y j‖) ^ regTubeQ E m) :=
  (norm_regTube4D_le E m).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2 hε hε1 hw y

/-- Damped holomorphic tube `regTube4D E m ε hε w y / ∏ j, (1 + w j)^(P_m + 2)` on `RightPolytube (Fin m)`. -/
def regTubeDamped4D (E : OS1975SchwingerSystem4D) (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (y : Fin m → Fin 3 → ℝ) (w : Fin m → ℂ) : ℂ :=
  regTube4D E m ε hε w y / ∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)

private lemma one_add_z_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : (1 : ℂ) + z ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith

private lemma damped_factor_bound {σ t : ℝ} (hσ : 0 < σ) (P : ℕ) :
    (1 + ‖(σ : ℂ) + (t : ℂ) * I‖) ^ P / ‖(1 : ℂ) + ((σ : ℂ) + (t : ℂ) * I)‖ ^ (P + 2) ≤
      (3 : ℝ) ^ P * (σ ^ 2 + t ^ 2)⁻¹ := by
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hre : ((1 : ℂ) + z).re = 1 + σ := by simp [z]
  have him : ((1 : ℂ) + z).im = t := by simp [z]
  have hnorm1_ge : 1 ≤ ‖(1 : ℂ) + z‖ := by
    have h1 : (1 + σ) ≤ ‖(1 : ℂ) + z‖ := by
      have := Complex.re_le_norm ((1 : ℂ) + z); linarith
    linarith
  have hnorm1_pos : 0 < ‖(1 : ℂ) + z‖ := by linarith
  have h1z_le : 1 + ‖z‖ ≤ 3 * ‖(1 : ℂ) + z‖ := by
    have hz_le : ‖z‖ ≤ ‖(1 : ℂ) + z‖ + 1 := by
      calc ‖z‖ = ‖((1 : ℂ) + z) - 1‖ := by ring_nf
        _ ≤ ‖(1 : ℂ) + z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖(1 : ℂ) + z‖ + 1 := by simp
    linarith
  have hsq_ge : σ ^ 2 + t ^ 2 ≤ ‖(1 : ℂ) + z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [hσ]
  have hpowP : (1 + ‖z‖) ^ P ≤ (3 : ℝ) ^ P * ‖(1 : ℂ) + z‖ ^ P := by
    refine (pow_le_pow_left₀ (by positivity) h1z_le P).trans_eq (mul_pow _ _ _)
  have hinv_sq : (‖(1 : ℂ) + z‖ ^ 2)⁻¹ ≤ (σ ^ 2 + t ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hsq_ge
  rw [pow_add, div_eq_mul_inv, mul_inv]
  calc (1 + ‖z‖) ^ P * ((‖(1 : ℂ) + z‖ ^ P)⁻¹ * (‖(1 : ℂ) + z‖ ^ 2)⁻¹)
      ≤ ((3 : ℝ) ^ P * ‖(1 : ℂ) + z‖ ^ P) * ((‖(1 : ℂ) + z‖ ^ P)⁻¹ * (‖(1 : ℂ) + z‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right hpowP (by positivity)
    _ = (3 : ℝ) ^ P * (‖(1 : ℂ) + z‖ ^ P * (‖(1 : ℂ) + z‖ ^ P)⁻¹) * (‖(1 : ℂ) + z‖ ^ 2)⁻¹ := by ring
    _ = (3 : ℝ) ^ P * (‖(1 : ℂ) + z‖ ^ 2)⁻¹ := by
        rw [mul_inv_cancel₀ (pow_pos hnorm1_pos P).ne', mul_one]
    _ ≤ (3 : ℝ) ^ P * (σ ^ 2 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_sq (by positivity)

lemma regTubeDamped4D_differentiableOn (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin m → Fin 3 → ℝ) :
    DifferentiableOn ℂ (regTubeDamped4D E m ε hε y) (RightPolytube (Fin m)) := by
  intro w hw
  have hden : Differentiable ℂ (fun z : Fin m → ℂ => ∏ j : Fin m, (1 + z j) ^ (regTubeP E m + 2)) := by
    fun_prop
  have hne : (∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (one_add_z_ne_zero_of_re_pos (hw j))
  have hinv : DifferentiableWithinAt ℂ
      (fun z : Fin m → ℂ => (∏ j : Fin m, (1 + z j) ^ (regTubeP E m + 2))⁻¹)
      (RightPolytube (Fin m)) w :=
    (differentiableAt_inv hne).comp_differentiableWithinAt w (hden w).differentiableWithinAt
  have hmul := (regTube4D_differentiableOn E m hε hε1 y w hw).mul hinv
  exact hmul.congr (fun z _ => (div_eq_mul_inv _ _).symm) (div_eq_mul_inv _ _).symm

lemma norm_regTubeDamped4D_le (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin m → Fin 3 → ℝ)
    (σ t : Fin m → ℝ) (hσ : ∀ j, 0 < σ j) :
    ‖regTubeDamped4D E m ε hε y (fun j => (σ j : ℂ) + (t j : ℂ) * I)‖ ≤
      (regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) * ε⁻¹ ^ regTubeN E m *
          ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
        ∏ j : Fin m, (1 + (σ j)⁻¹) ^ regTubeM E m * ((σ j) ^ 2 + (t j) ^ 2)⁻¹ := by
  have hw : (fun j : Fin m => (σ j : ℂ) + (t j : ℂ) * I) ∈ RightPolytube (Fin m) := fun j => by
    simpa using hσ j
  have hre (j : Fin m) : ((σ j : ℂ) + (t j : ℂ) * I).re = σ j := by simp
  unfold regTubeDamped4D
  rw [norm_div, norm_prod]
  have hden_pos : 0 < ∏ j : Fin m, ‖((1 : ℂ) + ((σ j : ℂ) + (t j : ℂ) * I)) ^ (regTubeP E m + 2)‖ :=
    Finset.prod_pos fun j _ => norm_pos_iff.mpr (pow_ne_zero _ (one_add_z_ne_zero_of_re_pos (hw j)))
  have hnum := norm_regTube4D_le_params E m hε hε1 hw y
  simp_rw [hre] at hnum
  refine (div_le_div_of_nonneg_right hnum hden_pos.le).trans ?_
  have hsplit :
      (regTubeC E m * ε⁻¹ ^ regTubeN E m *
          ∏ j : Fin m, ((1 + ‖(σ j : ℂ) + (t j : ℂ) * I‖) ^ regTubeP E m *
            (1 + (σ j)⁻¹) ^ regTubeM E m * (1 + ‖y j‖) ^ regTubeQ E m)) /
        ∏ j : Fin m, ‖((1 : ℂ) + ((σ j : ℂ) + (t j : ℂ) * I)) ^ (regTubeP E m + 2)‖ =
      (regTubeC E m * ε⁻¹ ^ regTubeN E m * ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
        ∏ j : Fin m, ((1 + (σ j)⁻¹) ^ regTubeM E m *
          ((1 + ‖(σ j : ℂ) + (t j : ℂ) * I‖) ^ regTubeP E m /
            ‖(1 : ℂ) + ((σ j : ℂ) + (t j : ℂ) * I)‖ ^ (regTubeP E m + 2))) := by
    rw [mul_div_assoc, ← Finset.prod_div_distrib]
    simp_rw [norm_pow]
    have hprod_eq :
        (∏ j : Fin m, ((1 + ‖(σ j : ℂ) + (t j : ℂ) * I‖) ^ regTubeP E m *
            (1 + (σ j)⁻¹) ^ regTubeM E m * (1 + ‖y j‖) ^ regTubeQ E m) /
            ‖(1 : ℂ) + ((σ j : ℂ) + (t j : ℂ) * I)‖ ^ (regTubeP E m + 2)) =
        (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
          ∏ j : Fin m, ((1 + (σ j)⁻¹) ^ regTubeM E m *
            ((1 + ‖(σ j : ℂ) + (t j : ℂ) * I‖) ^ regTubeP E m /
              ‖(1 : ℂ) + ((σ j : ℂ) + (t j : ℂ) * I)‖ ^ (regTubeP E m + 2))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hprod_eq]; ring
  rw [hsplit]
  have hprod_le :
      (∏ j : Fin m, ((1 + (σ j)⁻¹) ^ regTubeM E m *
          ((1 + ‖(σ j : ℂ) + (t j : ℂ) * I‖) ^ regTubeP E m /
            ‖(1 : ℂ) + ((σ j : ℂ) + (t j : ℂ) * I)‖ ^ (regTubeP E m + 2)))) ≤
      (3 : ℝ) ^ (m * regTubeP E m) *
        ∏ j : Fin m, (1 + (σ j)⁻¹) ^ regTubeM E m * ((σ j) ^ 2 + (t j) ^ 2)⁻¹ := by
    have hstep :
        (∏ j : Fin m, ((1 + (σ j)⁻¹) ^ regTubeM E m *
            ((1 + ‖(σ j : ℂ) + (t j : ℂ) * I‖) ^ regTubeP E m /
              ‖(1 : ℂ) + ((σ j : ℂ) + (t j : ℂ) * I)‖ ^ (regTubeP E m + 2)))) ≤
        ∏ j : Fin m, ((3 : ℝ) ^ regTubeP E m *
          ((1 + (σ j)⁻¹) ^ regTubeM E m * ((σ j) ^ 2 + (t j) ^ 2)⁻¹)) :=
      Finset.prod_le_prod (fun j _ => by have := hσ j; positivity) fun j _ => by
        have h1 := mul_le_mul_of_nonneg_left (damped_factor_bound (σ := σ j) (hσ j) (t := t j) (regTubeP E m))
          (pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (hσ j).le)) (regTubeM E m))
        exact h1.trans_eq (by ring)
    refine hstep.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (regTubeP E m) m]
  have hpref_nn : 0 ≤ regTubeC E m * ε⁻¹ ^ regTubeN E m * ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m :=
    mul_nonneg (mul_nonneg (by linarith [regTubeC_ge_one E m]) (by positivity))
      (Finset.prod_nonneg fun j _ => by positivity)
  refine (mul_le_mul_of_nonneg_left hprod_le hpref_nn).trans_eq ?_
  ring

/-- Continuous, orthant-supported, polynomially bounded inverse Laplace density of `regTubeDamped4D`. -/
def regDensity4D (E : OS1975SchwingerSystem4D) (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) : ℂ :=
  polytubeInvLaplace (regTubeDamped4D E m ε hε y) E_vec

/-- **Exact Half-Space Support in Energy Variables:** `regDensity4D E m ε hε E_vec y = 0`
whenever any energy coordinate `E_vec j₀ < 0`. -/
theorem regDensity4D_eq_zero_of_neg (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {E_vec : Fin m → ℝ} {j₀ : Fin m} (hneg : E_vec j₀ < 0) (y : Fin m → Fin 3 → ℝ) :
    regDensity4D E m ε hε E_vec y = 0 := by
  have hC_nn : 0 ≤ regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) * ε⁻¹ ^ regTubeN E m *
      ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith [regTubeC_ge_one E m]) (by positivity)) (by positivity))
      (Finset.prod_nonneg fun j _ => by positivity)
  exact polytubeInvLaplace_eq_zero_of_neg (regTubeDamped4D_differentiableOn E m hε hε1 y) hC_nn
    (norm_regTubeDamped4D_le E m hε hε1 y) hneg

/-- **Uniform-Order Polynomial Growth Bound on `regDensity4D`:**
with exponents `N_m, M_m + 1, Q_m` completely independent of `ε ∈ (0, 1]`. -/
theorem norm_regDensity4D_le (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C_d : ℝ), 0 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
        (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ),
        ‖regDensity4D E m ε hε E_vec y‖ ≤
          C_d * ε⁻¹ ^ regTubeN E m *
            (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
            (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) := by
  let K : ℝ := regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) *
    (Real.exp 1 * (2 : ℝ) ^ regTubeM E m) ^ m
  have hK_nn : 0 ≤ K := by
    have := regTubeC_ge_one E m; positivity
  refine ⟨K, hK_nn, fun {ε} hε hε1 E_vec y => ?_⟩
  by_cases hnn : ∀ j : Fin m, 0 ≤ E_vec j
  · have hC_nn : 0 ≤ regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) * ε⁻¹ ^ regTubeN E m *
        ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith [regTubeC_ge_one E m]) (by positivity)) (by positivity))
        (Finset.prod_nonneg fun j _ => by positivity)
    have hpb := polytubeInvLaplace_poly_bound (regTubeDamped4D_differentiableOn E m hε hε1 y) hC_nn
      (norm_regTubeDamped4D_le E m hε hε1 y) hnn
    refine hpb.trans_eq ?_
    simp only [Fintype.card_fin]
    have habs : (∏ j : Fin m, (1 + E_vec j) ^ (regTubeM E m + 1)) =
        ∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1) :=
      Finset.prod_congr rfl fun j _ => by rw [abs_of_nonneg (hnn j)]
    rw [habs]; dsimp only [K]; ring
  · push Not at hnn
    rcases hnn with ⟨j₀, hj₀⟩
    rw [regDensity4D_eq_zero_of_neg E m hε hε1 hj₀ y, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK_nn (by positivity))
      (Finset.prod_nonneg fun j _ => by positivity))
      (Finset.prod_nonneg fun j _ => by positivity)

private lemma continuous_regDensity4D_integrand (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Continuous (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → ℝ) =>
      regTubeDamped4D E m ε hε q.1.2 (fun j => (1 : ℂ) + (q.2 j : ℂ) * I) *
        Complex.exp (∑ j : Fin m, ((1 : ℂ) + (q.2 j : ℂ) * I) * (q.1.1 j : ℂ))) := by
  have hmap : Continuous (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → ℝ) =>
      ((fun j : Fin m => (1 : ℂ) + (q.2 j : ℂ) * I), q.1.2)) := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_snd.comp continuous_fst)
    fun_prop
  have h1 := (regTube4D_continuousOn_joint E m hε hε1).comp_continuous hmap fun q => ⟨fun j => by simp, trivial⟩
  have h2 : Continuous (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → ℝ) =>
      ∏ j : Fin m, ((1 : ℂ) + ((1 : ℂ) + (q.2 j : ℂ) * I)) ^ (regTubeP E m + 2)) := by fun_prop
  have h2_ne : ∀ q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → ℝ),
      (∏ j : Fin m, ((1 : ℂ) + ((1 : ℂ) + (q.2 j : ℂ) * I)) ^ (regTubeP E m + 2)) ≠ 0 := fun _ =>
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (one_add_z_ne_zero_of_re_pos (by simp))
  have h3 : Continuous (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → ℝ) =>
      Complex.exp (∑ j : Fin m, ((1 : ℂ) + (q.2 j : ℂ) * I) * (q.1.1 j : ℂ))) := by fun_prop
  exact ((h1.div h2 h2_ne).mul h3)

/-- **Joint Continuity of `regDensity4D` in `(E_vec, y)`:**
proved via dominated convergence on the `σ = 1` Bromwich integral `polytubeInvLaplaceAt _ (fun _ => 1)`. -/
theorem continuous_regDensity4D (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Continuous (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => regDensity4D E m ε hε p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨E₀, y₀⟩
  let K_box : Set ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) :=
    {E_vec : Fin m → ℝ | ∀ j, |E_vec j - E₀ j| < 1} ×ˢ {y : Fin m → Fin 3 → ℝ | ∀ j, ‖y j - y₀ j‖ < 1}
  have hK_open : IsOpen K_box := by
    refine IsOpen.prod ?_ ?_
    · have heq : {E_vec : Fin m → ℝ | ∀ j, |E_vec j - E₀ j| < 1} =
          ⋂ j : Fin m, {E_vec : Fin m → ℝ | |E_vec j - E₀ j| < 1} := by ext x; simp
      rw [heq]; exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (((continuous_apply j).sub continuous_const).abs) continuous_const
    · have heq : {y : Fin m → Fin 3 → ℝ | ∀ j, ‖y j - y₀ j‖ < 1} =
          ⋂ j : Fin m, {y : Fin m → Fin 3 → ℝ | ‖y j - y₀ j‖ < 1} := by ext x; simp
      rw [heq]; exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (((continuous_apply j).sub continuous_const).norm) continuous_const
  have hmem : (E₀, y₀) ∈ K_box := ⟨fun j => by simp, fun j => by simp⟩
  let F : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) → (Fin m → ℝ) → ℂ := fun p t =>
    regTubeDamped4D E m ε hε p.2 (fun j => (1 : ℂ) + (t j : ℂ) * I) *
      Complex.exp (∑ j : Fin m, ((1 : ℂ) + (t j : ℂ) * I) * (p.1 j : ℂ))
  let C_box : ℝ := (regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) * ε⁻¹ ^ regTubeN E m *
      ∏ j : Fin m, (1 + (‖y₀ j‖ + 1)) ^ regTubeQ E m) *
    Real.exp (∑ j : Fin m, (|E₀ j| + 1)) * ((2 : ℝ) ^ regTubeM E m) ^ m
  let bound : (Fin m → ℝ) → ℝ := fun t => C_box * ∏ j : Fin m, ((1 : ℝ) ^ 2 + (t j) ^ 2)⁻¹
  have hbound_int : Integrable bound volume :=
    (Integrable.fintype_prod fun _ : Fin m => integrable_inv_sq_add_sq zero_lt_one).const_mul C_box
  have hF_cont_joint : Continuous (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → ℝ) => F q.1 q.2) :=
    continuous_regDensity4D_integrand E m hε hε1
  have hmeas : ∀ᶠ p in 𝓝 (E₀, y₀), AEStronglyMeasurable (F p) volume :=
    Filter.Eventually.of_forall fun p =>
      (hF_cont_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hdom : ∀ᶠ p in 𝓝 (E₀, y₀), ∀ᵐ t ∂volume, ‖F p t‖ ≤ bound t := by
    filter_upwards [hK_open.mem_nhds hmem] with p hp
    filter_upwards with t
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_exp]
    have hre_exp : (∑ j : Fin m, ((1 : ℂ) + (t j : ℂ) * I) * (p.1 j : ℂ)).re = ∑ j : Fin m, p.1 j := by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => by simp
    rw [hre_exp]
    have hbd := norm_regTubeDamped4D_le E m hε hε1 p.2 (fun _ => 1) t (fun _ => zero_lt_one)
    have hy_le : (∏ j : Fin m, (1 + ‖p.2 j‖) ^ regTubeQ E m) ≤
        ∏ j : Fin m, (1 + (‖y₀ j‖ + 1)) ^ regTubeQ E m :=
      Finset.prod_le_prod (fun j _ => by positivity) fun j _ => by
        have hny : ‖p.2 j‖ ≤ ‖y₀ j‖ + 1 := by
          calc ‖p.2 j‖ = ‖(p.2 j - y₀ j) + y₀ j‖ := by abel_nf
            _ ≤ ‖p.2 j - y₀ j‖ + ‖y₀ j‖ := norm_add_le _ _
            _ ≤ 1 + ‖y₀ j‖ := by linarith [hp.2 j]
            _ = ‖y₀ j‖ + 1 := by ring
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hexp_le : Real.exp (∑ j : Fin m, p.1 j) ≤ Real.exp (∑ j : Fin m, (|E₀ j| + 1)) := by
      refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ => ?_)
      have := (abs_lt.mp (hp.1 j)).2
      linarith [le_abs_self (E₀ j)]
    have hprod_t : (∏ j : Fin m, (1 + (1 : ℝ)⁻¹) ^ regTubeM E m * ((1 : ℝ) ^ 2 + (t j) ^ 2)⁻¹) =
        ((2 : ℝ) ^ regTubeM E m) ^ m * ∏ j : Fin m, ((1 : ℝ) ^ 2 + (t j) ^ 2)⁻¹ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hprod_t] at hbd
    have h1 : ‖regTubeDamped4D E m ε hε p.2 (fun j => (1 : ℂ) + (t j : ℂ) * I)‖ ≤
        (regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) * ε⁻¹ ^ regTubeN E m *
          ∏ j : Fin m, (1 + (‖y₀ j‖ + 1)) ^ regTubeQ E m) *
          (((2 : ℝ) ^ regTubeM E m) ^ m * ∏ j : Fin m, ((1 : ℝ) ^ 2 + (t j) ^ 2)⁻¹) := by
      refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left hy_le (by have := regTubeC_ge_one E m; positivity)
    calc ‖regTubeDamped4D E m ε hε p.2 (fun j => (1 : ℂ) + (t j : ℂ) * I)‖ * Real.exp (∑ j : Fin m, p.1 j)
        ≤ ((regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) * ε⁻¹ ^ regTubeN E m *
            ∏ j : Fin m, (1 + (‖y₀ j‖ + 1)) ^ regTubeQ E m) *
            (((2 : ℝ) ^ regTubeM E m) ^ m * ∏ j : Fin m, ((1 : ℝ) ^ 2 + (t j) ^ 2)⁻¹)) *
            Real.exp (∑ j : Fin m, (|E₀ j| + 1)) :=
          mul_le_mul h1 hexp_le (Real.exp_pos _).le (by have := regTubeC_ge_one E m; positivity)
      _ = C_box * ∏ j : Fin m, ((1 : ℝ) ^ 2 + (t j) ^ 2)⁻¹ := by dsimp only [C_box]; ring
  have hcont_pt : ∀ᵐ t ∂volume, ContinuousAt (fun p => F p t) (E₀, y₀) :=
    Filter.Eventually.of_forall fun t => (hF_cont_joint.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hint_cont := continuousAt_of_dominated hmeas hdom hbound_int hcont_pt
  have hrew : (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => regDensity4D E m ε hε p.1 p.2) =
      fun p => ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t : Fin m → ℝ, F p t := by
    ext p
    simp only [regDensity4D, polytubeInvLaplace, polytubeInvLaplaceAt, Fintype.card_fin, F,
      Complex.ofReal_one]
  rw [hrew]
  exact continuousAt_const.mul hint_cont

/-- **Exact Laplace Representation of `regTube4D`:**
for ALL `w ∈ RightPolytube (Fin m)` and ALL `y ∈ (ℝ³)^m`, `regTube4D E m ε hε w y` is the exact
Laplace transform of `regDensity4D E m ε hε` multiplied by `∏ j, (1 + w j)^(regTubeP E m + 2)`. -/
theorem regTube4D_eq_laplace_regDensity4D (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {w : Fin m → ℂ} (hw : w ∈ RightPolytube (Fin m)) (y : Fin m → Fin 3 → ℝ) :
    regTube4D E m ε hε w y =
      (∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) *
        ∫ E_vec : Fin m → ℝ, regDensity4D E m ε hε E_vec y *
          Complex.exp (-∑ j : Fin m, w j * (E_vec j : ℂ)) := by
  have hC_nn : 0 ≤ regTubeC E m * (3 : ℝ) ^ (m * regTubeP E m) * ε⁻¹ ^ regTubeN E m *
      ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith [regTubeC_ge_one E m]) (by positivity)) (by positivity))
      (Finset.prod_nonneg fun j _ => by positivity)
  have hrep := polytube_eq_laplace_of_invLaplace
    (regTubeDamped4D_differentiableOn E m hε hε1 y) hC_nn (norm_regTubeDamped4D_le E m hε hε1 y) hw
  have hden_ne : (∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (one_add_z_ne_zero_of_re_pos (hw j))
  unfold regDensity4D
  rw [← hrep]
  unfold regTubeDamped4D
  exact (mul_div_cancel₀ _ hden_ne).symm

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
