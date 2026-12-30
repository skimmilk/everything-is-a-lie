/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.Deconvolution4D

/-!
# Translation-Factored Schwinger Distribution and Raw Euclidean Laplace–Fourier Transform

Defines:
1. `schwingerDiff4D E m := (E.S (m + 1)).comp (diffLiftCLM m unitGauss4D)` and proves exact
   translation factorization `schwingerDiff4D_diffMarginal` and `SO(4)` rotation invariance
   `schwingerDiff4D_so4_inv`.
2. For any compactly-supported `G : SchwartzConfig m`, defines the raw Euclidean Laplace–Fourier
   integral `euclidLaplaceRaw m G p = ∫ ξ, G ξ * exp (-∑ ξ_j⁰ p_j⁰ - I ∑ ξ_j^{sp} · p_j^{sp})`,
   its exact Fréchet derivatives `euclidLaplaceRawDeriv`, and `contDiff_euclidLaplaceRaw`.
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

/-! ### Translation-Factored Schwinger Distribution `schwingerDiff4D` and `SO(4)` Invariance -/

/-- Translation-factored `m`-variable Euclidean difference distribution `E.S (m + 1) ∘ diffLiftS0CLM m unitGauss4D`. -/
def schwingerDiff4D (E : OS1975SchwingerSystem4D) (m : ℕ) : S0DiffConfig m →L[ℂ] ℂ :=
  (E.S (m + 1)).comp (diffLiftS0CLM m unitGauss4D)

lemma schwingerDiff4D_diffMarginal (E : OS1975SchwingerSystem4D) (m : ℕ) (Φ : S0Config (m + 1))
    (hM : diffMarginal m Φ.1 ∈ ZeroAtDiffCoincidences m) :
    E.S (m + 1) Φ = schwingerDiff4D E m ⟨diffMarginal m Φ.1, hM⟩ :=
  translation_invariant_diffMarginal_S0 (E.S (m + 1)) (E.trans_inv (m + 1)) Φ hM

lemma schwingerDiff4D_diffLift (E : OS1975SchwingerSystem4D) (m : ℕ) (F₀ : TestFn4D) (G : S0DiffConfig m) :
    E.S (m + 1) (diffLiftS0CLM m F₀ G) = (∫ u : Momentum, F₀ u) * schwingerDiff4D E m G :=
  translation_invariant_diffLift_S0 (E.S (m + 1)) (E.trans_inv (m + 1)) F₀ G

lemma eucNormSq_so4_transpose (R : SO4) (u : Momentum) : eucNormSq (R.1ᵀ *ᵥ u) = eucNormSq u := by
  have hdot (v : Momentum) : eucNormSq v = dotProduct v v := by
    simp [eucNormSq, dotProduct, Fin.sum_univ_four, sq]
  rw [hdot, hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have hRR : R.1 * R.1ᵀ = 1 := R.2.1.2
  rw [hRR, Matrix.one_mulVec]

lemma unitGauss4D_so4_transpose (R : SO4) (u : Momentum) : unitGauss4D (R.1ᵀ *ᵥ u) = unitGauss4D u := by
  change (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((Real.exp (-eucNormSq (R.1ᵀ *ᵥ u) / 2) : ℝ) : ℂ) =
    (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((Real.exp (-eucNormSq u / 2) : ℝ) : ℂ)
  rw [eucNormSq_so4_transpose]

/-- `schwingerDiff4D E m` is `SO(4)`-invariant on ALL `G : S0DiffConfig m`! -/
theorem schwingerDiff4D_so4_inv (E : OS1975SchwingerSystem4D) (m : ℕ) (R : SO4) (G : S0DiffConfig m) :
    schwingerDiff4D E m ⟨so4ConfigSchwartz m R G.1, so4ConfigSchwartz_mem_zeroAtDiffCoincidences R G.2⟩ =
      schwingerDiff4D E m G := by
  have hlift : so4S0Config (m + 1) R (diffLiftS0CLM m unitGauss4D G) =
      diffLiftS0CLM m unitGauss4D
        ⟨so4ConfigSchwartz m R G.1, so4ConfigSchwartz_mem_zeroAtDiffCoincidences R G.2⟩ := by
    apply Subtype.ext; ext x
    change so4ConfigSchwartz (m + 1) R (diffLift m unitGauss4D G.1) x =
      diffLift m unitGauss4D (so4ConfigSchwartz m R G.1) x
    rw [so4ConfigSchwartz_apply, diffLift_apply, diffLift_apply, so4ConfigSchwartz_apply,
      unitGauss4D_so4_transpose]
    congr 2; funext j; exact (Matrix.mulVec_sub R.1ᵀ (x j.succ) (x j.castSucc)).symm
  have h1 := E.so4_inv (m + 1) R (diffLiftS0CLM m unitGauss4D G)
  rw [hlift] at h1
  exact h1

/-! ### Euclidean Phase Functional and Compactly-Supported `euclidLaplaceFT` -/

/-- Continuous `ℝ`-linear phase functional `p ↦ -∑ ξ_j⁰ p_j⁰ - I ∑ ξ_j^{sp} · p_j^{sp}`. -/
def euclidPhase (m : ℕ) (ξ : Fin m → Momentum) : (Fin m → Momentum) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p =>
        -(∑ j : Fin m, (ξ j 0 : ℂ) * (p j 0 : ℂ)) -
        I * (∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (p j a.succ : ℂ))
      map_add' := fun p q => by
        simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r p => by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        have h1 : ∑ j : Fin m, (ξ j 0 : ℂ) * ((r : ℂ) * (p j 0 : ℂ)) =
            (r : ℂ) * ∑ j : Fin m, (ξ j 0 : ℂ) * (p j 0 : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have h2 : ∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * ((r : ℂ) * (p j a.succ : ℂ)) =
            (r : ℂ) * ∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (p j a.succ : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]; ring }

lemma euclidPhase_apply {m : ℕ} (ξ p : Fin m → Momentum) :
    euclidPhase m ξ p =
      -(∑ j : Fin m, (ξ j 0 : ℂ) * (p j 0 : ℂ)) -
      I * (∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (p j a.succ : ℂ)) := rfl

lemma opNorm_euclidPhase_le {m : ℕ} (ξ : Fin m → Momentum) :
    ‖euclidPhase m ξ‖ ≤ 4 * (m : ℝ) * ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [euclidPhase_apply]
  have h1 : ‖-(∑ j : Fin m, (ξ j 0 : ℂ) * (p j 0 : ℂ))‖ ≤ (m : ℝ) * ‖ξ‖ * ‖p‖ := by
    rw [norm_neg]; refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin m, ‖(ξ j 0 : ℂ) * (p j 0 : ℂ)‖
        ≤ ∑ _j : Fin m, (‖ξ‖ * ‖p‖) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Complex.norm_real]
          exact mul_le_mul ((norm_le_pi_norm (ξ j) 0).trans (norm_le_pi_norm ξ j))
            ((norm_le_pi_norm (p j) 0).trans (norm_le_pi_norm p j)) (norm_nonneg _) (norm_nonneg _)
      _ = (m : ℝ) * ‖ξ‖ * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 : ‖I * ∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (p j a.succ : ℂ)‖ ≤ 3 * (m : ℝ) * ‖ξ‖ * ‖p‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]; refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin m, ‖∑ a : Fin 3, (ξ j a.succ : ℂ) * (p j a.succ : ℂ)‖
        ≤ ∑ _j : Fin m, (3 * ‖ξ‖ * ‖p‖) := Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (by
          calc ∑ a : Fin 3, ‖(ξ j a.succ : ℂ) * (p j a.succ : ℂ)‖
              ≤ ∑ _a : Fin 3, (‖ξ‖ * ‖p‖) := Finset.sum_le_sum fun a _ => by
                rw [norm_mul, Complex.norm_real, Complex.norm_real]
                exact mul_le_mul ((norm_le_pi_norm (ξ j) a.succ).trans (norm_le_pi_norm ξ j))
                  ((norm_le_pi_norm (p j) a.succ).trans (norm_le_pi_norm p j)) (norm_nonneg _) (norm_nonneg _)
            _ = 3 * ‖ξ‖ * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      _ = 3 * (m : ℝ) * ‖ξ‖ * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (norm_sub_le _ _).trans (by linarith)

lemma re_euclidPhase_eq {m : ℕ} (ξ p : Fin m → Momentum) :
    (euclidPhase m ξ p).re = -∑ j : Fin m, ξ j 0 * p j 0 := by
  rw [euclidPhase_apply, Complex.sub_re, Complex.neg_re, Complex.re_sum, Complex.I_mul_re]
  have him : (∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (p j a.succ : ℂ)).im = 0 := by
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun a _ => by simp [Complex.mul_im]
  rw [him, neg_zero, sub_zero]
  congr 1; exact Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]

lemma norm_exp_euclidPhase_halfSpace_le {m : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    {ξ p : Fin m → Momentum} (hξR : ‖ξ‖ ≤ R) (hξδ : ∀ j, δ ≤ ξ j 0) (hp : ∀ j, -2 ≤ p j 0) :
    ‖Complex.exp (euclidPhase m ξ p)‖ ≤ Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ j : Fin m, p j 0) := by
  rw [Complex.norm_exp, re_euclidPhase_eq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsum : -∑ j : Fin m, ξ j 0 * p j 0 ≤ ∑ j : Fin m, (2 * R - δ * p j 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hξj : ξ j 0 ≤ R := by
      have h1 : |ξ j 0| ≤ R := by simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (ξ j) 0).trans (norm_le_pi_norm ξ j)).trans hξR
      exact (le_abs_self _).trans h1
    by_cases h0 : 0 ≤ p j 0
    · have hR_nn : 0 ≤ R := (norm_nonneg ξ).trans hξR
      nlinarith [hξδ j]
    · nlinarith [hp j, hξδ j, hδ]
  refine hsum.trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Raw Laplace–Fourier integral `∫ ξ, G ξ * exp (euclidPhase m ξ p)` for a compactly-supported `G`. -/
def euclidLaplaceRaw (m : ℕ) (G : SchwartzConfig m) (p : Fin m → Momentum) : ℂ :=
  ∫ ξ : Fin m → Momentum, G ξ * Complex.exp (euclidPhase m ξ p)

private lemma complex_exp_sub_one_sub_le_elft (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have h1 (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    have hftc : Complex.exp z - 1 = ∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := fun t _ => by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).cexp
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ =>
        z * Complex.exp ((t : ℂ) * z)).intervalIntegrable 0 1)).symm
    rw [hftc]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
      have ha := Complex.re_le_norm ((t : ℂ) * z)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at ha
      exact ha.trans (mul_le_of_le_one_left (norm_nonneg z) ht.2)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hftc : Complex.exp w - 1 - w = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w) - (s : ℂ) * w)
          (w * (Complex.exp ((t : ℂ) * w) - 1)) t := fun t _ => by
      have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_sub, mul_comm] using hl.cexp.fun_sub hl
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ =>
      w * (Complex.exp ((t : ℂ) * w) - 1)).intervalIntegrable 0 1)
    calc Complex.exp w - 1 - w
        = Complex.exp ((1 : ℝ) * w) - (1 : ℝ) * w - (Complex.exp ((0 : ℝ) * w) - (0 : ℝ) * w) := by simp; ring
      _ = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := hi.symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    have ha := h1 ((t : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at ha
    exact ha.trans (mul_le_mul (mul_le_of_le_one_left (norm_nonneg w) ht.2)
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg w) ht.2)) (Real.exp_pos _).le (norm_nonneg w))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

lemma continuous_euclidPhase_fixed {m : ℕ} (v : Fin m → Momentum) :
    Continuous (fun ξ : Fin m → Momentum => euclidPhase m ξ v) := by
  have hfun : (fun ξ : Fin m → Momentum => euclidPhase m ξ v) =
      fun ξ => -(∑ j : Fin m, (ξ j 0 : ℂ) * (v j 0 : ℂ)) -
        I * (∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (v j a.succ : ℂ)) := rfl
  rw [hfun]; fun_prop

lemma hasCompactSupport_of_norm_le {m : ℕ} {G : SchwartzConfig m} {R : ℝ}
    (hR : ∀ ξ : Fin m → Momentum, G ξ ≠ 0 → ‖ξ‖ ≤ R) :
    HasCompactSupport (⇑G : (Fin m → Momentum) → ℂ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin m → Momentum) R)
    fun ξ hξ => by rw [Metric.mem_closedBall, dist_zero_right]; exact hR ξ hξ

lemma integrable_euclidLaplaceRaw_deriv {m : ℕ} {G : SchwartzConfig m} {R : ℝ}
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (n : ℕ) (p : Fin m → Momentum) (v : Fin n → Fin m → Momentum) :
    Integrable (fun ξ : Fin m → Momentum =>
      G ξ * Complex.exp (euclidPhase m ξ p) * ∏ i : Fin n, euclidPhase m ξ (v i)) volume := by
  have hcont : Continuous (fun ξ : Fin m → Momentum =>
      G ξ * Complex.exp (euclidPhase m ξ p) * ∏ i : Fin n, euclidPhase m ξ (v i)) :=
    (G.continuous.mul (Complex.continuous_exp.comp (continuous_euclidPhase_fixed p))).mul
      (continuous_finsetProd _ fun i _ => continuous_euclidPhase_fixed (v i))
  exact hcont.integrable_of_hasCompactSupport
    ((hasCompactSupport_of_norm_le hR).mono fun ξ hξ h0 => hξ (by simp [h0]))

/-- Exact `n`-th Fréchet derivative of `euclidLaplaceRaw m G` for compactly-supported `G`. -/
def euclidLaplaceRawDeriv {m : ℕ} (G : SchwartzConfig m) {R : ℝ} (_hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (n : ℕ) (p : Fin m → Momentum) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin m → Momentum) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ∫ ξ : Fin m → Momentum,
        G ξ * Complex.exp (euclidPhase m ξ p) * ∏ i : Fin n, euclidPhase m ξ (v i)
      map_update_add' := fun v i x y => by
        rw [← integral_add (integrable_euclidLaplaceRaw_deriv hR n p _) (integrable_euclidLaplaceRaw_deriv hR n p _)]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only
        have hprod (w : Fin m → Momentum) :
            (∏ j : Fin n, euclidPhase m ξ (Function.update v i w j)) =
              euclidPhase m ξ w * ∏ j ∈ Finset.univ.erase i, euclidPhase m ξ (v j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hprod (x + y), hprod x, hprod y, map_add]; ring
      map_update_smul' := fun v i r x => by
        rw [Complex.real_smul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only
        have hprod (w : Fin m → Momentum) :
            (∏ j : Fin n, euclidPhase m ξ (Function.update v i w j)) =
              euclidPhase m ξ w * ∏ j ∈ Finset.univ.erase i, euclidPhase m ξ (v j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hprod (r • x), hprod x, map_smul, Complex.real_smul]; ring }
    ((∫ ξ : Fin m → Momentum, ‖G ξ‖) * ((4 * (m : ℝ) * R) ^ n * Real.exp (4 * (m : ℝ) * R * ‖p‖)))
    fun v => by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hintG : Integrable (fun ξ : Fin m → Momentum => ‖G ξ‖) volume :=
        G.continuous.norm.integrable_of_hasCompactSupport
          ((hasCompactSupport_of_norm_le hR).mono fun ξ hξ h0 => hξ (by simp [h0]))
      have hle : ∫ ξ : Fin m → Momentum, ‖G ξ * Complex.exp (euclidPhase m ξ p) * ∏ i : Fin n, euclidPhase m ξ (v i)‖ ≤
          ∫ ξ : Fin m → Momentum, ‖G ξ‖ * (((4 * (m : ℝ) * R) ^ n * Real.exp (4 * (m : ℝ) * R * ‖p‖)) * ∏ i : Fin n, ‖v i‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hintG.mul_const _) (ae_of_all _ fun ξ => ?_)
        dsimp only
        by_cases hG0 : G ξ = 0
        · simp [hG0]
        · have hξR : ‖ξ‖ ≤ R := hR ξ hG0
          rw [norm_mul, norm_mul, norm_prod]
          have hL : ‖euclidPhase m ξ‖ ≤ 4 * (m : ℝ) * R :=
            (opNorm_euclidPhase_le ξ).trans (mul_le_mul_of_nonneg_left hξR (by positivity))
          have hprod : ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖ ≤ (4 * (m : ℝ) * R) ^ n * ∏ i : Fin n, ‖v i‖ := by
            calc ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖
                ≤ ∏ i : Fin n, ((4 * (m : ℝ) * R) * ‖v i‖) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                  ((euclidPhase m ξ).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
              _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hexp : ‖Complex.exp (euclidPhase m ξ p)‖ ≤ Real.exp (4 * (m : ℝ) * R * ‖p‖) := by
            rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
            exact ((euclidPhase m ξ).le_opNorm p).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg p))
          have hmul := mul_le_mul hexp hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
          calc ‖G ξ‖ * ‖Complex.exp (euclidPhase m ξ p)‖ * ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖
              = ‖G ξ‖ * (‖Complex.exp (euclidPhase m ξ p)‖ * ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖) := by ring
            _ ≤ ‖G ξ‖ * (Real.exp (4 * (m : ℝ) * R * ‖p‖) * ((4 * (m : ℝ) * R) ^ n * ∏ i : Fin n, ‖v i‖)) :=
                mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
            _ = _ := by ring
      exact hle.trans_eq (by rw [integral_mul_const]; ring)

private lemma hasFDerivAt_euclidLaplaceRawDeriv {m : ℕ} (G : SchwartzConfig m) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (n : ℕ) (p₀ : Fin m → Momentum) :
    HasFDerivAt (euclidLaplaceRawDeriv G hR0 hR n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Fin m → Momentum) ℂ
        (euclidLaplaceRawDeriv G hR0 hR (n + 1) p₀)) p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hintG : Integrable (fun ξ : Fin m → Momentum => ‖G ξ‖) volume :=
    G.continuous.norm.integrable_of_hasCompactSupport
      ((hasCompactSupport_of_norm_le hR).mono fun ξ hξ h0 => hξ (by simp [h0]))
  have hIG_nn : 0 ≤ ∫ ξ : Fin m → Momentum, ‖G ξ‖ := integral_nonneg fun _ => norm_nonneg _
  let M : ℝ := (∫ ξ : Fin m → Momentum, ‖G ξ‖) * Real.exp (4 * (m : ℝ) * R * ‖p₀‖) *
    ((4 * (m : ℝ) * R) ^ 2 * Real.exp (4 * (m : ℝ) * R)) * (4 * (m : ℝ) * R) ^ n
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg hIG_nn (Real.exp_pos _).le) (by positivity)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin m → Momentum)
    (lt_min zero_lt_one (div_pos hc (by linarith : (0 : ℝ) < M + 1)))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
  have hhc : ‖h‖ ≤ c / (M + 1) := hh.le.trans (min_le_right _ _)
  have hnorm_le :
      ‖euclidLaplaceRawDeriv G hR0 hR n (p₀ + h) - euclidLaplaceRawDeriv G hR0 hR n p₀ -
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Fin m → Momentum) ℂ
          (euclidLaplaceRawDeriv G hR0 hR (n + 1) p₀)) h‖ ≤ M * ‖h‖ ^ 2 := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    change ‖euclidLaplaceRawDeriv G hR0 hR n (p₀ + h) v - euclidLaplaceRawDeriv G hR0 hR n p₀ v -
        euclidLaplaceRawDeriv G hR0 hR (n + 1) p₀ (Fin.cons h v)‖ ≤ M * ‖h‖ ^ 2 * ∏ i : Fin n, ‖v i‖
    have hsub_int : Integrable (fun ξ : Fin m → Momentum =>
        G ξ * Complex.exp (euclidPhase m ξ (p₀ + h)) * (∏ i : Fin n, euclidPhase m ξ (v i)) -
        G ξ * Complex.exp (euclidPhase m ξ p₀) * (∏ i : Fin n, euclidPhase m ξ (v i))) volume :=
      (integrable_euclidLaplaceRaw_deriv hR n (p₀ + h) v).sub (integrable_euclidLaplaceRaw_deriv hR n p₀ v)
    change ‖(∫ ξ, _) - (∫ ξ, _) - (∫ ξ, _)‖ ≤ _
    rw [← integral_sub (integrable_euclidLaplaceRaw_deriv hR n (p₀ + h) v) (integrable_euclidLaplaceRaw_deriv hR n p₀ v),
      ← integral_sub hsub_int (integrable_euclidLaplaceRaw_deriv hR (n + 1) p₀ (Fin.cons (α := fun _ => Fin m → Momentum) h v))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ ξ : Fin m → Momentum,
        ‖G ξ * Complex.exp (euclidPhase m ξ (p₀ + h)) * (∏ i : Fin n, euclidPhase m ξ (v i)) -
          G ξ * Complex.exp (euclidPhase m ξ p₀) * (∏ i : Fin n, euclidPhase m ξ (v i)) -
          G ξ * Complex.exp (euclidPhase m ξ p₀) *
            ∏ i : Fin (n + 1), euclidPhase m ξ (Fin.cons (α := fun _ => Fin m → Momentum) h v i)‖ ≤
        ∫ ξ : Fin m → Momentum, ‖G ξ‖ * (Real.exp (4 * (m : ℝ) * R * ‖p₀‖) *
          ((4 * (m : ℝ) * R) ^ 2 * Real.exp (4 * (m : ℝ) * R)) * (4 * (m : ℝ) * R) ^ n * ‖h‖ ^ 2 * ∏ i : Fin n, ‖v i‖) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hintG.mul_const _) (ae_of_all _ fun ξ => ?_)
      dsimp only
      by_cases hG0 : G ξ = 0
      · simp [hG0]
      · have hξR : ‖ξ‖ ≤ R := hR ξ hG0
        have hL : ‖euclidPhase m ξ‖ ≤ 4 * (m : ℝ) * R :=
          (opNorm_euclidPhase_le ξ).trans (mul_le_mul_of_nonneg_left hξR (by positivity))
        have hfact :
            G ξ * Complex.exp (euclidPhase m ξ (p₀ + h)) * (∏ i : Fin n, euclidPhase m ξ (v i)) -
              G ξ * Complex.exp (euclidPhase m ξ p₀) * (∏ i : Fin n, euclidPhase m ξ (v i)) -
              G ξ * Complex.exp (euclidPhase m ξ p₀) *
                ∏ i : Fin (n + 1), euclidPhase m ξ (Fin.cons (α := fun _ => Fin m → Momentum) h v i) =
            G ξ * Complex.exp (euclidPhase m ξ p₀) *
              (Complex.exp (euclidPhase m ξ h) - 1 - euclidPhase m ξ h) * ∏ i : Fin n, euclidPhase m ξ (v i) := by
          rw [map_add, Complex.exp_add, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
        rw [hfact, norm_mul, norm_mul, norm_mul, norm_prod]
        have hLh : ‖euclidPhase m ξ h‖ ≤ (4 * (m : ℝ) * R) * ‖h‖ :=
          ((euclidPhase m ξ).le_opNorm h).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg h))
        have hrem : ‖Complex.exp (euclidPhase m ξ h) - 1 - euclidPhase m ξ h‖ ≤
            ((4 * (m : ℝ) * R) ^ 2 * Real.exp (4 * (m : ℝ) * R)) * ‖h‖ ^ 2 := by
          refine (complex_exp_sub_one_sub_le_elft _).trans ?_
          have hexp_h : Real.exp ‖euclidPhase m ξ h‖ ≤ Real.exp (4 * (m : ℝ) * R) :=
            Real.exp_le_exp.mpr (hLh.trans (mul_le_of_le_one_right (by positivity) hh1))
          calc ‖euclidPhase m ξ h‖ ^ 2 * Real.exp ‖euclidPhase m ξ h‖
              ≤ ((4 * (m : ℝ) * R) * ‖h‖) ^ 2 * Real.exp (4 * (m : ℝ) * R) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hLh 2) hexp_h (Real.exp_pos _).le (by positivity)
            _ = _ := by rw [mul_pow]; ring
        have hprod : ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖ ≤ (4 * (m : ℝ) * R) ^ n * ∏ i : Fin n, ‖v i‖ := by
          calc ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖
              ≤ ∏ i : Fin n, ((4 * (m : ℝ) * R) * ‖v i‖) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                ((euclidPhase m ξ).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
            _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hexp0 : ‖Complex.exp (euclidPhase m ξ p₀)‖ ≤ Real.exp (4 * (m : ℝ) * R * ‖p₀‖) := by
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
          exact ((euclidPhase m ξ).le_opNorm p₀).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg p₀))
        have h1 := mul_le_mul (mul_le_mul hexp0 hrem (norm_nonneg _) (Real.exp_pos _).le) hprod
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        calc ‖G ξ‖ * ‖Complex.exp (euclidPhase m ξ p₀)‖ * ‖Complex.exp (euclidPhase m ξ h) - 1 - euclidPhase m ξ h‖ *
              ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖
            = ‖G ξ‖ * (‖Complex.exp (euclidPhase m ξ p₀)‖ * ‖Complex.exp (euclidPhase m ξ h) - 1 - euclidPhase m ξ h‖ *
              ∏ i : Fin n, ‖euclidPhase m ξ (v i)‖) := by ring
          _ ≤ ‖G ξ‖ * (Real.exp (4 * (m : ℝ) * R * ‖p₀‖) *
              (((4 * (m : ℝ) * R) ^ 2 * Real.exp (4 * (m : ℝ) * R)) * ‖h‖ ^ 2) *
              ((4 * (m : ℝ) * R) ^ n * ∏ i : Fin n, ‖v i‖)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = _ := by ring
    exact hle.trans_eq (by rw [integral_mul_const]; dsimp only [M]; ring)
  calc ‖_‖ ≤ M * ‖h‖ ^ 2 := hnorm_le
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ ((M + 1) * (c / (M + 1))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hhc (norm_nonneg _) (by linarith)) (norm_nonneg _)
    _ = c * ‖h‖ := by rw [mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)]

lemma iteratedFDeriv_euclidLaplaceRaw {m : ℕ} (G : SchwartzConfig m) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (n : ℕ) :
    iteratedFDeriv ℝ n (euclidLaplaceRaw m G) = euclidLaplaceRawDeriv G hR0 hR n := by
  induction n with
  | zero =>
    funext p; ext v; rw [iteratedFDeriv_zero_apply]; change euclidLaplaceRaw m G p = ∫ ξ, _; simp [euclidLaplaceRaw]
  | succ n ih =>
    funext p
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      (hasFDerivAt_euclidLaplaceRawDeriv G hR0 hR n p).fderiv, LinearIsometryEquiv.symm_apply_apply]

lemma contDiff_euclidLaplaceRaw {m : ℕ} (G : SchwartzConfig m) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) : ContDiff ℝ (⊤ : ℕ∞) (euclidLaplaceRaw m G) := by
  rw [contDiff_iff_continuous_differentiable]
  refine ⟨fun k _ => ?_, fun k _ => ?_⟩
  · rw [iteratedFDeriv_euclidLaplaceRaw G hR0 hR k]
    exact continuous_iff_continuousAt.mpr fun p => (hasFDerivAt_euclidLaplaceRawDeriv G hR0 hR k p).continuousAt
  · rw [iteratedFDeriv_euclidLaplaceRaw G hR0 hR k]
    exact fun p => (hasFDerivAt_euclidLaplaceRawDeriv G hR0 hR k p).differentiableAt

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
