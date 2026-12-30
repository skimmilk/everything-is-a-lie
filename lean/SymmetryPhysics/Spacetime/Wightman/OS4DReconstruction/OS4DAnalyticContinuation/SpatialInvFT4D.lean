/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.CoordDiffOps4D

/-!
# Partial Spatial Inverse Fourier Transform and Helmholtz Decay Bounds on `SchwartzConfig m`

Defines the partial spatial inverse Fourier transform `spatialInvFT4D` on `SchwartzConfig m`
at fixed energy `E_vec : Fin m → ℝ`, proves the exact integration-by-parts identities
`spatialInvFT4D_coordDerivCLM`, `spatialInvFT4D_spatialLapl1CLM`, and
`spatialInvFT4D_spatialLaplOp4D`, and establishes the uniform decay and seminorm bound
`norm_spatialInvFT4D_le`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical FourierTransform

noncomputable section

/-- Partial spatial inverse Fourier transform in `p_sp ∈ (ℝ³)^m` at fixed energy `E_vec ∈ ℝ^m`:
`(2π)^{-3m} ∫ p_sp, φ (joinTimeSpace4D m E_vec p_sp) * exp (+i ∑_{j, a} p_sp_{j,a} y_{j,a})`. -/
def spatialInvFT4D (m : ℕ) (φ : SchwartzConfig m) (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ : ℂ) *
    ∫ p_sp : Fin m → Fin 3 → ℝ,
      φ (joinTimeSpace4D m E_vec p_sp) *
        Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))

lemma integrable_inv_one_add_abs_sq : Integrable (fun t : ℝ => (1 + |t|)⁻¹ ^ 2) volume := by
  have hle : ∀ t : ℝ, ‖(1 + |t|)⁻¹ ^ 2‖ ≤ 2 * ((1 : ℝ) ^ 2 + t ^ 2)⁻¹ := fun t => by
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ^ 2 + t ^ 2 ≤ 2 * (1 + |t|) ^ 2 := by
      have hab : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [abs_nonneg t]
    rw [inv_pow, show 2 * ((1 : ℝ) ^ 2 + t ^ 2)⁻¹ = 2 / ((1 : ℝ) ^ 2 + t ^ 2) by ring,
      le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have hcont : Continuous fun t : ℝ => (1 + |t|)⁻¹ ^ 2 :=
    ((continuous_const.add continuous_abs).inv₀ fun t => by
      change (1 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t]).pow 2
  exact ((integrable_inv_sq_add_sq zero_lt_one).const_mul 2).mono'
    hcont.aestronglyMeasurable (ae_of_all _ hle)

/-- 1D integration by parts for a Schwartz slice against `exp (I * t * s)`. -/
private lemma integral_deriv_mul_exp_1d {g g' : ℝ → ℂ} {s : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg_int : Integrable g volume) (hg'_int : Integrable g' volume)
    (hg_top : Tendsto g atTop (𝓝 0)) (hg_bot : Tendsto g atBot (𝓝 0)) :
    ∫ t : ℝ, g' t * Complex.exp (I * ((t * s : ℝ) : ℂ)) =
      -(I * (s : ℂ)) * ∫ t : ℝ, g t * Complex.exp (I * ((t * s : ℝ) : ℂ)) := by
  let F : ℝ → ℂ := fun t => g t * Complex.exp (I * ((t * s : ℝ) : ℂ))
  let F' : ℝ → ℂ := fun t => g' t * Complex.exp (I * ((t * s : ℝ) : ℂ)) +
    g t * ((I * (s : ℂ)) * Complex.exp (I * ((t * s : ℝ) : ℂ)))
  have hF_deriv (t : ℝ) : HasDerivAt F (F' t) t := by
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (I * ((u * s : ℝ) : ℂ)))
        ((I * (s : ℂ)) * Complex.exp (I * ((t * s : ℝ) : ℂ))) t := by
      have hlin : HasDerivAt (fun u : ℝ => I * ((u * s : ℝ) : ℂ)) (I * (s : ℂ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * (s : ℂ)) (s : ℂ) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (s : ℂ)
        simpa [Complex.ofReal_mul] using h1.const_mul I
      simpa [mul_comm] using hlin.cexp
    exact (hderiv t).mul hexp
  have hexp_norm (t : ℝ) : ‖Complex.exp (I * ((t * s : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by rw [norm_mul, hexp_norm, mul_one]) (by simpa using hg_top.norm)
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm (fun t => by rw [norm_mul, hexp_norm, mul_one]) (by simpa using hg_bot.norm)
  have h1_int : Integrable (fun t => g' t * Complex.exp (I * ((t * s : ℝ) : ℂ))) volume :=
    hg'_int.norm.mono' (hg'_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (I * ((t * s : ℝ) : ℂ))).aestronglyMeasurable)
      (ae_of_all _ fun t => by rw [norm_mul, hexp_norm, mul_one])
  have h2_int : Integrable (fun t => g t * ((I * (s : ℂ)) * Complex.exp (I * ((t * s : ℝ) : ℂ)))) volume :=
    (hg_int.norm.const_mul ‖I * (s : ℂ)‖).mono'
      (hg_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
        (I * (s : ℂ)) * Complex.exp (I * ((t * s : ℝ) : ℂ))).aestronglyMeasurable)
      (ae_of_all _ fun t => by rw [norm_mul, norm_mul, hexp_norm, mul_one, mul_comm])
  have hzero : ∫ t : ℝ, F' t = 0 := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hF_deriv (h1_int.add h2_int) hF_bot hF_top
    simpa using h
  rw [show (∫ t : ℝ, F' t) = (∫ t : ℝ, g' t * Complex.exp (I * ((t * s : ℝ) : ℂ))) +
      (I * (s : ℂ)) * (∫ t : ℝ, g t * Complex.exp (I * ((t * s : ℝ) : ℂ))) by
    rw [MeasureTheory.integral_add h1_int h2_int, ← MeasureTheory.integral_const_mul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun t => by ring)] at hzero
  linear_combination hzero

/-- Integrability of `p_sp ↦ φ (joinTimeSpace4D m E_vec p_sp) * exp (I * ∑ p_sp · y)`. -/
lemma integrable_spatialInvFT4D_integrand {m : ℕ} (φ : SchwartzConfig m)
    (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    Integrable (fun p_sp : Fin m → Fin 3 → ℝ =>
      φ (joinTimeSpace4D m E_vec p_sp) *
        Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) volume := by
  let S : ℝ := ∑ k ∈ Finset.range (m * 0 + 3 * m * 2 + 1),
    ((Nat.choose (m * 0 + 3 * m * 2) k : ℝ) * SchwartzMap.seminorm ℂ k 0 φ)
  have hdom : Integrable (fun p_sp : Fin m → Fin 3 → ℝ =>
      S * ∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ 2) volume :=
    (Integrable.fintype_prod fun _ : Fin m =>
      Integrable.fintype_prod fun _ : Fin 3 => integrable_inv_one_add_abs_sq).const_mul S
  have hcont : Continuous (fun p_sp : Fin m → Fin 3 → ℝ =>
      φ (joinTimeSpace4D m E_vec p_sp) *
        Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) := by
    refine (φ.continuous.comp ((splitTimeSpace4D m).symm.continuous.comp
      (continuous_const.prodMk continuous_id))).mul ?_
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p_sp => ?_)
  have hexp : ‖Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)).re = 0 := by
      have hs : ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ) =
          ((∑ j : Fin m, ∑ a : Fin 3, p_sp j a * y j a : ℝ) : ℂ) := by push_cast; rfl
      rw [hs]; simp
    rw [hre, Real.exp_zero]
  rw [norm_mul, hexp, mul_one]
  have hbd := norm_schwartzConfig_coord_decay 0 2 φ E_vec p_sp
  simp only [pow_zero, Finset.prod_const_one, one_mul] at hbd
  exact hbd.trans_eq (mul_comm _ S)

/-- Single spatial partial-derivative integration by parts for `spatialInvFT4D`. -/
lemma spatialInvFT4D_coordDerivCLM {m : ℕ} (j : Fin m) (a : Fin 3) (φ : SchwartzConfig m)
    (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    spatialInvFT4D m (coordDerivCLM m j a.succ φ) E_vec y =
      -(I * (y j a : ℂ)) * spatialInvFT4D m φ E_vec y := by
  unfold spatialInvFT4D
  rw [← mul_assoc, mul_comm (-(I * (y j a : ℂ))), mul_assoc]
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := j.2; omega⟩
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin 3 → ℝ) j
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let e : (Fin (n + 1) → Fin 3 → ℝ) ≃ᵐ ((Fin 2 → ℝ) × (Fin n → Fin 3 → ℝ)) × ℝ :=
    ((e1.trans (e2.prodCongr (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodAssoc).trans
      MeasurableEquiv.prodComm
  have hmp_e : MeasurePreserving e volume ((volume.prod volume).prod volume) := by
    have h1 : MeasurePreserving e1 volume (volume.prod volume) := by
      rw [volume_pi, volume_pi]
      exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure (Fin 3 → ℝ))) j
    have h2 : MeasurePreserving e2 volume (volume.prod volume) := by
      rw [volume_pi, volume_pi]
      exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) a
    exact Measure.measurePreserving_swap.comp
      ((measurePreserving_prodAssoc _ _ _).comp ((h2.prod (MeasurePreserving.id _)).comp h1))
  rw [← hmp_e.symm.integral_comp' (g := fun p_sp =>
        coordDerivCLM (n + 1) j a.succ φ (joinTimeSpace4D (n + 1) E_vec p_sp) *
          Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((p_sp j' a' * y j' a' : ℝ) : ℂ))),
      ← hmp_e.symm.integral_comp' (g := fun p_sp =>
        φ (joinTimeSpace4D (n + 1) E_vec p_sp) *
          Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((p_sp j' a' * y j' a' : ℝ) : ℂ)))]
  have hint_d : Integrable (fun q =>
      coordDerivCLM (n + 1) j a.succ φ (joinTimeSpace4D (n + 1) E_vec (e.symm q)) *
        Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((e.symm q j' a' * y j' a' : ℝ) : ℂ)))
      ((volume.prod volume).prod volume) := by
    rw [← hmp_e.integrable_comp_emb e.measurableEmbedding]
    have hcomp : ((fun q =>
        coordDerivCLM (n + 1) j a.succ φ (joinTimeSpace4D (n + 1) E_vec (e.symm q)) *
          Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((e.symm q j' a' * y j' a' : ℝ) : ℂ))) ∘ ⇑e) =
        fun p_sp => coordDerivCLM (n + 1) j a.succ φ (joinTimeSpace4D (n + 1) E_vec p_sp) *
          Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((p_sp j' a' * y j' a' : ℝ) : ℂ)) :=
      funext fun p_sp => by simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [hcomp]
    exact integrable_spatialInvFT4D_integrand (coordDerivCLM (n + 1) j a.succ φ) E_vec y
  have hint_0 : Integrable (fun q =>
      φ (joinTimeSpace4D (n + 1) E_vec (e.symm q)) *
        Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((e.symm q j' a' * y j' a' : ℝ) : ℂ)))
      ((volume.prod volume).prod volume) := by
    rw [← hmp_e.integrable_comp_emb e.measurableEmbedding]
    have hcomp : ((fun q =>
        φ (joinTimeSpace4D (n + 1) E_vec (e.symm q)) *
          Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((e.symm q j' a' * y j' a' : ℝ) : ℂ))) ∘ ⇑e) =
        fun p_sp => φ (joinTimeSpace4D (n + 1) E_vec p_sp) *
          Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((p_sp j' a' * y j' a' : ℝ) : ℂ)) :=
      funext fun p_sp => by simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [hcomp]
    exact integrable_spatialInvFT4D_integrand φ E_vec y
  rw [MeasureTheory.integral_prod _ hint_d, MeasureTheory.integral_prod _ hint_0,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun rest => ?_)
  have he_symm (t : ℝ) : e.symm (rest, t) = Fin.insertNth j (Fin.insertNth a t rest.1) rest.2 := rfl
  let base : Fin (n + 1) → Fin 3 → ℝ := e.symm (rest, 0)
  have hshift (t : ℝ) :
      joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)) =
      joinTimeSpace4D (n + 1) E_vec base + t • basisVec4D (n + 1) j a.succ := by
    ext j' μ
    have hpt (k : Fin (n + 1)) (b : Fin 3) :
        e.symm (rest, t) k b = base k b + if k = j ∧ b = a then t else 0 := by
      rw [he_symm t, show base = Fin.insertNth j (Fin.insertNth a 0 rest.1) rest.2 from he_symm 0]
      by_cases hk : k = j
      · subst hk
        simp only [Fin.insertNth_apply_same, true_and]
        by_cases hb : b = a
        · subst hb; simp [Fin.insertNth_apply_same]
        · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
          simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    refine Fin.cases ?_ (fun b => ?_) μ
    · by_cases hk : j' = j
      · subst hk; simp [joinTimeSpace4D_apply_zero, basisVec4D]
      · simp [joinTimeSpace4D_apply_zero, basisVec4D, hk]
    · simp only [joinTimeSpace4D_apply_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        basisVec4D, hpt j' b]
      by_cases hk : j' = j
      · subst hk
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb, Fin.succ_inj]
      · simp [hk]
  let phaseRest : ℂ := Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((base j' a' * y j' a' : ℝ) : ℂ))
  have hexp_split (t : ℝ) :
      Complex.exp (I * ∑ j' : Fin (n + 1), ∑ a' : Fin 3, ((e.symm (rest, t) j' a' * y j' a' : ℝ) : ℂ)) =
      phaseRest * Complex.exp (I * ((t * y j a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    have hpt (k : Fin (n + 1)) (b : Fin 3) : e.symm (rest, t) k b =
        (joinTimeSpace4D (n + 1) E_vec base + t • basisVec4D (n + 1) j a.succ) k b.succ := by
      rw [← hshift t, joinTimeSpace4D_apply_succ]
    have hterm (k : Fin (n + 1)) (b : Fin 3) :
        ((e.symm (rest, t) k b * y k b : ℝ) : ℂ) =
        ((base k b * y k b : ℝ) : ℂ) + if k = j ∧ b = a then ((t * y j a : ℝ) : ℂ) else 0 := by
      rw [hpt k b]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, joinTimeSpace4D_apply_succ, basisVec4D]
      by_cases hk : k = j
      · subst hk
        by_cases hb : b = a
        · subst hb; simp [add_mul]
        · simp [hb, Fin.succ_inj]
      · simp [hk]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_ite : ∑ k : Fin (n + 1), ∑ b : Fin 3, (if k = j ∧ b = a then ((t * y j a : ℝ) : ℂ) else 0) =
        ((t * y j a : ℝ) : ℂ) := by
      have hinner (k : Fin (n + 1)) :
          ∑ b : Fin 3, (if k = j ∧ b = a then ((t * y j a : ℝ) : ℂ) else 0) =
          if k = j then ((t * y j a : ℝ) : ℂ) else 0 := by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      simp_rw [hinner]; simp
    rw [hsum_ite, mul_add]
  simp_rw [hexp_split]
  have hpull1 : (∫ t : ℝ, coordDerivCLM (n + 1) j a.succ φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t))) *
      (phaseRest * Complex.exp (I * ((t * y j a : ℝ) : ℂ)))) =
      phaseRest * ∫ t : ℝ, coordDerivCLM (n + 1) j a.succ φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t))) *
        Complex.exp (I * ((t * y j a : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have hpull2 : (∫ t : ℝ, φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t))) *
      (phaseRest * Complex.exp (I * ((t * y j a : ℝ) : ℂ)))) =
      phaseRest * ∫ t : ℝ, φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t))) *
        Complex.exp (I * ((t * y j a : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [hpull1, hpull2, ← mul_assoc, mul_comm (-(I * (y j a : ℂ))) phaseRest, mul_assoc]
  congr 1
  let g : ℝ → ℂ := fun t => φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))
  let g' : ℝ → ℂ := fun t => coordDerivCLM (n + 1) j a.succ φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have h0 := hasDerivAt_slice_coordDerivCLM j a.succ φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))
    have htr : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt (fun s : ℝ => φ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)) + s • basisVec4D (n + 1) j a.succ))
        (g' t) ((fun u : ℝ => u - t) t) := by simpa [sub_self] using h0
    have hc := HasDerivAt.scomp (h := fun u : ℝ => u - t) t h0' htr
    rw [one_smul] at hc
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [g, Function.comp_apply]
    rw [hshift u, hshift t, add_assoc, ← add_smul, add_sub_cancel]
  have hdecay_1d (ψ : SchwartzConfig (n + 1)) :
      Integrable (fun t : ℝ => ψ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))) volume ∧
      Tendsto (fun t : ℝ => ψ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => ψ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))) atBot (𝓝 0) := by
    let Cψ : ℝ := ∑ k ∈ Finset.range ((n + 1) * 0 + 3 * (n + 1) * 2 + 1),
      ((Nat.choose ((n + 1) * 0 + 3 * (n + 1) * 2) k : ℝ) * SchwartzMap.seminorm ℂ k 0 ψ)
    have hbd (t : ℝ) : ‖ψ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))‖ ≤ Cψ * (1 + |t|)⁻¹ ^ 2 := by
      have h1 := norm_schwartzConfig_coord_decay 0 2 ψ E_vec (e.symm (rest, t))
      simp only [pow_zero, Finset.prod_const_one, one_mul] at h1
      have hcoord : e.symm (rest, t) j a = t := by
        have h := congr_fun (congr_fun (hshift t) j) a.succ
        simp only [joinTimeSpace4D_apply_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          basisVec4D, Pi.single_eq_same, mul_one] at h
        have hbase0 : base j a = 0 := by
          rw [show base = Fin.insertNth j (Fin.insertNth a 0 rest.1) rest.2 from he_symm 0,
            Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        linarith
      have hprod_le : (∏ j' : Fin (n + 1), ∏ a' : Fin 3, (1 + |e.symm (rest, t) j' a'|)⁻¹ ^ 2) ≤
          (1 + |t|)⁻¹ ^ 2 := by
        have hle1 (j' : Fin (n + 1)) (a' : Fin 3) : (1 + |e.symm (rest, t) j' a'|)⁻¹ ^ 2 ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [abs_nonneg (e.symm (rest, t) j' a')]))
        have hinner : (∏ a' : Fin 3, (1 + |e.symm (rest, t) j a'|)⁻¹ ^ 2) ≤ (1 + |t|)⁻¹ ^ 2 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), hcoord]
          exact mul_le_of_le_one_right (by positivity)
            (Finset.prod_le_one (fun _ _ => by positivity) fun a' _ => hle1 j a')
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.prod_le_one (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun j' _ =>
            Finset.prod_le_one (fun _ _ => by positivity) fun a' _ => hle1 j' a')).trans hinner
      have hCψ_nn : 0 ≤ Cψ := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      exact h1.trans ((mul_le_mul_of_nonneg_right hprod_le hCψ_nn).trans_eq (mul_comm _ _))
    have hcont : Continuous (fun t : ℝ => ψ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))) := by
      have hlin : Continuous (fun t : ℝ => joinTimeSpace4D (n + 1) E_vec base + t • basisVec4D (n + 1) j a.succ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (ψ.continuous.comp hlin).congr fun t => congr_arg ψ (hshift t).symm
    have hint : Integrable (fun t : ℝ => ψ (joinTimeSpace4D (n + 1) E_vec (e.symm (rest, t)))) volume :=
      (integrable_inv_one_add_abs_sq.const_mul Cψ).mono' hcont.aestronglyMeasurable (ae_of_all _ hbd)
    have htop_lim : Tendsto (fun t : ℝ => Cψ * (1 + |t|)⁻¹ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 1 + |t|) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
      simpa using ((tendsto_inv_atTop_zero.comp h1).pow 2).const_mul Cψ
    have hbot_lim : Tendsto (fun t : ℝ => Cψ * (1 + |t|)⁻¹ ^ 2) atBot (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 1 + |t|) atBot atTop :=
        tendsto_atTop_add_const_left _ 1 tendsto_abs_atBot_atTop
      simpa using ((tendsto_inv_atTop_zero.comp h1).pow 2).const_mul Cψ
    exact ⟨hint, squeeze_zero_norm hbd htop_lim, squeeze_zero_norm hbd hbot_lim⟩
  have h0 := hdecay_1d φ
  have hd := hdecay_1d (coordDerivCLM (n + 1) j a.succ φ)
  exact integral_deriv_mul_exp_1d hg_deriv h0.1 hd.1 h0.2.1 h0.2.2

/-- Exact single-coordinate Helmholtz integration-by-parts identity for `spatialInvFT4D`. -/
lemma spatialInvFT4D_spatialLapl1CLM {m : ℕ} (j : Fin m) (a : Fin 3) (φ : SchwartzConfig m)
    (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    spatialInvFT4D m (spatialLapl1CLM m j a φ) E_vec y =
      ((1 + (y j a) ^ 2 : ℝ) : ℂ) * spatialInvFT4D m φ E_vec y := by
  have hlin : spatialInvFT4D m (spatialLapl1CLM m j a φ) E_vec y =
      spatialInvFT4D m φ E_vec y -
      spatialInvFT4D m (coordDerivCLM m j a.succ (coordDerivCLM m j a.succ φ)) E_vec y := by
    unfold spatialInvFT4D
    rw [← mul_sub, ← MeasureTheory.integral_sub
      (integrable_spatialInvFT4D_integrand φ E_vec y)
      (integrable_spatialInvFT4D_integrand (coordDerivCLM m j a.succ (coordDerivCLM m j a.succ φ)) E_vec y)]
    congr 1; exact integral_congr_ae (ae_of_all _ fun p_sp => by
      change (φ _ - coordDerivCLM m j a.succ (coordDerivCLM m j a.succ φ) _) * _ = _
      ring)
  rw [hlin, spatialInvFT4D_coordDerivCLM, spatialInvFT4D_coordDerivCLM]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Exact multi-coordinate Helmholtz integration-by-parts identity for `spatialInvFT4D`. -/
theorem spatialInvFT4D_spatialLaplOp4D {m : ℕ} (K : ℕ) (φ : SchwartzConfig m)
    (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    spatialInvFT4D m (spatialLaplOp4D m K φ) E_vec y =
      (∏ j : Fin m, ∏ a : Fin 3, ((1 + (y j a) ^ 2 : ℝ) : ℂ) ^ K) *
        spatialInvFT4D m φ E_vec y := by
  have hiter (j : Fin m) (a : Fin 3) (k : ℕ) (ψ : SchwartzConfig m) :
      spatialInvFT4D m (iterCLM k (spatialLapl1CLM m j a) ψ) E_vec y =
        ((1 + (y j a) ^ 2 : ℝ) : ℂ) ^ k * spatialInvFT4D m ψ E_vec y := by
    induction k with
    | zero => simp [iterCLM]
    | succ k ih =>
      rw [iterCLM_succ_apply, spatialInvFT4D_spatialLapl1CLM, ih, pow_succ']; ring
  have hfold_inner (j : Fin m) (L : List (Fin 3)) (acc : SchwartzConfig m →L[ℂ] SchwartzConfig m) :
      spatialInvFT4D m ((L.foldl (fun acc' a => (iterCLM K (spatialLapl1CLM m j a)).comp acc') acc) φ) E_vec y =
        (L.map fun a => ((1 + (y j a) ^ 2 : ℝ) : ℂ) ^ K).prod * spatialInvFT4D m (acc φ) E_vec y := by
    induction L generalizing acc with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih ((iterCLM K (spatialLapl1CLM m j a)).comp acc), ContinuousLinearMap.comp_apply,
        hiter j a K (acc φ)]; ring
  have hfold_outer (L : List (Fin m)) (acc : SchwartzConfig m →L[ℂ] SchwartzConfig m) :
      spatialInvFT4D m ((L.foldl (fun acc j => (List.finRange 3).foldl
          (fun acc' a => (iterCLM K (spatialLapl1CLM m j a)).comp acc') acc) acc) φ) E_vec y =
        (L.map fun j => ∏ a : Fin 3, ((1 + (y j a) ^ 2 : ℝ) : ℂ) ^ K).prod *
          spatialInvFT4D m (acc φ) E_vec y := by
    induction L generalizing acc with
    | nil => simp
    | cons j rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, hfold_inner j (List.finRange 3) acc, ← Fin.prod_univ_def]; ring
  unfold spatialLaplOp4D
  rw [hfold_outer (List.finRange m) (ContinuousLinearMap.id ℂ _), ← Fin.prod_univ_def]
  rfl

/-- **Uniform Decay and Seminorm Bound for `spatialInvFT4D`:**
for every `m, A, K : ℕ`, there exist a constant `C ≥ 0` and a finite set `s : Finset (ℕ × ℕ)`
such that `‖spatialInvFT4D m φ E_vec y‖` decays as `∏ (1 + |E_vec j|)^{-A} * ∏ (1 + (y j a)^2)^{-K}`
controlled uniformly by `∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ`. -/
theorem norm_spatialInvFT4D_le (m A K : ℕ) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧
      ∀ (φ : SchwartzConfig m) (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ),
        ‖spatialInvFT4D m φ E_vec y‖ ≤
          C * (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) *
            (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ K) *
            ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ := by
  let N : ℕ := m * A + 3 * m * 2
  let L : SchwartzConfig m →L[ℂ] SchwartzConfig m := spatialLaplOp4D m K
  have hsem (k : ℕ) : ∃ (s_k : Finset (ℕ × ℕ)) (C_k : ℝ), 0 ≤ C_k ∧
      ∀ φ : SchwartzConfig m, SchwartzMap.seminorm ℂ k 0 (L φ) ≤
        C_k * ∑ kl ∈ s_k, SchwartzMap.seminorm ℂ kl.1 kl.2 φ := by
    have hcont : Continuous ((SchwartzMap.seminorm ℂ k 0).comp L.toLinearMap) :=
      ((schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).continuous_seminorm (k, 0)).comp L.continuous
    obtain ⟨s_k, C_k, -, hbd⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
      ((SchwartzMap.seminorm ℂ k 0).comp L.toLinearMap) hcont
    refine ⟨s_k, C_k, C_k.coe_nonneg, fun φ => (hbd φ).trans (mul_le_mul_of_nonneg_left ?_ C_k.coe_nonneg)⟩
    exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun kl hkl =>
      Finset.single_le_sum (fun _ _ => apply_nonneg _ _) hkl
  choose s_k C_k hCk_nn hCk_bd using hsem
  let s : Finset (ℕ × ℕ) := (Finset.range (N + 1)).biUnion s_k
  let I_sp : ℝ := ∫ p_sp : Fin m → Fin 3 → ℝ, ∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ 2
  have hIsp_nn : 0 ≤ I_sp := integral_nonneg fun _ =>
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  let C_sum : ℝ := ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * C_k k
  let C : ℝ := ((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ * I_sp * C_sum
  have hC_nn : 0 ≤ C := by
    have hcs : 0 ≤ C_sum := Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hCk_nn k)
    positivity
  refine ⟨C, s, hC_nn, fun φ E_vec y => ?_⟩
  have hden_pos : 0 < ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2) ^ K :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => pow_pos (by positivity) K
  have hinv_eq : (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ K) =
      (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2) ^ K)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ => by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun a _ => inv_pow _ _
  have hnorm_ibp : (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2) ^ K) * ‖spatialInvFT4D m φ E_vec y‖ =
      ‖spatialInvFT4D m (L φ) E_vec y‖ := by
    rw [spatialInvFT4D_spatialLaplOp4D K φ E_vec y, norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by
      rw [norm_prod]
      exact Finset.prod_congr rfl fun a _ => by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hL_bd : ‖spatialInvFT4D m (L φ) E_vec y‖ ≤
      C * (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ := by
    unfold spatialInvFT4D
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    let M : ℝ := (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) *
      (C_sum * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ)
    have hsum_le : (∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * SchwartzMap.seminorm ℂ k 0 (L φ)) ≤
        C_sum * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hsub : s_k k ⊆ s := Finset.subset_biUnion_of_mem s_k hk
      have hsle : (∑ kl ∈ s_k k, SchwartzMap.seminorm ℂ kl.1 kl.2 φ) ≤
          ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => apply_nonneg _ _
      calc (Nat.choose N k : ℝ) * SchwartzMap.seminorm ℂ k 0 (L φ)
          ≤ (Nat.choose N k : ℝ) * (C_k k * ∑ kl ∈ s_k k, SchwartzMap.seminorm ℂ kl.1 kl.2 φ) :=
            mul_le_mul_of_nonneg_left (hCk_bd k φ) (Nat.cast_nonneg _)
        _ ≤ (Nat.choose N k : ℝ) * (C_k k * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsle (hCk_nn k)) (Nat.cast_nonneg _)
        _ = (Nat.choose N k : ℝ) * C_k k * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ := by ring
    have hint_bd : ‖∫ p_sp : Fin m → Fin 3 → ℝ, L φ (joinTimeSpace4D m E_vec p_sp) *
        Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))‖ ≤ M * I_sp := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hdom : Integrable (fun p_sp : Fin m → Fin 3 → ℝ =>
          M * ∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ 2) volume :=
        (Integrable.fintype_prod fun _ : Fin m =>
          Integrable.fintype_prod fun _ : Fin 3 => integrable_inv_one_add_abs_sq).const_mul M
      refine (MeasureTheory.integral_mono (integrable_spatialInvFT4D_integrand (L φ) E_vec y).norm hdom
        fun p_sp => ?_).trans_eq (MeasureTheory.integral_const_mul M _)
      have hexp : ‖Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hs : ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ) =
            ((∑ j : Fin m, ∑ a : Fin 3, p_sp j a * y j a : ℝ) : ℂ) := by push_cast; rfl
        rw [hs]; simp
      rw [norm_mul, hexp, mul_one]
      have hpt := norm_schwartzConfig_coord_decay A 2 (L φ) E_vec p_sp
      calc ‖L φ (joinTimeSpace4D m E_vec p_sp)‖
          ≤ (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) *
              (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ 2) *
              ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * SchwartzMap.seminorm ℂ k 0 (L φ) := hpt
        _ ≤ (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) *
              (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ 2) *
              (C_sum * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 φ) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
              (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity))
        _ = M * ∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ 2 := by dsimp only [M]; ring
    exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by dsimp only [C, M]; ring)
  rw [hinv_eq]
  have h1 := mul_le_mul_of_nonneg_left (hnorm_ibp.symm ▸ hL_bd) (inv_nonneg.mpr hden_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at h1
  exact h1.trans_eq (by ring)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
