/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidLaplaceFT4D

/-!
# Exponentially-Weighted Decay and Schwartz Property of `euclidLaplaceFT`

For any compactly-supported `G : SchwartzConfig m` supported in `{ξ | (∀ j, δ ≤ ξ j 0) ∧ ‖ξ‖ ≤ R}`
(`δ > 0`):
1. Proves spatial integration by parts `euclidLaplaceRaw_coordDeriv_space`.
2. Proves the exponentially-weighted half-space derivative bound `weighted_deriv_bound_euclidLaplaceRaw`.
3. Defines `euclidLaplaceFT m G hδ hR0 hR hsupp : SchwartzConfig m` by multiplying `euclidLaplaceRaw m G`
   by `halfSpaceCutoff m`, and establishes its global exponentially-weighted derivative bound
   `weighted_deriv_bound_euclidLaplaceFT`.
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

/-! ### Integration by Parts in Spatial Coordinates -/

/-- Spatial integration by parts for compactly-supported `H : SchwartzConfig m`:
`I * p_{j₀}^{a₀+1} * euclidLaplaceRaw m H p = euclidLaplaceRaw m (coordDerivCLM m j₀ a₀.succ H) p`. -/
lemma euclidLaplaceRaw_coordDeriv_space {m : ℕ} (j₀ : Fin m) (a₀ : Fin 3)
    (H : SchwartzConfig m) {R : ℝ} (hR : ∀ ξ, H ξ ≠ 0 → ‖ξ‖ ≤ R) (p : Fin m → Momentum) :
    I * (p j₀ a₀.succ : ℂ) * euclidLaplaceRaw m H p =
      euclidLaplaceRaw m (coordDerivCLM m j₀ a₀.succ H) p := by
  cases m with
  | zero => exact j₀.elim0
  | succ m' =>
  unfold euclidLaplaceRaw
  let e1 : (Fin (m' + 1) → Momentum) ≃ᵐ Momentum × (Fin m' → Momentum) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Momentum) j₀
  let e2 : Momentum ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) a₀.succ
  let e : (Fin (m' + 1) → Momentum) ≃ᵐ ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) :=
    (e1.trans (e2.prodCongr (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => Momentum) j₀).trans
      ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) a₀.succ).prod
        (MeasurePreserving.id _))).trans (MeasureTheory.measurePreserving_prodAssoc volume volume volume)
  have he_symm_cont : Continuous e.symm := by
    have he1s : Continuous (fun p : Momentum × (Fin m' → Momentum) =>
        Fin.insertNth (α := fun _ => Momentum) j₀ p.1 p.2) :=
      continuous_pi fun j => Fin.succAboveCases j₀ (by simp only [Fin.insertNth_apply_same]; exact continuous_fst)
        (fun i => by simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply i).comp continuous_snd) j
    have he2s : Continuous (fun p : ℝ × (Fin 3 → ℝ) =>
        Fin.insertNth (α := fun _ => ℝ) a₀.succ p.1 p.2) :=
      continuous_pi fun μ => Fin.succAboveCases a₀.succ (by simp only [Fin.insertNth_apply_same]; exact continuous_fst)
        (fun b => by simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply b).comp continuous_snd) μ
    change Continuous (fun z : ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) =>
      Fin.insertNth (α := fun _ => Momentum) j₀
        (Fin.insertNth (α := fun _ => ℝ) a₀.succ z.1 z.2.1) z.2.2)
    exact he1s.comp ((he2s.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  rw [← hmp.symm.integral_comp', ← hmp.symm.integral_comp']
  have hint_l : Integrable (fun z : ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) =>
      H (e.symm z) * Complex.exp (euclidPhase (m' + 1) (e.symm z) p)) (volume.prod (volume.prod volume)) := by
    change Integrable ((fun ξ => H ξ * Complex.exp (euclidPhase (m' + 1) ξ p)) ∘ e.symm) _
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by simpa using integrable_euclidLaplaceRaw_deriv hR 0 p Fin.elim0)
  have hR' : ∀ ξ, coordDerivCLM (m' + 1) j₀ a₀.succ H ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne => by
    by_contra hgt; push Not at hgt
    have hopen : IsOpen {q : Fin (m' + 1) → Momentum | R < ‖q‖} := isOpen_lt continuous_const continuous_norm
    have hev : (⇑H : (Fin (m' + 1) → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq => by
        rw [Set.mem_ofPred_eq] at hq; by_contra h0; linarith [hR q h0]
    exact hne (coordDerivCLM_eq_zero_of_eventually_zero j₀ a₀.succ hev)
  have hint_r : Integrable (fun z : ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) =>
      coordDerivCLM (m' + 1) j₀ a₀.succ H (e.symm z) * Complex.exp (euclidPhase (m' + 1) (e.symm z) p))
      (volume.prod (volume.prod volume)) := by
    change Integrable ((fun ξ => coordDerivCLM (m' + 1) j₀ a₀.succ H ξ * Complex.exp (euclidPhase (m' + 1) ξ p)) ∘ e.symm) _
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by simpa using integrable_euclidLaplaceRaw_deriv hR' 0 p Fin.elim0)
  rw [MeasureTheory.integral_prod_symm _ hint_l, MeasureTheory.integral_prod_symm _ hint_r, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun rest => ?_)
  dsimp only
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  let γ (t : ℝ) : Fin (m' + 1) → Momentum := e.symm (t, rest)
  have hγ_eval (t : ℝ) : γ t j₀ a₀.succ = t := by
    change Fin.insertNth (α := fun _ => Momentum) j₀
      (Fin.insertNth (α := fun _ => ℝ) a₀.succ t rest.1) rest.2 j₀ a₀.succ = t
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  have hγ_step (t s : ℝ) : γ (t + s) = γ t + s • basisVec4D (m' + 1) j₀ a₀.succ := by
    ext j μ
    change Fin.insertNth (α := fun _ => Momentum) j₀
      (Fin.insertNth (α := fun _ => ℝ) a₀.succ (t + s) rest.1) rest.2 j μ =
      Fin.insertNth (α := fun _ => Momentum) j₀
        (Fin.insertNth (α := fun _ => ℝ) a₀.succ t rest.1) rest.2 j μ + s * basisVec4D (m' + 1) j₀ a₀.succ j μ
    refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      refine Fin.succAboveCases a₀.succ ?_ (fun b => ?_) μ
      · simp [Fin.insertNth_apply_same, basisVec4D]
      · simp [Fin.insertNth_apply_succAbove, basisVec4D, (Fin.succAbove_ne a₀.succ b)]
    · simp [Fin.insertNth_apply_succAbove, basisVec4D, (Fin.succAbove_ne j₀ i)]
  have hγ_deriv (t : ℝ) : HasDerivAt γ (basisVec4D (m' + 1) j₀ a₀.succ) t := by
    have h1 : γ = fun s => γ t + (s - t) • basisVec4D (m' + 1) j₀ a₀.succ := funext fun s => by
      rw [← hγ_step, add_sub_cancel]
    rw [h1]
    simpa using (((hasDerivAt_id t).sub_const t).smul_const (basisVec4D (m' + 1) j₀ a₀.succ)).const_add (γ t)
  have hphase_deriv (t : ℝ) : HasDerivAt (fun s => Complex.exp (euclidPhase (m' + 1) (γ s) p))
      (-I * (p j₀ a₀.succ : ℂ) * Complex.exp (euclidPhase (m' + 1) (γ t) p)) t := by
    have hlin : ∀ s : ℝ, euclidPhase (m' + 1) (γ s) p = euclidPhase (m' + 1) (γ 0) p + (s : ℂ) * (-I * (p j₀ a₀.succ : ℂ)) := fun s => by
      have h0 : γ s = γ 0 + s • basisVec4D (m' + 1) j₀ a₀.succ := by simpa using hγ_step 0 s
      rw [h0, euclidPhase_apply, euclidPhase_apply]
      have ht0 (j : Fin (m' + 1)) : (γ 0 + s • basisVec4D (m' + 1) j₀ a₀.succ) j 0 = γ 0 j 0 := by
        by_cases hj : j = j₀ <;> simp [basisVec4D, hj]
      have hsp (j : Fin (m' + 1)) (a : Fin 3) : (γ 0 + s • basisVec4D (m' + 1) j₀ a₀.succ) j a.succ =
          γ 0 j a.succ + if j = j₀ ∧ a = a₀ then s else 0 := by
        by_cases hj : j = j₀
        · subst hj; by_cases ha : a = a₀
          · subst ha; simp [basisVec4D]
          · simp [basisVec4D, ha]
        · simp [basisVec4D, hj]
      simp_rw [ht0, hsp, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      have hsingle : (∑ j : Fin (m' + 1), ∑ a : Fin 3, ((if j = j₀ ∧ a = a₀ then s else 0 : ℝ) : ℂ) * (p j a.succ : ℂ)) =
          (s : ℂ) * (p j₀ a₀.succ : ℂ) := by
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single a₀]
          · simp
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj; refine Finset.sum_eq_zero fun a _ => by simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle]; ring
    have hfun : (fun s : ℝ => Complex.exp (euclidPhase (m' + 1) (γ s) p)) =
        fun s : ℝ => Complex.exp (euclidPhase (m' + 1) (γ 0) p + (s : ℂ) * (-I * (p j₀ a₀.succ : ℂ))) :=
      funext fun s => congrArg Complex.exp (hlin s)
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => euclidPhase (m' + 1) (γ 0) p + (s : ℂ) * (-I * (p j₀ a₀.succ : ℂ)))
        (-I * (p j₀ a₀.succ : ℂ)) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * (-I * (p j₀ a₀.succ : ℂ))) (-I * (p j₀ a₀.succ : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-I * (p j₀ a₀.succ : ℂ))
      exact h0.const_add _
    simpa [hlin t, mul_comm] using h1.cexp
  have hprod_deriv (t : ℝ) : HasDerivAt (fun s => H (γ s) * Complex.exp (euclidPhase (m' + 1) (γ s) p))
      (coordDerivCLM (m' + 1) j₀ a₀.succ H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p) -
        I * (p j₀ a₀.succ : ℂ) * (H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p))) t := by
    have hH : HasDerivAt (fun s => H (γ s)) (coordDerivCLM (m' + 1) j₀ a₀.succ H (γ t)) t := by
      rw [coordDerivCLM_apply]
      exact ((H.smooth ⊤).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact (hH.mul (hphase_deriv t)).congr_deriv (by ring)
  have hvanish {t : ℝ} (ht : M ≤ |t|) : H (γ t) = 0 := by
    by_contra hne
    have hle : |t| ≤ ‖γ t‖ := by
      have h1 := (norm_le_pi_norm (γ t j₀) a₀.succ).trans (norm_le_pi_norm (γ t) j₀)
      rwa [Real.norm_eq_abs, hγ_eval t] at h1
    have := hR (γ t) hne; dsimp only [M] at ht; linarith [le_max_left R 0]
  have hvanish' {t : ℝ} (ht : M ≤ |t|) : coordDerivCLM (m' + 1) j₀ a₀.succ H (γ t) = 0 := by
    by_contra hne
    have hle : |t| ≤ ‖γ t‖ := by
      have h1 := (norm_le_pi_norm (γ t j₀) a₀.succ).trans (norm_le_pi_norm (γ t) j₀)
      rwa [Real.norm_eq_abs, hγ_eval t] at h1
    have := hR' (γ t) hne; dsimp only [M] at ht; linarith [le_max_left R 0]
  have hγ_cont : Continuous γ := he_symm_cont.comp (continuous_id.prodMk continuous_const)
  have hcont_l : Continuous (fun t => H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p)) :=
    (H.continuous.comp hγ_cont).mul (Complex.continuous_exp.comp ((continuous_euclidPhase_fixed p).comp hγ_cont))
  have hcont_r : Continuous (fun t => coordDerivCLM (m' + 1) j₀ a₀.succ H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p)) :=
    ((coordDerivCLM (m' + 1) j₀ a₀.succ H).continuous.comp hγ_cont).mul
      (Complex.continuous_exp.comp ((continuous_euclidPhase_fixed p).comp hγ_cont))
  have hftc : (∫ t in (-M)..M,
      (coordDerivCLM (m' + 1) j₀ a₀.succ H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p) -
        I * (p j₀ a₀.succ : ℂ) * (H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p)))) = 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod_deriv t)
      ((hcont_r.sub (continuous_const.mul hcont_l)).intervalIntegrable (-M) M)
    rw [hi, hvanish (by rw [abs_of_pos hM_pos]), hvanish (by rw [abs_neg, abs_of_pos hM_pos])]; simp
  have h_eq_int (F : ℝ → ℂ) (hF0 : ∀ t, M ≤ |t| → F t = 0) :
      ∫ t : ℝ, F t = ∫ t in (-M)..M, F t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hF0 t (by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · exact le_trans (by linarith) (neg_le_abs t)
      · exact le_trans h.le (le_abs_self t))).symm
  have h1 := h_eq_int (fun t => H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p))
    fun t ht => by rw [hvanish ht, zero_mul]
  have h2 := h_eq_int (fun t => coordDerivCLM (m' + 1) j₀ a₀.succ H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p))
    fun t ht => by rw [hvanish' ht, zero_mul]
  change I * (p j₀ a₀.succ : ℂ) * ∫ t : ℝ, H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p) =
    ∫ t : ℝ, coordDerivCLM (m' + 1) j₀ a₀.succ H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p)
  rw [h1, h2]
  have hsub := intervalIntegral.integral_sub (hcont_r.intervalIntegrable (μ := volume) (-M) M)
    ((hcont_l.const_mul (I * (p j₀ a₀.succ : ℂ))).intervalIntegrable (μ := volume) (-M) M)
  rw [hsub, intervalIntegral.integral_const_mul] at hftc
  exact (sub_eq_zero.mp hftc).symm

/-! ### Exponentially-Weighted Half-Space Derivative Bound -/

private lemma norm_euclidLaplaceRaw_halfSpace_le {m : ℕ} (H : SchwartzConfig m) {δ R : ℝ}
    (hδ : 0 < δ) (hHR : ∀ ξ, H ξ ≠ 0 → ‖ξ‖ ≤ R) (hHδ : ∀ ξ, H ξ ≠ 0 → ∀ j, δ ≤ ξ j 0)
    {p : Fin m → Momentum} (hp : ∀ j, -2 ≤ p j 0) :
    ‖euclidLaplaceRaw m H p‖ ≤
      (∫ ξ : Fin m → Momentum, ‖H ξ‖) * Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ j : Fin m, p j 0) := by
  unfold euclidLaplaceRaw
  refine (norm_integral_le_integral_norm _).trans ?_
  have hintH : Integrable (fun ξ : Fin m → Momentum => ‖H ξ‖) volume :=
    H.continuous.norm.integrable_of_hasCompactSupport
      ((hasCompactSupport_of_norm_le hHR).mono fun ξ hξ h0 => hξ (by simp [h0]))
  have hle : ∫ ξ, ‖H ξ * Complex.exp (euclidPhase m ξ p)‖ ≤
      ∫ ξ, ‖H ξ‖ * (Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ j : Fin m, p j 0)) :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hintH.mul_const _) (ae_of_all _ fun ξ => by
      dsimp only; by_cases h0 : H ξ = 0
      · simp [h0]
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left
          (norm_exp_euclidPhase_halfSpace_le hδ (hHR ξ h0) (hHδ ξ h0) hp) (norm_nonneg _))
  exact hle.trans_eq (by rw [integral_mul_const]; ring)

/-- **Exponentially-Weighted Derivative Bound** for `euclidLaplaceRaw m G` on `{p | ∀ j, -2 ≤ p j 0}`. -/
theorem weighted_deriv_bound_euclidLaplaceRaw {m : ℕ} (G : SchwartzConfig m) {δ R : ℝ}
    (hδ : 0 < δ) (hR0 : 0 ≤ R) (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) (K n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin m → Momentum, (∀ j : Fin m, -2 ≤ p j 0) →
      (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (euclidLaplaceRaw m G) p‖ ≤
        M * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
  have hiter_sp (j₀ : Fin m) (a₀ : Fin 3) (k : ℕ) :
      ∀ (H : SchwartzConfig m), (∀ ξ, H ξ ≠ 0 → ‖ξ‖ ≤ R) → (∀ ξ, H ξ ≠ 0 → ∀ j, δ ≤ ξ j 0) →
        ∀ p : Fin m → Momentum, (∀ j, -2 ≤ p j 0) →
          |p j₀ a₀.succ| ^ k * ‖euclidLaplaceRaw m H p‖ ≤
            (∫ ξ : Fin m → Momentum, ‖iterCLM k (coordDerivCLM m j₀ a₀.succ) H ξ‖) *
              Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ j : Fin m, p j 0) := by
    induction k with
    | zero =>
      intro H hHR hHδ p hp
      simpa [iterCLM] using norm_euclidLaplaceRaw_halfSpace_le H hδ hHR hHδ hp
    | succ k ih =>
      intro H hHR hHδ p hp
      have hHR' : ∀ ξ, coordDerivCLM m j₀ a₀.succ H ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne => by
        by_contra hgt; push Not at hgt
        have hopen : IsOpen {q : Fin m → Momentum | R < ‖q‖} := isOpen_lt continuous_const continuous_norm
        have hev : (⇑H : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq => by
            rw [Set.mem_ofPred_eq] at hq; by_contra h0; linarith [hHR q h0]
        exact hne (coordDerivCLM_eq_zero_of_eventually_zero j₀ a₀.succ hev)
      have hHδ' : ∀ ξ, coordDerivCLM m j₀ a₀.succ H ξ ≠ 0 → ∀ j, δ ≤ ξ j 0 := fun ξ hne j => by
        by_contra hlt; push Not at hlt
        have hopen : IsOpen {q : Fin m → Momentum | q j 0 < δ} :=
          isOpen_lt ((continuous_apply 0).comp (continuous_apply j)) continuous_const
        have hev : (⇑H : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hlt) fun q hq => by
            rw [Set.mem_ofPred_eq] at hq; by_contra h0; linarith [hHδ q h0 j]
        exact hne (coordDerivCLM_eq_zero_of_eventually_zero j₀ a₀.succ hev)
      have hibp := congrArg norm (euclidLaplaceRaw_coordDeriv_space j₀ a₀ H hHR p)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hibp
      have hcomm : iterCLM (k + 1) (coordDerivCLM m j₀ a₀.succ) H =
          iterCLM k (coordDerivCLM m j₀ a₀.succ) (coordDerivCLM m j₀ a₀.succ H) := by
        clear ih; induction k with
        | zero => rfl
        | succ k ihk => simp only [iterCLM_succ_apply, ihk]
      rw [pow_succ, mul_assoc, hibp, hcomm]
      exact ih (coordDerivCLM m j₀ a₀.succ H) hHR' hHδ' p hp
  let B_set := Fin m × Fin 4
  have hbasis_exp (v : Fin m → Momentum) : v = ∑ b : B_set, (v b.1 b.2) • basisVec4D m b.1 b.2 := by
    ext j μ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (j, μ)]
    · simp [basisVec4D]
    · intro ⟨j', μ'⟩ _ hne
      by_cases hj : j = j'
      · subst hj; have hμ : μ ≠ μ' := fun heq => hne (by simp [heq]); simp [basisVec4D, hμ]
      · simp [basisVec4D, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  let multBasis (β : Fin n → B_set) : SchwartzConfig m :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ : Fin m → Momentum => ∏ i : Fin n, euclidPhase m ξ (basisVec4D m (β i).1 (β i).2)) G
  have hmult_tg (β : Fin n → B_set) :
      Function.HasTemperateGrowth (fun ξ : Fin m → Momentum => ∏ i : Fin n, euclidPhase m ξ (basisVec4D m (β i).1 (β i).2)) := by
    have h1 (b : B_set) : Function.HasTemperateGrowth (fun ξ : Fin m → Momentum => euclidPhase m ξ (basisVec4D m b.1 b.2)) := by
      let L : (Fin m → Momentum) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun ξ => euclidPhase m ξ (basisVec4D m b.1 b.2)
          map_add' := fun ξ₁ ξ₂ => by
            simp only [euclidPhase_apply, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]; ring
          map_smul' := fun r ξ => by
            simp only [euclidPhase_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
            have ha : ∑ j : Fin m, ((r : ℂ) * (ξ j 0 : ℂ)) * (basisVec4D m b.1 b.2 j 0 : ℂ) =
                (r : ℂ) * ∑ j : Fin m, (ξ j 0 : ℂ) * (basisVec4D m b.1 b.2 j 0 : ℂ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            have hb : ∑ j : Fin m, ∑ a : Fin 3, ((r : ℂ) * (ξ j a.succ : ℂ)) * (basisVec4D m b.1 b.2 j a.succ : ℂ) =
                (r : ℂ) * ∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (basisVec4D m b.1 b.2 j a.succ : ℂ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [ha, hb]; ring }
      exact L.hasTemperateGrowth
    have hprod_tg (s : Finset (Fin n)) :
        Function.HasTemperateGrowth (fun ξ : Fin m → Momentum => ∏ i ∈ s, euclidPhase m ξ (basisVec4D m (β i).1 (β i).2)) := by
      induction s using Finset.induction_on with
      | empty => simp [Function.HasTemperateGrowth.const]
      | @insert a s ha ih =>
        have hfun : (fun ξ : Fin m → Momentum => ∏ i ∈ insert a s, euclidPhase m ξ (basisVec4D m (β i).1 (β i).2)) =
            fun ξ => euclidPhase m ξ (basisVec4D m (β a).1 (β a).2) * ∏ i ∈ s, euclidPhase m ξ (basisVec4D m (β i).1 (β i).2) :=
          funext fun ξ => Finset.prod_insert ha
        rw [hfun]; exact (h1 (β a)).mul ih
    exact hprod_tg Finset.univ
  have hmult_R (β : Fin n → B_set) : ∀ ξ, multBasis β ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne =>
    hR ξ fun h0 => hne (by
      dsimp only [multBasis]; rw [SchwartzMap.smulLeftCLM_apply_apply (hmult_tg β), smul_eq_mul, h0, mul_zero])
  have hmult_δ (β : Fin n → B_set) : ∀ ξ, multBasis β ξ ≠ 0 → ∀ j, δ ≤ ξ j 0 := fun ξ hne =>
    hsupp ξ fun h0 => hne (by
      dsimp only [multBasis]; rw [SchwartzMap.smulLeftCLM_apply_apply (hmult_tg β), smul_eq_mul, h0, mul_zero])
  have hderiv_le (p : Fin m → Momentum) :
      ‖iteratedFDeriv ℝ n (euclidLaplaceRaw m G) p‖ ≤ ∑ β : Fin n → B_set, ‖euclidLaplaceRaw m (multBasis β) p‖ := by
    rw [iteratedFDeriv_euclidLaplaceRaw G hR0 hR n]
    refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
    change ‖∫ ξ, G ξ * Complex.exp (euclidPhase m ξ p) * ∏ i : Fin n, euclidPhase m ξ (v i)‖ ≤ _
    have hexp_v (ξ : Fin m → Momentum) :
        ∏ i : Fin n, euclidPhase m ξ (v i) =
          ∑ β : Fin n → B_set, (∏ i : Fin n, ((v i (β i).1 (β i).2 : ℝ) : ℂ)) *
            ∏ i : Fin n, euclidPhase m ξ (basisVec4D m (β i).1 (β i).2) := by
      have h1 (i : Fin n) : euclidPhase m ξ (v i) =
          ∑ b : B_set, ((v i b.1 b.2 : ℝ) : ℂ) * euclidPhase m ξ (basisVec4D m b.1 b.2) := by
        conv_lhs => rw [hbasis_exp (v i)]
        rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, Complex.real_smul]
      simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
    have hrew : (∫ ξ, G ξ * Complex.exp (euclidPhase m ξ p) * ∏ i : Fin n, euclidPhase m ξ (v i)) =
        ∑ β : Fin n → B_set, (∏ i : Fin n, ((v i (β i).1 (β i).2 : ℝ) : ℂ)) * euclidLaplaceRaw m (multBasis β) p := by
      simp_rw [hexp_v, Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun β _ => ?_
        unfold euclidLaplaceRaw; rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only [multBasis]; rw [SchwartzMap.smulLeftCLM_apply_apply (hmult_tg β), smul_eq_mul]; ring
      · intro β _
        have hcont : Continuous (fun ξ : Fin m → Momentum =>
            G ξ * Complex.exp (euclidPhase m ξ p) *
              ((∏ i : Fin n, ((v i (β i).1 (β i).2 : ℝ) : ℂ)) * ∏ i : Fin n, euclidPhase m ξ (basisVec4D m (β i).1 (β i).2))) :=
          (G.continuous.mul (Complex.continuous_exp.comp (continuous_euclidPhase_fixed p))).mul
            (continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_euclidPhase_fixed _))
        exact hcont.integrable_of_hasCompactSupport ((hasCompactSupport_of_norm_le hR).mono fun ξ hξ h0 => hξ (by simp [h0]))
    rw [hrew]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [norm_mul, norm_prod]
    have hvp : ∏ i : Fin n, ‖((v i (β i).1 (β i).2 : ℝ) : ℂ)‖ ≤ ∏ i : Fin n, ‖v i‖ :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
        rw [Complex.norm_real]; exact (norm_le_pi_norm (v i (β i).1) (β i).2).trans (norm_le_pi_norm (v i) (β i).1)
    calc (∏ i : Fin n, ‖((v i (β i).1 (β i).2 : ℝ) : ℂ)‖) * ‖euclidLaplaceRaw m (multBasis β) p‖
        = ‖euclidLaplaceRaw m (multBasis β) p‖ * ∏ i : Fin n, ‖((v i (β i).1 (β i).2 : ℝ) : ℂ)‖ := mul_comm _ _
      _ ≤ ‖euclidLaplaceRaw m (multBasis β) p‖ * ∏ i : Fin n, ‖v i‖ := mul_le_mul_of_nonneg_left hvp (norm_nonneg _)
  obtain ⟨C_t, hCt_nn, hCt⟩ := one_add_abs_pow_mul_exp_neg_le (half_pos hδ) K
  let A_β (β : Fin n → B_set) : ℝ :=
    ((∫ ξ, ‖multBasis β ξ‖) * (1 + (m : ℝ) * C_t) +
      ∑ j : Fin m, ∑ a : Fin 3, ∫ ξ, ‖iterCLM K (coordDerivCLM m j a.succ) (multBasis β) ξ‖) *
    Real.exp (2 * (m : ℝ) * R + δ * (m : ℝ))
  let M_tot : ℝ := (2 : ℝ) ^ K * ∑ β : Fin n → B_set, A_β β
  have hAb_nn (β : Fin n → B_set) : 0 ≤ A_β β := mul_nonneg (add_nonneg
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)) (Real.exp_pos _).le
  refine ⟨M_tot, mul_nonneg (by positivity) (Finset.sum_nonneg fun β _ => hAb_nn β), fun p hp => ?_⟩
  have h1p : (1 + ‖p‖) ^ K ≤ (2 : ℝ) ^ K *
      (1 + ∑ j : Fin m, |p j 0| ^ K + ∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K) := by
    have hle1 : 1 + ‖p‖ ≤ 2 * max 1 ‖p‖ := by
      have h1 := le_max_left 1 ‖p‖; have h2 := le_max_right 1 ‖p‖; linarith
    have hmax_pow : (max 1 ‖p‖) ^ K ≤ 1 + ∑ j : Fin m, |p j 0| ^ K + ∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K := by
      rcases le_total 1 ‖p‖ with h | h
      · rw [max_eq_right h]
        by_cases hm0 : m = 0
        · subst hm0; have hp0 : ‖p‖ = 0 := by
            have : p = Fin.elim0 := Subsingleton.elim _ _; subst this; simp [Pi.norm_def]
          linarith
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          have hneB : (Finset.univ : Finset B_set).Nonempty := ⟨(⟨0, hm_pos⟩, 0), Finset.mem_univ _⟩
          obtain ⟨⟨j₀, μ₀⟩, _, hsup⟩ := Finset.exists_mem_eq_sup' hneB (fun q : B_set => |p q.1 q.2|)
          have hnorm_le : ‖p‖ ≤ |p j₀ μ₀| := by
            refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j =>
              (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun μ => ?_
            rw [Real.norm_eq_abs, ← hsup]
            exact Finset.le_sup' (f := fun q : B_set => |p q.1 q.2|) (Finset.mem_univ (j, μ))
          have hpow : ‖p‖ ^ K ≤ |p j₀ μ₀| ^ K := pow_le_pow_left₀ (norm_nonneg p) hnorm_le K
          have h1_nn : 0 ≤ ∑ j : Fin m, |p j 0| ^ K := Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) K
          have h2_nn : 0 ≤ ∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) K
          refine hpow.trans ?_
          refine Fin.cases ?_ (fun a₀ => ?_) μ₀
          · have hle := Finset.single_le_sum (f := fun j : Fin m => |p j 0| ^ K)
              (fun _ _ => pow_nonneg (abs_nonneg _) K) (Finset.mem_univ j₀)
            linarith
          · have hle1 := Finset.single_le_sum (f := fun a : Fin 3 => |p j₀ a.succ| ^ K)
              (fun _ _ => pow_nonneg (abs_nonneg _) K) (Finset.mem_univ a₀)
            have hle2 := Finset.single_le_sum (f := fun j : Fin m => ∑ a : Fin 3, |p j a.succ| ^ K)
              (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) K) (Finset.mem_univ j₀)
            linarith
      · rw [max_eq_left h, one_pow]
        have h1 : 0 ≤ ∑ j : Fin m, |p j 0| ^ K := Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) K
        have h2 : 0 ≤ ∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) K
        linarith
    calc (1 + ‖p‖) ^ K ≤ (2 * max 1 ‖p‖) ^ K := pow_le_pow_left₀ (by positivity) hle1 K
      _ = (2 : ℝ) ^ K * (max 1 ‖p‖) ^ K := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax_pow (by positivity)
  have hexp_half : Real.exp (-δ * ∑ j : Fin m, p j 0) ≤
      Real.exp (δ * (m : ℝ)) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsum : -2 * (m : ℝ) ≤ ∑ j : Fin m, p j 0 := by
      calc -2 * (m : ℝ) = ∑ _j : Fin m, (-2 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ j : Fin m, p j 0 := Finset.sum_le_sum fun j _ => hp j
    nlinarith
  have htime_exp : (1 + ∑ j : Fin m, |p j 0| ^ K) * Real.exp (-δ * ∑ j : Fin m, p j 0) ≤
      (1 + (m : ℝ) * C_t) * Real.exp (δ * (m : ℝ)) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
    have hsplit : Real.exp (-δ * ∑ j : Fin m, p j 0) =
        Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1_le : Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) ≤ Real.exp (δ * (m : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsum : -2 * (m : ℝ) ≤ ∑ j : Fin m, p j 0 := by
        calc -2 * (m : ℝ) = ∑ _j : Fin m, (-2 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ j : Fin m, p j 0 := Finset.sum_le_sum fun j _ => hp j
      nlinarith
    have hj_le (j₀ : Fin m) : |p j₀ 0| ^ K * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) ≤
        C_t * Real.exp (δ * (m : ℝ)) := by
      have herase : -(δ / 2) * ∑ j : Fin m, p j 0 =
          -(δ / 2) * p j₀ 0 + -(δ / 2) * ∑ j ∈ Finset.univ.erase j₀, p j 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]; ring
      have hrest : -(δ / 2) * ∑ j ∈ Finset.univ.erase j₀, p j 0 ≤ δ * (m : ℝ) := by
        have hsum_e : -2 * ((Finset.univ.erase j₀).card : ℝ) ≤ ∑ j ∈ Finset.univ.erase j₀, p j 0 := by
          calc -2 * ((Finset.univ.erase j₀).card : ℝ)
              = ∑ _j ∈ Finset.univ.erase j₀, (-2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ Finset.univ.erase j₀, p j 0 := Finset.sum_le_sum fun j _ => hp j
        have hcard : ((Finset.univ.erase j₀).card : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Finset.card_erase_le.trans (by simp))
        nlinarith
      rw [herase, Real.exp_add, ← mul_assoc]
      have h1 : |p j₀ 0| ^ K * Real.exp (-(δ / 2) * p j₀ 0) ≤ C_t :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by linarith) K) (Real.exp_pos _).le).trans
          (hCt (p j₀ 0) (hp j₀))
      exact mul_le_mul h1 (Real.exp_le_exp.mpr hrest) (Real.exp_pos _).le hCt_nn
    have hsum_le : (1 + ∑ j : Fin m, |p j 0| ^ K) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) ≤
        (1 + (m : ℝ) * C_t) * Real.exp (δ * (m : ℝ)) := by
      rw [add_mul, one_mul, Finset.sum_mul]
      have hs : ∑ j : Fin m, |p j 0| ^ K * Real.exp (-(δ / 2) * ∑ i : Fin m, p i 0) ≤
          ∑ _j : Fin m, (C_t * Real.exp (δ * (m : ℝ))) := Finset.sum_le_sum fun j _ => hj_le j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
  have hterm_β (β : Fin n → B_set) :
      (1 + ∑ j : Fin m, |p j 0| ^ K + ∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K) * ‖euclidLaplaceRaw m (multBasis β) p‖ ≤
        A_β β * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
    rw [add_mul]
    have hpart1 : (1 + ∑ j : Fin m, |p j 0| ^ K) * ‖euclidLaplaceRaw m (multBasis β) p‖ ≤
        (∫ ξ, ‖multBasis β ξ‖) * (1 + (m : ℝ) * C_t) * Real.exp (2 * (m : ℝ) * R + δ * (m : ℝ)) *
          Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
      have h0 := norm_euclidLaplaceRaw_halfSpace_le (multBasis β) hδ (hmult_R β) (hmult_δ β) hp
      have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 1 + ∑ j : Fin m, |p j 0| ^ K)
      have h2 : (1 + ∑ j : Fin m, |p j 0| ^ K) *
            ((∫ ξ, ‖multBasis β ξ‖) * Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ j : Fin m, p j 0)) =
          (∫ ξ, ‖multBasis β ξ‖) * Real.exp (2 * (m : ℝ) * R) *
            ((1 + ∑ j : Fin m, |p j 0| ^ K) * Real.exp (-δ * ∑ j : Fin m, p j 0)) := by ring
      rw [h2] at h1
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_left htime_exp
        (mul_nonneg (integral_nonneg (μ := volume) fun (ξ : Fin m → Momentum) => norm_nonneg (multBasis β ξ))
          (Real.exp_pos (2 * (m : ℝ) * R)).le)
      refine h3.trans_eq ?_; rw [Real.exp_add]; ring
    have hpart2 : (∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K) * ‖euclidLaplaceRaw m (multBasis β) p‖ ≤
        (∑ j : Fin m, ∑ a : Fin 3, ∫ ξ, ‖iterCLM K (coordDerivCLM m j a.succ) (multBasis β) ξ‖) *
          Real.exp (2 * (m : ℝ) * R + δ * (m : ℝ)) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
      rw [Finset.sum_mul]
      have hsum : ∑ j : Fin m, (∑ a : Fin 3, |p j a.succ| ^ K) * ‖euclidLaplaceRaw m (multBasis β) p‖ ≤
          ∑ j : Fin m, ∑ a : Fin 3,
            (∫ ξ, ‖iterCLM K (coordDerivCLM m j a.succ) (multBasis β) ξ‖) *
              Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ i : Fin m, p i 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ => hiter_sp j a K (multBasis β) (hmult_R β) (hmult_δ β) p hp
      have hfac : (∑ j : Fin m, ∑ a : Fin 3,
            (∫ ξ, ‖iterCLM K (coordDerivCLM m j a.succ) (multBasis β) ξ‖) *
              Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ i : Fin m, p i 0)) =
          (∑ j : Fin m, ∑ a : Fin 3, ∫ ξ, ‖iterCLM K (coordDerivCLM m j a.succ) (multBasis β) ξ‖) *
            Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ i : Fin m, p i 0) := by
        simp_rw [← Finset.sum_mul]
      rw [hfac] at hsum
      refine hsum.trans ?_
      refine (mul_le_mul_of_nonneg_left hexp_half ?_).trans_eq (by rw [Real.exp_add]; ring)
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => norm_nonneg _) (Real.exp_pos _).le
    exact (add_le_add hpart1 hpart2).trans_eq (by dsimp only [A_β]; ring)
  calc (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (euclidLaplaceRaw m G) p‖
      ≤ ((2 : ℝ) ^ K * (1 + ∑ j : Fin m, |p j 0| ^ K + ∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K)) *
          ∑ β : Fin n → B_set, ‖euclidLaplaceRaw m (multBasis β) p‖ :=
        mul_le_mul h1p (hderiv_le p) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ K * ∑ β : Fin n → B_set,
          (1 + ∑ j : Fin m, |p j 0| ^ K + ∑ j : Fin m, ∑ a : Fin 3, |p j a.succ| ^ K) *
            ‖euclidLaplaceRaw m (multBasis β) p‖ := by rw [mul_assoc, Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ K * ∑ β : Fin n → B_set, A_β β * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hterm_β β) (by positivity)
    _ = M_tot * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
        rw [← Finset.sum_mul]; dsimp only [M_tot]; ring

/-! ### Schwartz-Space Euclidean Laplace–Fourier Transform `euclidLaplaceFT` -/

private lemma iteratedFDeriv_halfSpaceCutoff_mul_eq_zero {m : ℕ} (f : (Fin m → Momentum) → ℂ)
    {p : Fin m → Momentum} (hp : ¬ ∀ j : Fin m, -2 ≤ p j 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun q => halfSpaceCutoff m q * f q) p = 0 := by
  push Not at hp; obtain ⟨j₀, hj₀⟩ := hp
  have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
    isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
  have hev : (fun q => halfSpaceCutoff m q * f q) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
      rw [Set.mem_ofPred_eq] at hq; dsimp only; rw [halfSpaceCutoff_eq_zero_of_le (j₀ := j₀) (by linarith), zero_mul]
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]

/-- Global exponentially-weighted derivative bound for `p ↦ halfSpaceCutoff m p * euclidLaplaceRaw m G p`. -/
theorem weighted_deriv_bound_euclidLaplaceFT_fn {m : ℕ} (G : SchwartzConfig m) {δ R : ℝ}
    (hδ : 0 < δ) (hR0 : 0 ≤ R) (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) (K n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin m → Momentum,
      (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (fun q => halfSpaceCutoff m q * euclidLaplaceRaw m G q) p‖ ≤
        M * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
  have hcut_tg := hasTemperateGrowth_halfSpaceCutoff m
  choose k_c C_c hC_c_nn hC_c using fun i => hcut_tg.norm_iteratedFDeriv_le_uniform i
  let Kmax : ℕ := K + (Finset.range (n + 1)).sup k_c
  choose M_big hM_big_nn hM_big using fun i => weighted_deriv_bound_euclidLaplaceRaw G hδ hR0 hR hsupp Kmax i
  let M_tot : ℝ := ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * C_c i * M_big (n - i))
  refine ⟨M_tot, Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i)) (hM_big_nn _), fun p => ?_⟩
  by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
  · have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
      hcut_tg.1 (contDiff_euclidLaplaceRaw G hR0 hR) p (by exact_mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left hleib (by positivity)).trans ?_
    rw [Finset.mul_sum]; dsimp only [M_tot]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hpow_le : (1 + ‖p‖) ^ K * (1 + ‖p‖) ^ (k_c i) ≤ (1 + ‖p‖) ^ Kmax := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [norm_nonneg p]) (Nat.add_le_add_left (Finset.le_sup hi) K)
    calc (1 + ‖p‖) ^ K * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (halfSpaceCutoff m) p‖ *
            ‖iteratedFDeriv ℝ (n - i) (euclidLaplaceRaw m G) p‖)
        ≤ (1 + ‖p‖) ^ K * ((n.choose i : ℝ) * (C_c i * (1 + ‖p‖) ^ (k_c i)) *
            ‖iteratedFDeriv ℝ (n - i) (euclidLaplaceRaw m G) p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hC_c i i le_rfl p) (Nat.cast_nonneg _)) (norm_nonneg _)) (by positivity)
      _ = (n.choose i : ℝ) * C_c i * ((1 + ‖p‖) ^ K * (1 + ‖p‖) ^ (k_c i) *
            ‖iteratedFDeriv ℝ (n - i) (euclidLaplaceRaw m G) p‖) := by ring
      _ ≤ (n.choose i : ℝ) * C_c i * ((1 + ‖p‖) ^ Kmax *
            ‖iteratedFDeriv ℝ (n - i) (euclidLaplaceRaw m G) p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i))
      _ ≤ (n.choose i : ℝ) * C_c i * (M_big (n - i) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0)) :=
          mul_le_mul_of_nonneg_left (hM_big (n - i) p hp) (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i))
      _ = _ := by ring
  · rw [iteratedFDeriv_halfSpaceCutoff_mul_eq_zero _ hp n, norm_zero, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i)) (hM_big_nn _))
      (Real.exp_pos _).le

/-- Compactly-supported Euclidean Laplace–Fourier transform `euclidLaplaceFT m G` as a Schwartz function
on `Fin m → Momentum`: `p ↦ halfSpaceCutoff m p * ∫ ξ, G ξ * exp (-∑ ξ_j⁰ p_j⁰ - I ∑ ξ_j^{sp} · p_j^{sp})`. -/
def euclidLaplaceFT (m : ℕ) (G : SchwartzConfig m) {δ R : ℝ}
    (hδ : 0 < δ) (hR0 : 0 ≤ R) (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) : SchwartzConfig m where
  toFun p := halfSpaceCutoff m p * euclidLaplaceRaw m G p
  smooth' := (hasTemperateGrowth_halfSpaceCutoff m).1.mul (contDiff_euclidLaplaceRaw G hR0 hR)
  decay' K n := by
    obtain ⟨M, hM_nn, hM⟩ := weighted_deriv_bound_euclidLaplaceFT_fn G hδ hR0 hR hsupp K n
    refine ⟨M * Real.exp (δ * (m : ℝ)), fun p => ?_⟩
    by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
    · have hexp_le : Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) ≤ Real.exp (δ * (m : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsum : -2 * (m : ℝ) ≤ ∑ j : Fin m, p j 0 := by
          calc -2 * (m : ℝ) = ∑ _j : Fin m, (-2 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ ∑ j : Fin m, p j 0 := Finset.sum_le_sum fun j _ => hp j
        nlinarith
      calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ n (fun q => halfSpaceCutoff m q * euclidLaplaceRaw m G q) p‖
          ≤ (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (fun q => halfSpaceCutoff m q * euclidLaplaceRaw m G q) p‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg p) (by linarith) K) (norm_nonneg _)
        _ ≤ M * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := hM p
        _ ≤ M * Real.exp (δ * (m : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hM_nn
    · rw [iteratedFDeriv_halfSpaceCutoff_mul_eq_zero _ hp n, norm_zero, mul_zero]
      exact mul_nonneg hM_nn (Real.exp_pos _).le

lemma euclidLaplaceFT_apply {m : ℕ} (G : SchwartzConfig m) {δ R : ℝ}
    (hδ : 0 < δ) (hR0 : 0 ≤ R) (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) (p : Fin m → Momentum) :
    euclidLaplaceFT m G hδ hR0 hR hsupp p = halfSpaceCutoff m p * euclidLaplaceRaw m G p := rfl

lemma weighted_deriv_bound_euclidLaplaceFT {m : ℕ} (G : SchwartzConfig m) {δ R : ℝ}
    (hδ : 0 < δ) (hR0 : 0 ≤ R) (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) (K n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin m → Momentum,
      (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (euclidLaplaceFT m G hδ hR0 hR hsupp) p‖ ≤
        M * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) :=
  weighted_deriv_bound_euclidLaplaceFT_fn G hδ hR0 hR hsupp K n

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
