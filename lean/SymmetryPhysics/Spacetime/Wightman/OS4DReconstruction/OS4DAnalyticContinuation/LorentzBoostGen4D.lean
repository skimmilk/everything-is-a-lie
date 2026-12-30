/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.SU2Invariance4D

/-!
# Infinitesimal `(0, 3)` Lorentz Boost Generator Annihilation

Derives annihilation of the momentum-space OS distribution `osMomDist4D E m` under the `(0, 3)`
Lorentz boost generator `matGenCLM m boostZGenMat` directly from `(E1)` Euclidean `(0, 3)`-plane
rotational invariance:

1. `euclidRot03`, `rot03TransposeGroup`, and `schwingerDiff4D_rot03Gen_eq_zero`: differentiates
   `SO(4)` rotational invariance in the `(0, 3)` plane at `θ = 0` via `OneParamMatGroup4D.hasDerivAt_comp`.
2. `euclidLaplaceRaw_coordDeriv_time` and `euclidLaplaceRaw_matGen_rot03`: converts the Euclidean
   `(0, 3)` rotation generator into `-I • matGenCLM m boostZGenMat` on `euclidLaplaceFT` by
   integration by parts in the `0`- and `3`-coordinates.
3. `osMomDist4D_boostZGen_eq_zero`: lifts annihilation from `euclidLaplaceFT` to all of
   `SchwartzConfig m` via `halfSpace_dist_eq_zero_of_euclidLaplaceFT_eq_zero`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-- `4 × 4` Euclidean rotation matrix in the `(0, 3)` plane by angle `θ`. -/
def euclidRot03Mat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos θ, 0, 0, -Real.sin θ;
     0,          1, 0, 0;
     0,          0, 1, 0;
     Real.sin θ, 0, 0, Real.cos θ]

lemma euclidRot03Mat_zero : euclidRot03Mat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [euclidRot03Mat]

lemma euclidRot03Mat_transpose (θ : ℝ) : (euclidRot03Mat θ)ᵀ = euclidRot03Mat (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [euclidRot03Mat, Real.cos_neg, Real.sin_neg]

lemma euclidRot03Mat_add (θ₁ θ₂ : ℝ) :
    euclidRot03Mat (θ₁ + θ₂) = euclidRot03Mat θ₁ * euclidRot03Mat θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [euclidRot03Mat, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring

/-- Proper `SO(4)` rotation in the Euclidean `(0, 3)` plane. -/
def euclidRot03 (θ : ℝ) : SO4 :=
  ⟨euclidRot03Mat θ, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        euclidRot03Mat_transpose, ← euclidRot03Mat_add, neg_add_cancel, euclidRot03Mat_zero]
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        euclidRot03Mat_transpose, ← euclidRot03Mat_add, add_neg_cancel, euclidRot03Mat_zero]
    · refine MonoidHom.mem_mker.mpr ?_
      change (euclidRot03Mat θ).det = 1
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [euclidRot03Mat, Matrix.det_fin_three, Fin.succAbove]
      linear_combination Real.cos_sq_add_sin_sq θ⟩

/-- Infinitesimal generator of `θ ↦ (euclidRot03Mat θ)ᵀ = euclidRot03Mat (-θ)` at `θ = 0`. -/
def rot03GenMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0;
    -1, 0, 0, 0]

/-- Infinitesimal generator of `t ↦ sl2Act (boostZ (-t))` at `t = 0`. -/
def boostZGenMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -1;
     0, 0, 0, 0;
     0, 0, 0, 0;
    -1, 0, 0, 0]

/-- Smooth one-parameter group `θ ↦ (euclidRot03Mat θ)ᵀ` with generator `rot03GenMat`. -/
def rot03TransposeGroup : OneParamMatGroup4D where
  A θ := euclidRot03Mat (-θ)
  X := rot03GenMat
  A_zero := by simp [euclidRot03Mat_zero]
  A_add s t := by rw [neg_add, euclidRot03Mat_add]
  A_cont i j := by
    fin_cases i <;> fin_cases j <;> simp only [euclidRot03Mat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Real.cos_neg, Real.sin_neg] <;> fun_prop
  A_deriv_zero i j := by
    fin_cases i <;> fin_cases j <;> simp only [euclidRot03Mat, rot03GenMat, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Real.cos_neg, Real.sin_neg, neg_neg]
    all_goals try exact hasDerivAt_const 0 _
    · simpa using Real.hasDerivAt_cos 0
    · simpa using Real.hasDerivAt_sin 0
    · simpa using HasDerivAt.fun_neg (Real.hasDerivAt_sin 0)
    · simpa using Real.hasDerivAt_cos 0

lemma schwingerDiff4D_rot03Gen_eq_zero (E : OS1975SchwingerSystem4D) {m : ℕ} (G : S0DiffConfig m)
    (hgen : matGenCLM m rot03GenMat G.1 ∈ ZeroAtDiffCoincidences m) :
    schwingerDiff4D E m ⟨matGenCLM m rot03GenMat G.1, hgen⟩ = 0 := by
  obtain ⟨Wext, hWext⟩ := exists_s0_continuous_extension (E.S (m + 1))
  let T_diff : SchwartzConfig m →L[ℂ] ℂ := Wext.comp (diffLiftCLM m unitGauss4D)
  have hT_eq : ∀ H : S0DiffConfig m, T_diff H.1 = schwingerDiff4D E m H := fun H =>
    hWext (diffLiftS0CLM m unitGauss4D H)
  have hconst : (fun θ : ℝ => T_diff (rot03TransposeGroup.act m θ G.1)) =
      fun _ => schwingerDiff4D E m G := funext fun θ => by
    have hact : rot03TransposeGroup.act m θ G.1 = so4ConfigSchwartz m (euclidRot03 θ) G.1 := by
      ext ξ; simp [OneParamMatGroup4D.act_apply, so4ConfigSchwartz_apply, rot03TransposeGroup,
        euclidRot03, euclidRot03Mat_transpose]
    rw [hact, hT_eq ⟨so4ConfigSchwartz m (euclidRot03 θ) G.1,
      so4ConfigSchwartz_mem_zeroAtDiffCoincidences (euclidRot03 θ) G.2⟩, schwingerDiff4D_so4_inv]
  have hd1 := rot03TransposeGroup.hasDerivAt_comp T_diff G.1 0
  rw [rot03TransposeGroup.act_zero] at hd1
  have hd2 : HasDerivAt (fun θ : ℝ => T_diff (rot03TransposeGroup.act m θ G.1)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  rw [← hT_eq ⟨matGenCLM m rot03GenMat G.1, hgen⟩]
  exact hd1.unique hd2

/-- Time-coordinate integration by parts for compactly-supported `H : SchwartzConfig m`:
`(p j₀ 0 : ℂ) * euclidLaplaceRaw m H p = euclidLaplaceRaw m (coordDerivCLM m j₀ 0 H) p`. -/
lemma euclidLaplaceRaw_coordDeriv_time {m : ℕ} (j₀ : Fin m)
    (H : SchwartzConfig m) {R : ℝ} (hR : ∀ ξ, H ξ ≠ 0 → ‖ξ‖ ≤ R) (p : Fin m → Momentum) :
    (p j₀ 0 : ℂ) * euclidLaplaceRaw m H p =
      euclidLaplaceRaw m (coordDerivCLM m j₀ 0 H) p := by
  cases m with
  | zero => exact j₀.elim0
  | succ m' =>
  unfold euclidLaplaceRaw
  let e1 : (Fin (m' + 1) → Momentum) ≃ᵐ Momentum × (Fin m' → Momentum) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Momentum) j₀
  let e2 : Momentum ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let e : (Fin (m' + 1) → Momentum) ≃ᵐ ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) :=
    (e1.trans (e2.prodCongr (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => Momentum) j₀).trans
      ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).prod
        (MeasurePreserving.id _))).trans (MeasureTheory.measurePreserving_prodAssoc volume volume volume)
  have he_symm_cont : Continuous e.symm := by
    have he1s : Continuous (fun q : Momentum × (Fin m' → Momentum) =>
        Fin.insertNth (α := fun _ => Momentum) j₀ q.1 q.2) :=
      continuous_pi fun j => Fin.succAboveCases j₀ (by simp only [Fin.insertNth_apply_same]; exact continuous_fst)
        (fun i => by simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply i).comp continuous_snd) j
    have he2s : Continuous (fun q : ℝ × (Fin 3 → ℝ) =>
        Fin.insertNth (α := fun _ => ℝ) (0 : Fin 4) q.1 q.2) :=
      continuous_pi fun μ => Fin.succAboveCases (0 : Fin 4) (by simp only [Fin.insertNth_apply_same]; exact continuous_fst)
        (fun b => by simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply b).comp continuous_snd) μ
    change Continuous (fun z : ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) =>
      Fin.insertNth (α := fun _ => Momentum) j₀
        (Fin.insertNth (α := fun _ => ℝ) (0 : Fin 4) z.1 z.2.1) z.2.2)
    exact he1s.comp ((he2s.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  rw [← hmp.symm.integral_comp', ← hmp.symm.integral_comp']
  have hint_l : Integrable (fun z : ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) =>
      H (e.symm z) * Complex.exp (euclidPhase (m' + 1) (e.symm z) p)) (volume.prod (volume.prod volume)) := by
    change Integrable ((fun ξ => H ξ * Complex.exp (euclidPhase (m' + 1) ξ p)) ∘ e.symm) _
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by simpa using integrable_euclidLaplaceRaw_deriv hR 0 p Fin.elim0)
  have hR' : ∀ ξ, coordDerivCLM (m' + 1) j₀ 0 H ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne => by
    by_contra hgt; push Not at hgt
    have hopen : IsOpen {q : Fin (m' + 1) → Momentum | R < ‖q‖} := isOpen_lt continuous_const continuous_norm
    have hev : (⇑H : (Fin (m' + 1) → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq => by
        rw [Set.mem_ofPred_eq] at hq; by_contra h0; linarith [hR q h0]
    exact hne (coordDerivCLM_eq_zero_of_eventually_zero j₀ 0 hev)
  have hint_r : Integrable (fun z : ℝ × ((Fin 3 → ℝ) × (Fin m' → Momentum)) =>
      coordDerivCLM (m' + 1) j₀ 0 H (e.symm z) * Complex.exp (euclidPhase (m' + 1) (e.symm z) p))
      (volume.prod (volume.prod volume)) := by
    change Integrable ((fun ξ => coordDerivCLM (m' + 1) j₀ 0 H ξ * Complex.exp (euclidPhase (m' + 1) ξ p)) ∘ e.symm) _
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by simpa using integrable_euclidLaplaceRaw_deriv hR' 0 p Fin.elim0)
  rw [MeasureTheory.integral_prod_symm _ hint_l, MeasureTheory.integral_prod_symm _ hint_r, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun rest => ?_)
  dsimp only
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  let γ (t : ℝ) : Fin (m' + 1) → Momentum := e.symm (t, rest)
  have hγ_eval (t : ℝ) : γ t j₀ 0 = t := by
    change Fin.insertNth (α := fun _ => Momentum) j₀
      (Fin.insertNth (α := fun _ => ℝ) (0 : Fin 4) t rest.1) rest.2 j₀ 0 = t
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  have hγ_step (t s : ℝ) : γ (t + s) = γ t + s • basisVec4D (m' + 1) j₀ 0 := by
    ext j μ
    change Fin.insertNth (α := fun _ => Momentum) j₀
      (Fin.insertNth (α := fun _ => ℝ) (0 : Fin 4) (t + s) rest.1) rest.2 j μ =
      Fin.insertNth (α := fun _ => Momentum) j₀
        (Fin.insertNth (α := fun _ => ℝ) (0 : Fin 4) t rest.1) rest.2 j μ + s * basisVec4D (m' + 1) j₀ 0 j μ
    refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      refine Fin.succAboveCases (0 : Fin 4) ?_ (fun b => ?_) μ
      · simp [Fin.insertNth_apply_same, basisVec4D]
      · simp [basisVec4D]
    · simp [Fin.insertNth_apply_succAbove, basisVec4D, (Fin.succAbove_ne j₀ i)]
  have hγ_deriv (t : ℝ) : HasDerivAt γ (basisVec4D (m' + 1) j₀ 0) t := by
    have h1 : γ = fun s => γ t + (s - t) • basisVec4D (m' + 1) j₀ 0 := funext fun s => by
      rw [← hγ_step, add_sub_cancel]
    rw [h1]
    simpa using (((hasDerivAt_id t).sub_const t).smul_const (basisVec4D (m' + 1) j₀ 0)).const_add (γ t)
  have hphase_deriv (t : ℝ) : HasDerivAt (fun s => Complex.exp (euclidPhase (m' + 1) (γ s) p))
      (-(p j₀ 0 : ℂ) * Complex.exp (euclidPhase (m' + 1) (γ t) p)) t := by
    have hlin : ∀ s : ℝ, euclidPhase (m' + 1) (γ s) p = euclidPhase (m' + 1) (γ 0) p + (s : ℂ) * (-(p j₀ 0 : ℂ)) := fun s => by
      have h0 : γ s = γ 0 + s • basisVec4D (m' + 1) j₀ 0 := by simpa using hγ_step 0 s
      rw [h0, euclidPhase_apply, euclidPhase_apply]
      have ht0 (j : Fin (m' + 1)) : (γ 0 + s • basisVec4D (m' + 1) j₀ 0) j 0 =
          γ 0 j 0 + if j = j₀ then s else 0 := by
        by_cases hj : j = j₀ <;> simp [basisVec4D, hj]
      have hsp (j : Fin (m' + 1)) (a : Fin 3) : (γ 0 + s • basisVec4D (m' + 1) j₀ 0) j a.succ = γ 0 j a.succ := by
        by_cases hj : j = j₀ <;> simp [basisVec4D, hj]
      simp_rw [ht0, hsp, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      have hsingle : (∑ j : Fin (m' + 1), ((if j = j₀ then s else 0 : ℝ) : ℂ) * (p j 0 : ℂ)) =
          (s : ℂ) * (p j₀ 0 : ℂ) := by
        rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      rw [hsingle]; ring
    have hfun : (fun s : ℝ => Complex.exp (euclidPhase (m' + 1) (γ s) p)) =
        fun s : ℝ => Complex.exp (euclidPhase (m' + 1) (γ 0) p + (s : ℂ) * (-(p j₀ 0 : ℂ))) :=
      funext fun s => congrArg Complex.exp (hlin s)
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => euclidPhase (m' + 1) (γ 0) p + (s : ℂ) * (-(p j₀ 0 : ℂ)))
        (-(p j₀ 0 : ℂ)) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * (-(p j₀ 0 : ℂ))) (-(p j₀ 0 : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-(p j₀ 0 : ℂ))
      exact h0.const_add _
    simpa [hlin t, mul_comm] using h1.cexp
  have hprod_deriv (t : ℝ) : HasDerivAt (fun s => H (γ s) * Complex.exp (euclidPhase (m' + 1) (γ s) p))
      (coordDerivCLM (m' + 1) j₀ 0 H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p) -
        (p j₀ 0 : ℂ) * (H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p))) t := by
    have hH : HasDerivAt (fun s => H (γ s)) (coordDerivCLM (m' + 1) j₀ 0 H (γ t)) t := by
      rw [coordDerivCLM_apply]
      exact ((H.smooth ⊤).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact (hH.mul (hphase_deriv t)).congr_deriv (by ring)
  have hvanish {t : ℝ} (ht : M ≤ |t|) : H (γ t) = 0 := by
    by_contra hne
    have hle : |t| ≤ ‖γ t‖ := by
      have h1 := (norm_le_pi_norm (γ t j₀) 0).trans (norm_le_pi_norm (γ t) j₀)
      rwa [Real.norm_eq_abs, hγ_eval t] at h1
    have := hR (γ t) hne; dsimp only [M] at ht; linarith [le_max_left R 0]
  have hvanish' {t : ℝ} (ht : M ≤ |t|) : coordDerivCLM (m' + 1) j₀ 0 H (γ t) = 0 := by
    by_contra hne
    have hle : |t| ≤ ‖γ t‖ := by
      have h1 := (norm_le_pi_norm (γ t j₀) 0).trans (norm_le_pi_norm (γ t) j₀)
      rwa [Real.norm_eq_abs, hγ_eval t] at h1
    have := hR' (γ t) hne; dsimp only [M] at ht; linarith [le_max_left R 0]
  have hγ_cont : Continuous γ := he_symm_cont.comp (continuous_id.prodMk continuous_const)
  have hcont_l : Continuous (fun t => H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p)) :=
    (H.continuous.comp hγ_cont).mul (Complex.continuous_exp.comp ((continuous_euclidPhase_fixed p).comp hγ_cont))
  have hcont_r : Continuous (fun t => coordDerivCLM (m' + 1) j₀ 0 H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p)) :=
    ((coordDerivCLM (m' + 1) j₀ 0 H).continuous.comp hγ_cont).mul
      (Complex.continuous_exp.comp ((continuous_euclidPhase_fixed p).comp hγ_cont))
  have hftc : (∫ t in (-M)..M,
      (coordDerivCLM (m' + 1) j₀ 0 H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p) -
        (p j₀ 0 : ℂ) * (H (γ t) * Complex.exp (euclidPhase (m' + 1) (γ t) p)))) = 0 := by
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
  rw [h_eq_int _ (fun t ht => by rw [hvanish ht, zero_mul]),
    h_eq_int _ (fun t ht => by rw [hvanish' ht, zero_mul])]
  rw [intervalIntegral.integral_sub (hcont_r.intervalIntegrable (-M) M)
    ((hcont_l.const_mul (p j₀ 0 : ℂ)).intervalIntegrable (-M) M),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
  exact hftc.symm

lemma euclidLaplaceRaw_matGen_rot03 {m : ℕ} (G : SchwartzConfig m) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (p : Fin m → Momentum) :
    euclidLaplaceRaw m (matGenCLM m rot03GenMat G) p =
      I * ∑ j : Fin m,
        ((p j 3 : ℂ) * fderiv ℝ (euclidLaplaceRaw m G) p (basisVec4D m j 0) +
          (p j 0 : ℂ) * fderiv ℝ (euclidLaplaceRaw m G) p (basisVec4D m j 3)) := by
  have hrot_eq : matGenCLM m rot03GenMat G =
      ∑ j : Fin m, (coordDerivCLM m j 0 (coordMulCLM m j 3 G) -
        coordDerivCLM m j 3 (coordMulCLM m j 0 G)) := by
    ext ξ
    rw [matGenCLM_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, rot03GenMat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_zero, zero_mul, add_zero, zero_add]
    have h03 := coordDerivCLM_coordMulCLM j 0 j 3 G
    have h30 := coordDerivCLM_coordMulCLM j 3 j 0 G
    simp only [show (0 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide, and_false,
      ↓reduceIte, zero_add] at h03 h30
    rw [_root_.sub_apply, h03, h30, coordMulCLM_apply, coordMulCLM_apply]; push_cast; ring
  have hR_mul (j : Fin m) (μ : Fin 4) : ∀ ξ, coordMulCLM m j μ G ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne =>
    hR ξ fun h0 => hne (by rw [coordMulCLM_apply, h0, mul_zero])
  have hR_d (j : Fin m) (μ ν : Fin 4) : ∀ ξ, coordDerivCLM m j μ (coordMulCLM m j ν G) ξ ≠ 0 → ‖ξ‖ ≤ R :=
    fun ξ hne => by
      by_contra hgt; push Not at hgt
      have hopen : IsOpen {q : Fin m → Momentum | R < ‖q‖} := isOpen_lt continuous_const continuous_norm
      have hev : (⇑(coordMulCLM m j ν G) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq => by
          rw [Set.mem_ofPred_eq] at hq; by_contra h0; linarith [hR_mul j ν q h0]
      exact hne (coordDerivCLM_eq_zero_of_eventually_zero j μ hev)
  have hadd (H₁ H₂ : SchwartzConfig m) (h1 : ∀ ξ, H₁ ξ ≠ 0 → ‖ξ‖ ≤ R) (h2 : ∀ ξ, H₂ ξ ≠ 0 → ‖ξ‖ ≤ R) :
      euclidLaplaceRaw m (H₁ - H₂) p = euclidLaplaceRaw m H₁ p - euclidLaplaceRaw m H₂ p := by
    unfold euclidLaplaceRaw
    have hi1 : Integrable (fun ξ => H₁ ξ * Complex.exp (euclidPhase m ξ p)) volume := by
      simpa using integrable_euclidLaplaceRaw_deriv h1 0 p Fin.elim0
    have hi2 : Integrable (fun ξ => H₂ ξ * Complex.exp (euclidPhase m ξ p)) volume := by
      simpa using integrable_euclidLaplaceRaw_deriv h2 0 p Fin.elim0
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only; rw [_root_.sub_apply]; ring
  have hsum_fn (s : Finset (Fin m)) (F : Fin m → SchwartzConfig m)
      (hF : ∀ j ∈ s, ∀ ξ, F j ξ ≠ 0 → ‖ξ‖ ≤ R) :
      euclidLaplaceRaw m (∑ j ∈ s, F j) p = ∑ j ∈ s, euclidLaplaceRaw m (F j) p := by
    induction s using Finset.induction_on with
    | empty => simp [euclidLaplaceRaw]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs : ∀ ξ, (∑ j ∈ s, F j) ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne => by
        rw [_root_.sum_apply] at hne
        obtain ⟨j, hjs, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact hF j (Finset.mem_insert_of_mem hjs) ξ hjne
      have hi1 : Integrable (fun ξ => F a ξ * Complex.exp (euclidPhase m ξ p)) volume := by
        simpa using integrable_euclidLaplaceRaw_deriv hFa 0 p Fin.elim0
      have hi2 : Integrable (fun ξ => (∑ j ∈ s, F j) ξ * Complex.exp (euclidPhase m ξ p)) volume := by
        simpa using integrable_euclidLaplaceRaw_deriv hFs 0 p Fin.elim0
      rw [← ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]
      unfold euclidLaplaceRaw
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; rw [_root_.add_apply]; ring
  rw [hrot_eq, hsum_fn Finset.univ _ (fun j _ ξ hne => by
    rw [_root_.sub_apply] at hne
    by_cases h1 : coordDerivCLM m j 0 (coordMulCLM m j 3 G) ξ = 0
    · rw [h1, zero_sub, neg_ne_zero] at hne; exact hR_d j 3 0 ξ hne
    · exact hR_d j 0 3 ξ h1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hadd _ _ (hR_d j 0 3) (hR_d j 3 0)]
  rw [← euclidLaplaceRaw_coordDeriv_time j (coordMulCLM m j 3 G) (hR_mul j 3) p]
  have hsp3 := euclidLaplaceRaw_coordDeriv_space j (2 : Fin 3) (coordMulCLM m j 0 G) (hR_mul j 0) p
  change I * (p j 3 : ℂ) * euclidLaplaceRaw m (coordMulCLM m j 0 G) p =
    euclidLaplaceRaw m (coordDerivCLM m j 3 (coordMulCLM m j 0 G)) p at hsp3
  rw [← hsp3]
  have hf1 (μ : Fin 4) : fderiv ℝ (euclidLaplaceRaw m G) p (basisVec4D m j μ) =
      ∫ ξ : Fin m → Momentum, G ξ * euclidPhase m ξ (basisVec4D m j μ) * Complex.exp (euclidPhase m ξ p) := by
    have h1 := congrArg (fun T => T p (fun _ : Fin 1 => basisVec4D m j μ))
      (iteratedFDeriv_euclidLaplaceRaw G hR0 hR 1)
    rw [iteratedFDeriv_one_apply] at h1
    simpa [euclidLaplaceRawDeriv, mul_right_comm] using h1
  have hph0 (ξ : Fin m → Momentum) : euclidPhase m ξ (basisVec4D m j 0) = -(ξ j 0 : ℂ) := by
    rw [euclidPhase_apply]
    have ht : (∑ k : Fin m, (ξ k 0 : ℂ) * (basisVec4D m j 0 k 0 : ℂ)) = (ξ j 0 : ℂ) := by
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [basisVec4D, hk])
        (fun h => absurd (Finset.mem_univ j) h)]; simp [basisVec4D]
    have hsp : (∑ k : Fin m, ∑ a : Fin 3, (ξ k a.succ : ℂ) * (basisVec4D m j 0 k a.succ : ℂ)) = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => by
        by_cases hk : k = j <;> simp [basisVec4D, hk]
    rw [ht, hsp]; ring
  have hph3 (ξ : Fin m → Momentum) : euclidPhase m ξ (basisVec4D m j 3) = -I * (ξ j 3 : ℂ) := by
    rw [euclidPhase_apply]
    have ht : (∑ k : Fin m, (ξ k 0 : ℂ) * (basisVec4D m j 3 k 0 : ℂ)) = 0 :=
      Finset.sum_eq_zero fun k _ => by by_cases hk : k = j <;> simp [basisVec4D, hk]
    have hsp : (∑ k : Fin m, ∑ a : Fin 3, (ξ k a.succ : ℂ) * (basisVec4D m j 3 k a.succ : ℂ)) = (ξ j 3 : ℂ) := by
      rw [Finset.sum_eq_single j (fun k _ hk => Finset.sum_eq_zero fun a _ => by simp [basisVec4D, hk])
        (fun h => absurd (Finset.mem_univ j) h)]
      rw [Finset.sum_eq_single (2 : Fin 3) (fun a _ ha => by
        have hne : a.succ ≠ (3 : Fin 4) := fun heq => ha (by fin_cases a <;> simp_all)
        simp [basisVec4D, hne]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [basisVec4D]
    rw [ht, hsp]; ring
  have hd0 : fderiv ℝ (euclidLaplaceRaw m G) p (basisVec4D m j 0) =
      -euclidLaplaceRaw m (coordMulCLM m j 0 G) p := by
    rw [hf1 0, euclidLaplaceRaw, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only; rw [hph0 ξ, coordMulCLM_apply]; ring
  have hd3 : fderiv ℝ (euclidLaplaceRaw m G) p (basisVec4D m j 3) =
      -I * euclidLaplaceRaw m (coordMulCLM m j 3 G) p := by
    rw [hf1 3, euclidLaplaceRaw, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only; rw [hph3 ξ, coordMulCLM_apply]; ring
  rw [hd0, hd3]
  linear_combination (p j 0 : ℂ) * euclidLaplaceRaw m (coordMulCLM m j 3 G) p * Complex.I_sq

/-- **Lorentz `(0, 3)` Boost Generator Annihilation of `osMomDist4D E m`:**
For every `ψ : SchwartzConfig m`, `osMomDist4D E m (matGenCLM m boostZGenMat ψ) = 0`. -/
theorem osMomDist4D_boostZGen_eq_zero (E : OS1975SchwingerSystem4D) (m : ℕ) (ψ : SchwartzConfig m) :
    osMomDist4D E m (matGenCLM m boostZGenMat ψ) = 0 := by
  let L : SchwartzConfig m →L[ℂ] ℂ := (osMomDist4D E m).comp (matGenCLM m boostZGenMat)
  suffices hL : L ψ = 0 from hL
  refine halfSpace_dist_eq_zero_of_euclidLaplaceFT_eq_zero L ?_ ?_ ψ
  · intro φ hdisj
    change osMomDist4D E m (matGenCLM m boostZGenMat φ) = 0
    refine osMomDist4D_eq_zero_of_disjoint_halfSpace E m ?_
    refine Set.disjoint_left.mpr fun p hp hhalf => Set.disjoint_left.mp hdisj ?_ hhalf
    by_contra hnot
    have hev : (⇑φ : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun q hq =>
        image_eq_zero_of_notMem_tsupport hq
    have hev' : (⇑(matGenCLM m boostZGenMat φ) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      hev.eventually_nhds.mono fun q hq => matGenCLM_eq_zero_of_eventually_zero boostZGenMat hq
    exact notMem_tsupport_iff_eventuallyEq.mpr hev' hp
  · intro G δ R hδ hR0 hR hsupp
    change osMomDist4D E m (matGenCLM m boostZGenMat (euclidLaplaceFT m G hδ hR0 hR hsupp)) = 0
    have hR' : ∀ ξ, matGenCLM m rot03GenMat G ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne => by
      by_contra hgt; push Not at hgt
      have hopen : IsOpen {q : Fin m → Momentum | R < ‖q‖} := isOpen_lt continuous_const continuous_norm
      have hev : (⇑G : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq => by
          rw [Set.mem_ofPred_eq] at hq; by_contra h0; linarith [hR q h0]
      exact hne (matGenCLM_eq_zero_of_eventually_zero rot03GenMat hev)
    have hsupp' : ∀ ξ, matGenCLM m rot03GenMat G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0 := fun ξ hne j => by
      by_contra hlt; push Not at hlt
      have hopen : IsOpen {q : Fin m → Momentum | q j 0 < δ} :=
        isOpen_lt ((continuous_apply 0).comp (continuous_apply j)) continuous_const
      have hev : (⇑G : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hlt) fun q hq => by
          rw [Set.mem_ofPred_eq] at hq; by_contra h0; linarith [hsupp q h0 j]
      exact hne (matGenCLM_eq_zero_of_eventually_zero rot03GenMat hev)
    have hzero_rot : osMomDist4D E m (euclidLaplaceFT m (matGenCLM m rot03GenMat G) hδ hR0 hR' hsupp') = 0 := by
      rw [← schwingerDiff4D_eq_osMomDist4D_euclidLaplaceFT E _ hδ hR0 hR' hsupp']
      exact schwingerDiff4D_rot03Gen_eq_zero E
        ⟨G, mem_zeroAtDiffCoincidences_of_posTime fun ξ hξ j => lt_of_lt_of_le hδ (hsupp ξ hξ j)⟩ _
    let D : SchwartzConfig m :=
      euclidLaplaceFT m (matGenCLM m rot03GenMat G) hδ hR0 hR' hsupp' -
        (-I) • matGenCLM m boostZGenMat (euclidLaplaceFT m G hδ hR0 hR hsupp)
    have hD_zero : osMomDist4D E m D = 0 := by
      refine osMomDist4D_eq_zero_of_disjoint_halfSpace E m ?_
      let U : Set (Fin m → Momentum) := {p | ∀ j : Fin m, -1 < p j 0}
      have hU_open : IsOpen U := by
        have h : U = ⋂ j : Fin m, {p : Fin m → Momentum | -1 < p j 0} := by ext p; simp [U]
        rw [h]; exact isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply j))
      have hD_on_U : ∀ p ∈ U, D p = 0 := fun p hp => by
        have hev_cut : (⇑(euclidLaplaceFT m G hδ hR0 hR hsupp) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p]
            euclidLaplaceRaw m G :=
          Filter.eventually_of_mem (hU_open.mem_nhds hp) fun q hq => by
            rw [euclidLaplaceFT_apply, halfSpaceCutoff_eq_one fun j => (hq j).le, one_mul]
        have hD_pt : D p = euclidLaplaceRaw m (matGenCLM m rot03GenMat G) p -
            (-I) * matGenCLM m boostZGenMat (euclidLaplaceFT m G hδ hR0 hR hsupp) p := by
          dsimp only [D]
          rw [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, euclidLaplaceFT_apply,
            halfSpaceCutoff_eq_one fun j => (hp j).le, one_mul]
        rw [hD_pt, euclidLaplaceRaw_matGen_rot03 G hR0 hR p, matGenCLM_apply]
        have hboost : (∑ j : Fin m, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            ((boostZGenMat ν ρ : ℝ) : ℂ) * (p j ρ : ℂ) *
              coordDerivCLM m j ν (euclidLaplaceFT m G hδ hR0 hR hsupp) p) =
            -∑ j : Fin m, ((p j 3 : ℂ) * fderiv ℝ (euclidLaplaceRaw m G) p (basisVec4D m j 0) +
              (p j 0 : ℂ) * fderiv ℝ (euclidLaplaceRaw m G) p (basisVec4D m j 3)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.sum_univ_four]
          simp only [Fin.sum_univ_four, boostZGenMat, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Complex.ofReal_zero, zero_mul, add_zero, zero_add, coordDerivCLM_apply, hev_cut.fderiv_eq]
          push_cast; ring
        rw [hboost]; ring
      refine Set.disjoint_left.mpr fun p hp hhalf => ?_
      have hpU : p ∈ U := fun j => by have := hhalf j; linarith
      have hev0 : (⇑D : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hpU) hD_on_U
      exact notMem_tsupport_iff_eventuallyEq.mpr hev0 hp
    dsimp only [D] at hD_zero
    rw [map_sub, map_smul, hzero_rot, zero_sub, neg_eq_zero, smul_eq_mul, neg_mul, neg_eq_zero] at hD_zero
    exact (mul_eq_zero.mp hD_zero).resolve_left Complex.I_ne_zero

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
