/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidLaplaceDecay4D

/-!
# Spatial Slices, `timeDiffOp4D` Action, and Uniform Spatial FT Decay for `euclidLaplaceFT`

Provides the differential-operator and integrability infrastructure for compactly-supported
Euclidean Laplace–Fourier transforms `euclidLaplaceFT m H`:
1. Defines the spatial slice `sliceSpace4D H τ` and proves the uniform seminorm bound
   `seminorm_sliceSpace4D_le`.
2. Computes `timeDiffOp4D m P (euclidLaplaceFT m H ...)` on `{p | ∀ j, -1 < p j 0}`.
3. Proves integrability of the `regMomDist4D` integrand (`integrable_regMomDist4D_integrand_pub`)
   and uniform spatial Fourier decay `spatialFT4DCLE_sliceSpace4D_decay`.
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

/-! ### Spatial Slice `sliceSpace4D` and Uniform Seminorm Bound -/

private lemma hasTemperateGrowth_one_add_time (m : ℕ) (j : Fin m) :
    Function.HasTemperateGrowth (fun ξ : Fin m → Momentum => (1 + (ξ j 0 : ℂ))) := by
  let L : (Fin m → Momentum) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) j))
  exact (Function.HasTemperateGrowth.const 1).add L.hasTemperateGrowth

private lemma hasTemperateGrowth_one_add_time_pow (m : ℕ) (j : Fin m) (k : ℕ) :
    Function.HasTemperateGrowth (fun ξ : Fin m → Momentum => (1 + (ξ j 0 : ℂ)) ^ k) := by
  induction k with
  | zero => simp [Function.HasTemperateGrowth.const]
  | succ k ih =>
    have hfun : (fun ξ : Fin m → Momentum => (1 + (ξ j 0 : ℂ)) ^ (k + 1)) =
        fun ξ => (1 + (ξ j 0 : ℂ)) ^ k * (1 + (ξ j 0 : ℂ)) := funext fun _ => pow_succ _ _
    rw [hfun]; exact ih.mul (hasTemperateGrowth_one_add_time m j)

lemma hasTemperateGrowth_list_timePow (m P : ℕ) (l : List (Fin m)) :
    Function.HasTemperateGrowth (fun ξ : Fin m → Momentum =>
      (l.map fun j => (1 + (ξ j 0 : ℂ)) ^ (P + 2)).prod) := by
  induction l with
  | nil => simp [Function.HasTemperateGrowth.const]
  | cons a l ih =>
    have hfun : (fun ξ : Fin m → Momentum => ((a :: l).map fun j => (1 + (ξ j 0 : ℂ)) ^ (P + 2)).prod) =
        fun ξ => (1 + (ξ a 0 : ℂ)) ^ (P + 2) * (l.map fun j => (1 + (ξ j 0 : ℂ)) ^ (P + 2)).prod :=
      funext fun _ => by simp [List.map_cons, List.prod_cons]
    rw [hfun]; exact (hasTemperateGrowth_one_add_time_pow m a (P + 2)).mul ih

lemma list_finRange_prod_eq {m : ℕ} (f : Fin m → ℂ) :
    ((List.finRange m).map f).prod = ∏ j : Fin m, f j := by
  have haux (l : List (Fin m)) (hl : l.Nodup) : (l.map f).prod = ∏ j ∈ l.toFinset, f j := by
    induction l with
    | nil => simp
    | cons a s ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simpa using hl.1), ih hl.2]
  rw [haux (List.finRange m) (List.nodup_finRange m)]
  congr 1; ext j; simp

private lemma sliceSpace4D_bound {m : ℕ} (H : SchwartzConfig m) (τ : Fin m → ℝ) (k n : ℕ)
    (y : Fin m → Fin 3 → ℝ) :
    ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z => H (joinTimeSpace4D m τ z)) y‖ ≤
      SchwartzMap.seminorm ℂ k n H := by
  let ι : (Fin m → Fin 3 → ℝ) →L[ℝ] (Fin m → Momentum) :=
    (splitTimeSpace4D m).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ))
  have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun μ => ?_
    refine Fin.cases ?_ (fun a => ?_) μ
    · simp [ι, splitTimeSpace4D]
    · exact (norm_le_pi_norm (z j) a).trans (norm_le_pi_norm z j)
  have harg (z : Fin m → Fin 3 → ℝ) : joinTimeSpace4D m τ 0 + ι z = joinTimeSpace4D m τ z := by
    ext j μ
    refine Fin.cases ?_ (fun a => ?_) μ
    · simp [ι, splitTimeSpace4D, joinTimeSpace4D_apply_zero]
    · simp [ι, splitTimeSpace4D, joinTimeSpace4D_apply_succ]
  have hder : iteratedFDeriv ℝ n (fun z => H (joinTimeSpace4D m τ z)) y =
      (iteratedFDeriv ℝ n (⇑H) (joinTimeSpace4D m τ y)).compContinuousLinearMap fun _ => ι := by
    have ht : (fun z : Fin m → Fin 3 → ℝ => H (joinTimeSpace4D m τ z)) =
        (fun w => H (joinTimeSpace4D m τ 0 + w)) ∘ ι := funext fun z => by simp [harg z]
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin m → Momentum => H (joinTimeSpace4D m τ 0 + w)) :=
      (H.smooth ⊤).comp (contDiff_const.add contDiff_id)
    rw [ht, ι.iteratedFDeriv_comp_right hshift y (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left, harg y]
  have hny : ‖y‖ ≤ ‖joinTimeSpace4D m τ y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
        (norm_le_pi_norm (joinTimeSpace4D m τ y j) a.succ).trans (norm_le_pi_norm (joinTimeSpace4D m τ y) j)
  have hnd : ‖iteratedFDeriv ℝ n (fun z => H (joinTimeSpace4D m τ z)) y‖ ≤
      ‖iteratedFDeriv ℝ n (⇑H) (joinTimeSpace4D m τ y)‖ := by
    rw [hder]
    refine ((iteratedFDeriv ℝ n (⇑H) (joinTimeSpace4D m τ y)).norm_compContinuousLinearMap_le _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hι_norm)
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) hny k) hnd (norm_nonneg _) (by positivity)).trans
    (SchwartzMap.le_seminorm ℂ k n H (joinTimeSpace4D m τ y))

/-- Spatial slice `y ↦ H (joinTimeSpace4D m τ y)` of `H : SchwartzConfig m` at fixed Euclidean times `τ`. -/
def sliceSpace4D {m : ℕ} (H : SchwartzConfig m) (τ : Fin m → ℝ) :
    SchwartzMap (Fin m → Fin 3 → ℝ) ℂ where
  toFun y := H (joinTimeSpace4D m τ y)
  smooth' := (H.smooth ⊤).comp ((splitTimeSpace4D m).symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
  decay' k n := ⟨SchwartzMap.seminorm ℂ k n H, sliceSpace4D_bound H τ k n⟩

lemma sliceSpace4D_apply {m : ℕ} (H : SchwartzConfig m) (τ : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    sliceSpace4D H τ y = H (joinTimeSpace4D m τ y) := rfl

lemma seminorm_sliceSpace4D_le {m : ℕ} (H : SchwartzConfig m) (τ : Fin m → ℝ) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (sliceSpace4D H τ) ≤ SchwartzMap.seminorm ℂ k n H :=
  SchwartzMap.seminorm_le_bound ℂ k n (sliceSpace4D H τ) (apply_nonneg _ _) (sliceSpace4D_bound H τ k n)

/-! ### Action of `timeDiffOp4D` on `euclidLaplaceFT` -/

/-- Action of `timeDiffOp4D m P` on `euclidLaplaceFT m H` on `{p | ∀ j, -1 < p j 0}`:
multiplies the integrand `H ξ` by `∏ j, (1 + ξ j 0)^(P + 2)`. -/
lemma timeDiffOp4D_euclidLaplaceFT_on_open {m : ℕ} (P : ℕ) (H : SchwartzConfig m) {δ R : ℝ}
    (hδ : 0 < δ) (hR0 : 0 ≤ R) (hR : ∀ ξ, H ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hsupp : ∀ ξ, H ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    ∀ p : Fin m → Momentum, (∀ j : Fin m, -1 < p j 0) →
      timeDiffOp4D m P (euclidLaplaceFT m H hδ hR0 hR hsupp) p =
        ∫ ξ : Fin m → Momentum,
          (∏ j : Fin m, (1 + (ξ j 0 : ℂ)) ^ (P + 2)) * H ξ * Complex.exp (euclidPhase m ξ p) := by
  let U : Set (Fin m → Momentum) := {p | ∀ j : Fin m, -1 < p j 0}
  have hU : IsOpen U := by
    rw [show U = ⋂ j : Fin m, {p : Fin m → Momentum | -1 < p j 0} by ext p; simp [U]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply j))
  have hstep (j₀ : Fin m) (F : SchwartzConfig m) (hFR : ∀ ξ, F ξ ≠ 0 → ‖ξ‖ ≤ R)
      (φ : SchwartzConfig m) (hφ : ∀ p ∈ U, φ p = euclidLaplaceRaw m F p) :
      ∀ p ∈ U, oneSubTimeDerivCLM m j₀ φ p =
        euclidLaplaceRaw m (SchwartzMap.smulLeftCLM ℂ (fun ξ : Fin m → Momentum => (1 + (ξ j₀ 0 : ℂ))) F) p := by
    intro p hp
    have htg1 := hasTemperateGrowth_one_add_time m j₀
    change φ p - coordDerivCLM m j₀ 0 φ p = _
    have hev : (⇑φ : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] euclidLaplaceRaw m F :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hφ
    have hfd : fderiv ℝ (⇑φ) p = fderiv ℝ (euclidLaplaceRaw m F) p := hev.fderiv_eq
    rw [hφ p hp, coordDerivCLM_apply, hfd]
    have h1 := congrFun (iteratedFDeriv_euclidLaplaceRaw F hR0 hFR 1) p
    have hder : fderiv ℝ (euclidLaplaceRaw m F) p (basisVec4D m j₀ 0) =
        ∫ ξ : Fin m → Momentum, F ξ * Complex.exp (euclidPhase m ξ p) * (-(ξ j₀ 0 : ℂ)) := by
      have h2 := congrArg (fun M => M (fun _ : Fin 1 => basisVec4D m j₀ 0)) h1
      rw [iteratedFDeriv_one_apply] at h2
      refine h2.trans ?_
      change (∫ ξ, F ξ * Complex.exp (euclidPhase m ξ p) * ∏ _i : Fin 1, euclidPhase m ξ (basisVec4D m j₀ 0)) = _
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; rw [Fin.prod_univ_one, euclidPhase_apply ξ (basisVec4D m j₀ 0)]
      have hs0 : (∑ j : Fin m, (ξ j 0 : ℂ) * (basisVec4D m j₀ 0 j 0 : ℂ)) = (ξ j₀ 0 : ℂ) := by
        rw [Finset.sum_eq_single j₀]
        · simp [basisVec4D]
        · intro j _ hj; simp [basisVec4D, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsp : (∑ j : Fin m, ∑ a : Fin 3, (ξ j a.succ : ℂ) * (basisVec4D m j₀ 0 j a.succ : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
        by_cases hj : j = j₀ <;> simp [basisVec4D, hj]
      rw [hs0, hsp]; ring
    rw [hder]; unfold euclidLaplaceRaw
    rw [← integral_sub (by simpa using integrable_euclidLaplaceRaw_deriv hFR 0 p Fin.elim0)]
    · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply htg1, smul_eq_mul]; ring
    · have hcont : Continuous (fun ξ : Fin m → Momentum => F ξ * Complex.exp (euclidPhase m ξ p) * (-(ξ j₀ 0 : ℂ))) :=
        (F.continuous.mul (Complex.continuous_exp.comp (continuous_euclidPhase_fixed p))).mul
          (Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_apply j₀))).neg
      exact hcont.integrable_of_hasCompactSupport ((hasCompactSupport_of_norm_le hFR).mono fun ξ hξ h0 => hξ (by simp [h0]))
  have hiter_step (j₀ : Fin m) (k : ℕ) (F : SchwartzConfig m) (hFR : ∀ ξ, F ξ ≠ 0 → ‖ξ‖ ≤ R)
      (φ : SchwartzConfig m) (hφ : ∀ p ∈ U, φ p = euclidLaplaceRaw m F p) :
      ∀ p ∈ U, iterCLM k (oneSubTimeDerivCLM m j₀) φ p =
        euclidLaplaceRaw m (SchwartzMap.smulLeftCLM ℂ (fun ξ : Fin m → Momentum => (1 + (ξ j₀ 0 : ℂ)) ^ k) F) p := by
    induction k with
    | zero =>
      intro p hp
      have hEq : SchwartzMap.smulLeftCLM ℂ (fun ξ : Fin m → Momentum => (1 + (ξ j₀ 0 : ℂ)) ^ 0) F = F := by
        ext ξ; rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_one_add_time_pow m j₀ 0),
          smul_eq_mul, pow_zero, one_mul]
      simpa [iterCLM, hEq] using hφ p hp
    | succ k ih =>
      intro p hp
      have htg_1 := hasTemperateGrowth_one_add_time m j₀
      have htg_k := hasTemperateGrowth_one_add_time_pow m j₀ k
      have htg_k1 := hasTemperateGrowth_one_add_time_pow m j₀ (k + 1)
      have hFRk : ∀ ξ, SchwartzMap.smulLeftCLM ℂ (fun ξ => (1 + (ξ j₀ 0 : ℂ)) ^ k) F ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne =>
        hFR ξ fun h0 => hne (by rw [SchwartzMap.smulLeftCLM_apply_apply htg_k, smul_eq_mul, h0, mul_zero])
      rw [iterCLM_succ_apply, hstep j₀ _ hFRk _ ih p hp]
      congr 1; ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_1, SchwartzMap.smulLeftCLM_apply_apply htg_k,
        SchwartzMap.smulLeftCLM_apply_apply htg_k1, smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_succ]; ring
  have hfold (l : List (Fin m)) (acc : SchwartzConfig m →L[ℂ] SchwartzConfig m)
      (F : SchwartzConfig m) (hFR : ∀ ξ, F ξ ≠ 0 → ‖ξ‖ ≤ R)
      (hacc : ∀ p ∈ U, acc (euclidLaplaceFT m H hδ hR0 hR hsupp) p = euclidLaplaceRaw m F p) :
      ∀ p ∈ U, (l.foldl (fun a j => (iterCLM (P + 2) (oneSubTimeDerivCLM m j)).comp a) acc)
          (euclidLaplaceFT m H hδ hR0 hR hsupp) p =
        euclidLaplaceRaw m (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Fin m → Momentum => (l.map fun j => (1 + (ξ j 0 : ℂ)) ^ (P + 2)).prod) F) p := by
    induction l generalizing acc F with
    | nil =>
      intro p hp
      have hEq : SchwartzMap.smulLeftCLM ℂ (fun _ : Fin m → Momentum => (1 : ℂ)) F = F := by
        ext ξ; rw [SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const 1), smul_eq_mul, one_mul]
      simpa [hEq] using hacc p hp
    | cons j₀ js ih =>
      intro p hp
      simp only [List.foldl_cons]
      have htg_j := hasTemperateGrowth_one_add_time_pow m j₀ (P + 2)
      have htg_js := hasTemperateGrowth_list_timePow m P js
      have htg_cons := hasTemperateGrowth_list_timePow m P (j₀ :: js)
      have hFR' : ∀ ξ, SchwartzMap.smulLeftCLM ℂ (fun ξ => (1 + (ξ j₀ 0 : ℂ)) ^ (P + 2)) F ξ ≠ 0 → ‖ξ‖ ≤ R := fun ξ hne =>
        hFR ξ fun h0 => hne (by rw [SchwartzMap.smulLeftCLM_apply_apply htg_j, smul_eq_mul, h0, mul_zero])
      have hres := ih ((iterCLM (P + 2) (oneSubTimeDerivCLM m j₀)).comp acc) _ hFR'
        (fun q hq => by rw [ContinuousLinearMap.comp_apply]; exact hiter_step j₀ (P + 2) F hFR _ hacc q hq) p hp
      refine hres.trans ?_; congr 1; ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_js, SchwartzMap.smulLeftCLM_apply_apply htg_j,
        SchwartzMap.smulLeftCLM_apply_apply htg_cons,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, List.map_cons, List.prod_cons]; ring
  intro p hp
  have hbase : ∀ q ∈ U, (ContinuousLinearMap.id ℂ (SchwartzConfig m)) (euclidLaplaceFT m H hδ hR0 hR hsupp) q =
      euclidLaplaceRaw m H q := fun q hq => by
    rw [ContinuousLinearMap.id_apply, euclidLaplaceFT_apply,
      halfSpaceCutoff_eq_one fun j => (hq j).le, one_mul]
  have hfin := hfold (List.finRange m) (ContinuousLinearMap.id ℂ (SchwartzConfig m)) H hR hbase p hp
  rw [timeDiffOp4D, hfin]; unfold euclidLaplaceRaw
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_list_timePow m P (List.finRange m)),
    smul_eq_mul, list_finRange_prod_eq]

/-! ### Exact Regularized Momentum Matching `regMomDist4D_eval_euclidLaplaceFT` -/

lemma integrable_regMomDist4D_integrand_pub (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ψ : SchwartzConfig m) :
    Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      regDensity4D E m ε hε p.1 p.2 *
        spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) p.1 p.2)
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := by
  obtain ⟨C_d, hC_d_nn, hC_d⟩ := norm_regDensity4D_le E m
  obtain ⟨C_f, s_f, hC_f_nn, hC_f⟩ := norm_spatialInvFT4D_le m (regTubeM E m + 3) (regTubeQ E m + 1)
  let φ : SchwartzConfig m := timeDiffOp4D m (regTubeP E m) ψ
  let M : ℝ := C_d * ε⁻¹ ^ regTubeN E m * (2 : ℝ) ^ (m * regTubeQ E m) *
    (C_f * ∑ kl ∈ s_f, SchwartzMap.seminorm ℂ kl.1 kl.2 φ)
  have hdom : Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      M * ((∏ j : Fin m, (1 + |p.1 j|)⁻¹ ^ 2) * (∏ j : Fin m, ∏ a : Fin 3, (1 + (p.2 j a) ^ 2)⁻¹)))
      (volume.prod volume) := by
    have hE : Integrable (fun E_vec : Fin m → ℝ => ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2) volume :=
      Integrable.fintype_prod fun _ : Fin m => integrable_inv_one_add_abs_sq
    have hy1 : Integrable (fun v : Fin 3 → ℝ => ∏ a : Fin 3, (1 + (v a) ^ 2)⁻¹) volume :=
      Integrable.fintype_prod fun _ : Fin 3 => (integrable_inv_one_add_sq : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume)
    have hy : Integrable (fun y : Fin m → Fin 3 → ℝ => ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹) volume :=
      Integrable.fintype_prod fun _ : Fin m => hy1
    exact (hE.mul_prod hy).const_mul M
  have hmeas_ft : AEStronglyMeasurable
      (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => spatialInvFT4D m φ p.1 p.2)
      (volume.prod volume) := by
    unfold spatialInvFT4D
    refine aestronglyMeasurable_const.mul ?_
    have hcont_int : Continuous (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → Fin 3 → ℝ) =>
        φ (joinTimeSpace4D m q.1.1 q.2) *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((q.2 j a * q.1.2 j a : ℝ) : ℂ))) := by
      refine (φ.continuous.comp
        ((splitTimeSpace4D m).symm.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).mul ?_
      fun_prop
    exact hcont_int.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  refine hdom.mono' ((continuous_regDensity4D E m hε hε1).aestronglyMeasurable.mul hmeas_ft)
    (ae_of_all _ fun ⟨E_vec, y⟩ => ?_)
  dsimp only; rw [norm_mul]
  have h1 := hC_d hε hε1 E_vec y
  have h2 := hC_f φ E_vec y
  have hE_cancel : (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
      (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ (regTubeM E m + 3)) = ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
    have hpos : (0 : ℝ) < 1 + |E_vec j| := by positivity
    rw [inv_pow, inv_pow, show regTubeM E m + 3 = (regTubeM E m + 1) + 2 from rfl,
      pow_add (1 + |E_vec j|) (regTubeM E m + 1) 2, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]
  have hy_cancel : (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
      (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ (regTubeQ E m + 1)) ≤
      (2 : ℝ) ^ (m * regTubeQ E m) * (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹) := by
    have h1y (j : Fin m) : 1 + ‖y j‖ ≤ 2 * ∏ a : Fin 3, (1 + (y j a) ^ 2) := by
      have hne3 : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' hne3 (fun a : Fin 3 => |y j a|)
      have hny : ‖y j‖ ≤ |y j a₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun a => by
        rw [Real.norm_eq_abs, ← ha₀]; exact Finset.le_sup' (f := fun b : Fin 3 => |y j b|) (Finset.mem_univ a)
      have hsq : 1 + |y j a₀| ≤ 2 * (1 + (y j a₀) ^ 2) := by nlinarith [sq_nonneg (|y j a₀| - 1), sq_abs (y j a₀)]
      have hprod_ge : 1 + (y j a₀) ^ 2 ≤ ∏ a : Fin 3, (1 + (y j a) ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
        exact le_mul_of_one_le_right (by positivity)
          (Finset.one_le_prod fun a _ => by linarith [sq_nonneg (y j a)])
      linarith
    have hpy : ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m ≤
        (2 : ℝ) ^ (m * regTubeQ E m) * ∏ j : Fin m, (∏ a : Fin 3, (1 + (y j a) ^ 2)) ^ regTubeQ E m := by
      calc ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m
          ≤ ∏ j : Fin m, (2 * ∏ a : Fin 3, (1 + (y j a) ^ 2)) ^ regTubeQ E m :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (by positivity) (h1y j) _
        _ = (∏ _j : Fin m, (2 : ℝ) ^ regTubeQ E m) * ∏ j : Fin m, (∏ a : Fin 3, (1 + (y j a) ^ 2)) ^ regTubeQ E m := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (regTubeQ E m) m]
    have hc : (∏ j : Fin m, (∏ a : Fin 3, (1 + (y j a) ^ 2)) ^ regTubeQ E m) *
        (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ (regTubeQ E m + 1)) =
        ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ => ?_
      have hpos : (0 : ℝ) < 1 + (y j a) ^ 2 := by positivity
      rw [inv_pow, pow_succ (1 + (y j a) ^ 2) (regTubeQ E m), mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]
    calc (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * _
        ≤ ((2 : ℝ) ^ (m * regTubeQ E m) * ∏ j : Fin m, (∏ a : Fin 3, (1 + (y j a) ^ 2)) ^ regTubeQ E m) * _ :=
          mul_le_mul_of_nonneg_right hpy (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      _ = (2 : ℝ) ^ (m * regTubeQ E m) * _ := by rw [mul_assoc, hc]
  have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hre : ((C_d * ε⁻¹ ^ regTubeN E m * ∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
        ∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
      (C_f * (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ (regTubeM E m + 3)) *
        (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ (regTubeQ E m + 1)) *
        ∑ kl ∈ s_f, SchwartzMap.seminorm ℂ kl.1 kl.2 φ) =
      (C_d * ε⁻¹ ^ regTubeN E m * (C_f * ∑ kl ∈ s_f, SchwartzMap.seminorm ℂ kl.1 kl.2 φ)) *
        ((∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
          (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ (regTubeM E m + 3))) *
        ((∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
          (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ (regTubeQ E m + 1))) := by ring
  rw [hre, hE_cancel] at hmul
  refine hmul.trans ?_
  have hnn : 0 ≤ (C_d * ε⁻¹ ^ regTubeN E m * (C_f * ∑ kl ∈ s_f, SchwartzMap.seminorm ℂ kl.1 kl.2 φ)) *
      ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_d_nn (by positivity))
      (mul_nonneg hC_f_nn (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)))
      (Finset.prod_nonneg fun _ _ => by positivity)
  exact (mul_le_mul_of_nonneg_left hy_cancel hnn).trans_eq (by dsimp only [M]; ring)

lemma spatialFT4DCLE_sliceSpace4D_decay {m : ℕ} (HP : SchwartzConfig m) :
    ∃ M_ft : ℝ, 0 ≤ M_ft ∧ ∀ (τ : Fin m → ℝ) (p_sp : Fin m → Fin 3 → ℝ),
      ‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖ ≤ M_ft * (1 + ‖p_sp‖)⁻¹ ^ (6 * m) := by
  obtain ⟨s_ft, C_ft, -, hC_ft⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ)
      ((schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ (6 * m, 0)).comp (spatialFT4DCLE m).toLinearMap)
      (((schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ).continuous_seminorm (6 * m, 0)).comp (spatialFT4DCLE m).continuous)
  obtain ⟨s_ft0, C_ft0, -, hC_ft0⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ)
      ((schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ (0, 0)).comp (spatialFT4DCLE m).toLinearMap)
      (((schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ).continuous_seminorm (0, 0)).comp (spatialFT4DCLE m).continuous)
  let M_ft : ℝ := (2 : ℝ) ^ (6 * m) *
    ((C_ft0 : ℝ) * (∑ kl ∈ s_ft0, SchwartzMap.seminorm ℂ kl.1 kl.2 HP) +
     (C_ft : ℝ) * (∑ kl ∈ s_ft, SchwartzMap.seminorm ℂ kl.1 kl.2 HP))
  refine ⟨M_ft, mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg C_ft0.coe_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
    (mul_nonneg C_ft.coe_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))), fun τ p_sp => ?_⟩
  have hsup_le (s : Finset (ℕ × ℕ)) :
      (s.sup (schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ)) (sliceSpace4D HP τ) ≤
        ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 HP := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
      exact sup_le (le_add_of_le_of_nonneg (seminorm_sliceSpace4D_le HP τ a.1 a.2)
        (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (le_add_of_nonneg_of_le (apply_nonneg _ _) ih)
  have h0 : ‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖ ≤
      (C_ft0 : ℝ) * (∑ kl ∈ s_ft0, SchwartzMap.seminorm ℂ kl.1 kl.2 HP) := by
    have h1 := SchwartzMap.le_seminorm ℂ 0 0 (spatialFT4DCLE m (sliceSpace4D HP τ)) p_sp
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    exact h1.trans ((hC_ft0 (sliceSpace4D HP τ)).trans (mul_le_mul_of_nonneg_left (hsup_le s_ft0) C_ft0.coe_nonneg))
  have hK : ‖p_sp‖ ^ (6 * m) * ‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖ ≤
      (C_ft : ℝ) * (∑ kl ∈ s_ft, SchwartzMap.seminorm ℂ kl.1 kl.2 HP) := by
    have h1 := SchwartzMap.le_seminorm ℂ (6 * m) 0 (spatialFT4DCLE m (sliceSpace4D HP τ)) p_sp
    simp only [norm_iteratedFDeriv_zero] at h1
    exact h1.trans ((hC_ft (sliceSpace4D HP τ)).trans (mul_le_mul_of_nonneg_left (hsup_le s_ft) C_ft.coe_nonneg))
  have hpow : (1 + ‖p_sp‖) ^ (6 * m) ≤ (2 : ℝ) ^ (6 * m) * (1 + ‖p_sp‖ ^ (6 * m)) := by
    have h1 : 1 + ‖p_sp‖ ≤ 2 * max 1 ‖p_sp‖ := by linarith [le_max_left 1 ‖p_sp‖, le_max_right 1 ‖p_sp‖]
    have h2 : (max 1 ‖p_sp‖) ^ (6 * m) ≤ 1 + ‖p_sp‖ ^ (6 * m) := by
      rcases le_total 1 ‖p_sp‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg p_sp) (6 * m)]
    calc (1 + ‖p_sp‖) ^ (6 * m) ≤ (2 * max 1 ‖p_sp‖) ^ (6 * m) := pow_le_pow_left₀ (by positivity) h1 _
      _ = (2 : ℝ) ^ (6 * m) * (max 1 ‖p_sp‖) ^ (6 * m) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hprod : (1 + ‖p_sp‖) ^ (6 * m) * ‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖ ≤ M_ft := by
    calc (1 + ‖p_sp‖) ^ (6 * m) * ‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖
        ≤ (2 : ℝ) ^ (6 * m) * (1 + ‖p_sp‖ ^ (6 * m)) * ‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ (6 * m) * (‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖ +
            ‖p_sp‖ ^ (6 * m) * ‖spatialFT4DCLE m (sliceSpace4D HP τ) p_sp‖) := by ring
      _ ≤ M_ft := mul_le_mul_of_nonneg_left (add_le_add h0 hK) (by positivity)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact hprod

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
