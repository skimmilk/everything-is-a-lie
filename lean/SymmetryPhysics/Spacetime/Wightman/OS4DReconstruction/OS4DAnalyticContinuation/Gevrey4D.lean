/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DWightmanBridge
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.Gevrey1D

/-!
# 4D Gevrey-2 Product Bump Mollifier and Schwartz Seminorm Bounds

Constructs the explicit 4D Gevrey-2 unit-integral product mollifier `gevreyBump4D ε hε : TestFn4D`
and its positive-time shift `gevreyPosBump4D ε hε : PosTestFn4D`, together with iterated Euclidean
time derivatives `timeDerivTestFn` and the quantitative `SchwartzMap.seminorm ℂ k l` bound
`seminorm_trans_timeDeriv_gevreyBump4D_le` on translated time-derivatives.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators

noncomputable section

/-- Directional derivative along the Euclidean time unit vector `e₀ = ![1, 0, 0, 0]` on `TestFn4D`. -/
def timeDeriv1TestFn (f : TestFn4D) : TestFn4D :=
  LineDeriv.lineDerivOp (euclidTimeVec 1) f

/-- Iterated `a`-th Euclidean time derivative `∂₀^a f` on `TestFn4D`. -/
def timeDerivTestFn : ℕ → TestFn4D → TestFn4D
  | 0, f => f
  | a + 1, f => timeDeriv1TestFn (timeDerivTestFn a f)

lemma timeDeriv1TestFn_apply (f : TestFn4D) (x : Momentum) :
    timeDeriv1TestFn f x = fderiv ℝ (⇑f) x (euclidTimeVec 1) := by
  unfold timeDeriv1TestFn; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]

lemma timeDeriv1TestFn_euclidTrans (a : Momentum) (f : TestFn4D) :
    timeDeriv1TestFn (euclidTransTestFn a f) = euclidTransTestFn a (timeDeriv1TestFn f) := by
  ext x
  rw [timeDeriv1TestFn_apply, euclidTransTestFn_apply, timeDeriv1TestFn_apply]
  have hfun : (⇑(euclidTransTestFn a f) : Momentum → ℂ) = fun y => f (y - a) :=
    funext fun y => euclidTransTestFn_apply a f y
  rw [hfun, fderiv_comp_sub]

lemma timeDerivTestFn_euclidTrans (n : ℕ) (a : Momentum) (f : TestFn4D) :
    timeDerivTestFn n (euclidTransTestFn a f) = euclidTransTestFn a (timeDerivTestFn n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [timeDerivTestFn, ih, timeDeriv1TestFn_euclidTrans]

lemma timeDeriv1TestFn_add (f g : TestFn4D) :
    timeDeriv1TestFn (f + g) = timeDeriv1TestFn f + timeDeriv1TestFn g := by
  ext x; simp [timeDeriv1TestFn, LineDeriv.lineDerivOp]

lemma timeDeriv1TestFn_smul (c : ℂ) (f : TestFn4D) :
    timeDeriv1TestFn (c • f) = c • timeDeriv1TestFn f := by
  ext x
  rw [timeDeriv1TestFn_apply, smul_apply, timeDeriv1TestFn_apply, smul_eq_mul]
  have hf := ((f.smooth ⊤).differentiable (by simp) x).hasFDerivAt
  have hsm : HasFDerivAt (fun y : Momentum => c * f y) (c • fderiv ℝ (⇑f) x) x := hf.const_smul c
  have hfun : (⇑(c • f) : Momentum → ℂ) = fun y => c * f y := rfl
  rw [hfun, hsm.fderiv]; rfl

lemma timeDerivTestFn_add (n : ℕ) (f g : TestFn4D) :
    timeDerivTestFn n (f + g) = timeDerivTestFn n f + timeDerivTestFn n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [timeDerivTestFn, ih, timeDeriv1TestFn_add]

lemma timeDerivTestFn_smul (n : ℕ) (c : ℂ) (f : TestFn4D) :
    timeDerivTestFn n (c • f) = c • timeDerivTestFn n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [timeDerivTestFn, ih, timeDeriv1TestFn_smul]

lemma timeDeriv1TestFn_eq_zero_of_nonpos {f : TestFn4D} (hf : ∀ x : Momentum, x 0 ≤ 0 → f x = 0)
    (x : Momentum) (hx : x 0 ≤ 0) : timeDeriv1TestFn f x = 0 := by
  rw [timeDeriv1TestFn_apply]
  have hzero_lt (y : Momentum) (hy : y 0 < 0) : fderiv ℝ (⇑f) y (euclidTimeVec 1) = 0 := by
    have hev : (⇑f : Momentum → ℂ) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hy)
        fun z hz => hf z (le_of_lt hz)
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  by_cases hlt : x 0 < 0
  · exact hzero_lt x hlt
  · have hx0 : x 0 = 0 := le_antisymm hx (not_lt.mp hlt)
    let seq : ℕ → Momentum := fun k => x - euclidTimeVec (1 / ((k : ℝ) + 1))
    have hseq_lt (k : ℕ) : seq k 0 < 0 := by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      change x 0 - euclidTimeVec (1 / ((k : ℝ) + 1)) 0 < 0
      rw [hx0]; simp only [euclidTimeVec, Matrix.cons_val_zero]; linarith
    have hseq_tend : Tendsto seq atTop (𝓝 x) := by
      have hvec : Tendsto (fun k : ℕ => euclidTimeVec (1 / ((k : ℝ) + 1))) atTop (𝓝 (0 : Momentum)) := by
        rw [tendsto_pi_nhds]; intro μ; fin_cases μ
        · exact tendsto_one_div_add_atTop_nhds_zero_nat
        all_goals exact tendsto_const_nhds
      simpa only [seq, sub_zero] using tendsto_const_nhds.sub hvec
    have hcont : Continuous (fun y : Momentum => fderiv ℝ (⇑f) y (euclidTimeVec 1)) :=
      ((f.smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const
    exact tendsto_nhds_unique ((hcont.tendsto x).comp hseq_tend)
      (tendsto_const_nhds.congr fun k => (hzero_lt (seq k) (hseq_lt k)).symm)

lemma timeDerivTestFn_eq_zero_of_nonpos (n : ℕ) {f : TestFn4D}
    (hf : ∀ x : Momentum, x 0 ≤ 0 → f x = 0) :
    ∀ x : Momentum, x 0 ≤ 0 → timeDerivTestFn n f x = 0 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact fun x hx => timeDeriv1TestFn_eq_zero_of_nonpos ih x hx

/-- Product of four 1D real functions lifted to `Momentum → ℂ`. -/
def prod4D (g : Fin 4 → ℝ → ℝ) (x : Momentum) : ℂ :=
  ∏ μ : Fin 4, (g μ (x μ) : ℂ)

private lemma contDiff_coord_lift {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (μ : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Momentum => (f (y μ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (hf.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff)

private lemma contDiff_prod4D {g : Fin 4 → ℝ → ℝ} (hg : ∀ μ, ContDiff ℝ (⊤ : ℕ∞) (g μ)) :
    ContDiff ℝ (⊤ : ℕ∞) (prod4D g) := by
  have hfn : prod4D g = fun y => ((g 0 (y 0) : ℂ) * (g 1 (y 1) : ℂ)) * ((g 2 (y 2) : ℂ) * (g 3 (y 3) : ℂ)) :=
    funext fun y => by simp [prod4D, Fin.prod_univ_four]; ring
  rw [hfn]
  exact ((contDiff_coord_lift (hg 0) 0).mul (contDiff_coord_lift (hg 1) 1)).mul
    ((contDiff_coord_lift (hg 2) 2).mul (contDiff_coord_lift (hg 3) 3))

private lemma fderiv_prod4D_e0 {g : Fin 4 → ℝ → ℝ} (hg : ∀ μ, ContDiff ℝ (⊤ : ℕ∞) (g μ))
    (x : Momentum) :
    fderiv ℝ (prod4D g) x (euclidTimeVec 1) = prod4D (Function.update g 0 (deriv (g 0))) x := by
  have h1 : HasDerivAt (fun s : ℝ => prod4D g (x + s • euclidTimeVec 1))
      (fderiv ℝ (prod4D g) x (euclidTimeVec 1)) 0 := by
    have hf : HasFDerivAt (prod4D g) (fderiv ℝ (prod4D g) x) (x + (0 : ℝ) • euclidTimeVec 1) := by
      simpa using ((contDiff_prod4D hg).differentiable (by simp) x).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => x + s • euclidTimeVec 1) (euclidTimeVec 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (euclidTimeVec 1)).const_add x
    exact hf.comp_hasDerivAt 0 hline
  have h2 : HasDerivAt (fun s : ℝ => prod4D g (x + s • euclidTimeVec 1))
      (prod4D (Function.update g 0 (deriv (g 0))) x) 0 := by
    have hfn : (fun s : ℝ => prod4D g (x + s • euclidTimeVec 1)) =
        fun s => (g 0 (x 0 + s) : ℂ) * ((g 1 (x 1) : ℂ) * ((g 2 (x 2) : ℂ) * (g 3 (x 3) : ℂ))) := by
      ext s; simp only [prod4D, Fin.prod_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        euclidTimeVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
        add_zero]; ring
    rw [hfn]
    have hd : HasDerivAt (fun s : ℝ => g 0 (x 0 + s)) (deriv (g 0) (x 0)) 0 := by
      have h0 : HasDerivAt (g 0) (deriv (g 0) (x 0 + 0)) (x 0 + 0) :=
        ((hg 0).differentiable (by simp) (x 0 + 0)).hasDerivAt
      have hadd : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      have hc := h0.comp (x := (0 : ℝ)) hadd
      rw [add_zero, mul_one] at hc
      exact hc
    have h0C : HasDerivAt (fun s : ℝ => (g 0 (x 0 + s) : ℂ)) ((deriv (g 0) (x 0) : ℝ) : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have heq : ((deriv (g 0) (x 0) : ℝ) : ℂ) * ((g 1 (x 1) : ℂ) * ((g 2 (x 2) : ℂ) * (g 3 (x 3) : ℂ))) =
        prod4D (Function.update g 0 (deriv (g 0))) x := by
      rw [prod4D, Fin.prod_univ_four]
      have h0 : Function.update g 0 (deriv (g 0)) 0 = deriv (g 0) := Function.update_self 0 _ g
      have h1' : Function.update g 0 (deriv (g 0)) 1 = g 1 := Function.update_of_ne (by decide) _ g
      have h2' : Function.update g 0 (deriv (g 0)) 2 = g 2 := Function.update_of_ne (by decide) _ g
      have h3' : Function.update g 0 (deriv (g 0)) 3 = g 3 := Function.update_of_ne (by decide) _ g
      rw [h0, h1', h2', h3']; ring
    rw [← heq]; exact h0C.mul_const _
  exact h1.unique h2

private lemma norm_iteratedFDeriv_coord_le (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (μ : Fin 4) (m : ℕ) (x : Momentum) :
    ‖iteratedFDeriv ℝ m (fun y : Momentum => (f (y μ) : ℂ)) x‖ ≤ |iteratedDeriv m f (x μ)| := by
  let P : Momentum →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ
  have hP_op : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y μ
  have hcomp : (fun y : Momentum => (f (y μ) : ℂ)) = (Complex.ofRealCLM ∘ f) ∘ P := rfl
  rw [hcomp, P.iteratedFDeriv_comp_right ((Complex.ofRealCLM.contDiff.comp hf).of_le (by exact_mod_cast le_top)) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod_le : (∏ _i : Fin m, ‖P‖) ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hP_op
  calc ‖iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ f) (P x)‖ * ∏ _i : Fin m, ‖P‖
      ≤ ‖iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ f) (P x)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = ‖iteratedDeriv m (fun t : ℝ => (f t : ℂ)) (x μ)‖ := by rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]; rfl
    _ = |iteratedDeriv m f (x μ)| := by
        have heq : ∀ t : ℝ, iteratedDeriv m (fun s : ℝ => (f s : ℂ)) t = ((iteratedDeriv m f t : ℝ) : ℂ) := by
          clear hP_op hcomp hprod_le x
          induction m with
          | zero => intro t; simp
          | succ m ih =>
            intro t
            rw [iteratedDeriv_succ, iteratedDeriv_succ]
            have hfun : iteratedDeriv m (fun s : ℝ => (f s : ℂ)) = fun s => ((iteratedDeriv m f s : ℝ) : ℂ) :=
              funext ih
            rw [hfun]
            have hd := ((contDiff_iteratedDeriv_top hf m).differentiable (by simp) t).hasDerivAt
            exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
        rw [heq (x μ), Complex.norm_real, Real.norm_eq_abs]

/-- 4D Gevrey-2 unit-integral product bump `gevreyBump4D ε hε : TestFn4D`,
supported in `[-ε/2, ε/2]⁴`. -/
def gevreyBump4D (ε : ℝ) (hε : 0 < ε) : TestFn4D where
  toFun := prod4D (fun _ => gevreyScaled1D ε)
  smooth' := contDiff_prod4D fun _ => gevreyScaled1D_contDiff
  decay' K N := by
    have hcomp : HasCompactSupport (prod4D (fun _ => gevreyScaled1D ε)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := -(ε / 2)) (b := ε / 2)) fun x hx μ _ => ?_
      by_contra hnot
      refine hx ?_
      change ∏ ν : Fin 4, (gevreyScaled1D ε (x ν) : ℂ) = 0
      refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
      have hge : ε / 2 ≤ |x μ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h | h
        · exact le_trans (by linarith) (neg_le_abs (x μ))
        · exact le_trans h.le (le_abs_self (x μ))
      simp [gevreyScaled1D_eq_zero_of_abs_ge hε hge]
    have hcont : Continuous (fun x : Momentum =>
        ‖x‖ ^ K * ‖iteratedFDeriv ℝ N (prod4D (fun _ => gevreyScaled1D ε)) x‖) :=
      (continuous_norm.pow K).mul
        (((contDiff_prod4D fun _ => gevreyScaled1D_contDiff).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm)
    obtain ⟨C, hC⟩ := hcomp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (prod4D (fun _ => gevreyScaled1D ε))
    · have h1 := hC x hx
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) K) (norm_nonneg _))] at h1
      exact h1.trans (le_max_left _ _)
    · have hev : prod4D (fun _ => gevreyScaled1D ε) =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy => by
          by_contra hne; exact hy (subset_closure hne)
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact le_max_right _ _

lemma gevreyBump4D_apply {ε : ℝ} (hε : 0 < ε) (x : Momentum) :
    gevreyBump4D ε hε x = ∏ μ : Fin 4, (gevreyScaled1D ε (x μ) : ℂ) := rfl

lemma gevreyBump4D_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {x : Momentum} (hx : ε / 2 ≤ ‖x‖) :
    gevreyBump4D ε hε x = 0 := by
  have hex : ∃ μ : Fin 4, ε / 2 ≤ |x μ| := by
    by_contra hall; push Not at hall
    have hlt : ‖x‖ < ε / 2 := (pi_norm_lt_iff (half_pos hε)).mpr fun μ => by simpa [Real.norm_eq_abs] using hall μ
    linarith
  rcases hex with ⟨μ, hμ⟩
  rw [gevreyBump4D_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ μ) (by simp [gevreyScaled1D_eq_zero_of_abs_ge hε hμ])

lemma gevreyBump4D_integral {ε : ℝ} (hε : 0 < ε) : ∫ x : Momentum, gevreyBump4D ε hε x = 1 := by
  change ∫ x : Fin 4 → ℝ, (∏ μ : Fin 4, (gevreyScaled1D ε (x μ) : ℂ)) ∂(Measure.pi fun _ => volume) = 1
  rw [integral_fintype_prod_eq_prod fun (_ : Fin 4) (t : ℝ) => (gevreyScaled1D ε t : ℂ)]
  refine Finset.prod_eq_one fun _ _ => ?_
  have hint : Integrable (gevreyScaled1D ε) volume := by
    have hcomp : HasCompactSupport (gevreyScaled1D ε) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(ε / 2)) (b := ε / 2)) fun t ht => by
        by_contra hnot; refine ht (gevreyScaled1D_eq_zero_of_abs_ge hε ?_)
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h | h
        · exact le_trans (by linarith) (neg_le_abs t)
        · exact le_trans h.le (le_abs_self t)
    exact gevreyScaled1D_contDiff.continuous.integrable_of_hasCompactSupport hcomp
  change ∫ t : ℝ, Complex.ofRealCLM (gevreyScaled1D ε t) = 1
  rw [Complex.ofRealCLM.integral_comp_comm hint, gevreyScaled1D_integral hε]; simp

lemma thetaTestFn_gevreyBump4D {ε : ℝ} (hε : 0 < ε) :
    thetaTestFn (gevreyBump4D ε hε) = gevreyBump4D ε hε := by
  ext x
  rw [thetaTestFn_apply, gevreyBump4D_apply, gevreyBump4D_apply, Fin.prod_univ_four, Fin.prod_univ_four]
  simp [timeReflect4D, gevreyScaled1D_even]

/-- Positive-time 4D Gevrey-2 bump supported in `(0, ε) × (-ε/2, ε/2)³`. -/
def gevreyPosBump4D (ε : ℝ) (hε : 0 < ε) : PosTestFn4D :=
  ⟨euclidTransTestFn (euclidTimeVec (ε / 2)) (gevreyBump4D ε hε), fun x hx => by
    rw [euclidTransTestFn_apply]
    refine gevreyBump4D_eq_zero_of_norm_ge hε ?_
    have h0 : ε / 2 ≤ |(x - euclidTimeVec (ε / 2)) 0| := by
      simp only [Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero]
      rw [abs_of_nonpos (by linarith)]; linarith
    exact h0.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - euclidTimeVec (ε / 2)) 0)⟩

lemma timeDerivTestFn_gevreyBump4D_apply {ε : ℝ} (hε : 0 < ε) (a : ℕ) (x : Momentum) :
    timeDerivTestFn a (gevreyBump4D ε hε) x =
      prod4D (Function.update (fun _ : Fin 4 => gevreyScaled1D ε) 0 (iteratedDeriv a (gevreyScaled1D ε))) x := by
  induction a generalizing x with
  | zero =>
    change prod4D (fun _ => gevreyScaled1D ε) x = _
    congr 1; funext μ; by_cases h0 : μ = 0 <;> simp [h0]
  | succ a ih =>
    rw [timeDerivTestFn, timeDeriv1TestFn_apply]
    have hfun : (⇑(timeDerivTestFn a (gevreyBump4D ε hε)) : Momentum → ℂ) =
        prod4D (Function.update (fun _ : Fin 4 => gevreyScaled1D ε) 0 (iteratedDeriv a (gevreyScaled1D ε))) :=
      funext ih
    rw [hfun, fderiv_prod4D_e0]
    · congr 1; funext μ
      by_cases h0 : μ = 0
      · subst h0; simp [iteratedDeriv_succ]
      · simp [h0]
    · intro μ; by_cases h0 : μ = 0
      · subst h0; simpa using contDiff_iteratedDeriv_top gevreyScaled1D_contDiff a
      · simpa [h0] using gevreyScaled1D_contDiff

/-- **Quantitative Gevrey-2 Schwartz Seminorm Bound for Translated Time-Derivatives:**
for ALL `k l a : ℕ`, `ε ∈ (0, 1]`, and `p : Momentum`, bounds
`SchwartzMap.seminorm ℂ k l (euclidTransTestFn p (timeDerivTestFn a (gevreyBump4D ε hε)))`. -/
theorem seminorm_trans_timeDeriv_gevreyBump4D_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k l a : ℕ) (p : Momentum) :
    SchwartzMap.seminorm ℂ k l (euclidTransTestFn p (timeDerivTestFn a (gevreyBump4D ε hε))) ≤
      (8 : ℝ) ^ l * (max 1 gevreyNormConst) ^ 4 * (1 + ‖p‖) ^ k *
        ε⁻¹ ^ (4 + 4 * l + a) * (32 : ℝ) ^ (a + 4 * l) *
        (((a + l).factorial : ℝ) ^ 2 * ((l.factorial : ℝ) ^ 2) ^ 3) := by
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  set Cg : ℝ := max 1 gevreyNormConst
  have hCg1 : 1 ≤ Cg := le_max_left _ _
  have hCg_ge : gevreyNormConst ≤ Cg := le_max_right _ _
  refine SchwartzMap.seminorm_le_bound ℂ k l _ (by positivity) fun x => ?_
  have htr : iteratedFDeriv ℝ l (⇑(euclidTransTestFn p (timeDerivTestFn a (gevreyBump4D ε hε)))) x =
      iteratedFDeriv ℝ l (⇑(timeDerivTestFn a (gevreyBump4D ε hε))) (x - p) := by
    have hfun : (⇑(euclidTransTestFn p (timeDerivTestFn a (gevreyBump4D ε hε))) : Momentum → ℂ) =
        fun y => timeDerivTestFn a (gevreyBump4D ε hε) (y - p) :=
      funext fun y => euclidTransTestFn_apply p _ y
    rw [hfun, iteratedFDeriv_comp_sub]
  rw [htr]
  by_cases hfar : ε / 2 < ‖x - p‖
  · have hopen : IsOpen {y : Momentum | ε / 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : (⇑(timeDerivTestFn a (gevreyBump4D ε hε)) : Momentum → ℂ) =ᶠ[𝓝 (x - p)] fun _ => 0 := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hfar) fun y hy => ?_
      change timeDerivTestFn a (gevreyBump4D ε hε) y = 0
      rw [timeDerivTestFn_gevreyBump4D_apply hε a y]
      have hex : ∃ μ : Fin 4, ε / 2 < |y μ| := by
        by_contra hall; push Not at hall
        have hle : ‖y‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun μ => by
          simpa [Real.norm_eq_abs] using hall μ
        have hy' : ε / 2 < ‖y‖ := hy
        linarith
      rcases hex with ⟨μ, hμ⟩
      refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
      have h0 : gevreyScaled1D ε =ᶠ[𝓝 (y μ)] (0 : ℝ → ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hμ) fun t ht =>
          gevreyScaled1D_eq_zero_of_abs_ge hε ht.le
      by_cases hμ0 : μ = 0
      · subst hμ0; simp [h0.iteratedDeriv_eq]
      · simp [hμ0, gevreyScaled1D_eq_zero_of_abs_ge hε hμ.le]
    rw [(hev.iteratedFDeriv ℝ l).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  · push Not at hfar
    have hx_le : ‖x‖ ≤ 1 + ‖p‖ := by
      have htri : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by simpa using norm_add_le (x - p) p
      linarith
    have hxk : ‖x‖ ^ k ≤ (1 + ‖p‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx_le k
    let g : Fin 4 → ℝ → ℝ :=
      Function.update (fun _ : Fin 4 => gevreyScaled1D ε) 0 (iteratedDeriv a (gevreyScaled1D ε))
    have hg_cd : ∀ μ, ContDiff ℝ (⊤ : ℕ∞) (g μ) := fun μ => by
      by_cases h0 : μ = 0
      · subst h0; simpa [g] using contDiff_iteratedDeriv_top gevreyScaled1D_contDiff a
      · simpa [g, h0] using gevreyScaled1D_contDiff
    have hfun : (⇑(timeDerivTestFn a (gevreyBump4D ε hε)) : Momentum → ℂ) = prod4D g :=
      funext (timeDerivTestFn_gevreyBump4D_apply hε a)
    rw [hfun]
    let B0 : ℕ → ℝ := fun m => Cg * ε⁻¹ ^ (a + m + 1) * (32 : ℝ) ^ (a + m) * (((a + m).factorial : ℝ) ^ 2)
    let B1 : ℕ → ℝ := fun m => Cg * ε⁻¹ ^ (m + 1) * (32 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2)
    have hB0_m : Monotone B0 := fun i j hij => by
      dsimp only [B0]
      have h1 : ε⁻¹ ^ (a + i + 1) ≤ ε⁻¹ ^ (a + j + 1) := pow_le_pow_right₀ hεinv1 (by omega)
      have h2 : (32 : ℝ) ^ (a + i) ≤ (32 : ℝ) ^ (a + j) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (((a + i).factorial : ℝ) ^ 2) ≤ (((a + j).factorial : ℝ) ^ 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le (by omega)) 2
      gcongr
    have hB1_m : Monotone B1 := fun i j hij => by
      dsimp only [B1]
      have h1 : ε⁻¹ ^ (i + 1) ≤ ε⁻¹ ^ (j + 1) := pow_le_pow_right₀ hεinv1 (by omega)
      have h2 : (32 : ℝ) ^ i ≤ (32 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
      have h3 : ((i.factorial : ℝ) ^ 2) ≤ ((j.factorial : ℝ) ^ 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le hij) 2
      gcongr
    have hbd0 (m : ℕ) (t : ℝ) : |iteratedDeriv m (g 0) t| ≤ B0 m := by
      have heq : iteratedDeriv m (g 0) t = iteratedDeriv (m + a) (gevreyScaled1D ε) t := by
        simpa [g] using congr_fun (iteratedDeriv_comp_iteratedDeriv (gevreyScaled1D ε) m a) t
      rw [heq, add_comm m a]
      exact (abs_iteratedDeriv_gevreyScaled1D_le hε (a + m) t).trans (by dsimp only [B0]; gcongr)
    have hbd1 (μ : Fin 4) (hμ : μ ≠ 0) (m : ℕ) (t : ℝ) : |iteratedDeriv m (g μ) t| ≤ B1 m := by
      simp only [g, Function.update_of_ne hμ]
      exact (abs_iteratedDeriv_gevreyScaled1D_le hε m t).trans (by dsimp only [B1]; gcongr)
    have hmul2 {f₁ f₂ : Momentum → ℂ} (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
        {U₁ U₂ : ℕ → ℝ} (hU₁ : ∀ m, ‖iteratedFDeriv ℝ m f₁ (x - p)‖ ≤ U₁ m)
        (hU₂ : ∀ m, ‖iteratedFDeriv ℝ m f₂ (x - p)‖ ≤ U₂ m) (hU₁_nn : ∀ m, 0 ≤ U₁ m)
        (hU₁_m : Monotone U₁) (hU₂_m : Monotone U₂) (n : ℕ) :
        ‖iteratedFDeriv ℝ n (fun y => f₁ y * f₂ y) (x - p)‖ ≤ (2 : ℝ) ^ n * U₁ n * U₂ n := by
      refine (norm_iteratedFDeriv_mul_le hf₁ hf₂ (x - p) (by exact_mod_cast le_top)).trans ?_
      calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ (x - p)‖ * ‖iteratedFDeriv ℝ (n - i) f₂ (x - p)‖
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U₁ n * U₂ n :=
            Finset.sum_le_sum fun i hi => by
              have hil : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact mul_le_mul (mul_le_mul_of_nonneg_left ((hU₁ i).trans (hU₁_m hil)) (Nat.cast_nonneg _))
                ((hU₂ (n - i)).trans (hU₂_m (Nat.sub_le n i))) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hU₁_nn n))
        _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (U₁ n * U₂ n) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (2 : ℝ) ^ n * U₁ n * U₂ n := by rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    have h01 (n : ℕ) :
        ‖iteratedFDeriv ℝ n (fun y : Momentum => (g 0 (y 0) : ℂ) * (g 1 (y 1) : ℂ)) (x - p)‖ ≤
          (2 : ℝ) ^ n * B0 n * B1 n :=
      hmul2 (contDiff_coord_lift (hg_cd 0) 0) (contDiff_coord_lift (hg_cd 1) 1)
        (fun m => (norm_iteratedFDeriv_coord_le (g 0) (hg_cd 0) 0 m (x - p)).trans (hbd0 m _))
        (fun m => (norm_iteratedFDeriv_coord_le (g 1) (hg_cd 1) 1 m (x - p)).trans (hbd1 1 (by decide) m _))
        (fun _ => by dsimp [B0]; positivity) hB0_m hB1_m n
    have h23 (n : ℕ) :
        ‖iteratedFDeriv ℝ n (fun y : Momentum => (g 2 (y 2) : ℂ) * (g 3 (y 3) : ℂ)) (x - p)‖ ≤
          (2 : ℝ) ^ n * B1 n * B1 n :=
      hmul2 (contDiff_coord_lift (hg_cd 2) 2) (contDiff_coord_lift (hg_cd 3) 3)
        (fun m => (norm_iteratedFDeriv_coord_le (g 2) (hg_cd 2) 2 m (x - p)).trans (hbd1 2 (by decide) m _))
        (fun m => (norm_iteratedFDeriv_coord_le (g 3) (hg_cd 3) 3 m (x - p)).trans (hbd1 3 (by decide) m _))
        (fun _ => by dsimp [B1]; positivity) hB1_m hB1_m n
    have h01_m : Monotone (fun n => (2 : ℝ) ^ n * B0 n * B1 n) := fun i j hij => by
      have h2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
      have h0 := hB0_m hij; have h1 := hB1_m hij
      have h0nn : 0 ≤ B0 i := by dsimp [B0]; positivity
      have h1nn : 0 ≤ B1 i := by dsimp [B1]; positivity
      have h0nn' : 0 ≤ B0 j := by dsimp [B0]; positivity
      exact mul_le_mul (mul_le_mul h2 h0 h0nn (by positivity)) h1 h1nn (mul_nonneg (by positivity) h0nn')
    have h23_m : Monotone (fun n => (2 : ℝ) ^ n * B1 n * B1 n) := fun i j hij => by
      have h2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
      have h1 := hB1_m hij
      have h1nn : 0 ≤ B1 i := by dsimp [B1]; positivity
      have h1nn' : 0 ≤ B1 j := by dsimp [B1]; positivity
      exact mul_le_mul (mul_le_mul h2 h1 h1nn (by positivity)) h1 h1nn (mul_nonneg (by positivity) h1nn')
    have hprod_eq : prod4D g = fun y => ((g 0 (y 0) : ℂ) * (g 1 (y 1) : ℂ)) * ((g 2 (y 2) : ℂ) * (g 3 (y 3) : ℂ)) :=
      funext fun y => by simp [prod4D, Fin.prod_univ_four]; ring
    have hall : ‖iteratedFDeriv ℝ l (prod4D g) (x - p)‖ ≤
        (8 : ℝ) ^ l * Cg ^ 4 * ε⁻¹ ^ (4 + 4 * l + a) * (32 : ℝ) ^ (a + 4 * l) *
          (((a + l).factorial : ℝ) ^ 2 * ((l.factorial : ℝ) ^ 2) ^ 3) := by
      rw [hprod_eq]
      refine (hmul2 ((contDiff_coord_lift (hg_cd 0) 0).mul (contDiff_coord_lift (hg_cd 1) 1))
        ((contDiff_coord_lift (hg_cd 2) 2).mul (contDiff_coord_lift (hg_cd 3) 3)) h01 h23
        (fun _ => by dsimp [B0, B1]; positivity) h01_m h23_m l).trans_eq ?_
      dsimp only [B0, B1]
      have h8 : (2 : ℝ) ^ l * (2 : ℝ) ^ l * (2 : ℝ) ^ l = (8 : ℝ) ^ l := by
        rw [← mul_pow, ← mul_pow]; norm_num
      have he1 : ε⁻¹ ^ (a + l + 1) * ε⁻¹ ^ (l + 1) * ε⁻¹ ^ (l + 1) * ε⁻¹ ^ (l + 1) = ε⁻¹ ^ (4 + 4 * l + a) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have h32 : (32 : ℝ) ^ (a + l) * (32 : ℝ) ^ l * (32 : ℝ) ^ l * (32 : ℝ) ^ l = (32 : ℝ) ^ (a + 4 * l) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      calc (2 : ℝ) ^ l * ((2 : ℝ) ^ l * (Cg * ε⁻¹ ^ (a + l + 1) * 32 ^ (a + l) * (a + l).factorial ^ 2) *
              (Cg * ε⁻¹ ^ (l + 1) * 32 ^ l * l.factorial ^ 2)) *
            ((2 : ℝ) ^ l * (Cg * ε⁻¹ ^ (l + 1) * 32 ^ l * l.factorial ^ 2) *
              (Cg * ε⁻¹ ^ (l + 1) * 32 ^ l * l.factorial ^ 2))
          = ((2 : ℝ) ^ l * (2 : ℝ) ^ l * (2 : ℝ) ^ l) * Cg ^ 4 *
              (ε⁻¹ ^ (a + l + 1) * ε⁻¹ ^ (l + 1) * ε⁻¹ ^ (l + 1) * ε⁻¹ ^ (l + 1)) *
              ((32 : ℝ) ^ (a + l) * (32 : ℝ) ^ l * (32 : ℝ) ^ l * (32 : ℝ) ^ l) *
              (((a + l).factorial : ℝ) ^ 2 * ((l.factorial : ℝ) ^ 2) ^ 3) := by ring
        _ = _ := by rw [h8, he1, h32]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (prod4D g) (x - p)‖
        ≤ (1 + ‖p‖) ^ k * ((8 : ℝ) ^ l * Cg ^ 4 * ε⁻¹ ^ (4 + 4 * l + a) * (32 : ℝ) ^ (a + 4 * l) *
            (((a + l).factorial : ℝ) ^ 2 * ((l.factorial : ℝ) ^ 2) ^ 3)) :=
          mul_le_mul hxk hall (norm_nonneg _) (by positivity)
      _ = _ := by ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
