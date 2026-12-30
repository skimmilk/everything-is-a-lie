/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionShell

/-!
# Smoothness and Uniform Derivative Bounds of the Deconvolution Shell Kernel

Proves smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) and exact differentiation under the integral sign for
`regMultiplier k ε hε`, deduces uniform derivative bounds on `(regMultiplier k (shellEps k r))⁻¹`
and `shellWeight k r`, and establishes the exact finite polynomial–exponential expansion,
entire `z`-holomorphy, support control, and uniform `r`-independent derivative bound for
`lcDiagDeriv d (shellKernel k r z) u`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Differentiation Under Compactly Supported Exponential Integrals -/

private lemma continuous_regShiftLC {k : ℕ} (ε : ℝ) (ι : LCIdx k) :
    Continuous (fun x : Fin (k + 1) → ℝ × ℝ => regShiftLC ε x ι) := by
  rcases ι with ⟨j, b⟩
  cases b <;> unfold regShiftLC tubeToLC <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma integrable_weight_exp {k : ℕ} {ε : ℝ} {W : (Fin (k + 1) → ℝ × ℝ) → ℂ}
    (hWc : Continuous W) (hWs : HasCompactSupport W) (u : LCIdx k → ℝ) :
    Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
      W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))) volume := by
  have hcont : Continuous (fun x : Fin (k + 1) → ℝ × ℝ =>
      W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))) :=
    hWc.mul (Complex.continuous_exp.comp
      (continuous_finsetSum Finset.univ fun ι _ => (continuous_regShiftLC ε ι).mul continuous_const).neg)
  exact hcont.integrable_of_hasCompactSupport (hWs.mul_right)

def coordCLM {k : ℕ} (ι : LCIdx k) : ℂ →L[ℝ] ((LCIdx k → ℝ) →L[ℝ] ℂ) :=
  ((ContinuousLinearMap.compL ℝ (LCIdx k → ℝ) ℝ ℂ).flip
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LCIdx k => ℝ) ι)).comp
    (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ))

lemma coordCLM_apply {k : ℕ} (ι : LCIdx k) (c : ℂ) (v : LCIdx k → ℝ) :
    coordCLM ι c v = (v ι : ℂ) * c := by
  simp [coordCLM, Complex.real_smul]

/-- Exact Fréchet derivative under the integral sign for compactly supported exponential integrals. -/
lemma hasFDerivAt_integral_exp_compact {k : ℕ} (ε : ℝ) {W : (Fin (k + 1) → ℝ × ℝ) → ℂ}
    (hWc : Continuous W) (hWs : HasCompactSupport W) (u₀ : LCIdx k → ℝ) :
    HasFDerivAt
      (fun u : LCIdx k → ℝ =>
        ∫ x : Fin (k + 1) → ℝ × ℝ, W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)))
      (∑ ι : LCIdx k,
        coordCLM ι (∫ x : Fin (k + 1) → ℝ × ℝ,
          (W x * (-regShiftLC ε x ι)) * Complex.exp (-∑ κ : LCIdx k, regShiftLC ε x κ * (u₀ κ : ℂ))))
      u₀ := by
  let F : (LCIdx k → ℝ) → (Fin (k + 1) → ℝ × ℝ) → ℂ := fun u x =>
    W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))
  let F' : (LCIdx k → ℝ) → (Fin (k + 1) → ℝ × ℝ) → ((LCIdx k → ℝ) →L[ℝ] ℂ) := fun u x =>
    ∑ ι : LCIdx k,
      coordCLM ι ((W x * (-regShiftLC ε x ι)) * Complex.exp (-∑ κ : LCIdx k, regShiftLC ε x κ * (u κ : ℂ)))
  have hdiff (x : Fin (k + 1) → ℝ × ℝ) (u : LCIdx k → ℝ) : HasFDerivAt (fun v => F v x) (F' u x) u := by
    let L : (LCIdx k → ℝ) →L[ℝ] ℂ := -∑ ι : LCIdx k, coordCLM ι (regShiftLC ε x ι)
    have hL (v : LCIdx k → ℝ) : L v = -∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ) := by
      simp only [L, FunLike.coe_neg, FunLike.coe_sum, Pi.neg_apply, Finset.sum_apply, coordCLM_apply, mul_comm]
    have hexp : HasFDerivAt (fun v => Complex.exp (L v))
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L u))).restrictScalars ℝ).comp L) u :=
      ((Complex.hasDerivAt_exp (L u)).hasFDerivAt.restrictScalars ℝ).comp u L.hasFDerivAt
    have hmul := hexp.const_mul (W x)
    have hfeq : (fun v => F v x) = fun v => W x * Complex.exp (L v) := funext fun v => by simp [F, hL]
    rw [hfeq]
    refine hmul.congr_fderiv ?_
    ext v
    change W x * (L v * Complex.exp (L u)) = F' u x v
    simp only [F', FunLike.coe_sum, Finset.sum_apply, coordCLM_apply, hL]
    rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ι _ => by ring
  let K : Set (Fin (k + 1) → ℝ × ℝ) := tsupport W
  have hK : IsCompact K := hWs
  have hA_cont : Continuous (fun p : (Fin (k + 1) → ℝ × ℝ) × (LCIdx k → ℝ) => ‖F' p.2 p.1‖) := by
    refine Continuous.norm ?_
    refine continuous_finsetSum Finset.univ fun ι _ => ?_
    have h1 : Continuous (fun p : (Fin (k + 1) → ℝ × ℝ) × (LCIdx k → ℝ) =>
        (W p.1 * (-regShiftLC ε p.1 ι)) * Complex.exp (-∑ κ : LCIdx k, regShiftLC ε p.1 κ * (p.2 κ : ℂ))) :=
      ((hWc.comp continuous_fst).mul ((continuous_regShiftLC ε ι).comp continuous_fst).neg).mul
        (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun κ _ =>
          ((continuous_regShiftLC ε κ).comp continuous_fst).mul
            (Complex.continuous_ofReal.comp ((continuous_apply κ).comp continuous_snd))).neg)
    exact (coordCLM ι).continuous.comp h1
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall u₀ 1)).exists_bound_of_continuousOn hA_cont.continuousOn
  let bound : (Fin (k + 1) → ℝ × ℝ) → ℝ := K.indicator fun _ => max M 0
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
  have hF'_meas : AEStronglyMeasurable (F' u₀) volume := by
    have hcont : Continuous (F' u₀) :=
      continuous_finsetSum Finset.univ fun ι _ =>
        (coordCLM ι).continuous.comp ((hWc.mul (continuous_regShiftLC ε ι).neg).mul
          (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun κ _ =>
            (continuous_regShiftLC ε κ).mul continuous_const).neg))
    exact hcont.aestronglyMeasurable
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (s := Metric.ball u₀ 1) (hs := Metric.ball_mem_nhds u₀ zero_lt_one)
    (Eventually.of_forall fun u => (integrable_weight_exp hWc hWs u).aestronglyMeasurable)
    (integrable_weight_exp hWc hWs u₀) hF'_meas
    (ae_of_all _ fun x u hu => by
      dsimp only [bound]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have hle := hM (x, u) ⟨hx, Metric.ball_subset_closedBall hu⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
        exact hle.trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx]
        have hW0 : W x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hF'0 : F' u x = 0 := by ext v; simp [F', hW0]
        rw [hF'0, norm_zero])
    hbound_int
    (ae_of_all _ fun x u _ => hdiff x u)
  refine hmain.congr_fderiv ?_
  ext v
  have hint_F' : Integrable (F' u₀) volume :=
    hbound_int.mono' hF'_meas (ae_of_all _ fun x => by
      dsimp only [bound]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have hle := hM (x, u₀) ⟨hx, Metric.mem_closedBall_self zero_le_one⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
        exact hle.trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx]
        have hW0 : W x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hF'0 : F' u₀ x = 0 := by ext w; simp [F', hW0]
        rw [hF'0, norm_zero])
  rw [ContinuousLinearMap.integral_apply hint_F' v]
  simp only [F', FunLike.coe_sum, Finset.sum_apply, coordCLM_apply]
  rw [integral_finsetSum _ fun ι _ =>
    (integrable_weight_exp (W := fun x => W x * (-regShiftLC ε x ι))
      (hWc.mul (continuous_regShiftLC ε ι).neg) hWs.mul_right u₀).const_mul _]
  refine Finset.sum_congr rfl fun ι _ => integral_const_mul _ _

lemma osCoordDeriv_integral_exp_compact {k : ℕ} (ε : ℝ) {W : (Fin (k + 1) → ℝ × ℝ) → ℂ}
    (hWc : Continuous W) (hWs : HasCompactSupport W) (κ : LCIdx k) (u : LCIdx k → ℝ) :
    osCoordDeriv κ
        (fun v : LCIdx k → ℝ =>
          ∫ x : Fin (k + 1) → ℝ × ℝ, W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ))) u =
      ∫ x : Fin (k + 1) → ℝ × ℝ,
        (W x * (-regShiftLC ε x κ)) * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)) := by
  unfold osCoordDeriv
  rw [(hasFDerivAt_integral_exp_compact ε hWc hWs u).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, coordCLM_apply]
  rw [Finset.sum_eq_single κ]
  · simp
  · intro ι _ hι; simp [Pi.single_eq_of_ne hι]
  · intro h; exact absurd (Finset.mem_univ κ) h

lemma contDiff_integral_exp_compact {k : ℕ} (ε : ℝ) :
    ∀ (n : ℕ) {W : (Fin (k + 1) → ℝ × ℝ) → ℂ}, Continuous W → HasCompactSupport W →
      ContDiff ℝ n (fun u : LCIdx k → ℝ =>
        ∫ x : Fin (k + 1) → ℝ × ℝ, W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)))
  | 0, W, hWc, hWs => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun u₀ => (hasFDerivAt_integral_exp_compact ε hWc hWs u₀).continuousAt
  | n + 1, W, hWc, hWs => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun u => (hasFDerivAt_integral_exp_compact ε hWc hWs u).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ (fun u : LCIdx k → ℝ =>
          ∫ x : Fin (k + 1) → ℝ × ℝ, W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))) =
        fun u => ∑ ι : LCIdx k,
          coordCLM ι (∫ x : Fin (k + 1) → ℝ × ℝ,
            (W x * (-regShiftLC ε x ι)) * Complex.exp (-∑ κ : LCIdx k, regShiftLC ε x κ * (u κ : ℂ))) :=
      funext fun u => (hasFDerivAt_integral_exp_compact ε hWc hWs u).fderiv
    rw [hfderiv_eq]
    refine ⟨fun h => absurd h (by simp), ContDiff.sum fun ι _ => ?_⟩
    have hW_i_c : Continuous (fun x => W x * (-regShiftLC ε x ι)) := hWc.mul (continuous_regShiftLC ε ι).neg
    have hW_i_s : HasCompactSupport (fun x => W x * (-regShiftLC ε x ι)) := hWs.mul_right
    exact (coordCLM ι).contDiff.comp (contDiff_integral_exp_compact ε n hW_i_c hW_i_s)

lemma contDiff_infty_integral_exp_compact {k : ℕ} (ε : ℝ) {W : (Fin (k + 1) → ℝ × ℝ) → ℂ}
    (hWc : Continuous W) (hWs : HasCompactSupport W) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : LCIdx k → ℝ =>
      ∫ x : Fin (k + 1) → ℝ × ℝ, W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))) :=
  contDiff_infty.mpr fun n => contDiff_integral_exp_compact ε n hWc hWs

lemma lcMultiDeriv_integral_exp_compact {k : ℕ} (ε : ℝ) {W : (Fin (k + 1) → ℝ × ℝ) → ℂ}
    (hWc : Continuous W) (hWs : HasCompactSupport W) (α : LCIdx k → ℕ) (u : LCIdx k → ℝ) :
    lcMultiDeriv α (fun v : LCIdx k → ℝ =>
        ∫ x : Fin (k + 1) → ℝ × ℝ, W x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ))) u =
      ∫ x : Fin (k + 1) → ℝ × ℝ,
        (W x * ∏ ι : LCIdx k, (-regShiftLC ε x ι) ^ (α ι)) *
          Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)) := by
  have hiter : ∀ (κ : LCIdx k) (n : ℕ) (W' : (Fin (k + 1) → ℝ × ℝ) → ℂ),
      Continuous W' → HasCompactSupport W' → ∀ v : LCIdx k → ℝ,
        osCoordDerivIter κ n (fun w =>
          ∫ x, W' x * Complex.exp (-∑ ι, regShiftLC ε x ι * (w ι : ℂ))) v =
        ∫ x, (W' x * (-regShiftLC ε x κ) ^ n) * Complex.exp (-∑ ι, regShiftLC ε x ι * (v ι : ℂ)) := by
    intro κ n; induction n with
    | zero => intro W' _ _ v; simp [osCoordDerivIter_zero_order]
    | succ n ih =>
      intro W' hW'c hW's v
      rw [osCoordDerivIter_succ]
      have heq : osCoordDerivIter κ n (fun w =>
          ∫ x, W' x * Complex.exp (-∑ ι, regShiftLC ε x ι * (w ι : ℂ))) =
          fun w => ∫ x, (W' x * (-regShiftLC ε x κ) ^ n) * Complex.exp (-∑ ι, regShiftLC ε x ι * (w ι : ℂ)) :=
        funext (ih W' hW'c hW's)
      have hW_n_c : Continuous (fun x => W' x * (-regShiftLC ε x κ) ^ n) :=
        hW'c.mul ((continuous_regShiftLC ε κ).neg.pow n)
      have hW_n_s : HasCompactSupport (fun x => W' x * (-regShiftLC ε x κ) ^ n) := hW's.mul_right
      rw [heq, osCoordDeriv_integral_exp_compact ε hW_n_c hW_n_s]
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [pow_succ]; ring)
  have hlist : ∀ (L : List (LCIdx k)) (_hL : L.Nodup) (W' : (Fin (k + 1) → ℝ × ℝ) → ℂ),
      Continuous W' → HasCompactSupport W' → ∀ v : LCIdx k → ℝ,
        listMultiDeriv L α (fun w =>
          ∫ x, W' x * Complex.exp (-∑ ι, regShiftLC ε x ι * (w ι : ℂ))) v =
        ∫ x, (W' x * ∏ ι ∈ L.toFinset, (-regShiftLC ε x ι) ^ (α ι)) *
          Complex.exp (-∑ ι, regShiftLC ε x ι * (v ι : ℂ)) := by
    intro L hL; induction L with
    | nil => intro W' _ _ v; simp [listMultiDeriv_nil]
    | cons κ tl ih =>
      rcases List.nodup_cons.mp hL with ⟨hκ, htl⟩
      intro W' hW'c hW's v
      rw [listMultiDeriv_cons]
      have heq : listMultiDeriv tl α (fun w =>
          ∫ x, W' x * Complex.exp (-∑ ι, regShiftLC ε x ι * (w ι : ℂ))) =
          fun w => ∫ x, (W' x * ∏ ι ∈ tl.toFinset, (-regShiftLC ε x ι) ^ (α ι)) *
            Complex.exp (-∑ ι, regShiftLC ε x ι * (w ι : ℂ)) := funext (ih htl W' hW'c hW's)
      have hWtl_c : Continuous (fun x => W' x * ∏ ι ∈ tl.toFinset, (-regShiftLC ε x ι) ^ (α ι)) :=
        hW'c.mul (continuous_finsetProd _ fun ι _ => (continuous_regShiftLC ε ι).neg.pow _)
      rw [heq, hiter κ (α κ) _ hWtl_c hW's.mul_right v]
      refine integral_congr_ae (ae_of_all _ fun x => by
        dsimp only; rw [List.toFinset_cons, Finset.prod_insert (by simpa using hκ)]; ring)
  have htoFin : (lcIdxList k).toFinset = Finset.univ := by ext ι; simp [mem_lcIdxList]
  simpa only [lcMultiDeriv, htoFin] using hlist (lcIdxList k) (lcIdxList_nodup k) W hWc hWs u

/-! ### 2. Smoothness and Uniform Derivative Bounds of `regMultiplier` and `shellWeight` -/

private lemma continuous_prod_gevrey (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : Fin (k + 1) → ℝ × ℝ =>
      ∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) :=
  continuous_finsetProd Finset.univ fun i _ =>
    Complex.continuous_ofReal.comp ((gevreyScaledBump ε hε).fn.continuous.comp (continuous_apply i))

private lemma hasCompactSupport_prod_gevrey (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun x : Fin (k + 1) → ℝ × ℝ =>
      ∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ : Fin (k + 1) =>
      (isCompact_Icc (a := -(ε / 2)) (b := ε / 2)).prod (isCompact_Icc (a := -(ε / 2)) (b := ε / 2)))
    fun x hx i _ => ?_
  have hne : (gevreyScaledBump ε hε).fn.toFun (x i) ≠ 0 := fun h0 =>
    hx (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  exact ⟨abs_le.mp (gevreyScaledBump_abs_le_half hε hne).1, abs_le.mp (gevreyScaledBump_abs_le_half hε hne).2⟩

theorem regMultiplier_contDiff (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regMultiplier k ε hε) :=
  contDiff_infty_integral_exp_compact ε (continuous_prod_gevrey k hε) (hasCompactSupport_prod_gevrey k hε)

theorem lcMultiDeriv_regMultiplier_norm_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (α : LCIdx k → ℕ) {u : LCIdx k → ℝ} (hu : ∑ ι : LCIdx k, |u ι| ≤ (4 * ε)⁻¹) :
    ‖lcMultiDeriv α (regMultiplier k ε hε) u‖ ≤ (2 : ℝ) ^ (∑ ι : LCIdx k, α ι) * Real.exp (1 / 4) := by
  have hrew : lcMultiDeriv α (regMultiplier k ε hε) u =
      ∫ x : Fin (k + 1) → ℝ × ℝ,
        ((∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
          ∏ ι : LCIdx k, (-regShiftLC ε x ι) ^ (α ι)) *
          Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)) :=
    lcMultiDeriv_integral_exp_compact ε (continuous_prod_gevrey k hε) (hasCompactSupport_prod_gevrey k hε) α u
  rw [hrew]
  have hprod_int : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i)) = 1 := by
    change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) ∂Measure.pi fun _ => volume) = 1
    rw [integral_fintype_prod_eq_prod fun _ y => (gevreyScaledBump ε hε).fn.toFun y]
    exact Finset.prod_eq_one fun _ _ => gevreyScaledBump_integral hε
  have hdom_int : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
      ((2 : ℝ) ^ (∑ ι : LCIdx k, α ι) * Real.exp (1 / 4)) *
        ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i)) volume :=
    (Integrable.fintype_prod fun _ =>
      (gevreyScaledBump ε hε).fn.continuous.integrable_of_hasCompactSupport (gevreyScaledBump ε hε).fn.hasCompactSupport).const_mul _
  calc ‖∫ x : Fin (k + 1) → ℝ × ℝ,
          ((∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
            ∏ ι : LCIdx k, (-regShiftLC ε x ι) ^ (α ι)) *
            Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))‖
      ≤ ∫ x : Fin (k + 1) → ℝ × ℝ,
          ‖((∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
            ∏ ι : LCIdx k, (-regShiftLC ε x ι) ^ (α ι)) *
            Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ,
          ((2 : ℝ) ^ (∑ ι : LCIdx k, α ι) * Real.exp (1 / 4)) *
            ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_int (ae_of_all _ fun x => ?_)
        by_cases h0 : (∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i)) = 0
        · have h0C : (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) = 0 := by
            have : (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) =
              ((∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) : ℝ) : ℂ) := by push_cast; rfl
            rw [this, h0, Complex.ofReal_zero]
          simp [h0, h0C]
        · have hne (i : Fin (k + 1)) : (gevreyScaledBump ε hε).fn.toFun (x i) ≠ 0 := fun hi =>
            h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
          have hx := fun i => gevreyScaledBump_abs_le_half hε (hne i)
          dsimp only
          rw [norm_mul, norm_mul, norm_prod, norm_prod, Complex.norm_exp]
          have hpn : (∏ i : Fin (k + 1), ‖((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)‖) =
              ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) :=
            Finset.prod_congr rfl fun i _ => by
              rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaledBump_nonneg hε (x i))]
          have hsh_le : (∏ ι : LCIdx k, ‖(-regShiftLC ε x ι) ^ (α ι)‖) ≤ (2 : ℝ) ^ (∑ ι : LCIdx k, α ι) := by
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => ?_
            rw [norm_pow, norm_neg]
            exact pow_le_pow_left₀ (norm_nonneg _) ((regShiftLC_bounds hε hx ι).2.2.2.trans (by linarith)) _
          have hexp_le : Real.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)).re ≤ Real.exp (1 / 4) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Complex.neg_re, Complex.re_sum]
            have h1 : |∑ ι : LCIdx k, (regShiftLC ε x ι * (u ι : ℂ)).re| ≤ 1 / 4 := by
              calc |∑ ι : LCIdx k, (regShiftLC ε x ι * (u ι : ℂ)).re|
                  ≤ ∑ ι : LCIdx k, |(regShiftLC ε x ι * (u ι : ℂ)).re| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ ι : LCIdx k, |(regShiftLC ε x ι).re| * |u ι| :=
                    Finset.sum_congr rfl fun ι _ => by simp [abs_mul]
                _ ≤ ∑ ι : LCIdx k, ε * |u ι| := Finset.sum_le_sum fun ι _ => by
                    have hb := regShiftLC_bounds hε hx ι
                    rw [abs_of_nonneg hb.1]; exact mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _)
                _ = ε * ∑ ι : LCIdx k, |u ι| := (Finset.mul_sum ..).symm
                _ ≤ ε * (4 * ε)⁻¹ := mul_le_mul_of_nonneg_left hu hε.le
                _ = 1 / 4 := by field_simp [hε.ne']
            linarith [(abs_le.mp h1).1]
          rw [hpn]
          have hnn : 0 ≤ ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) :=
            Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg hε (x i)
          calc (∏ i, (gevreyScaledBump ε hε).fn.toFun (x i)) * (∏ ι, ‖(-regShiftLC ε x ι) ^ (α ι)‖) *
                Real.exp (-∑ ι, regShiftLC ε x ι * (u ι : ℂ)).re
              ≤ (∏ i, (gevreyScaledBump ε hε).fn.toFun (x i)) * (2 : ℝ) ^ (∑ ι, α ι) * Real.exp (1 / 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsh_le hnn) hexp_le (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
    _ = ((2 : ℝ) ^ (∑ ι : LCIdx k, α ι) * Real.exp (1 / 4)) *
          ∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) :=
        integral_const_mul _ _
    _ = (2 : ℝ) ^ (∑ ι : LCIdx k, α ι) * Real.exp (1 / 4) := by rw [hprod_int, mul_one]

/-- Smooth compactly supported shell weight `shellCut r u / regMultiplier k (shellEps k r) u`. -/
def shellWeight (k r : ℕ) (u : LCIdx k → ℝ) : ℂ :=
  ((shellCut r u : ℝ) : ℂ) * (regMultiplier k (shellEps k r) (shellEps_pos k r) u)⁻¹

lemma tsupport_shellCut_subset_shellOpen (k r : ℕ) :
    tsupport (shellCut (k := k) r) ⊆ shellOpen k r := by
  let C : Set (LCIdx k → ℝ) := {u | (∀ ι : LCIdx k, -2 ≤ u ι) ∧ (∑ ι : LCIdx k, u ι) ≤ 2 * (2 : ℝ) ^ r}
  have hC_closed : IsClosed C := by
    have heq : C = (⋂ ι : LCIdx k, {u : LCIdx k → ℝ | -2 ≤ u ι}) ∩
        {u : LCIdx k → ℝ | (∑ ι : LCIdx k, u ι) ≤ 2 * (2 : ℝ) ^ r} := by ext u; simp [C]
    rw [heq]
    exact (isClosed_iInter fun ι => isClosed_le continuous_const (continuous_apply ι)).inter
      (isClosed_le (continuous_finsetSum Finset.univ fun ι _ => continuous_apply ι) continuous_const)
  have hsub1 : Function.support (shellCut (k := k) r) ⊆ C := fun u hu => by
    have horth_ne : orthCut u ≠ 0 := left_ne_zero_of_mul hu
    have hsh_ne : dyadicShell1D r (∑ κ : LCIdx k, u κ) ≠ 0 := right_ne_zero_of_mul hu
    refine ⟨fun ι => ?_, ?_⟩
    · by_contra hlt; exact horth_ne (orthCut_eq_zero_of_le (not_le.mp hlt).le)
    · by_contra hgt; exact hsh_ne (dyadicShell1D_eq_zero_of_ge (not_le.mp hgt).le)
  have hsub2 : C ⊆ shellOpen k r := fun u hu => ⟨fun ι => by linarith [hu.1 ι], by
    have hpow : 2 * (2 : ℝ) ^ r < (2 : ℝ) ^ (r + 2) := by
      rw [pow_add]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r]
    linarith [hu.2]⟩
  exact (closure_minimal hsub1 hC_closed).trans hsub2

lemma shellWeight_contDiff (k r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (shellWeight k r) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ shellOpen k r
  · have hΨ_ne : ∀ v ∈ shellOpen k r, regMultiplier k (shellEps k r) (shellEps_pos k r) v ≠ 0 := fun v hv =>
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (regMultiplier_norm_ge_half k (shellEps_pos k r) (sum_abs_le_of_mem_shellOpen hv)))
    have hon : ContDiffOn ℝ (⊤ : ℕ∞) (shellWeight k r) (shellOpen k r) :=
      (Complex.ofRealCLM.contDiff.comp (shellCut_contDiff k r)).contDiffOn.mul
        ((regMultiplier_contDiff k (shellEps_pos k r)).contDiffOn.inv hΨ_ne)
    exact hon.contDiffAt ((shellOpen_isOpen k r).mem_nhds hu)
  · have hnot : u ∉ tsupport (shellCut (k := k) r) := fun hmem => hu (tsupport_shellCut_subset_shellOpen k r hmem)
    have hopen : IsOpen (tsupport (shellCut (k := k) r))ᶜ := (isClosed_tsupport _).isOpen_compl
    have hev : shellWeight k r =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hnot] with v hv
      simp [shellWeight, image_eq_zero_of_notMem_tsupport hv]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma shellWeight_hasCompactSupport (k r : ℕ) : HasCompactSupport (shellWeight k r) :=
  ((shellCut_hasCompactSupport k r).comp_left Complex.ofReal_zero).mul_right

lemma shellWeight_mul_regMultiplier (k r : ℕ) (u : LCIdx k → ℝ) :
    shellWeight k r u * regMultiplier k (shellEps k r) (shellEps_pos k r) u = ((shellCut r u : ℝ) : ℂ) := by
  by_cases hu : u ∈ shellOpen k r
  · have hne : regMultiplier k (shellEps k r) (shellEps_pos k r) u ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (regMultiplier_norm_ge_half k (shellEps_pos k r) (sum_abs_le_of_mem_shellOpen hu)))
    unfold shellWeight; rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · have h0 : shellCut r u = 0 := by
      by_contra hne; exact hu (support_shellCut_subset_shellOpen k r hne)
    simp [shellWeight, h0]

/-- Uniform `r`-independent derivative bound on `shellWeight k r` across `[0, ∞)^{2k}`. -/
theorem lcMultiDeriv_shellWeight_bdd (k : ℕ) (α : LCIdx k → ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (r : ℕ) (u : LCIdx k → ℝ), (∀ ι, 0 ≤ u ι) →
      ‖lcMultiDeriv α (shellWeight k r) u‖ ≤ M := by
  let S := Fintype.piFinset (fun ι : LCIdx k => Finset.range (α ι + 1))
  obtain ⟨B_inv, hBinv, hinv_bd⟩ := lcMultiDeriv_inv_norm_bound k (by norm_num : (0 : ℝ) < 1 / 2)
    (fun n => (2 : ℝ) ^ n * Real.exp (1 / 4)) (fun n => by positivity) (∑ ι : LCIdx k, α ι)
  have hsh_ex (β : LCIdx k → ℕ) := lcMultiDeriv_shellCut_bdd k β
  let M_sh (β : LCIdx k → ℕ) : ℝ := (hsh_ex β).choose
  let M_tot : ℝ := ∑ β ∈ S, (∏ ι : LCIdx k, ((α ι).choose (β ι) : ℝ)) * M_sh β * B_inv
  refine ⟨M_tot, Finset.sum_nonneg fun β _ => mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (hsh_ex β).choose_spec.1) hBinv, fun r u hu => ?_⟩
  by_cases hu_open : u ∈ shellOpen k r
  · have hΨ_ne : ∀ v ∈ shellOpen k r, regMultiplier k (shellEps k r) (shellEps_pos k r) v ≠ 0 := fun v hv =>
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (regMultiplier_norm_ge_half k (shellEps_pos k r) (sum_abs_le_of_mem_shellOpen hv)))
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => ((shellCut r v : ℝ) : ℂ)) (shellOpen k r) :=
      (Complex.ofRealCLM.contDiff.comp (shellCut_contDiff k r)).contDiffOn
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (regMultiplier k (shellEps k r) (shellEps_pos k r) v)⁻¹) (shellOpen k r) :=
      (regMultiplier_contDiff k (shellEps_pos k r)).contDiffOn.inv hΨ_ne
    rw [show shellWeight k r = fun v => ((shellCut r v : ℝ) : ℂ) *
        (regMultiplier k (shellEps k r) (shellEps_pos k r) v)⁻¹ from rfl,
      lcMultiDeriv_mul α (shellOpen_isOpen k r) hu_open h1 h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hβ_le (ι : LCIdx k) : β ι ≤ α ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ ι))
    rw [norm_mul, norm_mul, norm_prod]
    have hch : (∏ ι : LCIdx k, ‖((α ι).choose (β ι) : ℂ)‖) = ∏ ι : LCIdx k, ((α ι).choose (β ι) : ℝ) :=
      Finset.prod_congr rfl fun ι _ => Complex.norm_natCast _
    rw [hch]
    have hsub_le : (∑ ι : LCIdx k, (α ι - β ι)) ≤ ∑ ι : LCIdx k, α ι :=
      Finset.sum_le_sum fun ι _ => Nat.sub_le _ _
    have hb_sh : ‖lcMultiDeriv β (fun v => ((shellCut r v : ℝ) : ℂ)) u‖ ≤ M_sh β :=
      (hsh_ex β).choose_spec.2 r u hu
    have hb_inv : ‖lcMultiDeriv (fun ι => α ι - β ι)
          (fun v => (regMultiplier k (shellEps k r) (shellEps_pos k r) v)⁻¹) u‖ ≤ B_inv :=
      hinv_bd (shellOpen_isOpen k r) (fun ι => α ι - β ι) hu_open hsub_le
        (regMultiplier_contDiff k (shellEps_pos k r)).contDiffOn
        (fun v hv => regMultiplier_norm_ge_half k (shellEps_pos k r) (sum_abs_le_of_mem_shellOpen hv))
        (fun γ _ => lcMultiDeriv_regMultiplier_norm_le k (shellEps_pos k r) (shellEps_le_one k r) γ
          (sum_abs_le_of_mem_shellOpen hu_open))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb_sh (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
      hb_inv (norm_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (hsh_ex β).choose_spec.1)
  · have hnot : u ∉ tsupport (shellCut (k := k) r) := fun hmem => hu_open (tsupport_shellCut_subset_shellOpen k r hmem)
    have hopen : IsOpen (tsupport (shellCut (k := k) r))ᶜ := (isClosed_tsupport _).isOpen_compl
    have hev : shellWeight k r =ᶠ[𝓝 u] (0 : (LCIdx k → ℝ) → ℂ) := by
      filter_upwards [hopen.mem_nhds hnot] with v hv
      simp [shellWeight, image_eq_zero_of_notMem_tsupport hv]
    rw [lcMultiDeriv_congr_of_eventuallyEq α hev, lcMultiDeriv, listMultiDeriv_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact Finset.sum_nonneg fun β _ => mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (hsh_ex β).choose_spec.1) hBinv

/-! ### 3. Deconvolution Shell Kernel `shellKernel` -/

/-- Compactly supported smooth shell kernel `shellWeight k r u * exp(-∑ z_ι u_ι)`. -/
def shellKernel (k r : ℕ) (z : LCIdx k → ℂ) (u : LCIdx k → ℝ) : ℂ :=
  shellWeight k r u * Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ))

lemma shellKernel_contDiff (k r : ℕ) (z : LCIdx k → ℂ) : ContDiff ℝ (⊤ : ℕ∞) (shellKernel k r z) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun v : LCIdx k → ℝ => -∑ ι : LCIdx k, z ι * (v ι : ℂ)) :=
    (ContDiff.sum fun ι _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ι))).neg
  exact (shellWeight_contDiff k r).mul (Complex.contDiff_exp.comp hlin)

lemma shellKernel_hasCompactSupport (k r : ℕ) (z : LCIdx k → ℂ) : HasCompactSupport (shellKernel k r z) :=
  (shellWeight_hasCompactSupport k r).mul_right

/-- Exact finite polynomial–exponential expansion of `lcDiagDeriv d (shellKernel k r z) u`. -/
theorem lcDiagDeriv_shellKernel_eq (k d r : ℕ) (z : LCIdx k → ℂ) (u : LCIdx k → ℝ) :
    lcDiagDeriv d (shellKernel k r z) u =
      (∑ β ∈ Fintype.piFinset (fun _ : LCIdx k => Finset.range (d + 1)),
        (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) * lcMultiDeriv β (shellWeight k r) u *
          (∏ ι : LCIdx k, (-z ι) ^ (d - β ι))) *
        Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ)) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun v : LCIdx k → ℝ => -∑ ι : LCIdx k, z ι * (v ι : ℂ)) :=
    (ContDiff.sum fun ι _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ι))).neg
  have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) :=
    Complex.contDiff_exp.comp hlin
  unfold lcDiagDeriv
  rw [show shellKernel k r z = fun v => shellWeight k r v * Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ)) from rfl,
    lcMultiDeriv_mul (fun _ => d) isOpen_univ (Set.mem_univ u)
      (shellWeight_contDiff k r).contDiffOn hexp_cd.contDiffOn,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => by rw [lcMultiDeriv_exp]; ring

theorem lcDiagDeriv_shellKernel_eq_zero_of_notMem_tsupport (k d r : ℕ) (z : LCIdx k → ℂ)
    {u : LCIdx k → ℝ} (hu : u ∉ tsupport (shellCut (k := k) r)) :
    lcDiagDeriv d (shellKernel k r z) u = 0 := by
  have hopen : IsOpen (tsupport (shellCut (k := k) r))ᶜ := (isClosed_tsupport _).isOpen_compl
  have hev : shellKernel k r z =ᶠ[𝓝 u] (0 : (LCIdx k → ℝ) → ℂ) := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    simp [shellKernel, shellWeight, image_eq_zero_of_notMem_tsupport hv]
  rw [lcDiagDeriv, lcMultiDeriv_congr_of_eventuallyEq _ hev, lcMultiDeriv, listMultiDeriv_zero]; rfl

theorem lcDiagDeriv_shellKernel_bdd (k d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℕ) (z : LCIdx k → ℂ) (u : LCIdx k → ℝ), (∀ ι, 0 ≤ u ι) →
      ‖lcDiagDeriv d (shellKernel k r z) u‖ ≤
        B * (∏ ι : LCIdx k, (1 + ‖z ι‖) ^ d) * Real.exp (-∑ ι : LCIdx k, (z ι).re * u ι) := by
  let S := Fintype.piFinset (fun _ : LCIdx k => Finset.range (d + 1))
  have hsh (β : LCIdx k → ℕ) := lcMultiDeriv_shellWeight_bdd k β
  let B : ℝ := ∑ β ∈ S, (∏ ι : LCIdx k, (d.choose (β ι) : ℝ)) * (hsh β).choose
  refine ⟨B, Finset.sum_nonneg fun β _ => mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (hsh β).choose_spec.1, fun r z u hu => ?_⟩
  rw [lcDiagDeriv_shellKernel_eq, norm_mul, Complex.norm_exp]
  have hre : (-∑ ι : LCIdx k, z ι * (u ι : ℂ)).re = -∑ ι : LCIdx k, (z ι).re * u ι := by
    rw [Complex.neg_re, Complex.re_sum]; congr 1; exact Finset.sum_congr rfl fun ι _ => by simp
  rw [hre]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  have hch : (∏ ι : LCIdx k, ‖(d.choose (β ι) : ℂ)‖) = ∏ ι : LCIdx k, (d.choose (β ι) : ℝ) :=
    Finset.prod_congr rfl fun ι _ => Complex.norm_natCast _
  have hz_le : (∏ ι : LCIdx k, ‖(-z ι) ^ (d - β ι)‖) ≤ ∏ ι : LCIdx k, (1 + ‖z ι‖) ^ d := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => ?_
    rw [norm_pow, norm_neg]
    calc ‖z ι‖ ^ (d - β ι) ≤ (1 + ‖z ι‖) ^ (d - β ι) := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
      _ ≤ (1 + ‖z ι‖) ^ d := pow_le_pow_right₀ (by linarith [norm_nonneg (z ι)]) (Nat.sub_le d (β ι))
  rw [hch]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hsh β).choose_spec.2 r u hu)
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) hz_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (hsh β).choose_spec.1)

end

end SymmetryPhysics.QFT2D.Phi42D
