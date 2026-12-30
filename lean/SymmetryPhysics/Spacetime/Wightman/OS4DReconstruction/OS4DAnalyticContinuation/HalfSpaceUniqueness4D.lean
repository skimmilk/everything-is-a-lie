/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidWaveHol4D
import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanRiemann

/-!
# Half-Space Laplace–Fourier Uniqueness Theorem for Tempered Distributions

Proves the reusable **Half-Space Uniqueness Theorem** (`halfSpace_dist_eq_of_euclidWave_eq`):
any two tempered distributions `T₁, T₂ : SchwartzConfig m →L[ℂ] ℂ` supported in
`HalfSpaceConfig m = {p | ∀ j, 0 ≤ p j 0}` that agree on `euclidWaveSchwartz m (fun j => (τ j : ℂ)) _ g`
for all `τ ∈ (0, ∞)^m` and all spatial Schwartz functions `g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ`
are identically equal (`T₁ = T₂`).

Proof outline:
1. Analytic continuation from `(0, ∞)^m` to `RightPolytube (Fin m)` via
   `apply_euclidWaveSchwartz_eq_zero_of_real`.
2. Smooth compactly-supported spatial radial cutoff `spCutoffScale m δ hδ` equal to `1` on
   `‖eucSpaceEquiv m p_sp‖ ≤ δ⁻¹`, giving `modulateSchwartz A_δ x = euclidWaveSchwartz (δ - i x⁰) (trans x⃗ g_δ)`.
3. Pairing via `integral_schwartz_mul_apply_modulateSchwartz` yields `D (ψ * A_δ) = 0` for all
   `ψ : SchwartzConfig m` and `δ > 0`, and sending `δ → 0⁺` in the Schwartz topology gives
   `D (halfSpaceCutoff m * ψ) = 0`, hence `D ψ = 0`.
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

/-! ### Smooth Radial Spatial Cutoff `spCutoff` and Scaling `spCutoffScale` -/

private def spCutoffFun (m : ℕ) (p_sp : Fin m → Fin 3 → ℝ) : ℂ :=
  ((Real.smoothTransition (2 - ‖eucSpaceEquiv m p_sp‖ ^ 2) : ℝ) : ℂ)

private lemma contDiff_spCutoffFun (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (spCutoffFun m) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun p_sp : Fin m → Fin 3 → ℝ => ‖eucSpaceEquiv m p_sp‖ ^ 2) :=
    ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin (m * 3)))).comp
      (eucSpaceEquiv m).hasTemperateGrowth).1
  exact Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub hsq))

private lemma spCutoffFun_eq_one {m : ℕ} {p_sp : Fin m → Fin 3 → ℝ}
    (hp : ‖eucSpaceEquiv m p_sp‖ ≤ 1) : spCutoffFun m p_sp = 1 := by
  unfold spCutoffFun
  have hsq : ‖eucSpaceEquiv m p_sp‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (eucSpaceEquiv m p_sp)]
  rw [Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

private lemma spCutoffFun_eq_zero {m : ℕ} {p_sp : Fin m → Fin 3 → ℝ}
    (hp : 2 ≤ ‖eucSpaceEquiv m p_sp‖ ^ 2) : spCutoffFun m p_sp = 0 := by
  unfold spCutoffFun
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]

/-- Smooth compactly-supported spatial cutoff equal to `1` on `‖eucSpaceEquiv m p_sp‖ ≤ 1`. -/
def spCutoff (m : ℕ) : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ where
  toFun := spCutoffFun m
  smooth' := contDiff_spCutoffFun m
  decay' := fun k n => by
    have hcont : Continuous (fun p_sp : Fin m → Fin 3 → ℝ =>
        ‖p_sp‖ ^ k * ‖iteratedFDeriv ℝ n (spCutoffFun m) p_sp‖) :=
      (continuous_norm.pow k).mul
        (((contDiff_spCutoffFun m).continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm)
    let R : ℝ := 2 * ‖(eucSpaceEquiv m).symm.toContinuousLinearMap‖ + 1
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin m → Fin 3 → ℝ) R).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun p_sp => ?_⟩
    by_cases hmem : ‖p_sp‖ ≤ R
    · have hbd := hC p_sp (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k) (norm_nonneg _))] at hbd
      exact hbd.trans (le_max_left _ _)
    · push Not at hmem
      have hgt2 : 2 < ‖eucSpaceEquiv m p_sp‖ ^ 2 := by
        have hle : ‖p_sp‖ ≤ ‖(eucSpaceEquiv m).symm.toContinuousLinearMap‖ * ‖eucSpaceEquiv m p_sp‖ := by
          have := (eucSpaceEquiv m).symm.toContinuousLinearMap.le_opNorm (eucSpaceEquiv m p_sp)
          simpa using this
        have hgt : 2 < ‖eucSpaceEquiv m p_sp‖ := by
          nlinarith [norm_nonneg (eucSpaceEquiv m).symm.toContinuousLinearMap, norm_nonneg (eucSpaceEquiv m p_sp)]
        nlinarith [norm_nonneg (eucSpaceEquiv m p_sp)]
      have hopen : IsOpen {q : Fin m → Fin 3 → ℝ | 2 < ‖eucSpaceEquiv m q‖ ^ 2} :=
        isOpen_lt continuous_const (((eucSpaceEquiv m).continuous.norm).pow 2)
      have hev : spCutoffFun m =ᶠ[𝓝 p_sp] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt2) fun q hq => spCutoffFun_eq_zero hq.le
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact le_max_right _ _

/-- Rescaled spatial cutoff `p_sp ↦ spCutoff m (δ • p_sp)` for `δ > 0`. -/
def spCutoffScale (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ :=
  schwartzCompCLE (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p : Fin m → Fin 3 → ℝ => δ • p
      invFun := fun p => δ⁻¹ • p
      map_add' := fun x y => smul_add δ x y
      map_smul' := fun r x => smul_comm δ r x
      left_inv := fun p => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      right_inv := fun p => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul] }) (spCutoff m)

lemma spCutoffScale_apply (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (p_sp : Fin m → Fin 3 → ℝ) :
    spCutoffScale m hδ p_sp = spCutoff m (δ • p_sp) := rfl

/-- Spatial translation on `SchwartzMap (Fin m → Fin 3 → ℝ) ℂ`: `(transSpaceSchwartz m a g) y = g (y - a)`. -/
def transSpaceSchwartz (m : ℕ) (a : Fin m → Fin 3 → ℝ) :
    SchwartzMap (Fin m → Fin 3 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin m → Fin 3 → ℝ) ℂ :=
  SchwartzMap.compSubConstCLM ℂ a

lemma spatialFT4DCLE_transSpaceSchwartz {m : ℕ} (a : Fin m → Fin 3 → ℝ)
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) (p_sp : Fin m → Fin 3 → ℝ) :
    spatialFT4DCLE m (transSpaceSchwartz m a g) p_sp =
      spatialFT4DCLE m g p_sp * Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * a j b : ℝ) : ℂ)) := by
  rw [spatialFT4DCLE_apply, spatialFT4DCLE_apply]
  have htr : (∫ y : Fin m → Fin 3 → ℝ, transSpaceSchwartz m a g y *
      Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * y j b : ℝ) : ℂ))) =
      ∫ u : Fin m → Fin 3 → ℝ, g u *
        Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * (u + a) j b : ℝ) : ℂ)) := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (Fin m → Fin 3 → ℝ)))
      (fun y : Fin m → Fin 3 → ℝ => g y *
        Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * (y + a) j b : ℝ) : ℂ))) a
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change g (y - a) * _ = g (y - a) * _
    rw [sub_add_cancel]
  rw [htr, ← MeasureTheory.integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]; congr 2
  have hsum : (∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * (u + a) j b : ℝ) : ℂ)) =
      (∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * u j b : ℝ) : ℂ)) +
      (∑ j : Fin m, ∑ b : Fin 3, ((p_sp j b * a j b : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Pi.add_apply, mul_add]
  rw [hsum, mul_add]

private lemma const_mem_rightPolytube {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (fun _ : Fin m => (δ : ℂ)) ∈ RightPolytube (Fin m) := fun _ => by simpa using hδ

private lemma shift_mem_rightPolytube {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin m → Momentum) :
    (fun j : Fin m => (δ : ℂ) - I * (x j 0 : ℂ)) ∈ RightPolytube (Fin m) := fun j => by
  show 0 < ((δ : ℂ) - I * (x j 0 : ℂ)).re
  simpa [Complex.sub_re, Complex.mul_re] using hδ

/-- Modulating the `δ`-damped radial-cutoff wave `A_δ` by `x : Fin m → Momentum` produces another
`euclidWaveSchwartz` with `w_j = δ - i x_j⁰` and spatially translated kernel! -/
lemma modulateSchwartz_euclidWave_cutoff {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin m → Momentum) :
    let g_δ : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ := (spatialFT4DCLE m).symm (spCutoffScale m hδ)
    let A_δ : SchwartzConfig m := euclidWaveSchwartz m (fun _ => (δ : ℂ)) (const_mem_rightPolytube hδ) g_δ
    modulateSchwartz A_δ x =
      euclidWaveSchwartz m (fun j => (δ : ℂ) - I * (x j 0 : ℂ)) (shift_mem_rightPolytube hδ x)
        (transSpaceSchwartz m (fun j b => x j b.succ) g_δ) := by
  intro g_δ A_δ
  ext p
  dsimp only [A_δ]
  rw [modulateSchwartz_apply, euclidWaveSchwartz_apply, euclidWaveSchwartz_apply,
    spatialFT4DCLE_transSpaceSchwartz]
  have hphase : Complex.exp (phaseCLM (ofRealConfig x) p) =
      Complex.exp (I * ∑ j : Fin m, ((p j 0 * x j 0 : ℝ) : ℂ)) *
        Complex.exp (-I * ∑ j : Fin m, ∑ b : Fin 3, ((p j b.succ * x j b.succ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, phaseCLM_apply]; congr 1
    have hterm (j : Fin m) : minkowskiBilinC (ofRealVec (p j)) (ofRealConfig x j) =
        ((p j 0 * x j 0 : ℝ) : ℂ) - ∑ b : Fin 3, ((p j b.succ * x j b.succ : ℝ) : ℂ) := by
      simp [minkowskiBilinC, ofRealVec, ofRealConfig, Fin.sum_univ_three]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]; ring
  rw [hphase]
  have htime : Complex.exp (-∑ j : Fin m, ((δ : ℂ) - I * (x j 0 : ℂ)) * (p j 0 : ℂ)) =
      Complex.exp (-∑ j : Fin m, (δ : ℂ) * (p j 0 : ℂ)) *
        Complex.exp (I * ∑ j : Fin m, ((p j 0 * x j 0 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
  rw [htime]; ring

/-! ### Convergence `ψ * A_δ → halfSpaceCutoff m * ψ` as `δ → 0⁺` in `SchwartzConfig m` -/

/-- Derivative bound for `D_δ(p) = exp (-δ ∑ p_j⁰) * spCutoff(δ • p_sp) - 1` on `{p | ∀ j, -2 ≤ p j 0}`:
for all `0 < δ ≤ 1`, every `r`-th Fréchet derivative is `O(δ * (1 + ‖p‖))`! -/
private lemma norm_iteratedFDeriv_damping_sub_one_le (m : ℕ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ (p : Fin m → Momentum),
      (∀ j : Fin m, -2 ≤ p j 0) →
      ‖iteratedFDeriv ℝ r (fun q : Fin m → Momentum =>
        Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) *
          spCutoff m (δ • (fun (j : Fin m) (b : Fin 3) => q j b.succ)) - 1) p‖ ≤
        C * (1 + ‖p‖) * δ := by
  let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
  -- Bound on `E_δ(q) = exp (-δ ∑ q_j⁰)`:
  have hE_norm {δ : ℝ} (_hδ : 0 < δ) (hδ1 : δ ≤ 1) (p : Fin m → Momentum) (hp : ∀ j, -2 ≤ p j 0) :
      ‖Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) p)‖ ≤ Real.exp (2 * (m : ℝ)) := by
    rw [Complex.norm_exp, timeExpPhaseCLM_apply, Complex.neg_re, Complex.re_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum : -∑ j : Fin m, ((δ : ℂ) * (p j 0 : ℂ)).re ≤ ∑ _j : Fin m, (2 : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [hp j]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hsum
  have hE_deriv (i : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (p : Fin m → Momentum) (hp : ∀ j, -2 ≤ p j 0) :
      ‖iteratedFDeriv ℝ i (fun q => Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q)) p‖ ≤
        (m : ℝ) ^ i * Real.exp (2 * (m : ℝ)) * δ ^ i := by
    have h1 := norm_iteratedFDeriv_cexp_comp_CLM (timeExpPhaseCLM (fun _ : Fin m => (δ : ℂ))) i p
    have hop : ‖timeExpPhaseCLM (fun _ : Fin m => (δ : ℂ))‖ ≤ (m : ℝ) * δ := by
      refine (opNorm_timeExpPhaseCLM_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun _ => by simp [abs_of_pos hδ]
    calc ‖iteratedFDeriv ℝ i (fun q => Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q)) p‖
        ≤ ‖timeExpPhaseCLM (fun _ : Fin m => (δ : ℂ))‖ ^ i *
            ‖Complex.exp (timeExpPhaseCLM (fun _ : Fin m => (δ : ℂ)) p)‖ := h1
      _ ≤ ((m : ℝ) * δ) ^ i * Real.exp (2 * (m : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hop i) (hE_norm hδ hδ1 p hp) (norm_nonneg _) (by positivity)
      _ = (m : ℝ) ^ i * Real.exp (2 * (m : ℝ)) * δ ^ i := by rw [mul_pow]; ring
  -- Bound on `S_δ(q) = spCutoff m (δ • projSp q)`:
  have hS_deriv (i : ℕ) {δ : ℝ} (hδ : 0 < δ) (p : Fin m → Momentum) :
      ‖iteratedFDeriv ℝ i (fun q => spCutoff m (δ • projSp q)) p‖ ≤
        SchwartzMap.seminorm ℂ 0 i (spCutoff m) * ‖projSp‖ ^ i * δ ^ i := by
    let L : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) := δ • projSp
    have hfun : (fun q => spCutoff m (δ • projSp q)) = ⇑(spCutoff m) ∘ ⇑L := rfl
    rw [hfun, L.iteratedFDeriv_comp_right (n := (i : ℕ∞)) (((spCutoff m).smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p (by rfl)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hL : ‖L‖ ≤ δ * ‖projSp‖ := by
      dsimp only [L]; rw [norm_smul, Real.norm_of_nonneg hδ.le]
    have hsem : ‖iteratedFDeriv ℝ i (spCutoff m) (L p)‖ ≤ SchwartzMap.seminorm ℂ 0 i (spCutoff m) := by
      simpa using SchwartzMap.le_seminorm ℂ 0 i (spCutoff m) (L p)
    calc ‖iteratedFDeriv ℝ i (spCutoff m) (L p)‖ * ‖L‖ ^ i
        ≤ SchwartzMap.seminorm ℂ 0 i (spCutoff m) * (δ * ‖projSp‖) ^ i :=
          mul_le_mul hsem (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) (apply_nonneg _ _)
      _ = SchwartzMap.seminorm ℂ 0 i (spCutoff m) * ‖projSp‖ ^ i * δ ^ i := by rw [mul_pow]; ring
  cases r with
  | zero =>
    let E_op : ℝ := ‖(eucSpaceEquiv m).toContinuousLinearMap‖
    let C₀ : ℝ := Real.exp (2 * (m : ℝ)) * (E_op * ‖projSp‖ + (m : ℝ) * Real.exp (2 * (m : ℝ))) +
      E_op * ‖projSp‖ + (m : ℝ) * Real.exp (2 * (m : ℝ))
    refine ⟨C₀, by positivity, fun {δ} hδ hδ1 p hp => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    change ‖Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) p) * spCutoff m (δ • projSp p) - 1‖ ≤ _
    have hsplit : Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) p) * spCutoff m (δ • projSp p) - 1 =
        Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) p) * (spCutoff m (δ • projSp p) - 1) +
        (Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) p) - 1) := by ring
    rw [hsplit]
    have hS_sub : ‖spCutoff m (δ • projSp p) - 1‖ ≤ E_op * ‖projSp‖ * ‖p‖ * δ := by
      by_cases hle : ‖eucSpaceEquiv m (δ • projSp p)‖ ≤ 1
      · change ‖spCutoffFun m (δ • projSp p) - 1‖ ≤ _
        rw [spCutoffFun_eq_one hle, sub_self, norm_zero]; positivity
      · push Not at hle
        have h1 : ‖spCutoff m (δ • projSp p) - 1‖ ≤ 1 := by
          change ‖((Real.smoothTransition _ : ℝ) : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ 1
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have h0 := Real.smoothTransition.nonneg (2 - ‖eucSpaceEquiv m (δ • projSp p)‖ ^ 2)
          have h1' := Real.smoothTransition.le_one (2 - ‖eucSpaceEquiv m (δ • projSp p)‖ ^ 2)
          rw [abs_le]; constructor <;> linarith
        have h2 : 1 ≤ E_op * ‖projSp‖ * ‖p‖ * δ := by
          have ha : ‖eucSpaceEquiv m (δ • projSp p)‖ = δ * ‖eucSpaceEquiv m (projSp p)‖ := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg hδ.le]
          have hb : ‖eucSpaceEquiv m (projSp p)‖ ≤ E_op * (‖projSp‖ * ‖p‖) :=
            ((eucSpaceEquiv m).toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (projSp.le_opNorm p) (norm_nonneg _))
          nlinarith
        exact h1.trans h2
    have hE_sub : ‖Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) p) - 1‖ ≤
        (m : ℝ) * Real.exp (2 * (m : ℝ)) * ‖p‖ * δ := by
      have hre : (timeExpPhaseCLM (fun _ => (δ : ℂ)) p) = ((-δ * ∑ j : Fin m, p j 0 : ℝ) : ℂ) := by
        rw [timeExpPhaseCLM_apply]; push_cast; rw [← Finset.mul_sum]; ring
      rw [hre, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      let u : ℝ := -δ * ∑ j : Fin m, p j 0
      have hu_le : u ≤ 2 * (m : ℝ) := by
        have hsum : -∑ j : Fin m, p j 0 ≤ 2 * (m : ℝ) := by
          rw [← Finset.sum_neg_distrib]
          calc ∑ j : Fin m, -p j 0 ≤ ∑ _j : Fin m, (2 : ℝ) := Finset.sum_le_sum fun j _ => by linarith [hp j]
            _ = 2 * (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have : u = δ * (-∑ j : Fin m, p j 0) := by dsimp only [u]; ring
        rw [this]
        by_cases hs : 0 ≤ -∑ j : Fin m, p j 0
        · exact (mul_le_mul_of_nonneg_right hδ1 hs).trans (by linarith)
        · have : δ * (-∑ j : Fin m, p j 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le (by linarith)
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have habs_exp : |Real.exp u - 1| ≤ |u| * Real.exp (2 * (m : ℝ)) := by
        have hftc : Real.exp u - 1 = ∫ t in (0 : ℝ)..1, u * Real.exp (t * u) := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Real.exp (s * u)) (u * Real.exp (t * u)) t :=
            fun t _ => by simpa [mul_comm] using ((hasDerivAt_id t).mul_const u).exp
          have hi := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun t : ℝ => u * Real.exp (t * u)).intervalIntegrable 0 1)).symm
          rw [← hi]; simp
        rw [hftc, ← Real.norm_eq_abs]
        have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖u * Real.exp (t * u)‖ ≤ |u| * Real.exp (2 * (m : ℝ)) := fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg u)
          by_cases hu0 : 0 ≤ u
          · exact (mul_le_of_le_one_left hu0 ht.2).trans hu_le
          · have : t * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1.le (by linarith)
            linarith [Nat.cast_nonneg (α := ℝ) m]
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hu_abs : |u| ≤ (m : ℝ) * ‖p‖ * δ := by
        dsimp only [u]; rw [abs_mul, abs_neg, abs_of_pos hδ]
        have hs : |∑ j : Fin m, p j 0| ≤ (m : ℝ) * ‖p‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin m, |p j 0| ≤ ∑ _j : Fin m, ‖p‖ := Finset.sum_le_sum fun j _ => by
                simpa [Real.norm_eq_abs] using (norm_le_pi_norm (p j) 0).trans (norm_le_pi_norm p j)
            _ = (m : ℝ) * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc δ * |∑ j : Fin m, p j 0| ≤ δ * ((m : ℝ) * ‖p‖) := mul_le_mul_of_nonneg_left hs hδ.le
          _ = (m : ℝ) * ‖p‖ * δ := by ring
      exact habs_exp.trans ((mul_le_mul_of_nonneg_right hu_abs (Real.exp_pos _).le).trans_eq (by ring))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 := mul_le_mul (hE_norm hδ hδ1 p hp) hS_sub (norm_nonneg _) (Real.exp_pos _).le
    have hsum : Real.exp (2 * (m : ℝ)) * (E_op * ‖projSp‖ * ‖p‖ * δ) +
        (m : ℝ) * Real.exp (2 * (m : ℝ)) * ‖p‖ * δ ≤ C₀ * (1 + ‖p‖) * δ := by
      have hp1 : ‖p‖ ≤ 1 + ‖p‖ := by linarith
      have hcoef : Real.exp (2 * (m : ℝ)) * (E_op * ‖projSp‖) + (m : ℝ) * Real.exp (2 * (m : ℝ)) ≤ C₀ := by
        dsimp only [C₀]
        have h1 : 0 ≤ Real.exp (2 * (m : ℝ)) * ((m : ℝ) * Real.exp (2 * (m : ℝ))) := by positivity
        have h2 : 0 ≤ E_op * ‖projSp‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      calc Real.exp (2 * (m : ℝ)) * (E_op * ‖projSp‖ * ‖p‖ * δ) +
            (m : ℝ) * Real.exp (2 * (m : ℝ)) * ‖p‖ * δ
          = (Real.exp (2 * (m : ℝ)) * (E_op * ‖projSp‖) + (m : ℝ) * Real.exp (2 * (m : ℝ))) * ‖p‖ * δ := by ring
        _ ≤ C₀ * (1 + ‖p‖) * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcoef hp1 (norm_nonneg p) (by positivity)) hδ.le
    exact (add_le_add h1 hE_sub).trans hsum
  | succ k =>
    let C_k : ℝ := ∑ i ∈ Finset.range (k + 2), (Nat.choose (k + 1) i : ℝ) *
      ((m : ℝ) ^ i * Real.exp (2 * (m : ℝ))) * (SchwartzMap.seminorm ℂ 0 (k + 1 - i) (spCutoff m) * ‖projSp‖ ^ (k + 1 - i))
    refine ⟨C_k, Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (mul_nonneg (apply_nonneg _ _) (by positivity)), fun {δ} hδ hδ1 p hp => ?_⟩
    change ‖iteratedFDeriv ℝ (k + 1) (fun q =>
        Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) * spCutoff m (δ • projSp q) - 1) p‖ ≤ _
    have hS_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q => spCutoff m (δ • projSp q)) :=
      ((spCutoff m).smooth ⊤).comp (δ • projSp).contDiff
    have hsub : iteratedFDeriv ℝ (k + 1) (fun q =>
        Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) * spCutoff m (δ • projSp q) - 1) p =
        iteratedFDeriv ℝ (k + 1) (fun q =>
        Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) * spCutoff m (δ • projSp q)) p := by
      have hf : ContDiff ℝ (⊤ : ℕ∞) (fun q => Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) * spCutoff m (δ • projSp q)) :=
        (contDiff_cexp_real.comp (timeExpPhaseCLM _).contDiff).mul hS_cd
      rw [show (fun q => Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) * spCutoff m (δ • projSp q) - 1) =
          (fun q => Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) * spCutoff m (δ • projSp q)) - fun _ => (1 : ℂ) from rfl,
        iteratedFDeriv_sub_apply (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (contDiff_const.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, sub_zero]
    rw [hsub]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k + 1) (N := (⊤ : ℕ∞))
      (f := fun q => Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q))
      (g := fun q => spCutoff m (δ • projSp q))
      (contDiff_cexp_real.comp (timeExpPhaseCLM _).contDiff) hS_cd p (WithTop.coe_le_coe.mpr le_top)
    have hδpow : δ ^ (k + 1) ≤ δ := by
      rw [pow_succ']; exact mul_le_of_le_one_right hδ.le (pow_le_one₀ hδ.le hδ1)
    have h1p : (1 : ℝ) ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
    refine hleib.trans ?_
    calc ∑ i ∈ Finset.range (k + 2), (Nat.choose (k + 1) i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun q => Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q)) p‖ *
            ‖iteratedFDeriv ℝ (k + 1 - i) (fun q => spCutoff m (δ • projSp q)) p‖
        ≤ ∑ i ∈ Finset.range (k + 2), (Nat.choose (k + 1) i : ℝ) *
            ((m : ℝ) ^ i * Real.exp (2 * (m : ℝ)) * δ ^ i) *
            (SchwartzMap.seminorm ℂ 0 (k + 1 - i) (spCutoff m) * ‖projSp‖ ^ (k + 1 - i) * δ ^ (k + 1 - i)) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul (mul_le_mul_of_nonneg_left (hE_deriv i hδ hδ1 p hp) (Nat.cast_nonneg _))
              (hS_deriv (k + 1 - i) hδ p) (norm_nonneg _) (by positivity)
      _ = C_k * δ ^ (k + 1) := by
          dsimp only [C_k]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : δ ^ i * δ ^ (k + 1 - i) = δ ^ (k + 1) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
          calc (Nat.choose (k + 1) i : ℝ) * ((m : ℝ) ^ i * Real.exp (2 * (m : ℝ)) * δ ^ i) *
                (SchwartzMap.seminorm ℂ 0 (k + 1 - i) (spCutoff m) * ‖projSp‖ ^ (k + 1 - i) * δ ^ (k + 1 - i))
              = (Nat.choose (k + 1) i : ℝ) * ((m : ℝ) ^ i * Real.exp (2 * (m : ℝ))) *
                (SchwartzMap.seminorm ℂ 0 (k + 1 - i) (spCutoff m) * ‖projSp‖ ^ (k + 1 - i)) *
                (δ ^ i * δ ^ (k + 1 - i)) := by ring
            _ = _ := by rw [hpow]
      _ ≤ C_k * (1 + ‖p‖) * δ := by
          have hCk_nn : 0 ≤ C_k := Finset.sum_nonneg fun i _ =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (mul_nonneg (apply_nonneg _ _) (by positivity))
          calc C_k * δ ^ (k + 1) ≤ C_k * δ := mul_le_mul_of_nonneg_left hδpow hCk_nn
            _ = (C_k * 1) * δ := by ring
            _ ≤ (C_k * (1 + ‖p‖)) * δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1p hCk_nn) hδ.le

/-! ### Half-Space Uniqueness Theorem (`halfSpace_dist_eq_of_euclidWave_eq`) -/

/-- **Half-Space Laplace–Fourier Uniqueness Theorem:**
any two tempered distributions `T₁, T₂ : SchwartzConfig m →L[ℂ] ℂ` supported in
`HalfSpaceConfig m = {p | ∀ j, 0 ≤ p j 0}` that agree on `euclidWaveSchwartz m (fun j => (τ j : ℂ)) _ g`
for all `τ ∈ (0, ∞)^m` and all spatial Schwartz functions `g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ`
are identically equal (`T₁ = T₂`). -/
theorem halfSpace_dist_eq_of_euclidWave_eq {m : ℕ}
    {T₁ T₂ : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp₁ : ∀ ψ : SchwartzConfig m, Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m) → T₁ ψ = 0)
    (hsupp₂ : ∀ ψ : SchwartzConfig m, Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m) → T₂ ψ = 0)
    (heq : ∀ (τ : Fin m → ℝ) (hτ : ∀ j, 0 < τ j) (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ),
      T₁ (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (fun j => by simpa using hτ j) g) =
      T₂ (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (fun j => by simpa using hτ j) g)) :
    T₁ = T₂ := by
  let D : SchwartzConfig m →L[ℂ] ℂ := T₁ - T₂
  have hD_supp : ∀ ψ : SchwartzConfig m, Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m) → D ψ = 0 :=
    fun ψ h => by simp [D, hsupp₁ ψ h, hsupp₂ ψ h]
  have hD_wave : ∀ (w : Fin m → ℂ) (hw : w ∈ RightPolytube (Fin m)) (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ),
      D (euclidWaveSchwartz m w hw g) = 0 := fun w hw g =>
    apply_euclidWaveSchwartz_eq_zero_of_real D g
      (fun τ hτ => by simp [D, heq τ hτ g]) hw
  -- For any `ψ : SchwartzConfig m` and `δ > 0`, `D (ψ * A_δ) = 0` via `integral_schwartz_mul_apply_modulateSchwartz`!
  have hD_A (ψ : SchwartzConfig m) {δ : ℝ} (hδ : 0 < δ) :
      D (SchwartzMap.smulLeftCLM ℂ ψ
        (euclidWaveSchwartz m (fun _ => (δ : ℂ)) (const_mem_rightPolytube hδ)
          ((spatialFT4DCLE m).symm (spCutoffScale m hδ)))) = 0 := by
    let g_δ := (spatialFT4DCLE m).symm (spCutoffScale m hδ)
    let A_δ := euclidWaveSchwartz m (fun _ => (δ : ℂ)) (const_mem_rightPolytube hδ) g_δ
    let φ : SchwartzConfig m := (nPointMinkFourierPosCLE m).symm ψ
    have hpair := integral_schwartz_mul_apply_modulateSchwartz D A_δ φ
    have hφ_eq : nPointMinkFourierPosCLE m φ = ψ := ContinuousLinearEquiv.apply_symm_apply _ ψ
    rw [hφ_eq] at hpair
    rw [← hpair]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    dsimp only [A_δ]
    rw [modulateSchwartz_euclidWave_cutoff hδ x, hD_wave, mul_zero]; rfl
  -- Now send `δ → 0⁺` in `SchwartzConfig m` to show `D (halfSpaceCutoff m * ψ) = 0`!
  ext ψ
  rw [← sub_eq_zero]
  change D ψ = 0
  rw [← halfSpace_dist_smulLeft_cutoff hD_supp ψ]
  obtain ⟨s, C_D, -, hD_bd⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp D.toLinearMap) (continuous_norm.comp D.continuous)
  have hD_sum (χ : SchwartzConfig m) :
      ‖D χ‖ ≤ (C_D : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 χ := by
    refine (hD_bd χ).trans (mul_le_mul_of_nonneg_left ?_ C_D.coe_nonneg)
    exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun kn hkn =>
      Finset.single_le_sum (fun _ _ => apply_nonneg _ _) hkn
  let ψ₀ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ
  have hsem_diff (K N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1),
      SchwartzMap.seminorm ℂ K N (SchwartzMap.smulLeftCLM ℂ ψ
        (euclidWaveSchwartz m (fun _ => (δ : ℂ)) (const_mem_rightPolytube hδ)
          ((spatialFT4DCLE m).symm (spCutoffScale m hδ))) - ψ₀) ≤ B * δ := by
    choose C_r hCr_nn hCr using fun r : ℕ => norm_iteratedFDeriv_damping_sub_one_le m r
    let B : ℝ := ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
      (SchwartzMap.seminorm ℂ K i ψ₀ + SchwartzMap.seminorm ℂ (K + 1) i ψ₀) * C_r (N - i)
    refine ⟨B, Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) (hCr_nn _), fun {δ} hδ hδ1 => ?_⟩
    refine SchwartzMap.seminorm_le_bound ℂ K N _ (mul_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) (hCr_nn _)) hδ.le) fun p => ?_
    let F_δ : (Fin m → Momentum) → ℂ := fun q =>
      Complex.exp (timeExpPhaseCLM (fun _ => (δ : ℂ)) q) *
        spCutoff m (δ • (fun (j : Fin m) (b : Fin 3) => q j b.succ)) - 1
    have hdiff_eq : (⇑(SchwartzMap.smulLeftCLM ℂ ψ
        (euclidWaveSchwartz m (fun _ => (δ : ℂ)) (const_mem_rightPolytube hδ)
          ((spatialFT4DCLE m).symm (spCutoffScale m hδ))) - ψ₀) : (Fin m → Momentum) → ℂ) =
        fun q => ψ₀ q * F_δ q := by
      funext q
      change SchwartzMap.smulLeftCLM ℂ ψ _ q - ψ₀ q = _
      rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul, euclidWaveSchwartz_apply,
        ContinuousLinearEquiv.apply_symm_apply, spCutoffScale_apply]
      dsimp only [ψ₀, F_δ]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m), smul_eq_mul,
        timeExpPhaseCLM_apply]; ring
    rw [hdiff_eq]
    by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
    · have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F_δ := by
        let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
          (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
        exact ((contDiff_cexp_real.comp (timeExpPhaseCLM _).contDiff).mul
          (((spCutoff m).smooth ⊤).comp (δ • projSp).contDiff)).sub contDiff_const
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
        (f := ⇑ψ₀) (g := F_δ) (ψ₀.smooth ⊤) hF_cd p (WithTop.coe_le_coe.mpr le_top)
      calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => ψ₀ q * F_δ q) p‖
          ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
              ‖iteratedFDeriv ℝ i ψ₀ p‖ * ‖iteratedFDeriv ℝ (N - i) F_δ p‖ :=
            mul_le_mul_of_nonneg_left hleib (by positivity)
        _ = ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
              (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ₀ p‖ * ‖iteratedFDeriv ℝ (N - i) F_δ p‖) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
              ((SchwartzMap.seminorm ℂ K i ψ₀ + SchwartzMap.seminorm ℂ (K + 1) i ψ₀) * C_r (N - i) * δ) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h1 := hCr (N - i) hδ hδ1 p hp
            have h2 : ‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ₀ p‖ * (1 + ‖p‖) ≤
                SchwartzMap.seminorm ℂ K i ψ₀ + SchwartzMap.seminorm ℂ (K + 1) i ψ₀ := by
              have ha := SchwartzMap.le_seminorm ℂ K i ψ₀ p
              have hb := SchwartzMap.le_seminorm ℂ (K + 1) i ψ₀ p
              rw [pow_succ] at hb; linarith
            calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ₀ p‖ * ‖iteratedFDeriv ℝ (N - i) F_δ p‖
                ≤ ‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ₀ p‖ * (C_r (N - i) * (1 + ‖p‖) * δ) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (norm_nonneg _))
              _ = (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ₀ p‖ * (1 + ‖p‖)) * C_r (N - i) * δ := by ring
              _ ≤ (SchwartzMap.seminorm ℂ K i ψ₀ + SchwartzMap.seminorm ℂ (K + 1) i ψ₀) * C_r (N - i) * δ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (hCr_nn _)) hδ.le
        _ = B * δ := by dsimp only [B]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    · push Not at hp
      rcases hp with ⟨j₀, hj₀⟩
      have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
        isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
      have hev : (fun q => ψ₀ q * F_δ q) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
          dsimp only [ψ₀]
          rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m),
            smul_eq_mul, halfSpaceCutoff_eq_zero_of_le hq.le, zero_mul, zero_mul]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) (hCr_nn _)) hδ.le
  choose B_kn hBkn_nn hBkn using fun kn : ℕ × ℕ => hsem_diff kn.1 kn.2
  have hnorm_le : ∀ {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1),
      ‖D ψ₀‖ ≤ ((C_D : ℝ) * ∑ kn ∈ s, B_kn kn) * δ := fun {δ} hδ hδ1 => by
    have h0 : D ψ₀ = -(D (SchwartzMap.smulLeftCLM ℂ ψ
        (euclidWaveSchwartz m (fun _ => (δ : ℂ)) (const_mem_rightPolytube hδ)
          ((spatialFT4DCLE m).symm (spCutoffScale m hδ))) - ψ₀)) := by
      rw [map_sub, hD_A ψ hδ, zero_sub, neg_neg]
    rw [h0, norm_neg]
    refine (hD_sum _).trans ?_
    calc (C_D : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 _
        ≤ (C_D : ℝ) * ∑ kn ∈ s, (B_kn kn * δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn _ => hBkn kn hδ hδ1) C_D.coe_nonneg
      _ = ((C_D : ℝ) * ∑ kn ∈ s, B_kn kn) * δ := by rw [← Finset.sum_mul]; ring
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  by_contra hpos
  push Not at hpos
  let K_D : ℝ := (C_D : ℝ) * ∑ kn ∈ s, B_kn kn
  have hKD_nn : 0 ≤ K_D := mul_nonneg C_D.coe_nonneg (Finset.sum_nonneg fun kn _ => hBkn_nn kn)
  let δ : ℝ := min 1 (‖D ψ₀‖ / (2 * (K_D + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hpos (by linarith))
  have h1 := hnorm_le hδ (min_le_left _ _)
  have h2 : K_D * δ ≤ ‖D ψ₀‖ / 2 := by
    calc K_D * δ ≤ (K_D + 1) * (‖D ψ₀‖ / (2 * (K_D + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ.le (by linarith)
      _ = ‖D ψ₀‖ / 2 := by field_simp [show K_D + 1 ≠ 0 by linarith]
  linarith

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
