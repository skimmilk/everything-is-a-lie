/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.DeconvolutionLowerBound4D

/-!
# Smooth Dyadic Partition of Unity and Deconvolution Weight CLMs

Constructs:
1. Smooth dyadic radial partition of unity `dyadicShell4D m r` (`∑_{r=0}^R dyadicShell4D m r = cutBall4D m R → 1`)
   with `r`-independent derivative bounds and dyadic support `2^{r-1} / (2 √(m+1)) ≤ ‖p‖ ≤ 2^{r+1}`.
2. Shell-adapted regularization scale `deconvEps m r := 1 / (4 * (m + 1) * (2^{r+1} + 2))` and
   deconvolution weight `deconvWeight4D m r p := dyadicShell4D m r p * (regMult4D m (deconvEps m r) p)⁻¹`.
3. Exact algebraic cancellation `regMult4DCLM m (deconvEps_pos m r) (deconvWeight4DCLM m r ψ) =
   smulLeftCLM (halfSpaceCutoff m) (dyadicShell4DCLM m r ψ)` and arbitrary-order super-polynomial
   dyadic decay `deconvWeight4DCLM_seminorm_decay`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Smooth Euclidean Squared Norm and Dyadic Partition of Unity -/

/-- Smooth Euclidean squared norm `∑ j, ∑ μ, (p j μ)^2` on `Fin m → Momentum`. -/
def normSqConfig4D (m : ℕ) (p : Fin m → Momentum) : ℝ :=
  ∑ j : Fin m, ∑ μ : Fin 4, (p j μ) ^ 2

lemma normSqConfig4D_nonneg (m : ℕ) (p : Fin m → Momentum) : 0 ≤ normSqConfig4D m p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSqConfig4D_smul (m : ℕ) (s : ℝ) (p : Fin m → Momentum) :
    normSqConfig4D m (s • p) = s ^ 2 * normSqConfig4D m p := by
  unfold normSqConfig4D
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
  simp [Pi.smul_apply, mul_pow]

lemma norm_sq_le_normSqConfig4D (m : ℕ) (p : Fin m → Momentum) :
    ‖p‖ ^ 2 ≤ normSqConfig4D m p := by
  by_cases hm : m = 0
  · subst hm; have hp : p = Fin.elim0 := Subsingleton.elim _ _; subst hp
    have h0 : ‖(Fin.elim0 : Fin 0 → Momentum)‖ = 0 := by simp [Pi.norm_def]
    simp [h0, normSqConfig4D]
  · have hle (j : Fin m) (μ : Fin 4) : |p j μ| ^ 2 ≤ normSqConfig4D m p := by
      have h1 : (p j μ) ^ 2 ≤ ∑ ν : Fin 4, (p j ν) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
      have h2 : ∑ ν : Fin 4, (p j ν) ^ 2 ≤ normSqConfig4D m p :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [sq_abs] using h1.trans h2
    have hnorm : ‖p‖ ≤ Real.sqrt (normSqConfig4D m p) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _)]
          exact Real.sqrt_le_sqrt (hle j μ)
    calc ‖p‖ ^ 2 ≤ (Real.sqrt (normSqConfig4D m p)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = normSqConfig4D m p := Real.sq_sqrt (normSqConfig4D_nonneg m p)

lemma normSqConfig4D_le_norm_sq (m : ℕ) (p : Fin m → Momentum) :
    normSqConfig4D m p ≤ 4 * ((m : ℝ) + 1) * ‖p‖ ^ 2 := by
  unfold normSqConfig4D
  calc ∑ j : Fin m, ∑ μ : Fin 4, (p j μ) ^ 2
      ≤ ∑ _j : Fin m, ∑ _μ : Fin 4, ‖p‖ ^ 2 := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun μ _ => by
        rw [← sq_abs]
        have h1 : |p j μ| ≤ ‖p‖ := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (p j) μ).trans (norm_le_pi_norm p j)
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 4 * (m : ℝ) * ‖p‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ 4 * ((m : ℝ) + 1) * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]

lemma contDiff_normSqConfig4D (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (normSqConfig4D m) := by
  unfold normSqConfig4D
  refine ContDiff.sum fun j _ => ContDiff.sum fun μ _ => ?_
  let L : (Fin m → Momentum) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p => p j μ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact L.contDiff.pow 2

/-- Smooth radial cutoff equal to `1` on `normSqConfig4D m p ≤ 1` and `0` on `normSqConfig4D m p ≥ 2`. -/
def cutBall0 (m : ℕ) (p : Fin m → Momentum) : ℂ :=
  ((Real.smoothTransition (2 - normSqConfig4D m p) : ℝ) : ℂ)

lemma contDiff_cutBall0 (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutBall0 m) :=
  Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_normSqConfig4D m)))

lemma cutBall0_eq_one {m : ℕ} {p : Fin m → Momentum} (hp : normSqConfig4D m p ≤ 1) :
    cutBall0 m p = 1 := by
  unfold cutBall0; rw [Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

lemma cutBall0_eq_zero {m : ℕ} {p : Fin m → Momentum} (hp : 2 ≤ normSqConfig4D m p) :
    cutBall0 m p = 0 := by
  unfold cutBall0; rw [Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]

lemma norm_iteratedFDeriv_cutBall0_le (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Fin m → Momentum, ‖iteratedFDeriv ℝ n (cutBall0 m) p‖ ≤ C := by
  have hcont : Continuous (fun p : Fin m → Momentum => ‖iteratedFDeriv ℝ n (cutBall0 m) p‖) :=
    ((contDiff_cutBall0 m).continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin m → Momentum) 2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
  by_cases hp : ‖p‖ ≤ 2
  · have h1 := hC p (by rwa [Metric.mem_closedBall, dist_zero_right])
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · push Not at hp
    have hopen : IsOpen {q : Fin m → Momentum | 2 < ‖q‖} := isOpen_lt continuous_const continuous_norm
    have hev : cutBall0 m =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => cutBall0_eq_zero (by
        have hq' : 2 < ‖q‖ := hq
        have := norm_sq_le_normSqConfig4D m q; nlinarith)
    rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

/-- Rescaled smooth ball cutoff `cutBall4D m r p = cutBall0 m ((2⁻¹)^r • p)`. -/
def cutBall4D (m r : ℕ) (p : Fin m → Momentum) : ℂ :=
  cutBall0 m (((2 : ℝ)⁻¹ ^ r) • p)

lemma contDiff_cutBall4D (m r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutBall4D m r) := by
  let L : (Fin m → Momentum) →L[ℝ] (Fin m → Momentum) := ((2 : ℝ)⁻¹ ^ r) • ContinuousLinearMap.id ℝ _
  exact (contDiff_cutBall0 m).comp L.contDiff

lemma cutBall4D_eq_one {m r : ℕ} {p : Fin m → Momentum} (hp : normSqConfig4D m p ≤ (4 : ℝ) ^ r) :
    cutBall4D m r p = 1 := by
  refine cutBall0_eq_one ?_
  rw [normSqConfig4D_smul]
  have h4 : ((2 : ℝ)⁻¹ ^ r) ^ 2 = ((4 : ℝ) ^ r)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [h4]; exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using hp)

lemma cutBall4D_eq_zero {m r : ℕ} {p : Fin m → Momentum} (hp : 2 * (4 : ℝ) ^ r ≤ normSqConfig4D m p) :
    cutBall4D m r p = 0 := by
  refine cutBall0_eq_zero ?_
  rw [normSqConfig4D_smul]
  have h4 : ((2 : ℝ)⁻¹ ^ r) ^ 2 = ((4 : ℝ) ^ r)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [h4]; exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)

lemma norm_iteratedFDeriv_cutBall4D_le (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (p : Fin m → Momentum), ‖iteratedFDeriv ℝ n (cutBall4D m r) p‖ ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := norm_iteratedFDeriv_cutBall0_le m n
  refine ⟨C, hC_nn, fun r p => ?_⟩
  let L : (Fin m → Momentum) →L[ℝ] (Fin m → Momentum) := ((2 : ℝ)⁻¹ ^ r) • ContinuousLinearMap.id ℝ _
  have hfun : cutBall4D m r = cutBall0 m ∘ ⇑L := rfl
  rw [hfun, L.iteratedFDeriv_comp_right (n := (n : ℕ∞))
    ((contDiff_cutBall0 m).of_le (WithTop.coe_le_coe.mpr le_top)) p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL_le : ‖L‖ ≤ 1 := by
    dsimp only [L]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (2 : ℝ)⁻¹ ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans (by linarith)
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL_le)).trans (hC (L p))

/-- Smooth dyadic shell partition of unity on `Fin m → Momentum`. -/
def dyadicShell4D (m : ℕ) : ℕ → (Fin m → Momentum) → ℂ
  | 0 => cutBall4D m 0
  | r + 1 => fun p => cutBall4D m (r + 1) p - cutBall4D m r p

lemma contDiff_dyadicShell4D (m r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dyadicShell4D m r) := by
  cases r with
  | zero => exact contDiff_cutBall4D m 0
  | succ r => exact (contDiff_cutBall4D m (r + 1)).sub (contDiff_cutBall4D m r)

lemma sum_dyadicShell4D (m R : ℕ) (p : Fin m → Momentum) :
    ∑ r ∈ Finset.range (R + 1), dyadicShell4D m r p = cutBall4D m R p := by
  induction R with
  | zero => simp [dyadicShell4D]
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]; simp [dyadicShell4D]

lemma dyadicShell4D_eq_zero_of_norm_ge {m r : ℕ} {p : Fin m → Momentum}
    (hp : (2 : ℝ) ^ (r + 1) ≤ ‖p‖) : dyadicShell4D m r p = 0 := by
  have hsq : 4 * (4 : ℝ) ^ r ≤ normSqConfig4D m p := by
    have h1 : ((2 : ℝ) ^ (r + 1)) ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
    have h2 : ((2 : ℝ) ^ (r + 1)) ^ 2 = 4 * (4 : ℝ) ^ r := by
      rw [← pow_mul, mul_comm (r + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
    linarith [norm_sq_le_normSqConfig4D m p]
  cases r with
  | zero => exact cutBall4D_eq_zero (by linarith)
  | succ r =>
    simp only [dyadicShell4D]
    have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ (r + 1) := by positivity
    have h1 : cutBall4D m (r + 1) p = 0 := cutBall4D_eq_zero (by linarith)
    have h2 : cutBall4D m r p = 0 := cutBall4D_eq_zero (by
      have : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) r]
      linarith)
    rw [h1, h2, sub_self]

lemma dyadicShell4D_eq_zero_of_norm_le {m r : ℕ} {p : Fin m → Momentum}
    (hp : 4 * ((m : ℝ) + 1) * ‖p‖ ^ 2 ≤ (4 : ℝ) ^ r) : dyadicShell4D m (r + 1) p = 0 := by
  simp only [dyadicShell4D]
  have hns : normSqConfig4D m p ≤ (4 : ℝ) ^ r := (normSqConfig4D_le_norm_sq m p).trans hp
  have hns1 : normSqConfig4D m p ≤ (4 : ℝ) ^ (r + 1) :=
    hns.trans (by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) r])
  rw [cutBall4D_eq_one hns1, cutBall4D_eq_one hns, sub_self]

lemma norm_iteratedFDeriv_dyadicShell4D_le (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (p : Fin m → Momentum), ‖iteratedFDeriv ℝ n (dyadicShell4D m r) p‖ ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := norm_iteratedFDeriv_cutBall4D_le m n
  refine ⟨2 * C, by linarith, fun r p => ?_⟩
  cases r with
  | zero => exact (hC 0 p).trans (by linarith)
  | succ r =>
    change ‖iteratedFDeriv ℝ n (cutBall4D m (r + 1) - cutBall4D m r) p‖ ≤ 2 * C
    rw [iteratedFDeriv_sub_apply ((contDiff_cutBall4D m (r + 1)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      ((contDiff_cutBall4D m r).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    exact (norm_sub_le _ _).trans (by linarith [hC (r + 1) p, hC r p])

lemma hasTemperateGrowth_dyadicShell4D (m r : ℕ) : Function.HasTemperateGrowth (dyadicShell4D m r) := by
  refine ⟨contDiff_dyadicShell4D m r, fun n => ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := norm_iteratedFDeriv_dyadicShell4D_le m n
  exact ⟨0, C, fun p => by simpa using hC r p⟩

/-- Multiplication CLM on `SchwartzConfig m` by `dyadicShell4D m r`. -/
def dyadicShell4DCLM (m r : ℕ) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  SchwartzMap.smulLeftCLM ℂ (dyadicShell4D m r)

/-! ### Shell-Adapted Scale `deconvEps` and Deconvolution Weight `deconvWeight4D` -/

/-- Shell-adapted regularization scale `ε_r = 1 / (4 (m + 1) (2^{r+1} + 2)) ∈ (0, 1]`. -/
def deconvEps (m r : ℕ) : ℝ :=
  1 / (4 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (r + 1) + 2))

lemma deconvEps_pos (m r : ℕ) : 0 < deconvEps m r := by unfold deconvEps; positivity

lemma deconvEps_le_one (m r : ℕ) : deconvEps m r ≤ 1 := by
  unfold deconvEps
  rw [div_le_one (by positivity)]
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) + 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r + 1)]
  nlinarith

lemma deconvEps_inv_le (m r : ℕ) : (deconvEps m r)⁻¹ ≤ 16 * ((m : ℝ) + 1) * (2 : ℝ) ^ r := by
  unfold deconvEps
  rw [one_div, inv_inv]
  have h1 : (2 : ℝ) ^ (r + 1) + 2 ≤ 4 * (2 : ℝ) ^ r := by
    rw [pow_succ]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    linarith
  have hm : 0 ≤ 4 * ((m : ℝ) + 1) := by positivity
  calc 4 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (r + 1) + 2)
      ≤ 4 * ((m : ℝ) + 1) * (4 * (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left h1 hm
    _ = 16 * ((m : ℝ) + 1) * (2 : ℝ) ^ r := by ring

/-- Deconvolution weight `dyadicShell4D m r * (regMult4D m (deconvEps m r))⁻¹`. -/
def deconvWeight4D (m r : ℕ) (p : Fin m → Momentum) : ℂ :=
  dyadicShell4D m r p * (regMult4D m (deconvEps m r) p)⁻¹

private lemma regMult4D_deconvEps_lower (m r : ℕ) {p : Fin m → Momentum}
    (hp : p ∈ Metric.ball (0 : Fin m → Momentum) ((2 : ℝ) ^ (r + 1) + 1)) :
    ((1 / 2 : ℝ) ^ (3 * (m + 1) + 1)) ≤ ‖regMult4D m (deconvEps m r) p‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  refine regMult4D_lower_bound (deconvEps_pos m r) (by positivity) ?_ hp.le
  unfold deconvEps
  have hpos : (0 : ℝ) < 4 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (r + 1) + 2) := by positivity
  rw [show (2 : ℝ) ^ (r + 1) + 1 + 1 = (2 : ℝ) ^ (r + 1) + 2 by ring, one_div_mul_cancel hpos.ne']

private lemma regMult4D_deconvEps_deriv_le (m r k : ℕ) {p : Fin m → Momentum}
    (hp : p ∈ Metric.ball (0 : Fin m → Momentum) ((2 : ℝ) ^ (r + 1) + 1)) :
    ‖iteratedFDeriv ℝ k (regMult4D m (deconvEps m r)) p‖ ≤ (5 * (m : ℝ)) ^ k * Real.exp 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  refine (norm_iteratedFDeriv_regMult4D_ball_le (deconvEps_pos m r) k hp.le).trans ?_
  have h1 : 5 * (m : ℝ) * deconvEps m r ≤ 5 * (m : ℝ) :=
    mul_le_of_le_one_right (by positivity) (deconvEps_le_one m r)
  have h2 : 2 * (m : ℝ) * deconvEps m r * ((2 : ℝ) ^ (r + 1) + 1) ≤ 1 := by
    unfold deconvEps
    have hpos : (0 : ℝ) < 4 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (r + 1) + 2) := by positivity
    rw [show 2 * (m : ℝ) * (1 / (4 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (r + 1) + 2))) * ((2 : ℝ) ^ (r + 1) + 1) =
        (2 * (m : ℝ) * ((2 : ℝ) ^ (r + 1) + 1)) / (4 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (r + 1) + 2)) by ring,
      div_le_one hpos]
    have h1' : (2 : ℝ) ^ (r + 1) + 1 ≤ (2 : ℝ) ^ (r + 1) + 2 := by linarith
    have h2' : 2 * (m : ℝ) ≤ 4 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r + 1)]
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (by positivity) (deconvEps_pos m r).le) h1 k)
    (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)

lemma contDiff_deconvWeight4D (m r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (deconvWeight4D m r) := by
  rw [contDiff_iff_contDiffAt]; intro p
  by_cases hp : ‖p‖ < (2 : ℝ) ^ (r + 1) + 1
  · have hmem : p ∈ Metric.ball (0 : Fin m → Momentum) ((2 : ℝ) ^ (r + 1) + 1) := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hne : regMult4D m (deconvEps m r) p ≠ 0 := fun h0 => by
      have hge := regMult4D_deconvEps_lower m r hmem
      rw [h0, norm_zero] at hge; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (3 * (m + 1) + 1)]
    exact ((contDiff_dyadicShell4D m r).contDiffAt).mul (((contDiff_regMult4D (deconvEps_pos m r)).contDiffAt).inv hne)
  · push Not at hp
    have hopen : IsOpen {q : Fin m → Momentum | (2 : ℝ) ^ (r + 1) < ‖q‖} :=
      isOpen_lt continuous_const continuous_norm
    have hlt : (2 : ℝ) ^ (r + 1) < ‖p‖ := by linarith
    have hev : deconvWeight4D m r =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun q hq => by
        simp [deconvWeight4D, dyadicShell4D_eq_zero_of_norm_ge hq.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Uniform `r`-independent derivative bound on `deconvWeight4D m r`. -/
theorem norm_iteratedFDeriv_deconvWeight4D_le (m n : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (r : ℕ) (p : Fin m → Momentum),
      ‖iteratedFDeriv ℝ n (deconvWeight4D m r) p‖ ≤ W := by
  choose S hS_nn hS using fun i : ℕ => norm_iteratedFDeriv_dyadicShell4D_le m i
  choose B hB_nn hB using fun j : ℕ =>
    norm_iteratedFDeriv_inv_le (E := Fin m → Momentum) ((1 / 2 : ℝ) ^ (3 * (m + 1) + 1)) (by positivity)
      (fun k => (5 * (m : ℝ)) ^ k * Real.exp 1) (fun k => by positivity) j
  let W : ℝ := ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * S i * B (n - i)
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hS_nn i)) (hB_nn _)
  refine ⟨W, hW_nn, fun r p => ?_⟩
  by_cases hp : ‖p‖ < (2 : ℝ) ^ (r + 1) + 1
  · let U : Set (Fin m → Momentum) := Metric.ball 0 ((2 : ℝ) ^ (r + 1) + 1)
    have hmem : p ∈ U := by rwa [Metric.mem_ball, dist_zero_right]
    have hne : ∀ q ∈ U, regMult4D m (deconvEps m r) q ≠ 0 := fun q hq h0 => by
      have hge := regMult4D_deconvEps_lower m r hq
      rw [h0, norm_zero] at hge; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (3 * (m + 1) + 1)]
    have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (regMult4D m (deconvEps m r) q)⁻¹) U :=
      (contDiff_regMult4D (deconvEps_pos m r)).contDiffOn.inv hne
    rw [← iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hmem]
    have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
      (f := dyadicShell4D m r) (g := fun q => (regMult4D m (deconvEps m r) q)⁻¹)
      (contDiff_dyadicShell4D m r).contDiffOn hinv_cd Metric.isOpen_ball.uniqueDiffOn hmem
      (WithTop.coe_le_coe.mpr le_top)
    refine hleib.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hmem,
      iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hmem]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hS i r p) (Nat.cast_nonneg _))
      (hB (n - i) U Metric.isOpen_ball (regMult4D m (deconvEps m r))
        (contDiff_regMult4D (deconvEps_pos m r)).contDiffOn
        (fun q hq => regMult4D_deconvEps_lower m r hq)
        (fun k q hq => regMult4D_deconvEps_deriv_le m r k hq) p hmem)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hS_nn i))
  · push Not at hp
    have hopen : IsOpen {q : Fin m → Momentum | (2 : ℝ) ^ (r + 1) < ‖q‖} :=
      isOpen_lt continuous_const continuous_norm
    have hlt : (2 : ℝ) ^ (r + 1) < ‖p‖ := by linarith
    have hev : deconvWeight4D m r =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun q hq => by
        simp [deconvWeight4D, dyadicShell4D_eq_zero_of_norm_ge hq.le]
    rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hW_nn

lemma hasTemperateGrowth_deconvWeight4D (m r : ℕ) : Function.HasTemperateGrowth (deconvWeight4D m r) := by
  refine ⟨contDiff_deconvWeight4D m r, fun n => ?_⟩
  obtain ⟨W, _, hW⟩ := norm_iteratedFDeriv_deconvWeight4D_le m n
  exact ⟨0, W, fun p => by simpa using hW r p⟩

/-- Multiplication CLM on `SchwartzConfig m` by `deconvWeight4D m r`. -/
def deconvWeight4DCLM (m r : ℕ) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  SchwartzMap.smulLeftCLM ℂ (deconvWeight4D m r)

lemma regMult4DCLM_deconvWeight4DCLM (m r : ℕ) (ψ : SchwartzConfig m) :
    regMult4DCLM m (deconvEps_pos m r) (deconvWeight4DCLM m r ψ) =
      SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) (dyadicShell4DCLM m r ψ) := by
  ext p
  rw [regMult4DCLM_apply, deconvWeight4DCLM, dyadicShell4DCLM,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_deconvWeight4D m r),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_dyadicShell4D m r),
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  by_cases hp : ‖p‖ < (2 : ℝ) ^ (r + 1) + 1
  · have hmem : p ∈ Metric.ball (0 : Fin m → Momentum) ((2 : ℝ) ^ (r + 1) + 1) := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hne : regMult4D m (deconvEps m r) p ≠ 0 := fun h0 => by
      have hge := regMult4D_deconvEps_lower m r hmem
      rw [h0, norm_zero] at hge; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (3 * (m + 1) + 1)]
    unfold deconvWeight4D
    calc halfSpaceCutoff m p * regMult4D m (deconvEps m r) p *
            (dyadicShell4D m r p * (regMult4D m (deconvEps m r) p)⁻¹ * ψ p)
        = halfSpaceCutoff m p * (regMult4D m (deconvEps m r) p * (regMult4D m (deconvEps m r) p)⁻¹) *
            (dyadicShell4D m r p * ψ p) := by ring
      _ = halfSpaceCutoff m p * (dyadicShell4D m r p * ψ p) := by rw [mul_inv_cancel₀ hne, mul_one]
  · push Not at hp
    have h0 : dyadicShell4D m r p = 0 := dyadicShell4D_eq_zero_of_norm_ge (by linarith)
    simp [deconvWeight4D, h0]

/-- Arbitrary-order dyadic decay of Schwartz seminorms of `deconvWeight4DCLM m r ψ`! -/
theorem deconvWeight4DCLM_seminorm_decay (m D K N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (ψ : SchwartzConfig m),
      SchwartzMap.seminorm ℂ K N (deconvWeight4DCLM m r ψ) ≤
        C * ((2 : ℝ)⁻¹ ^ r) ^ D *
          ∑ i ∈ Finset.range (N + 1), (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ) := by
  choose W hW_nn hW using fun j : ℕ => norm_iteratedFDeriv_deconvWeight4D_le m j
  let α : ℝ := (4 * ((m : ℝ) + 1)) ^ D
  let C : ℝ := α * ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * W (N - i)
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hW_nn _))
  refine ⟨C, hC_nn, fun r ψ => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ K N _
    (mul_nonneg (mul_nonneg hC_nn (by positivity))
      (Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) fun p => ?_
  have hfn : (⇑(deconvWeight4DCLM m r ψ) : (Fin m → Momentum) → ℂ) = fun q => ψ q * deconvWeight4D m r q := by
    funext q; unfold deconvWeight4DCLM
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_deconvWeight4D m r), smul_eq_mul, mul_comm]
  rw [hfn]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
    (f := ⇑ψ) (g := deconvWeight4D m r) (ψ.smooth ⊤) (contDiff_deconvWeight4D m r) p (WithTop.coe_le_coe.mpr le_top)
  cases r with
  | zero =>
    have hα1 : (1 : ℝ) ≤ α := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    simp only [pow_zero, one_pow, mul_one]
    calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => ψ q * deconvWeight4D m 0 q) p‖
        ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
            ‖iteratedFDeriv ℝ i ψ p‖ * ‖iteratedFDeriv ℝ (N - i) (deconvWeight4D m 0) p‖ :=
          mul_le_mul_of_nonneg_left hleib (by positivity)
      _ = ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
            ‖iteratedFDeriv ℝ (N - i) (deconvWeight4D m 0) p‖ * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range (N + 1), ((Nat.choose N i : ℝ) * W (N - i)) *
            (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul (mul_le_mul_of_nonneg_left (hW (N - i) 0 p) (Nat.cast_nonneg _))
              ((SchwartzMap.le_seminorm ℂ K i ψ p).trans (le_add_of_nonneg_right (apply_nonneg _ _)))
              (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hW_nn _))
      _ ≤ (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * W (N - i)) *
            (∑ i ∈ Finset.range (N + 1), (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hi)
            (mul_nonneg (Nat.cast_nonneg _) (hW_nn _))
      _ ≤ C * ∑ i ∈ Finset.range (N + 1), (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (hW_nn _)) hα1)
            (Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  | succ r =>
    by_cases hp : (4 : ℝ) ^ r ≤ 4 * ((m : ℝ) + 1) * ‖p‖ ^ 2
    · have hscale : (1 : ℝ) ≤ α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D * ‖p‖ ^ D := by
        have h1 : (2 : ℝ) ^ r ≤ 2 * ((m : ℝ) + 1) * ‖p‖ := by
          have hsq : ((2 : ℝ) ^ r) ^ 2 ≤ (2 * ((m : ℝ) + 1) * ‖p‖) ^ 2 := by
            have h4 : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h4, mul_pow, mul_pow]
            have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            nlinarith [sq_nonneg ‖p‖]
          exact le_of_sq_le_sq hsq (by positivity)
        have h2 : (1 : ℝ) ≤ (4 * ((m : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ (r + 1)) * ‖p‖ := by
          have hinv : (2 : ℝ)⁻¹ ^ (r + 1) = ((2 : ℝ) ^ (r + 1))⁻¹ := inv_pow 2 (r + 1)
          rw [hinv, pow_succ]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ r * 2 := by positivity
          calc (1 : ℝ) = ((2 : ℝ) ^ r * 2) * ((2 : ℝ) ^ r * 2)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
            _ ≤ (4 * ((m : ℝ) + 1) * ‖p‖) * ((2 : ℝ) ^ r * 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
            _ = (4 * ((m : ℝ) + 1)) * ((2 : ℝ) ^ r * 2)⁻¹ * ‖p‖ := by ring
        calc (1 : ℝ) = 1 ^ D := (one_pow D).symm
          _ ≤ ((4 * ((m : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ (r + 1)) * ‖p‖) ^ D := pow_le_pow_left₀ zero_le_one h2 D
          _ = α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D * ‖p‖ ^ D := by rw [mul_pow, mul_pow]
      calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => ψ q * deconvWeight4D m (r + 1) q) p‖
          ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
              ‖iteratedFDeriv ℝ i ψ p‖ * ‖iteratedFDeriv ℝ (N - i) (deconvWeight4D m (r + 1)) p‖ :=
            mul_le_mul_of_nonneg_left hleib (by positivity)
        _ = ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
              ‖iteratedFDeriv ℝ (N - i) (deconvWeight4D m (r + 1)) p‖ * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (N + 1), ((Nat.choose N i : ℝ) * W (N - i)) *
              (α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D * (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ)) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul (mul_le_mul_of_nonneg_left (hW (N - i) (r + 1) p) (Nat.cast_nonneg _)) ?_
                (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hW_nn _))
            calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖
                = 1 * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖) := (one_mul _).symm
              _ ≤ (α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D * ‖p‖ ^ D) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖) :=
                  mul_le_mul_of_nonneg_right hscale (by positivity)
              _ = α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D * (‖p‖ ^ (K + D) * ‖iteratedFDeriv ℝ i ψ p‖) := by rw [pow_add]; ring
              _ ≤ α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D * (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ) :=
                  mul_le_mul_of_nonneg_left
                    ((SchwartzMap.le_seminorm ℂ (K + D) i ψ p).trans (le_add_of_nonneg_left (apply_nonneg _ _)))
                    (by positivity)
        _ ≤ C * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D *
              ∑ i ∈ Finset.range (N + 1), (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ) := by
            have hstep : ∀ i ∈ Finset.range (N + 1),
                ((Nat.choose N i : ℝ) * W (N - i)) *
                  (α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D * (SchwartzMap.seminorm ℂ K i ψ + SchwartzMap.seminorm ℂ (K + D) i ψ)) ≤
                ((Nat.choose N i : ℝ) * W (N - i)) *
                  (α * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ D *
                    ∑ j ∈ Finset.range (N + 1), (SchwartzMap.seminorm ℂ K j ψ + SchwartzMap.seminorm ℂ (K + D) j ψ)) :=
              fun i hi => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hi) (by positivity))
                (mul_nonneg (Nat.cast_nonneg _) (hW_nn _))
            refine (Finset.sum_le_sum hstep).trans_eq ?_
            rw [← Finset.sum_mul]; dsimp only [C]; ring
    · push Not at hp
      have hopen : IsOpen {q : Fin m → Momentum | 4 * ((m : ℝ) + 1) * ‖q‖ ^ 2 < (4 : ℝ) ^ r} :=
        isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const
      have hev : (fun q => ψ q * deconvWeight4D m (r + 1) q) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
          simp [deconvWeight4D, dyadicShell4D_eq_zero_of_norm_le hq.le]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hC_nn (by positivity))
        (Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

/-- Partial sums of the dyadic partition of unity `∑_{r=0}^R dyadicShell4DCLM m r ψ` converge to `ψ`
in `SchwartzConfig m` as `R → ∞`! -/
theorem tendsto_sum_dyadicShell4DCLM (m : ℕ) (ψ : SchwartzConfig m) :
    Tendsto (fun R : ℕ => ∑ r ∈ Finset.range (R + 1), dyadicShell4DCLM m r ψ) atTop (𝓝 ψ) := by
  rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
  intro ⟨K, N⟩ ε hε
  choose C_i hCi_nn hCi using fun j : ℕ => norm_iteratedFDeriv_cutBall4D_le m j
  let A : ℝ := 2 * ((m : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
    (C_i (N - i) + 1) * SchwartzMap.seminorm ℂ (K + 1) i ψ
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [hCi_nn (N - i)])) (apply_nonneg _ _))
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (A / ε)
  refine Filter.eventually_atTop.mpr ⟨R₀, fun R hR => ?_⟩
  have hsem : SchwartzMap.seminorm ℂ K N ((∑ r ∈ Finset.range (R + 1), dyadicShell4DCLM m r ψ) - ψ) ≤
      A * ((2 : ℝ)⁻¹ ^ R) := by
    refine SchwartzMap.seminorm_le_bound ℂ K N _ (mul_nonneg hA_nn (by positivity)) fun p => ?_
    have hfn : (⇑((∑ r ∈ Finset.range (R + 1), dyadicShell4DCLM m r ψ) - ψ) : (Fin m → Momentum) → ℂ) =
        fun q => ψ q * (cutBall4D m R q - 1) := by
      funext q
      change (∑ r ∈ Finset.range (R + 1), dyadicShell4DCLM m r ψ) q - ψ q = _
      rw [sum_apply]
      have hterm (r : ℕ) : dyadicShell4DCLM m r ψ q = dyadicShell4D m r q * ψ q := by
        unfold dyadicShell4DCLM
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_dyadicShell4D m r), smul_eq_mul]
      simp_rw [hterm, ← Finset.sum_mul, sum_dyadicShell4D]; ring
    rw [hfn]
    by_cases hp : (4 : ℝ) ^ R ≤ 4 * ((m : ℝ) + 1) * ‖p‖ ^ 2
    · have hscale : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ R) * ‖p‖ := by
        have hsq : ((2 : ℝ) ^ R) ^ 2 ≤ (2 * ((m : ℝ) + 1) * ‖p‖) ^ 2 := by
          have h4 : ((2 : ℝ) ^ R) ^ 2 = (4 : ℝ) ^ R := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4, mul_pow, mul_pow]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith [sq_nonneg ‖p‖]
        have h1 : (2 : ℝ) ^ R ≤ 2 * ((m : ℝ) + 1) * ‖p‖ := le_of_sq_le_sq hsq (by positivity)
        rw [inv_pow]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
        calc (1 : ℝ) = (2 : ℝ) ^ R * ((2 : ℝ) ^ R)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
          _ ≤ (2 * ((m : ℝ) + 1) * ‖p‖) * ((2 : ℝ) ^ R)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
          _ = 2 * ((m : ℝ) + 1) * ((2 : ℝ) ^ R)⁻¹ * ‖p‖ := by ring
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun q => cutBall4D m R q - 1) := (contDiff_cutBall4D m R).sub contDiff_const
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
        (f := ⇑ψ) (g := fun q => cutBall4D m R q - 1) (ψ.smooth ⊤) hcd p (WithTop.coe_le_coe.mpr le_top)
      have hsub_bd (j : ℕ) : ‖iteratedFDeriv ℝ j (fun q => cutBall4D m R q - 1) p‖ ≤ C_i j + 1 := by
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          exact (norm_sub_le _ _).trans (by simpa [norm_iteratedFDeriv_zero] using add_le_add_right (hCi 0 R p) 1)
        | succ j =>
          rw [show (fun q => cutBall4D m R q - 1) = cutBall4D m R - fun _ => (1 : ℂ) from rfl,
            iteratedFDeriv_sub_apply ((contDiff_cutBall4D m R).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
              (contDiff_const.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, sub_zero]
          linarith [hCi (j + 1) R p]
      calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => ψ q * (cutBall4D m R q - 1)) p‖
          ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
              ‖iteratedFDeriv ℝ i ψ p‖ * ‖iteratedFDeriv ℝ (N - i) (fun q => cutBall4D m R q - 1) p‖ :=
            mul_le_mul_of_nonneg_left hleib (by positivity)
        _ = ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) *
              ‖iteratedFDeriv ℝ (N - i) (fun q => cutBall4D m R q - 1) p‖ * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * (C_i (N - i) + 1) *
              (2 * ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ R) * SchwartzMap.seminorm ℂ (K + 1) i ψ) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul (mul_le_mul_of_nonneg_left (hsub_bd (N - i)) (Nat.cast_nonneg _)) ?_
                (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by linarith [hCi_nn (N - i)]))
            calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖
                = 1 * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖) := (one_mul _).symm
              _ ≤ (2 * ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ R) * ‖p‖) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖) :=
                  mul_le_mul_of_nonneg_right hscale (by positivity)
              _ = 2 * ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ R) * (‖p‖ ^ (K + 1) * ‖iteratedFDeriv ℝ i ψ p‖) := by rw [pow_succ]; ring
              _ ≤ 2 * ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ R) * SchwartzMap.seminorm ℂ (K + 1) i ψ :=
                  mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (K + 1) i ψ p) (by positivity)
        _ = A * ((2 : ℝ)⁻¹ ^ R) := by
            dsimp only [A]; rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
    · push Not at hp
      have hopen : IsOpen {q : Fin m → Momentum | 4 * ((m : ℝ) + 1) * ‖q‖ ^ 2 < (4 : ℝ) ^ R} :=
        isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const
      have hev : (fun q => ψ q * (cutBall4D m R q - 1)) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
          have h1 : cutBall4D m R q = 1 := cutBall4D_eq_one ((normSqConfig4D_le_norm_sq m q).trans hq.le)
          simp [h1]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg hA_nn (by positivity)
  have h2R : (R : ℝ) < (2 : ℝ) ^ R := by
    have hlt : R < 2 ^ R := Nat.lt_two_pow_self
    exact_mod_cast hlt
  have hR_gt : A / ε < (2 : ℝ) ^ R := lt_of_lt_of_le hR₀ (by exact_mod_cast hR) |>.trans h2R
  have hlt : A * ((2 : ℝ)⁻¹ ^ R) < ε := by
    rw [inv_pow, mul_inv_lt_iff₀ (by positivity)]
    exact (div_lt_iff₀ hε).mp hR_gt |> lt_of_lt_of_eq <| mul_comm _ _
  exact hsem.trans_lt hlt

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
