/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.TimeLaplaceDist4D

/-!
# Euclidean Exponential-Wave Schwartz Functions on the Energy Half-Space

Constructs the smooth half-space cutoff `halfSpaceCutoff m` (equal to `1` on `{p | ∀ j, -1 ≤ p j 0}`
and `0` outside `{p | ∀ j, -2 ≤ p j 0}`), the energy-exponential phase `timeExpPhaseCLM`, and the
Euclidean exponential-wave Schwartz test function `euclidWaveSchwartz m w hw g` for
`w ∈ RightPolytube (Fin m)` and spatial Schwartz functions `g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ`:

1. `halfSpace_dist_smulLeft_cutoff`: any tempered distribution supported in `HalfSpaceConfig m`
   is invariant under multiplication by `halfSpaceCutoff m`.
2. `regMomDist4D_eval_euclidWave`:
   `regMomDist4D E m hε hε1 (euclidWaveSchwartz m w hw g) = ∫ y, g y * regTube4D E m ε hε w y`.
3. `euclidWaveSchwartz_exp_weighted_deriv_bound`: weighted derivative bound absorbing
   `exp ((r₀ / 2) * ∑ |p j 0|)` against the exponential decay of `euclidWaveSchwartz m w₀ hw₀ g`.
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
open scoped BigOperators Classical FourierTransform

noncomputable section

/-! ### Smooth Half-Space Cutoff `halfSpaceCutoff` -/

/-- Smooth 1D cutoff equal to `1` on `[-1, ∞)` and `0` on `(-∞, -2]`. -/
def halfLineCutoff (t : ℝ) : ℝ := Real.smoothTransition (t + 2)

lemma halfLineCutoff_eq_one {t : ℝ} (ht : -1 ≤ t) : halfLineCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma halfLineCutoff_eq_zero {t : ℝ} (ht : t ≤ -2) : halfLineCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma hasTemperateGrowth_halfLineCutoff : Function.HasTemperateGrowth halfLineCutoff := by
  have hlin : Function.HasTemperateGrowth (fun t : ℝ => t + 2) :=
    Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const 2)
  exact hasTemperateGrowth_smoothTransition.comp hlin

/-- Smooth `m`-variable half-space cutoff `p ↦ ∏ j, halfLineCutoff (p j 0)`. -/
def halfSpaceCutoff (m : ℕ) (p : Fin m → Momentum) : ℂ :=
  ∏ j : Fin m, ((halfLineCutoff (p j 0) : ℝ) : ℂ)

lemma halfSpaceCutoff_eq_one {m : ℕ} {p : Fin m → Momentum} (hp : ∀ j : Fin m, -1 ≤ p j 0) :
    halfSpaceCutoff m p = 1 :=
  Finset.prod_eq_one fun j _ => by rw [halfLineCutoff_eq_one (hp j), Complex.ofReal_one]

lemma halfSpaceCutoff_eq_zero_of_le {m : ℕ} {p : Fin m → Momentum} {j₀ : Fin m} (hj₀ : p j₀ 0 ≤ -2) :
    halfSpaceCutoff m p = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [halfLineCutoff_eq_zero hj₀, Complex.ofReal_zero])

lemma hasTemperateGrowth_halfSpaceCutoff (m : ℕ) :
    Function.HasTemperateGrowth (halfSpaceCutoff m) := by
  have h1 (j : Fin m) : Function.HasTemperateGrowth
      (fun p : Fin m → Momentum => ((halfLineCutoff (p j 0) : ℝ) : ℂ)) := by
    let proj : (Fin m → Momentum) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun p => p j 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_halfLineCutoff.comp proj.hasTemperateGrowth)
  have hprod : ∀ s : Finset (Fin m), Function.HasTemperateGrowth
      (fun p : Fin m → Momentum => ∏ j ∈ s, ((halfLineCutoff (p j 0) : ℝ) : ℂ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Function.HasTemperateGrowth.const]
    | insert a t ha ih =>
      have heq : (fun p : Fin m → Momentum => ∏ j ∈ insert a t, ((halfLineCutoff (p j 0) : ℝ) : ℂ)) =
          fun p => ((halfLineCutoff (p a 0) : ℝ) : ℂ) * ∏ j ∈ t, ((halfLineCutoff (p j 0) : ℝ) : ℂ) :=
        funext fun p => Finset.prod_insert ha
      rw [heq]; exact (h1 a).mul ih
  exact hprod Finset.univ

/-- A tempered distribution supported in `HalfSpaceConfig m` is invariant under multiplying by
`halfSpaceCutoff m`. -/
lemma halfSpace_dist_smulLeft_cutoff {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : ∀ ψ : SchwartzConfig m, Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m) → T ψ = 0)
    (ψ : SchwartzConfig m) :
    T (SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ) = T ψ := by
  rw [← sub_eq_zero, ← map_sub]
  refine hsupp _ ?_
  let U : Set (Fin m → Momentum) := {p : Fin m → Momentum | ∀ j : Fin m, -1 < p j 0}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ j : Fin m, {p : Fin m → Momentum | -1 < p j 0} := by ext p; simp [U]
    rw [heq]; exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply j))
  have hU_zero : ∀ p ∈ U, (SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ - ψ) p = 0 := fun p hp => by
    change SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ p - ψ p = 0
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m),
      smul_eq_mul, halfSpaceCutoff_eq_one (fun j => (hp j).le), one_mul, sub_self]
  refine Set.disjoint_left.mpr fun p hp_tsupp hp_hs => ?_
  have hsub : Function.support (⇑(SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ - ψ)) ⊆ Uᶜ :=
    fun q hq hqU => hq (hU_zero q hqU)
  exact closure_minimal hsub hU_open.isClosed_compl hp_tsupp fun j => by linarith [hp_hs j]

/-! ### Energy-Exponential Phase and Decay Helpers -/

/-- Continuous `ℝ`-linear energy-exponential phase `p ↦ -∑ j, w j * p j 0`. -/
def timeExpPhaseCLM {m : ℕ} (w : Fin m → ℂ) : (Fin m → Momentum) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => -∑ j : Fin m, w j * (p j 0 : ℂ)
      map_add' := fun p q => by
        simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib, neg_add]
      map_smul' := fun r p => by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        rw [mul_neg, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ => by ring }

lemma timeExpPhaseCLM_apply {m : ℕ} (w : Fin m → ℂ) (p : Fin m → Momentum) :
    timeExpPhaseCLM w p = -∑ j : Fin m, w j * (p j 0 : ℂ) := rfl

lemma timeExpPhaseCLM_add {m : ℕ} (w₁ w₂ : Fin m → ℂ) (p : Fin m → Momentum) :
    timeExpPhaseCLM (w₁ + w₂) p = timeExpPhaseCLM w₁ p + timeExpPhaseCLM w₂ p := by
  simp only [timeExpPhaseCLM_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]

lemma timeExpPhaseCLM_smul {m : ℕ} (c : ℂ) (w : Fin m → ℂ) (p : Fin m → Momentum) :
    timeExpPhaseCLM (c • w) p = c * timeExpPhaseCLM w p := by
  simp only [timeExpPhaseCLM_apply, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ => by ring

lemma opNorm_timeExpPhaseCLM_le {m : ℕ} (w : Fin m → ℂ) :
    ‖timeExpPhaseCLM w‖ ≤ (m : ℝ) * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [timeExpPhaseCLM_apply, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin m, ‖w j * (p j 0 : ℂ)‖
      ≤ ∑ _j : Fin m, (‖w‖ * ‖p‖) := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (norm_le_pi_norm w j) ((norm_le_pi_norm (p j) 0).trans (norm_le_pi_norm p j))
          (norm_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * ‖w‖ * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma norm_timeExpPhaseCLM_apply_le {m : ℕ} (w : Fin m → ℂ) (p : Fin m → Momentum) :
    ‖timeExpPhaseCLM w p‖ ≤ (∑ j : Fin m, |p j 0|) * ‖w‖ := by
  rw [timeExpPhaseCLM_apply, norm_neg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (abs_nonneg _)

/-- Uniform bound on `(1 + |t|)^k * exp (-c * t)` for `c > 0` and `t ≥ -2`. -/
lemma one_add_abs_pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, -2 ≤ t → (1 + |t|) ^ k * Real.exp (-c * t) ≤ C := by
  have hfac : ∀ u : ℝ, 0 ≤ u → u ^ k * Real.exp (-c * u) ≤ (k.factorial : ℝ) / c ^ k := fun u hu => by
    have h1 : (c * u) ^ k ≤ Real.exp (c * u) * (k.factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (c * u) (mul_nonneg hc.le hu) k)
    have h2 : u ^ k ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * u) := by
      rw [mul_pow] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc k)]; linarith
    calc u ^ k * Real.exp (-c * u)
        ≤ (((k.factorial : ℝ) / c ^ k) * Real.exp (c * u)) * Real.exp (-c * u) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = ((k.factorial : ℝ) / c ^ k) * (Real.exp (c * u) * Real.exp (-(c * u))) := by ring_nf
      _ = (k.factorial : ℝ) / c ^ k := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  let C : ℝ := Real.exp (3 * c) * ((3 : ℝ) ^ k * ((k.factorial : ℝ) / c ^ k) + (3 : ℝ) ^ k)
  refine ⟨C, by positivity, fun t ht => ?_⟩
  by_cases ht0 : 0 ≤ t
  · rw [abs_of_nonneg ht0]
    have hpow : (1 + t) ^ k ≤ (2 : ℝ) ^ k * (1 + t ^ k) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · exact (pow_le_pow_left₀ (by linarith) (by linarith) k).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht0 k]))
      · exact (pow_le_pow_left₀ (by linarith) (by linarith) k).trans_eq (mul_pow 2 t k) |>.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hmul : (1 + t) ^ k * Real.exp (-c * t) ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) := by
      calc (1 + t) ^ k * Real.exp (-c * t)
          ≤ (2 : ℝ) ^ k * (1 + t ^ k) * Real.exp (-c * t) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (2 : ℝ) ^ k * (Real.exp (-c * t) + t ^ k * Real.exp (-c * t)) := by ring
        _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) :=
            mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_one_iff.mpr (by nlinarith)) (hfac t ht0)) (by positivity)
    calc (1 + t) ^ k * Real.exp (-c * t)
        ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) := hmul
      _ ≤ (3 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by positivity)
      _ = 1 * ((3 : ℝ) ^ k * ((k.factorial : ℝ) / c ^ k) + (3 : ℝ) ^ k) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (by positivity)
  · push Not at ht0
    have habs : 1 + |t| ≤ 3 := by rw [abs_of_neg ht0]; linarith
    calc (1 + |t|) ^ k * Real.exp (-c * t)
        ≤ (3 : ℝ) ^ k * Real.exp (3 * c) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) habs k) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ C := by dsimp only [C]; nlinarith [Real.exp_pos (3 * c), show (0 : ℝ) ≤ (3 : ℝ) ^ k * ((k.factorial : ℝ) / c ^ k) by positivity]

lemma norm_one_add_le_space_prod_time {m : ℕ} (p : Fin m → Momentum) :
    1 + ‖p‖ ≤ (1 + ‖fun j (a : Fin 3) => p j a.succ‖) * ∏ j : Fin m, (1 + |p j 0|) := by
  have hle : ‖p‖ ≤ ‖fun j (a : Fin 3) => p j a.succ‖ + ∑ j : Fin m, |p j 0| := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))).mpr fun μ => ?_
    refine Fin.cases ?_ (fun a => ?_) μ
    · have h1 : ‖p j 0‖ ≤ ∑ j' : Fin m, |p j' 0| := by
        simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun j' : Fin m => |p j' 0|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [norm_nonneg (fun j (a : Fin 3) => p j a.succ)]
    · have h1 : ‖p j a.succ‖ ≤ ‖fun j (a : Fin 3) => p j a.succ‖ :=
        (norm_le_pi_norm (fun a' : Fin 3 => p j a'.succ) a).trans
          (norm_le_pi_norm (fun j' (a' : Fin 3) => p j' a'.succ) j)
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (j' : Fin m) _ => abs_nonneg (p j' 0)]
  have hprod : 1 + ∑ j : Fin m, |p j 0| ≤ ∏ j : Fin m, (1 + |p j 0|) :=
    one_add_sum_le_prod_one_add Finset.univ (fun j => |p j 0|) (fun _ _ => abs_nonneg _)
  have h1 : 1 + ‖p‖ ≤ (1 + ‖fun j (a : Fin 3) => p j a.succ‖) + ∑ j : Fin m, |p j 0| := by linarith
  have h2 : (1 + ‖fun j (a : Fin 3) => p j a.succ‖) + ∑ j : Fin m, |p j 0| ≤
      (1 + ‖fun j (a : Fin 3) => p j a.succ‖) * (1 + ∑ j : Fin m, |p j 0|) := by
    nlinarith [norm_nonneg (fun j (a : Fin 3) => p j a.succ),
      Finset.sum_nonneg (s := Finset.univ) fun (j : Fin m) _ => abs_nonneg (p j 0)]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hprod (by positivity)))

/-- Derivative bound for `p ↦ halfSpaceCutoff m p * exp (timeExpPhaseCLM w p)`. -/
lemma norm_iteratedFDeriv_halfSpaceCutoff_mul_exp {m : ℕ} (w : Fin m → ℂ) (r : ℕ) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ p : Fin m → Momentum,
      ‖iteratedFDeriv ℝ r (fun q => halfSpaceCutoff m q * Complex.exp (timeExpPhaseCLM w q)) p‖ ≤
        A * (1 + ‖p‖) ^ d * Real.exp (-∑ j : Fin m, (w j).re * p j 0) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (halfSpaceCutoff m) := (hasTemperateGrowth_halfSpaceCutoff m).1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p => Complex.exp (timeExpPhaseCLM w p)) :=
    contDiff_cexp_real.comp (timeExpPhaseCLM w).contDiff
  choose d_i A_i hAi_bd using fun i : ℕ => (hasTemperateGrowth_halfSpaceCutoff m).2 i
  let D : ℕ := (Finset.range (r + 1)).sup d_i
  let A : ℝ := ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℝ) * max (A_i i) 0 * ‖timeExpPhaseCLM w‖ ^ (r - i)
  refine ⟨A, D, Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (by positivity),
    fun p => ?_⟩
  have hre : ‖Complex.exp (timeExpPhaseCLM w p)‖ = Real.exp (-∑ j : Fin m, (w j).re * p j 0) := by
    rw [Complex.norm_exp, timeExpPhaseCLM_apply, Complex.neg_re, Complex.re_sum]
    congr 2; exact Finset.sum_congr rfl fun j _ => by simp
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := r) (N := (⊤ : ℕ∞))
    (f := halfSpaceCutoff m) (g := fun q => Complex.exp (timeExpPhaseCLM w q))
    h1 h2 p (WithTop.coe_le_coe.mpr le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hcut_i : ‖iteratedFDeriv ℝ i (halfSpaceCutoff m) p‖ ≤ max (A_i i) 0 * (1 + ‖p‖) ^ D :=
    (hAi_bd i p).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (by linarith [norm_nonneg p]) (Finset.le_sup hi)) (by positivity) (le_max_right _ _))
  have hexp_i : ‖iteratedFDeriv ℝ (r - i) (fun q => Complex.exp (timeExpPhaseCLM w q)) p‖ ≤
      ‖timeExpPhaseCLM w‖ ^ (r - i) * Real.exp (-∑ j : Fin m, (w j).re * p j 0) :=
    hre ▸ norm_iteratedFDeriv_cexp_comp_CLM (timeExpPhaseCLM w) (r - i) p
  calc (Nat.choose r i : ℝ) * ‖iteratedFDeriv ℝ i (halfSpaceCutoff m) p‖ *
        ‖iteratedFDeriv ℝ (r - i) (fun q => Complex.exp (timeExpPhaseCLM w q)) p‖
      ≤ (Nat.choose r i : ℝ) * (max (A_i i) 0 * (1 + ‖p‖) ^ D) *
          (‖timeExpPhaseCLM w‖ ^ (r - i) * Real.exp (-∑ j : Fin m, (w j).re * p j 0)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcut_i (Nat.cast_nonneg _)) hexp_i (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) (by positivity)))
    _ = _ := by ring

/-- Weighted derivative bound for `p ↦ halfSpaceCutoff m p * exp (timeExpPhaseCLM w p) * h (p_sp)`
absorbing an extra exponential growth `exp (c_abs * ∑ |p j 0|)` provided `∀ j, c_abs < (w j).re`. -/
lemma weighted_deriv_bound_halfSpaceExp_mul_space {m : ℕ} (w : Fin m → ℂ)
    {c_abs : ℝ} (hc_abs : 0 ≤ c_abs) (hgap : ∀ j : Fin m, c_abs < (w j).re)
    (h : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) (K n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin m → Momentum, (∀ j, -2 ≤ p j 0) →
      (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n
          (fun q => halfSpaceCutoff m q * Complex.exp (timeExpPhaseCLM w q) * h (fun j a => q j a.succ)) p‖ *
        Real.exp (c_abs * ∑ j : Fin m, |p j 0|) ≤ M := by
  let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
  let f_t : (Fin m → Momentum) → ℂ := fun q => halfSpaceCutoff m q * Complex.exp (timeExpPhaseCLM w q)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_t :=
    (hasTemperateGrowth_halfSpaceCutoff m).1.mul (contDiff_cexp_real.comp (timeExpPhaseCLM w).contDiff)
  have hsp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin m → Momentum => h (projSp q)) := (h.smooth ⊤).comp projSp.contDiff
  have hsp_bd (r s : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Fin m → Momentum,
      (1 + ‖projSp p‖) ^ s * ‖iteratedFDeriv ℝ r (fun q => h (projSp q)) p‖ ≤ B := by
    let B : ℝ := ‖projSp‖ ^ r * ∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * SchwartzMap.seminorm ℂ j r h
    refine ⟨B, by positivity, fun p => ?_⟩
    have hcomp : ‖iteratedFDeriv ℝ r (fun q => h (projSp q)) p‖ ≤ ‖iteratedFDeriv ℝ r h (projSp p)‖ * ‖projSp‖ ^ r := by
      rw [show (fun q => h (projSp q)) = ⇑h ∘ ⇑projSp from rfl,
        projSp.iteratedFDeriv_comp_right (n := (r : ℕ∞)) ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p (by rfl)]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hbin : (1 + ‖projSp p‖) ^ s * ‖iteratedFDeriv ℝ r h (projSp p)‖ ≤
        ∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * SchwartzMap.seminorm ℂ j r h := by
      rw [add_comm, add_pow, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [one_pow, mul_one, mul_comm (‖projSp p‖ ^ j), mul_assoc]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ j r h (projSp p)) (Nat.cast_nonneg _)
    calc (1 + ‖projSp p‖) ^ s * ‖iteratedFDeriv ℝ r (fun q => h (projSp q)) p‖
        ≤ (1 + ‖projSp p‖) ^ s * (‖iteratedFDeriv ℝ r h (projSp p)‖ * ‖projSp‖ ^ r) :=
          mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = ‖projSp‖ ^ r * ((1 + ‖projSp p‖) ^ s * ‖iteratedFDeriv ℝ r h (projSp p)‖) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hbin (by positivity)
  -- Absorb `exp (c_abs * ∑ |p j 0|)` into `exp (-∑ (w j).re * p j 0)` with gap `c_j := (w j).re - c_abs > 0`:
  let c_gap : Fin m → ℝ := fun j => (w j).re - c_abs
  have hc_pos (j : Fin m) : 0 < c_gap j := sub_pos.mpr (hgap j)
  let C_e : ℝ := Real.exp (4 * (m : ℝ) * c_abs)
  have hexp_abs (p : Fin m → Momentum) (hp : ∀ j, -2 ≤ p j 0) :
      Real.exp (-∑ j : Fin m, (w j).re * p j 0) * Real.exp (c_abs * ∑ j : Fin m, |p j 0|) ≤
        C_e * Real.exp (-∑ j : Fin m, c_gap j * p j 0) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h4 : 4 * (m : ℝ) * c_abs = ∑ _j : Fin m, (4 * c_abs) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h4, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [c_gap]
    by_cases hj : 0 ≤ p j 0
    · rw [abs_of_nonneg hj]; nlinarith
    · push Not at hj; rw [abs_of_neg hj]; nlinarith [hp j]
  have hterm (i : ℕ) : ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ p : Fin m → Momentum, (∀ j, -2 ≤ p j 0) →
      (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ i f_t p‖ * ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖ *
        Real.exp (c_abs * ∑ j : Fin m, |p j 0|) ≤ M_i := by
    obtain ⟨A, d, hA_nn, hA⟩ := norm_iteratedFDeriv_halfSpaceCutoff_mul_exp w i
    obtain ⟨B, hB_nn, hB⟩ := hsp_bd (n - i) (K + d)
    choose K_j hKj_nn hKj using fun j : Fin m => one_add_abs_pow_mul_exp_neg_le (hc_pos j) (K + d)
    refine ⟨A * C_e * B * ∏ j : Fin m, K_j j, by
      have := Finset.prod_nonneg (s := Finset.univ) fun j _ => hKj_nn j; positivity, fun p hp => ?_⟩
    have hpow_sp : (1 + ‖p‖) ^ (K + d) ≤ (1 + ‖projSp p‖) ^ (K + d) * ∏ j : Fin m, (1 + |p j 0|) ^ (K + d) := by
      calc (1 + ‖p‖) ^ (K + d)
          ≤ ((1 + ‖projSp p‖) * ∏ j : Fin m, (1 + |p j 0|)) ^ (K + d) :=
            pow_le_pow_left₀ (by positivity) (norm_one_add_le_space_prod_time p) _
        _ = _ := by rw [mul_pow, ← Finset.prod_pow]
    have hexp_prod : (∏ j : Fin m, (1 + |p j 0|) ^ (K + d)) * Real.exp (-∑ j : Fin m, c_gap j * p j 0) ≤
        ∏ j : Fin m, K_j j := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by simpa [neg_mul] using hKj j (p j 0) (hp j)
    calc (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ i f_t p‖ * ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖ *
          Real.exp (c_abs * ∑ j : Fin m, |p j 0|)
        ≤ (1 + ‖p‖) ^ K * (A * (1 + ‖p‖) ^ d * Real.exp (-∑ j : Fin m, (w j).re * p j 0)) *
            ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖ * Real.exp (c_abs * ∑ j : Fin m, |p j 0|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA p) (by positivity))
            (norm_nonneg _)) (Real.exp_pos _).le
      _ = A * ((1 + ‖p‖) ^ (K + d) *
            (Real.exp (-∑ j : Fin m, (w j).re * p j 0) * Real.exp (c_abs * ∑ j : Fin m, |p j 0|)) *
            ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖) := by rw [pow_add]; ring
      _ ≤ A * (((1 + ‖projSp p‖) ^ (K + d) * ∏ j : Fin m, (1 + |p j 0|) ^ (K + d)) *
            (C_e * Real.exp (-∑ j : Fin m, c_gap j * p j 0)) *
            ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul hpow_sp (hexp_abs p hp) (by positivity) (by positivity)) (norm_nonneg _)) hA_nn
      _ = A * C_e * (((1 + ‖projSp p‖) ^ (K + d) * ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖) *
            ((∏ j : Fin m, (1 + |p j 0|) ^ (K + d)) * Real.exp (-∑ j : Fin m, c_gap j * p j 0))) := by ring
      _ ≤ A * C_e * (B * ∏ j : Fin m, K_j j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hB p) hexp_prod (by positivity) hB_nn) (by positivity)
      _ = A * C_e * B * ∏ j : Fin m, K_j j := by ring
  choose M_i hMi_nn hMi using hterm
  refine ⟨∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * M_i i,
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hMi_nn i), fun p hp => ?_⟩
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
    (f := f_t) (g := fun q => h (projSp q)) hf_cd hsp_cd p (WithTop.coe_le_coe.mpr le_top)
  calc (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (fun q => f_t q * h (projSp q)) p‖ * Real.exp (c_abs * ∑ j : Fin m, |p j 0|)
      ≤ (1 + ‖p‖) ^ K * (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * ‖iteratedFDeriv ℝ i f_t p‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖) * Real.exp (c_abs * ∑ j : Fin m, |p j 0|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleib (by positivity)) (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) *
          ((1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ i f_t p‖ * ‖iteratedFDeriv ℝ (n - i) (fun q => h (projSp q)) p‖ *
            Real.exp (c_abs * ∑ j : Fin m, |p j 0|)) := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * M_i i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMi i p hp) (Nat.cast_nonneg _)

/-! ### Euclidean Exponential-Wave Schwartz Function `euclidWaveSchwartz` -/

/-- **Euclidean Exponential-Wave Schwartz Test Function:**
`euclidWaveSchwartz m w hw g p = halfSpaceCutoff m p * exp (-∑ w_j p_j⁰) * spatialFT4DCLE m g (p_sp)`. -/
def euclidWaveSchwartz (m : ℕ) (w : Fin m → ℂ) (hw : w ∈ RightPolytube (Fin m))
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) : SchwartzConfig m where
  toFun := fun p => halfSpaceCutoff m p * Complex.exp (timeExpPhaseCLM w p) *
    spatialFT4DCLE m g (fun j a => p j a.succ)
  smooth' := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (halfSpaceCutoff m) := (hasTemperateGrowth_halfSpaceCutoff m).1
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p => Complex.exp (timeExpPhaseCLM w p)) :=
      contDiff_cexp_real.comp (timeExpPhaseCLM w).contDiff
    let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
    exact (h1.mul h2).mul (((spatialFT4DCLE m g).smooth ⊤).comp projSp.contDiff)
  decay' := fun k n => by
    obtain ⟨M, hM_nn, hM⟩ := weighted_deriv_bound_halfSpaceExp_mul_space w le_rfl hw (spatialFT4DCLE m g) k n
    refine ⟨M, fun p => ?_⟩
    by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
    · have h1 := hM p hp
      simp only [zero_mul, Real.exp_zero, mul_one] at h1
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg p) (by linarith) k) (norm_nonneg _)).trans h1
    · push Not at hp
      rcases hp with ⟨j₀, hj₀⟩
      have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
        isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
      have hev : (fun q : Fin m → Momentum => halfSpaceCutoff m q * Complex.exp (timeExpPhaseCLM w q) *
          spatialFT4DCLE m g (fun j a => q j a.succ)) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
          dsimp only; rw [halfSpaceCutoff_eq_zero_of_le hq.le, zero_mul, zero_mul]
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact hM_nn

lemma euclidWaveSchwartz_apply {m : ℕ} (w : Fin m → ℂ) (hw : w ∈ RightPolytube (Fin m))
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) (p : Fin m → Momentum) :
    euclidWaveSchwartz m w hw g p =
      halfSpaceCutoff m p * Complex.exp (-∑ j : Fin m, w j * (p j 0 : ℂ)) *
        spatialFT4DCLE m g (fun j a => p j a.succ) := rfl

/-- Exact evaluation of `regMomDist4D` on `euclidWaveSchwartz`. -/
theorem regMomDist4D_eval_euclidWave (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {w : Fin m → ℂ} (hw : w ∈ RightPolytube (Fin m))
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) :
    regMomDist4D E m hε hε1 (euclidWaveSchwartz m w hw g) =
      ∫ y : Fin m → Fin 3 → ℝ, g y * regTube4D E m ε hε w y := by
  let U : Set (Fin m → Momentum) := {p : Fin m → Momentum | ∀ j : Fin m, -1 < p j 0}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ j : Fin m, {p : Fin m → Momentum | -1 < p j 0} := by ext p; simp [U]
    rw [heq]; exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply j))
  refine regMomDist4D_eval_of_eqOn_halfSpace E m hε hε1 hw g hU_open
    (fun p hp j => by linarith [hp j]) fun p hp => ?_
  rw [euclidWaveSchwartz_apply, halfSpaceCutoff_eq_one fun j => (hp j).le, one_mul, mul_comm]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
