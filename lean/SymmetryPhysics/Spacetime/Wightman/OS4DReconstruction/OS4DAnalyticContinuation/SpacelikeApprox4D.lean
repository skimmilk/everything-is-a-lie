/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.LocalityExtendedTube4D

/-!
# Schwartz Approximation of Lightcone-Vanishing Functions by Strictly Spacelike Cutoffs

For any Schwartz function `G : SchwartzConfig (n + 1)` vanishing on `{ξ | 0 ≤ minkowskiQuad (ξ k)}`
(as arises from `diffMarginal (n + 1) (prodSchwartz f)` whenever `SpacelikeSeparated (f k.castSucc) (f k.succ)`),
constructs smooth cutoffs `spacelikeCutoff k R` vanishing on `{ξ | -minkowskiQuad (ξ k) ≤ 1 / (2 (R + 1))}`
and proves `SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R) G → G` in the Schwartz topology as `R → ∞`:

1. `spacelikeCutoff`, `hasTemperateGrowth_spacelikeCutoff`, and `norm_iteratedFDeriv_spacelikeCutoff_le`:
   smooth spacelike cutoff with polynomial derivative growth `O((R + 1)^j (1 + ‖ξ‖)^j)`.
2. `iteratedFDeriv_eq_zero_of_minkowskiQuad_nonneg`: vanishing of `G` to all orders on the closed
   causal set `{ξ | 0 ≤ minkowskiQuad (ξ k)}`.
3. `norm_iteratedFDeriv_le_of_vanish_seg` & `exists_lightcone_point`: iterated 1D mean-value bound
   and exact `√(-minkowskiQuad (ξ k))` distance estimate to the lightcone.
4. `tendsto_spacelikeCutoff_smul`: convergence in `SchwartzConfig (n + 1)` as `R → ∞`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-! ### Smooth Spacelike Cutoff and Its Derivative Bounds -/

/-- Negative Minkowski quadratic form `q(ξ) = -minkowskiQuad (ξ k) = ‖ξ⃗_k‖² - (ξ_k⁰)²`. -/
def negMinkQuadAt {n : ℕ} (k : Fin (n + 1)) (ξ : Fin (n + 1) → Momentum) : ℝ :=
  -minkowskiQuad (ξ k)

private def coordCLM {n : ℕ} (k : Fin (n + 1)) (μ : Fin 4) :
    (Fin (n + 1) → Momentum) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => ξ k μ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma norm_coordCLM_le {n : ℕ} (k : Fin (n + 1)) (μ : Fin 4) :
    ‖coordCLM k μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact (norm_le_pi_norm (ξ k) μ).trans (norm_le_pi_norm ξ k)

private lemma norm_iteratedFDeriv_coordSq_le {n : ℕ} (k : Fin (n + 1)) (μ : Fin 4)
    (i : ℕ) (hi : 1 ≤ i) (ξ : Fin (n + 1) → Momentum) :
    ‖iteratedFDeriv ℝ i (fun η : Fin (n + 1) → Momentum => (coordCLM k μ η) ^ 2) ξ‖ ≤
      2 * (1 + ‖ξ‖) := by
  have hfn : (fun η : Fin (n + 1) → Momentum => (coordCLM k μ η) ^ 2) =
      (fun t : ℝ => t ^ 2) ∘ ⇑(coordCLM k μ) := rfl
  have hsq_cd : ContDiff ℝ (i : ℕ∞) (fun t : ℝ => t ^ 2) :=
    (contDiff_id.pow 2).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hfn, (coordCLM k μ).iteratedFDeriv_comp_right hsq_cd ξ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL : ‖coordCLM k μ‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_coordCLM_le k μ)
  refine (mul_le_of_le_one_right (norm_nonneg _) hL).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv i (fun t : ℝ => t ^ 2) (ξ k μ)‖ ≤ 2 * (1 + ‖ξ‖)
  rcases i with _ | i
  · omega
  · rcases i with _ | i
    · have hd1 : iteratedDeriv 1 (fun t : ℝ => t ^ 2) (ξ k μ) = 2 * ξ k μ := by
        rw [iteratedDeriv_one]; simp [(hasDerivAt_pow 2 (ξ k μ)).deriv]
      rw [show (0 : ℕ) + 1 = 1 from rfl, hd1, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hξ : |ξ k μ| ≤ ‖ξ‖ := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (ξ k) μ).trans (norm_le_pi_norm ξ k)
      linarith
    · rcases i with _ | i
      · have hd2 : iteratedDeriv 2 (fun t : ℝ => t ^ 2) (ξ k μ) = 2 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have h1 : deriv (fun t : ℝ => t ^ 2) = fun t : ℝ => 2 * t := funext fun t => by
            simp [(hasDerivAt_pow 2 t).deriv]
          rw [h1]; simp
        rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, hd2, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_nonneg ξ]
      · have hd3 : iteratedDeriv (i + 3) (fun t : ℝ => t ^ 2) (ξ k μ) = 0 := by
          have h2 : iteratedDeriv 2 (fun t : ℝ => t ^ 2) = fun _ : ℝ => (2 : ℝ) := funext fun t => by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            have h1 : deriv (fun s : ℝ => s ^ 2) = fun s : ℝ => 2 * s := funext fun s => by
              simp [(hasDerivAt_pow 2 s).deriv]
            rw [h1]; simp
          have h3 : deriv^[3] (fun t : ℝ => t ^ 2) = 0 := by
            rw [← iteratedDeriv_eq_iterate, iteratedDeriv_succ, h2]; ext t; exact deriv_const t (2 : ℝ)
          have hzero_iter (m : ℕ) : deriv^[m] (0 : ℝ → ℝ) = 0 := by
            induction m with
            | zero => rfl
            | succ m ih => rw [Function.iterate_succ_apply', ih]; ext t; exact deriv_const t (0 : ℝ)
          rw [iteratedDeriv_eq_iterate, Function.iterate_add_apply, h3, hzero_iter i]; rfl
        rw [show i + 1 + 1 + 1 = i + 3 from rfl, hd3, norm_zero]; positivity

private lemma contDiff_negMinkQuadAt {n : ℕ} (k : Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (negMinkQuadAt k) := by
  have heq : negMinkQuadAt k = fun ξ =>
      (coordCLM k 1 ξ) ^ 2 + (coordCLM k 2 ξ) ^ 2 + (coordCLM k 3 ξ) ^ 2 - (coordCLM k 0 ξ) ^ 2 := by
    funext ξ; simp [negMinkQuadAt, minkowskiQuad, coordCLM]; ring
  rw [heq]
  exact ((((coordCLM k 1).contDiff.pow 2).add ((coordCLM k 2).contDiff.pow 2)).add
    ((coordCLM k 3).contDiff.pow 2)).sub ((coordCLM k 0).contDiff.pow 2)

private lemma norm_iteratedFDeriv_negMinkQuadAt_le {n : ℕ} (k : Fin (n + 1))
    (i : ℕ) (hi : 1 ≤ i) (ξ : Fin (n + 1) → Momentum) :
    ‖iteratedFDeriv ℝ i (negMinkQuadAt k) ξ‖ ≤ 8 * (1 + ‖ξ‖) := by
  let q0 : (Fin (n + 1) → Momentum) → ℝ := fun η => (coordCLM k 0 η) ^ 2
  let q1 : (Fin (n + 1) → Momentum) → ℝ := fun η => (coordCLM k 1 η) ^ 2
  let q2 : (Fin (n + 1) → Momentum) → ℝ := fun η => (coordCLM k 2 η) ^ 2
  let q3 : (Fin (n + 1) → Momentum) → ℝ := fun η => (coordCLM k 3 η) ^ 2
  have heq : negMinkQuadAt k = ((q1 + q2) + q3) - q0 := by
    funext ξ; simp [q0, q1, q2, q3, negMinkQuadAt, minkowskiQuad, coordCLM]; ring
  rw [heq]
  have hcd (μ : Fin 4) : ContDiffAt ℝ i (fun η : Fin (n + 1) → Momentum => (coordCLM k μ η) ^ 2) ξ :=
    ((coordCLM k μ).contDiff.pow 2).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hq0 : ContDiffAt ℝ i q0 ξ := hcd 0
  have hq1 : ContDiffAt ℝ i q1 ξ := hcd 1
  have hq2 : ContDiffAt ℝ i q2 ξ := hcd 2
  have hq3 : ContDiffAt ℝ i q3 ξ := hcd 3
  have hq12 : ContDiffAt ℝ i (q1 + q2) ξ := hq1.add hq2
  have hq123 : ContDiffAt ℝ i (q1 + q2 + q3) ξ := hq12.add hq3
  rw [iteratedFDeriv_sub_apply hq123 hq0,
    iteratedFDeriv_add_apply hq12 hq3,
    iteratedFDeriv_add_apply hq1 hq2]
  have b0 := norm_iteratedFDeriv_coordSq_le k 0 i hi ξ
  have b1 := norm_iteratedFDeriv_coordSq_le k 1 i hi ξ
  have b2 := norm_iteratedFDeriv_coordSq_le k 2 i hi ξ
  have b3 := norm_iteratedFDeriv_coordSq_le k 3 i hi ξ
  have h1 := norm_sub_le (iteratedFDeriv ℝ i q1 ξ + iteratedFDeriv ℝ i q2 ξ + iteratedFDeriv ℝ i q3 ξ)
    (iteratedFDeriv ℝ i q0 ξ)
  have h2 := norm_add_le (iteratedFDeriv ℝ i q1 ξ + iteratedFDeriv ℝ i q2 ξ) (iteratedFDeriv ℝ i q3 ξ)
  have h3 := norm_add_le (iteratedFDeriv ℝ i q1 ξ) (iteratedFDeriv ℝ i q2 ξ)
  dsimp only [q0, q1, q2, q3] at h1 h2 h3 ⊢
  linarith

/-- Smooth cutoff equal to `0` for `-minkowskiQuad (ξ k) ≤ 1 / (2 (R + 1))` and `1` for
`-minkowskiQuad (ξ k) ≥ 1 / (R + 1)`. -/
def spacelikeCutoff {n : ℕ} (k : Fin (n + 1)) (R : ℕ) (ξ : Fin (n + 1) → Momentum) : ℂ :=
  ((Real.smoothTransition (2 * ((R : ℝ) + 1) * negMinkQuadAt k ξ - 1) : ℝ) : ℂ)

lemma contDiff_spacelikeCutoff {n : ℕ} (k : Fin (n + 1)) (R : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (spacelikeCutoff k R) :=
  Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul (contDiff_negMinkQuadAt k)).sub contDiff_const))

lemma spacelikeCutoff_eq_zero {n : ℕ} (k : Fin (n + 1)) (R : ℕ) {ξ : Fin (n + 1) → Momentum}
    (hξ : negMinkQuadAt k ξ ≤ 1 / (2 * ((R : ℝ) + 1))) :
    spacelikeCutoff k R ξ = 0 := by
  unfold spacelikeCutoff
  have hle : 2 * ((R : ℝ) + 1) * negMinkQuadAt k ξ - 1 ≤ 0 := by
    have hpos : (0 : ℝ) < 2 * ((R : ℝ) + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hξ hpos.le
    rw [mul_one_div_cancel hpos.ne'] at h1; linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, Complex.ofReal_zero]

lemma spacelikeCutoff_eq_one {n : ℕ} (k : Fin (n + 1)) (R : ℕ) {ξ : Fin (n + 1) → Momentum}
    (hξ : 1 / ((R : ℝ) + 1) ≤ negMinkQuadAt k ξ) :
    spacelikeCutoff k R ξ = 1 := by
  unfold spacelikeCutoff
  have hge : 1 ≤ 2 * ((R : ℝ) + 1) * negMinkQuadAt k ξ - 1 := by
    have hpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hξ hpos.le
    rw [mul_one_div_cancel hpos.ne'] at h1; linarith
  rw [Real.smoothTransition.one_of_one_le hge, Complex.ofReal_one]

private lemma norm_iteratedFDeriv_smoothTransitionC_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ j (fun s : ℝ => (Real.smoothTransition s : ℂ)) t‖ ≤ C := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (Real.smoothTransition s : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hcd.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn)
  refine ⟨max (max M 0) 1, by positivity, fun t => ?_⟩
  by_cases ht0 : t < 0
  · have hev : (fun s : ℝ => (Real.smoothTransition s : ℂ)) =ᶠ[𝓝 t] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s (hs : s < 0) => by
        dsimp only; rw [Real.smoothTransition.zero_of_nonpos hs.le, Complex.ofReal_zero]
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
  · by_cases ht1 : 1 < t
    · have hev : (fun s : ℝ => (Real.smoothTransition s : ℂ)) =ᶠ[𝓝 t] fun _ => (1 : ℂ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s (hs : 1 < s) => by
          dsimp only; rw [Real.smoothTransition.one_of_one_le hs.le, Complex.ofReal_one]
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      rcases j with _ | j
      · simp [norm_iteratedFDeriv_zero]
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero]; positivity
    · push Not at ht0 ht1
      have h1 := hM t ⟨ht0, ht1⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left M 0).trans (le_max_left _ 1))

lemma norm_iteratedFDeriv_spacelikeCutoff_le {n : ℕ} (k : Fin (n + 1)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (ξ : Fin (n + 1) → Momentum),
      ‖iteratedFDeriv ℝ j (spacelikeCutoff k R) ξ‖ ≤ C * ((R : ℝ) + 1) ^ j * (1 + ‖ξ‖) ^ j := by
  choose Cg hCg_nn hCg using fun i : ℕ => norm_iteratedFDeriv_smoothTransitionC_le i
  let Ctot : ℝ := ∑ i ∈ Finset.range (j + 1), Cg i
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun i _ => hCg_nn i
  refine ⟨(j.factorial : ℝ) * Ctot * (16 : ℝ) ^ j, by positivity, fun R ξ => ?_⟩
  let g : ℝ → ℂ := fun s => (Real.smoothTransition s : ℂ)
  let f : (Fin (n + 1) → Momentum) → ℝ := fun η => 2 * ((R : ℝ) + 1) * negMinkQuadAt k η - 1
  have hcomp : spacelikeCutoff k R = g ∘ f := rfl
  rw [hcomp]
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.mul (contDiff_negMinkQuadAt k)).sub contDiff_const
  let D : ℝ := 16 * ((R : ℝ) + 1) * (1 + ‖ξ‖)
  have hD_ge1 : 1 ≤ D := by
    have hR : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hξ : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    dsimp only [D]; nlinarith
  have h1 := norm_iteratedFDeriv_comp_le hg_cd hf_cd (n := j) (WithTop.coe_le_coe.mpr le_top) ξ (C := Ctot) (D := D)
    (fun i hi => (hCg i (f ξ)).trans (Finset.single_le_sum (fun m _ => hCg_nn m) (Finset.mem_range.mpr (by omega))))
    (fun i hi1 _ => by
      have hf_eq : iteratedFDeriv ℝ i f ξ = (2 * ((R : ℝ) + 1)) • iteratedFDeriv ℝ i (negMinkQuadAt k) ξ := by
        have hsub : f = (fun η => (2 * ((R : ℝ) + 1)) • negMinkQuadAt k η) - (fun _ => (1 : ℝ)) := rfl
        rw [hsub, iteratedFDeriv_sub_apply
          (((contDiff_negMinkQuadAt k).const_smul _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          contDiffAt_const,
          iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, sub_zero]
        exact iteratedFDeriv_const_smul_apply' ((contDiff_negMinkQuadAt k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      rw [hf_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hbd := norm_iteratedFDeriv_negMinkQuadAt_le k i hi1 ξ
      have hleD : 2 * ((R : ℝ) + 1) * ‖iteratedFDeriv ℝ i (negMinkQuadAt k) ξ‖ ≤ D := by
        dsimp only [D]; nlinarith [Nat.cast_nonneg (α := ℝ) R, norm_nonneg ξ]
      have hDpow : D ≤ D ^ i := by
        calc D = D ^ 1 := (pow_one D).symm
          _ ≤ D ^ i := pow_le_pow_right₀ hD_ge1 hi1
      exact hleD.trans hDpow)
  calc ‖iteratedFDeriv ℝ j (g ∘ f) ξ‖ ≤ (j.factorial : ℝ) * Ctot * D ^ j := h1
    _ = (j.factorial : ℝ) * Ctot * (16 : ℝ) ^ j * ((R : ℝ) + 1) ^ j * (1 + ‖ξ‖) ^ j := by
        dsimp only [D]; rw [mul_pow, mul_pow]; ring

lemma hasTemperateGrowth_spacelikeCutoff {n : ℕ} (k : Fin (n + 1)) (R : ℕ) :
    Function.HasTemperateGrowth (spacelikeCutoff k R) := by
  refine ⟨contDiff_spacelikeCutoff k R, fun j => ?_⟩
  obtain ⟨C, _, hbd⟩ := norm_iteratedFDeriv_spacelikeCutoff_le k j
  exact ⟨j, C * ((R : ℝ) + 1) ^ j, fun ξ => hbd R ξ⟩

/-! ### All-Order Vanishing on the Lightcone, Iterated MVT, and Schwartz Convergence -/

/-- If `G` vanishes on `{ξ | 0 ≤ minkowskiQuad (ξ k)}`, then ALL derivatives of `G` vanish there. -/
lemma iteratedFDeriv_eq_zero_of_minkowskiQuad_nonneg {n : ℕ} (k : Fin (n + 1))
    (G : SchwartzConfig (n + 1))
    (hsupp : ∀ ξ : Fin (n + 1) → Momentum, G ξ ≠ 0 → minkowskiQuad (ξ k) < 0)
    (r : ℕ) {ξ : Fin (n + 1) → Momentum} (hξ : 0 ≤ minkowskiQuad (ξ k)) :
    iteratedFDeriv ℝ r G ξ = 0 := by
  let s : ℝ := if 0 ≤ ξ k 0 then 1 else -1
  let e : Fin (n + 1) → Momentum := fun j => if j = k then ![s, 0, 0, 0] else 0
  have hzero (t : ℝ) (ht : 0 < t) : iteratedFDeriv ℝ r G (ξ + t • e) = 0 := by
    let U : Set (Fin (n + 1) → Momentum) := {η | 0 < minkowskiQuad (η k)}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (by
        show Continuous fun η : Fin (n + 1) → Momentum => minkowskiQuad (η k)
        unfold minkowskiQuad; fun_prop)
    have hmem : ξ + t • e ∈ U := by
      change 0 < minkowskiQuad ((ξ + t • e) k)
      have hk : (ξ + t • e) k = ![ξ k 0 + t * s, ξ k 1, ξ k 2, ξ k 3] := by
        ext μ; fin_cases μ <;> simp [e]
      rw [hk]
      have hsq : minkowskiQuad ![ξ k 0 + t * s, ξ k 1, ξ k 2, ξ k 3] =
          minkowskiQuad (ξ k) + 2 * t * (s * ξ k 0) + t ^ 2 := by
        have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        simp only [minkowskiQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hs2]
      have hsx : 0 ≤ s * ξ k 0 := by dsimp [s]; split_ifs with h <;> nlinarith
      rw [hsq]; nlinarith [sq_pos_of_pos ht]
    have hev : (⇑G : (Fin (n + 1) → Momentum) → ℂ) =ᶠ[𝓝 (ξ + t • e)] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hmem) fun η (hη : 0 < minkowskiQuad (η k)) => by
        by_contra hne; exact not_lt_of_ge hη.le (hsupp η hne)
    rw [(hev.iteratedFDeriv ℝ r).self_of_nhds, iteratedFDeriv_fun_zero]; rfl
  have hlim : Tendsto (fun t : ℝ => iteratedFDeriv ℝ r G (ξ + t • e)) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedFDeriv ℝ r G ξ)) := by
    have hcont : Continuous (fun t : ℝ => iteratedFDeriv ℝ r G (ξ + t • e)) :=
      (G.smooth'.continuous_iteratedFDeriv (m := r) (WithTop.coe_le_coe.mpr le_top)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => (hzero t ht).symm))

/-- Iterated 1D mean-value estimate along `[0, 1]` for a smooth function vanishing to order `N` at `x₀`. -/
private lemma norm_iteratedFDeriv_le_of_vanish_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x₀ : E) :
    ∀ (N r : ℕ) (v : E) {B : ℝ}, 0 ≤ B →
      (∀ i < N, iteratedFDeriv ℝ (r + i) F x₀ = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (r + N) F (x₀ + t • v)‖ ≤ B) →
      ‖iteratedFDeriv ℝ r F (x₀ + v)‖ ≤ B * ‖v‖ ^ N := by
  intro N
  induction N with
  | zero =>
    intro r v B _ _ hB
    simpa using hB 1 ⟨zero_le_one, le_rfl⟩
  | succ N ih =>
    intro r v B hB_nn hvan hB
    have hstep (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖iteratedFDeriv ℝ (r + 1) F (x₀ + t • v)‖ ≤ B * ‖v‖ ^ N := by
      have h1 := ih (r + 1) (t • v) hB_nn
        (fun i hi => by
          have := hvan (i + 1) (by omega)
          rwa [show r + 1 + i = r + (i + 1) by omega])
        (fun s hs => by
          rw [smul_smul, show r + 1 + N = r + (N + 1) by omega]
          exact hB (s * t) ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩)
      have htv : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg v) ht.2
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htv N) hB_nn)
    let h : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℂ :=
      fun t => iteratedFDeriv ℝ r F (x₀ + t • v)
    have hdiff (t : ℝ) : HasDerivAt h (fderiv ℝ (iteratedFDeriv ℝ r F) (x₀ + t • v) v) t := by
      have hfd : HasFDerivAt (iteratedFDeriv ℝ r F) (fderiv ℝ (iteratedFDeriv ℝ r F) (x₀ + t • v)) (x₀ + t • v) :=
        ((hF.iteratedFDeriv_right (m := (1 : ℕ∞)) (by norm_cast; exact le_top)).differentiable (by simp)).differentiableAt.hasFDerivAt
      have hseg : HasDerivAt (fun s : ℝ => x₀ + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
      exact hfd.comp_hasDerivAt t hseg
    have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖fderiv ℝ (iteratedFDeriv ℝ r F) (x₀ + t • v) v‖ ≤ B * ‖v‖ ^ (N + 1) := by
      calc ‖fderiv ℝ (iteratedFDeriv ℝ r F) (x₀ + t • v) v‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ r F) (x₀ + t • v)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (r + 1) F (x₀ + t • v)‖ * ‖v‖ := by rw [norm_fderiv_iteratedFDeriv]
        _ ≤ (B * ‖v‖ ^ N) * ‖v‖ := mul_le_mul_of_nonneg_right (hstep t ht) (norm_nonneg v)
        _ = B * ‖v‖ ^ (N + 1) := by rw [pow_succ]; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hdiff t).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have h0 : h 0 = 0 := by simpa [h] using hvan 0 (Nat.succ_pos N)
    simpa [h, h0] using hmvt

/-- Exact `√(-minkowskiQuad (ξ k))` distance from any spacelike `ξ` to the lightcone `{minkowskiQuad = 0}`. -/
private lemma exists_lightcone_point {n : ℕ} (k : Fin (n + 1)) {ξ : Fin (n + 1) → Momentum}
    (hq : 0 ≤ negMinkQuadAt k ξ) :
    ∃ ξ' : Fin (n + 1) → Momentum, 0 ≤ minkowskiQuad (ξ' k) ∧
      ‖ξ - ξ'‖ ≤ Real.sqrt (negMinkQuadAt k ξ) := by
  let r : ℝ := Real.sqrt (ξ k 1 ^ 2 + ξ k 2 ^ 2 + ξ k 3 ^ 2)
  have hr_sq : r ^ 2 = ξ k 1 ^ 2 + ξ k 2 ^ 2 + ξ k 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hq_eq : negMinkQuadAt k ξ = r ^ 2 - ξ k 0 ^ 2 := by
    simp only [negMinkQuadAt, minkowskiQuad]; linarith [hr_sq]
  have hr_ge : |ξ k 0| ≤ r := by
    have h1 : |ξ k 0| ^ 2 ≤ r ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (ξ k 0), Real.sqrt_nonneg (ξ k 1 ^ 2 + ξ k 2 ^ 2 + ξ k 3 ^ 2)]
  have hr_sub : r - |ξ k 0| ≤ Real.sqrt (negMinkQuadAt k ξ) := by
    have hsq : r ^ 2 ≤ (|ξ k 0| + Real.sqrt (negMinkQuadAt k ξ)) ^ 2 := by
      have h1 : Real.sqrt (negMinkQuadAt k ξ) ^ 2 = negMinkQuadAt k ξ := Real.sq_sqrt hq
      nlinarith [abs_nonneg (ξ k 0), Real.sqrt_nonneg (negMinkQuadAt k ξ), sq_abs (ξ k 0)]
    nlinarith [abs_nonneg (ξ k 0), Real.sqrt_nonneg (negMinkQuadAt k ξ),
      Real.sqrt_nonneg (ξ k 1 ^ 2 + ξ k 2 ^ 2 + ξ k 3 ^ 2)]
  let w : Momentum := ![if 0 ≤ ξ k 0 then r else -r, ξ k 1, ξ k 2, ξ k 3]
  let ξ' : Fin (n + 1) → Momentum := Function.update ξ k w
  refine ⟨ξ', ?_, ?_⟩
  · have hk : ξ' k = w := Function.update_self k w ξ
    rw [hk]
    simp only [minkowskiQuad, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> linarith [hr_sq]
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    by_cases hjk : j = k
    · subst hjk
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => ?_
      change ‖ξ j μ - Function.update ξ j w j μ‖ ≤ _
      rw [Function.update_self, Real.norm_eq_abs]
      fin_cases μ
      · change |ξ j 0 - (if 0 ≤ ξ j 0 then r else -r)| ≤ Real.sqrt (negMinkQuadAt j ξ)
        split_ifs with h0
        · rw [abs_of_nonpos (by linarith [abs_of_nonneg h0])]; linarith [abs_of_nonneg h0]
        · push Not at h0
          rw [sub_neg_eq_add, abs_of_nonneg (by linarith [abs_of_neg h0])]; linarith [abs_of_neg h0]
      · simp [w, Real.sqrt_nonneg]
      · simp [w, Real.sqrt_nonneg]
      · simp [w, Real.sqrt_nonneg]
    · change ‖ξ j - Function.update ξ k w j‖ ≤ _
      rw [Function.update_of_ne hjk, sub_self, norm_zero]; exact Real.sqrt_nonneg _

/-- **Schwartz Convergence of `spacelikeCutoff k R * G → G` (`R → ∞`):**
For any `G : SchwartzConfig (n + 1)` vanishing on `{ξ | 0 ≤ minkowskiQuad (ξ k)}`,
`SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R) G → G` in the Schwartz topology as `R → ∞`. -/
theorem tendsto_spacelikeCutoff_smul {n : ℕ} (k : Fin (n + 1)) (G : SchwartzConfig (n + 1))
    (hsupp : ∀ ξ : Fin (n + 1) → Momentum, G ξ ≠ 0 → minkowskiQuad (ξ k) < 0) :
    Tendsto (fun R : ℕ => SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R) G) atTop (𝓝 G) := by
  rw [(schwartz_withSeminorms ℂ (Fin (n + 1) → Momentum) ℂ).tendsto_nhds _ G]
  intro ⟨K, M⟩ ε hε
  choose Cc hCc_nn hCc using fun j : ℕ => norm_iteratedFDeriv_spacelikeCutoff_le k j
  let N : ℕ := 2 * M + 1
  -- Uniform Schwartz bound for `iteratedFDeriv ℝ (i + N) G` with weight `(1 + ‖y‖)^(K + M)`.
  have hG_bd (i : ℕ) : ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ y : Fin (n + 1) → Momentum,
      (1 + ‖y‖) ^ (K + M) * ‖iteratedFDeriv ℝ (i + N) G y‖ ≤ B_i := by
    refine ⟨∑ a ∈ Finset.range (K + M + 1), ((K + M).choose a : ℝ) * SchwartzMap.seminorm ℂ a (i + N) G,
      Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _), fun y => ?_⟩
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [one_pow, mul_one]
    calc ‖y‖ ^ a * ((K + M).choose a : ℝ) * ‖iteratedFDeriv ℝ (i + N) G y‖
        = ((K + M).choose a : ℝ) * (‖y‖ ^ a * ‖iteratedFDeriv ℝ (i + N) G y‖) := by ring
      _ ≤ ((K + M).choose a : ℝ) * SchwartzMap.seminorm ℂ a (i + N) G :=
          mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ a (i + N) G y) (Nat.cast_nonneg _)
  choose Bg hBg_nn hBg using hG_bd
  let C_tot : ℝ := ∑ i ∈ Finset.range (M + 1),
    (M.choose i : ℝ) * (Cc (M - i) + 1) * (2 : ℝ) ^ (K + M) * Bg i
  have hCtot_nn : 0 ≤ C_tot := Finset.sum_nonneg fun i _ => by
    have := hCc_nn (M - i); have := hBg_nn i; positivity
  -- Pick `R₀` so that `C_tot / √(R₀ + 1) < ε`.
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ((C_tot / ε) ^ 2)
  refine Filter.eventually_atTop.mpr ⟨R₀, fun R hR => ?_⟩
  have hsR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hle_sup : SchwartzMap.seminorm ℂ K M (SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R) G - G) ≤
      C_tot / Real.sqrt ((R : ℝ) + 1) := by
    refine SchwartzMap.seminorm_le_bound ℂ K M _ (by positivity) fun ξ => ?_
    have hdiff_fn : (⇑(SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R) G - G) :
        (Fin (n + 1) → Momentum) → ℂ) = fun η => (spacelikeCutoff k R η - 1) * G η := funext fun η => by
      change SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R) G η - G η = _
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_spacelikeCutoff k R), smul_eq_mul]; ring
    by_cases hgt : 1 / ((R : ℝ) + 1) < negMinkQuadAt k ξ
    · have hopen : IsOpen {η : Fin (n + 1) → Momentum | 1 / ((R : ℝ) + 1) < negMinkQuadAt k η} :=
        isOpen_lt continuous_const (contDiff_negMinkQuadAt k).continuous
      have hev : (⇑(SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R) G - G) :
          (Fin (n + 1) → Momentum) → ℂ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
        rw [hdiff_fn]
        exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun η (hη : 1 / ((R : ℝ) + 1) < negMinkQuadAt k η) => by
          dsimp only; rw [spacelikeCutoff_eq_one k R hη.le, sub_self, zero_mul]
      rw [(hev.iteratedFDeriv ℝ M).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity
    · push Not at hgt
      by_cases hq_neg : negMinkQuadAt k ξ ≤ 0
      · have hmq : 0 ≤ minkowskiQuad (ξ k) := by unfold negMinkQuadAt at hq_neg; linarith
        have hzero_i (i : ℕ) : iteratedFDeriv ℝ i G ξ = 0 :=
          iteratedFDeriv_eq_zero_of_minkowskiQuad_nonneg k G hsupp i hmq
        rw [hdiff_fn]
        have hleib := norm_iteratedFDeriv_mul_le (f := fun η => spacelikeCutoff k R η - 1) (g := ⇑G)
          ((contDiff_spacelikeCutoff k R).sub contDiff_const) G.smooth'
          (x := ξ) (n := M) (WithTop.coe_le_coe.mpr le_top)
        have hsum0 : (∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun η => spacelikeCutoff k R η - 1) ξ‖ *
            ‖iteratedFDeriv ℝ (M - i) G ξ‖) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hzero_i (M - i), norm_zero, mul_zero]
        rw [hsum0] at hleib
        have h0 : ‖iteratedFDeriv ℝ M (fun η => (spacelikeCutoff k R η - 1) * G η) ξ‖ = 0 :=
          le_antisymm hleib (norm_nonneg _)
        rw [h0, mul_zero]; positivity
      · push Not at hq_neg
        obtain ⟨ξ', hξ'_mq, hξ'_dist⟩ := exists_lightcone_point k hq_neg.le
        have hdist_le : ‖ξ - ξ'‖ ≤ (Real.sqrt ((R : ℝ) + 1))⁻¹ := by
          calc ‖ξ - ξ'‖ ≤ Real.sqrt (negMinkQuadAt k ξ) := hξ'_dist
            _ ≤ Real.sqrt (1 / ((R : ℝ) + 1)) := Real.sqrt_le_sqrt hgt
            _ = (Real.sqrt ((R : ℝ) + 1))⁻¹ := by rw [one_div, Real.sqrt_inv]
        have hdist_le1 : ‖ξ - ξ'‖ ≤ 1 := hdist_le.trans (inv_le_one_of_one_le₀ (by
          rw [Real.le_sqrt (by norm_num) hsR_pos.le]; linarith [Nat.cast_nonneg (α := ℝ) R]))
        have hG_i (i : ℕ) (hi : i ≤ M) :
            (1 + ‖ξ‖) ^ (K + M) * ‖iteratedFDeriv ℝ i G ξ‖ ≤
              (2 : ℝ) ^ (K + M) * Bg i * ((Real.sqrt ((R : ℝ) + 1))⁻¹) ^ N := by
          have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
              ‖iteratedFDeriv ℝ (i + N) G (ξ' + t • (ξ - ξ'))‖ ≤
                ((2 : ℝ) ^ (K + M) * Bg i) / (1 + ‖ξ‖) ^ (K + M) := by
            have hnorm_y : 1 + ‖ξ‖ ≤ 2 * (1 + ‖ξ' + t • (ξ - ξ')‖) := by
              have hdiff : ξ - (ξ' + t • (ξ - ξ')) = (1 - t) • (ξ - ξ') := by module
              have hle_d : ‖ξ - (ξ' + t • (ξ - ξ'))‖ ≤ 1 := by
                rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
                exact (mul_le_mul_of_nonneg_left hdist_le1 (by linarith [ht.2])).trans (by linarith [ht.1])
              have htri := norm_add_le (ξ - (ξ' + t • (ξ - ξ'))) (ξ' + t • (ξ - ξ'))
              rw [sub_add_cancel] at htri; linarith [norm_nonneg (ξ' + t • (ξ - ξ'))]
            have hpow_y : (1 + ‖ξ‖) ^ (K + M) ≤ (2 : ℝ) ^ (K + M) * (1 + ‖ξ' + t • (ξ - ξ')‖) ^ (K + M) := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnorm_y (K + M)
            rw [le_div_iff₀ (by positivity)]
            calc ‖iteratedFDeriv ℝ (i + N) G (ξ' + t • (ξ - ξ'))‖ * (1 + ‖ξ‖) ^ (K + M)
                ≤ ‖iteratedFDeriv ℝ (i + N) G (ξ' + t • (ξ - ξ'))‖ *
                    ((2 : ℝ) ^ (K + M) * (1 + ‖ξ' + t • (ξ - ξ')‖) ^ (K + M)) :=
                  mul_le_mul_of_nonneg_left hpow_y (norm_nonneg _)
              _ = (2 : ℝ) ^ (K + M) * ((1 + ‖ξ' + t • (ξ - ξ')‖) ^ (K + M) *
                    ‖iteratedFDeriv ℝ (i + N) G (ξ' + t • (ξ - ξ'))‖) := by ring
              _ ≤ (2 : ℝ) ^ (K + M) * Bg i := mul_le_mul_of_nonneg_left (hBg i _) (by positivity)
          have hBg_i := hBg_nn i
          have hmvt := norm_iteratedFDeriv_le_of_vanish_seg G.smooth' ξ' N i (ξ - ξ')
            (by positivity) (fun j _ => iteratedFDeriv_eq_zero_of_minkowskiQuad_nonneg k G hsupp (i + j) hξ'_mq)
            hseg
          rw [add_sub_cancel] at hmvt
          have hpow_d := pow_le_pow_left₀ (norm_nonneg _) hdist_le N
          have h1 := hmvt.trans (mul_le_mul_of_nonneg_left hpow_d (by positivity))
          have hpos : (0 : ℝ) < (1 + ‖ξ‖) ^ (K + M) := by positivity
          calc (1 + ‖ξ‖) ^ (K + M) * ‖iteratedFDeriv ℝ i G ξ‖
              ≤ (1 + ‖ξ‖) ^ (K + M) * (((2 : ℝ) ^ (K + M) * Bg i) / (1 + ‖ξ‖) ^ (K + M) *
                  ((Real.sqrt ((R : ℝ) + 1))⁻¹) ^ N) := mul_le_mul_of_nonneg_left h1 hpos.le
            _ = (2 : ℝ) ^ (K + M) * Bg i * ((Real.sqrt ((R : ℝ) + 1))⁻¹) ^ N := by
                field_simp [hpos.ne']
        have hcut_sub (j : ℕ) :
            ‖iteratedFDeriv ℝ j (fun η => spacelikeCutoff k R η - 1) ξ‖ ≤
              (Cc j + 1) * ((R : ℝ) + 1) ^ j * (1 + ‖ξ‖) ^ j := by
          rcases j with _ | j
          · rw [norm_iteratedFDeriv_zero]
            have h0 := hCc 0 R ξ
            rw [norm_iteratedFDeriv_zero, pow_zero, pow_zero, mul_one, mul_one] at h0
            calc ‖spacelikeCutoff k R ξ - 1‖ ≤ ‖spacelikeCutoff k R ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ ≤ Cc 0 + 1 := by rw [norm_one]; linarith
              _ = _ := by ring
          · have hsub : (fun η => spacelikeCutoff k R η - 1) = spacelikeCutoff k R - fun _ => (1 : ℂ) := rfl
            rw [hsub, iteratedFDeriv_sub_apply
              ((contDiff_spacelikeCutoff k R).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) contDiffAt_const,
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, sub_zero]
            exact (hCc (j + 1) R ξ).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
        rw [hdiff_fn]
        have hleib := norm_iteratedFDeriv_mul_le (f := fun η => spacelikeCutoff k R η - 1) (g := ⇑G)
          ((contDiff_spacelikeCutoff k R).sub contDiff_const) G.smooth'
          (x := ξ) (n := M) (WithTop.coe_le_coe.mpr le_top)
        have hrew : (∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun η => spacelikeCutoff k R η - 1) ξ‖ *
            ‖iteratedFDeriv ℝ (M - j) G ξ‖) =
            ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) *
            ‖iteratedFDeriv ℝ (M - i) (fun η => spacelikeCutoff k R η - 1) ξ‖ *
            ‖iteratedFDeriv ℝ i G ξ‖ := by
          refine Finset.sum_bij (fun j _ => M - j) (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
            (fun j₁ hj₁ j₂ hj₂ heq => by rw [Finset.mem_range] at hj₁ hj₂; omega)
            (fun i hi => ⟨M - i, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega), by rw [Finset.mem_range] at hi; omega⟩)
            (fun j hj => by
              rw [Finset.mem_range] at hj
              rw [Nat.choose_symm (by omega), show M - (M - j) = j by omega])
        rw [hrew] at hleib
        calc ‖ξ‖ ^ K * ‖iteratedFDeriv ℝ M (fun η => (spacelikeCutoff k R η - 1) * G η) ξ‖
            ≤ ‖ξ‖ ^ K * ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) *
                ‖iteratedFDeriv ℝ (M - i) (fun η => spacelikeCutoff k R η - 1) ξ‖ *
                ‖iteratedFDeriv ℝ i G ξ‖ := mul_le_mul_of_nonneg_left hleib (by positivity)
          _ = ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) *
                ‖iteratedFDeriv ℝ (M - i) (fun η => spacelikeCutoff k R η - 1) ξ‖ *
                (‖ξ‖ ^ K * ‖iteratedFDeriv ℝ i G ξ‖) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) *
                ((Cc (M - i) + 1) * (2 : ℝ) ^ (K + M) * Bg i) / Real.sqrt ((R : ℝ) + 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiM : i ≤ M := by rw [Finset.mem_range] at hi; omega
              have hCc_i := hCc_nn (M - i)
              have hBg_i := hBg_nn i
              have h1 := hcut_sub (M - i)
              have h2 := hG_i i hiM
              have hξ_pow : ‖ξ‖ ^ K * (1 + ‖ξ‖) ^ (M - i) ≤ (1 + ‖ξ‖) ^ (K + M) := by
                calc ‖ξ‖ ^ K * (1 + ‖ξ‖) ^ (M - i)
                    ≤ (1 + ‖ξ‖) ^ K * (1 + ‖ξ‖) ^ M :=
                      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) K)
                        (pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (Nat.sub_le M i))
                        (by positivity) (by positivity)
                  _ = (1 + ‖ξ‖) ^ (K + M) := (pow_add _ K M).symm
              have hR_pow : ((R : ℝ) + 1) ^ (M - i) * ((Real.sqrt ((R : ℝ) + 1))⁻¹) ^ N ≤
                  (Real.sqrt ((R : ℝ) + 1))⁻¹ := by
                have hsq : Real.sqrt ((R : ℝ) + 1) ^ 2 = (R : ℝ) + 1 := Real.sq_sqrt hsR_pos.le
                have hinvN : ((Real.sqrt ((R : ℝ) + 1))⁻¹) ^ N =
                    (((R : ℝ) + 1) ^ M)⁻¹ * (Real.sqrt ((R : ℝ) + 1))⁻¹ := by
                  dsimp only [N]; rw [pow_succ, pow_mul, inv_pow, hsq, ← inv_pow]
                rw [hinvN, ← mul_assoc]
                have hRle : ((R : ℝ) + 1) ^ (M - i) * (((R : ℝ) + 1) ^ M)⁻¹ ≤ 1 := by
                  rw [← div_eq_mul_inv, div_le_one (by positivity)]
                  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) R]) (Nat.sub_le M i)
                exact mul_le_of_le_one_left (by positivity) hRle
              calc (M.choose i : ℝ) * ‖iteratedFDeriv ℝ (M - i) (fun η => spacelikeCutoff k R η - 1) ξ‖ *
                    (‖ξ‖ ^ K * ‖iteratedFDeriv ℝ i G ξ‖)
                  ≤ (M.choose i : ℝ) * ((Cc (M - i) + 1) * ((R : ℝ) + 1) ^ (M - i) * (1 + ‖ξ‖) ^ (M - i)) *
                      (‖ξ‖ ^ K * ‖iteratedFDeriv ℝ i G ξ‖) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (by positivity)
                _ = (M.choose i : ℝ) * (Cc (M - i) + 1) * ((R : ℝ) + 1) ^ (M - i) *
                      ((‖ξ‖ ^ K * (1 + ‖ξ‖) ^ (M - i)) * ‖iteratedFDeriv ℝ i G ξ‖) := by ring
                _ ≤ (M.choose i : ℝ) * (Cc (M - i) + 1) * ((R : ℝ) + 1) ^ (M - i) *
                      ((1 + ‖ξ‖) ^ (K + M) * ‖iteratedFDeriv ℝ i G ξ‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ_pow (norm_nonneg _)) (by positivity)
                _ ≤ (M.choose i : ℝ) * (Cc (M - i) + 1) * ((R : ℝ) + 1) ^ (M - i) *
                      ((2 : ℝ) ^ (K + M) * Bg i * ((Real.sqrt ((R : ℝ) + 1))⁻¹) ^ N) :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = (M.choose i : ℝ) * ((Cc (M - i) + 1) * (2 : ℝ) ^ (K + M) * Bg i) *
                      (((R : ℝ) + 1) ^ (M - i) * ((Real.sqrt ((R : ℝ) + 1))⁻¹) ^ N) := by ring
                _ ≤ (M.choose i : ℝ) * ((Cc (M - i) + 1) * (2 : ℝ) ^ (K + M) * Bg i) *
                      (Real.sqrt ((R : ℝ) + 1))⁻¹ :=
                    mul_le_mul_of_nonneg_left hR_pow (by positivity)
                _ = _ := by rw [div_eq_mul_inv]
          _ = C_tot / Real.sqrt ((R : ℝ) + 1) := by
              rw [← Finset.sum_div]; dsimp only [C_tot]
              congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  refine hle_sup.trans_lt ?_
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hsR_pos)]
  have hR_gt : (C_tot / ε) ^ 2 < (R : ℝ) + 1 := by
    have : (R₀ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
    linarith
  have hsqrt_gt : C_tot / ε < Real.sqrt ((R : ℝ) + 1) := by
    have := Real.lt_sqrt_of_sq_lt hR_gt; exact this
  rwa [div_lt_iff₀ hε, mul_comm] at hsqrt_gt

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
