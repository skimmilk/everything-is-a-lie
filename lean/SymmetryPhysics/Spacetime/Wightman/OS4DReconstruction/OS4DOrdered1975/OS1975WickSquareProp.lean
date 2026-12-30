/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975Axioms
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarLaplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# 4D Massive Euclidean Heat-Kernel Propagator and Non-Local-Integrability of `:φ²:`

Defines the position-space 4D massive Euclidean propagator via its Schwinger proper-time
(heat-kernel) integral:
`heatKernelProp4D m z := ∫ s in Ioi 0, (4 π s)⁻² exp(-m² s - ‖z‖² / (4 s))`

Proves:
1. Manifest nonnegativity, parity `heatKernelProp4D m (-z) = heatKernelProp4D m z`, and
   `SO(4)` invariance `heatKernelProp4D m (R *ᵥ z) = heatKernelProp4D m z`.
2. Sharp two-sided short-distance bounds:
   - `heatKernelProp4D_le_inv_sq`: `heatKernelProp4D m z ≤ (4 π² ‖z‖²)⁻¹` for all `z ≠ 0`;
   - `heatKernelProp4D_ge_inv_sq`: `e^{-9/4} / (4 π² ‖z‖²) ≤ heatKernelProp4D m z` for all
     `0 < ‖z‖² ≤ m⁻²`.
3. `not_integrableOn_wickSquare_twoPt`: for every `m > 0`, the 2-point Schwinger function
   `z ↦ 2 * (heatKernelProp4D m z)²` of the Wick square `:φ²:` is **not** locally integrable
   on `Metric.ball 0 1` in `ℝ⁴`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal ENNReal

noncomputable section

/-! ### Section 1: Heat-Kernel 4D Massive Propagator and Symmetries -/

/-- Position-space 4D Euclidean massive propagator via Schwinger proper time:
`G_m(z) = ∫_{0}^{∞} (4 π s)⁻² exp(-m² s - ‖z‖² / (4 s)) ds`. -/
def heatKernelProp4D (m : ℝ) (z : Momentum) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), (4 * Real.pi * s)⁻¹ ^ 2 * Real.exp (-m ^ 2 * s - eucNormSq z / (4 * s))

lemma heatKernelProp4D_nonneg (m : ℝ) (z : Momentum) : 0 ≤ heatKernelProp4D m z :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity

lemma heatKernelProp4D_neg (m : ℝ) (z : Momentum) :
    heatKernelProp4D m (-z) = heatKernelProp4D m z := by
  unfold heatKernelProp4D eucNormSq; simp

lemma heatKernelProp4D_so4 (m : ℝ) (R : SO4) (z : Momentum) :
    heatKernelProp4D m (R.1ᵀ *ᵥ z) = heatKernelProp4D m z := by
  unfold heatKernelProp4D
  have hnorm : eucNormSq (R.1ᵀ *ᵥ z) = eucNormSq z := by
    have hdot (v : Momentum) : eucNormSq v = dotProduct v v := by
      simp [eucNormSq, dotProduct, Fin.sum_univ_four, sq]
    have hRR : R.1 * R.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.2
    rw [hdot, hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      hRR, Matrix.one_mulVec]
  rw [hnorm]

lemma eucNormSq_pos_of_ne_zero {z : Momentum} (hz : z ≠ 0) : 0 < eucNormSq z := by
  have hex : ∃ μ : Fin 4, z μ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (funext hall)
  obtain ⟨μ, hμ⟩ := hex
  unfold eucNormSq
  have hle : (z μ) ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    fin_cases μ <;> dsimp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hμ) hle

lemma norm_sq_le_eucNormSq (z : Momentum) : ‖z‖ ^ 2 ≤ eucNormSq z := by
  have hle (μ : Fin 4) : ‖z μ‖ ^ 2 ≤ eucNormSq z := by
    rw [Real.norm_eq_abs, sq_abs]; unfold eucNormSq
    fin_cases μ <;> dsimp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h0 : ‖z‖ ≤ Real.sqrt (eucNormSq z) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ =>
      (Real.le_sqrt_of_sq_le (hle μ))
  have hnn : 0 ≤ eucNormSq z := by unfold eucNormSq; positivity
  calc ‖z‖ ^ 2 ≤ (Real.sqrt (eucNormSq z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    _ = eucNormSq z := Real.sq_sqrt hnn

lemma eucNormSq_le_four_norm_sq (z : Momentum) : eucNormSq z ≤ 4 * ‖z‖ ^ 2 := by
  have hle (μ : Fin 4) : (z μ) ^ 2 ≤ ‖z‖ ^ 2 := by
    have h1 : |z μ| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z μ
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold eucNormSq; linarith [hle 0, hle 1, hle 2, hle 3]

/-! ### Section 2: Exact `u = ‖z‖² / (4 s)` Change of Variables and Sharp `1 / ‖z‖²` Bounds -/

/-- Exact change of variables `u = r² / (4 s)` rewriting `heatKernelProp4D m z` on `Ioi 0`. -/
theorem heatKernelProp4D_eq_u_integral (m : ℝ) {z : Momentum} (hz : z ≠ 0) :
    heatKernelProp4D m z =
      (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u)) := by
  set r2 : ℝ := eucNormSq z
  have hr2 : 0 < r2 := eucNormSq_pos_of_ne_zero hz
  let φ : ℝ → ℝ := fun u => r2 / (4 * u)
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ h => by
    dsimp only [φ] at h
    have h1 : 0 < 4 * u₁ := by linarith [Set.mem_Ioi.mp hu₁]
    have h2 : 0 < 4 * u₂ := by linarith [Set.mem_Ioi.mp hu₂]
    have hm : r2 * (4 * u₂) = r2 * (4 * u₁) := by
      rw [div_eq_div_iff h1.ne' h2.ne'] at h; exact h
    nlinarith
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp only [φ]; positivity
    · intro hs; refine ⟨r2 / (4 * s), by positivity, ?_⟩
      dsimp only [φ]; field_simp [hr2.ne', hs.ne']
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-r2 / (4 * u ^ 2)) (Set.Ioi 0) u := by
    intro u hu
    have hu' : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ => (r2 / 4) * x⁻¹) ((r2 / 4) * (-u ^ 2)⁻¹) u := by
      simpa using (hasDerivAt_inv hu').const_mul (r2 / 4)
    have heq : φ = fun x : ℝ => (r2 / 4) * x⁻¹ := funext fun x => by dsimp only [φ]; ring
    rw [heq]
    refine (h1.hasDerivWithinAt).congr_deriv ?_
    field_simp [hu']
  unfold heatKernelProp4D
  conv_lhs => rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have habs : |-r2 / (4 * u ^ 2)| = r2 / (4 * u ^ 2) := by
    rw [abs_div, abs_neg, abs_of_pos hr2, abs_of_pos (by positivity)]
  rw [smul_eq_mul, habs]
  have hexp : -m ^ 2 * φ u - r2 / (4 * φ u) = -u - m ^ 2 * r2 / (4 * u) := by
    dsimp only [φ]; field_simp [hr2.ne', hu_pos.ne']; ring
  have hcoef : r2 / (4 * u ^ 2) * (4 * Real.pi * φ u)⁻¹ ^ 2 = (4 * Real.pi ^ 2 * r2)⁻¹ := by
    dsimp only [φ]; field_simp [hr2.ne', hu_pos.ne', hpi.ne']
  rw [hexp, ← mul_assoc, hcoef]

lemma integrableOn_exp_neg_sub (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => Real.exp (-u - a / (4 * u))) (Set.Ioi 0) volume := by
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |>.congr_fun (fun u _ => by simp) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u - a / (4 * u))) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu' : 4 * u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
    fun_prop (disch := assumption)
  refine hint_exp.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnn : 0 ≤ a / (4 * u) := by positivity
  exact Real.exp_le_exp.mpr (by linarith)

/-- Sharp short-distance upper bound: `heatKernelProp4D m z ≤ (4 π² ‖z‖²)⁻¹` for ALL `z ≠ 0`. -/
theorem heatKernelProp4D_le_inv_sq (m : ℝ) {z : Momentum} (hz : z ≠ 0) :
    heatKernelProp4D m z ≤ (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ := by
  rw [heatKernelProp4D_eq_u_integral m hz]
  have hr2 : 0 < eucNormSq z := eucNormSq_pos_of_ne_zero hz
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |>.congr_fun (fun u _ => by simp) measurableSet_Ioi
  have hle : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u))) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_sub (m ^ 2 * eucNormSq z) (by positivity)) hint_exp measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hnn : 0 ≤ m ^ 2 * eucNormSq z / (4 * u) := by positivity
    exact Real.exp_le_exp.mpr (by linarith)
  have hval : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
    have h1 := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    simpa using h1
  rw [hval] at hle
  calc (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ * _ ≤ (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := mul_one _

/-- Sharp short-distance lower bound: `e^{-9/4} / (4 π² ‖z‖²) ≤ heatKernelProp4D m z`
whenever `0 < ‖z‖² ≤ m⁻²`. -/
theorem heatKernelProp4D_ge_inv_sq {m : ℝ} (hm : 0 < m) {z : Momentum} (hz : z ≠ 0)
    (hsmall : m ^ 2 * eucNormSq z ≤ 1) :
    Real.exp (-9 / 4) * (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ ≤ heatKernelProp4D m z := by
  rw [heatKernelProp4D_eq_u_integral m hz]
  have hr2 : 0 < eucNormSq z := eucNormSq_pos_of_ne_zero hz
  have hint := integrableOn_exp_neg_sub (m ^ 2 * eucNormSq z) (by positivity)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) :=
    fun u hu => Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
  have hge1 : (∫ u in Set.Icc (1 : ℝ) 2, Real.exp (-9 / 4)) ≤
      ∫ u in Set.Icc (1 : ℝ) 2, Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u)) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Icc fun u hu => ?_
    have hu1 : 1 ≤ u := (Set.mem_Icc.mp hu).1
    have hu2 : u ≤ 2 := (Set.mem_Icc.mp hu).2
    have hdiv : m ^ 2 * eucNormSq z / (4 * u) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact Real.exp_le_exp.mpr (by linarith)
  have hge2 : (∫ u in Set.Icc (1 : ℝ) 2, Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u))) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u)) :=
    setIntegral_mono_set hint (ae_of_all _ fun u => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
  have hconst : (∫ _u in Set.Icc (1 : ℝ) 2, Real.exp (-9 / 4)) = Real.exp (-9 / 4) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
    norm_num
  rw [hconst] at hge1
  calc Real.exp (-9 / 4) * (4 * Real.pi ^ 2 * eucNormSq z)⁻¹
      = (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ * Real.exp (-9 / 4) := mul_comm _ _
    _ ≤ (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ * _ :=
        mul_le_mul_of_nonneg_left (hge1.trans hge2) (by positivity)

lemma continuousOn_heatKernelProp4D (m : ℝ) :
    ContinuousOn (heatKernelProp4D m) {z : Momentum | z ≠ 0} := by
  intro z₀ hz₀
  have hr₀ : 0 < eucNormSq z₀ := eucNormSq_pos_of_ne_zero hz₀
  have hcont_r : ContinuousAt eucNormSq z₀ := by unfold eucNormSq; fun_prop
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont_r (eucNormSq z₀ / 2) (half_pos hr₀)
  have hcont_u : ContinuousAt (fun z : Momentum =>
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u))) z₀ := by
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun u : ℝ => Real.exp (-u)) ?_ ?_
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |>.congr_fun (fun u _ => by simp) measurableSet_Ioi) ?_
    · refine Filter.Eventually.of_forall fun z => ?_
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu' : 4 * u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      fun_prop (disch := assumption)
    · refine Filter.Eventually.of_forall fun z => ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hnn : 0 ≤ eucNormSq z := by unfold eucNormSq; positivity
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hdiv_nn : 0 ≤ m ^ 2 * eucNormSq z / (4 * u) := by positivity
      exact Real.exp_le_exp.mpr (by linarith)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      have hu' : 4 * u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have : ContinuousAt eucNormSq z₀ := hcont_r
      fun_prop (disch := assumption)
  have hcont_prod : ContinuousAt (fun z : Momentum =>
      (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u))) z₀ :=
    ((continuousAt_const.mul hcont_r).inv₀ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hr₀).ne').mul hcont_u
  refine hcont_prod.continuousWithinAt.congr_of_eventuallyEq ?_ (heatKernelProp4D_eq_u_integral m hz₀)
  refine nhdsWithin_le_nhds (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hρ) fun z hz => ?_)
  have hzne : z ≠ 0 := by
    intro h0; subst h0
    have hd := hball hz
    have h0' : eucNormSq 0 = 0 := by simp [eucNormSq]
    rw [h0', Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr₀] at hd
    linarith
  exact heatKernelProp4D_eq_u_integral m hzne

/-! ### Section 3: Non-Local-Integrability of the `:φ²:` 2-Point Function Near `0` -/

/-- **Non-Local-Integrability of the 4D Wick-Square 2-Point Function:**
For every `m > 0`, `z ↦ 2 * (heatKernelProp4D m z)²` grows like `|z|⁻⁴` near `0` and is NOT
locally integrable on `Metric.ball 0 1 ⊆ ℝ⁴`. -/
theorem not_integrableOn_wickSquare_twoPt {m : ℝ} (hm : 0 < m) :
    ¬ IntegrableOn (fun z : Momentum => 2 * (heatKernelProp4D m z) ^ 2) (Metric.ball 0 1) volume := by
  intro hint
  let R : ℝ := min (1 / 2) (1 / (4 * m))
  have hR_pos : 0 < R := lt_min (by norm_num) (by positivity)
  let c : ℝ := 2 * (Real.exp (-9 / 4) / (4 * Real.pi ^ 2)) ^ 2 / 16
  have hc_pos : 0 < c := by positivity
  let box (r : ℝ) : Set Momentum := Set.univ.pi fun _ : Fin 4 => Set.Icc (-r) r
  have hbox_meas (r : ℝ) : MeasurableSet (box r) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_vol (r : ℝ) (hr : 0 < r) : volume (box r) = ENNReal.ofReal ((2 * r) ^ 4) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  let ann (k : ℕ) : Set Momentum := box (R / (2 : ℝ) ^ k) \ box (R / (2 : ℝ) ^ (k + 1))
  have hann_meas (k : ℕ) : MeasurableSet (ann k) := (hbox_meas _).diff (hbox_meas _)
  have hann_sub_ball (k : ℕ) : ann k ⊆ Metric.ball 0 1 := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff zero_lt_one).mpr fun μ => ?_
    have hμ := hz.1 μ (Set.mem_univ _)
    rw [Real.norm_eq_abs, abs_lt]
    have hle : R / (2 : ℝ) ^ k ≤ 1 / 2 :=
      (div_le_self hR_pos.le (one_le_pow₀ (by norm_num))).trans (min_le_left _ _)
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hann_disj : Pairwise fun i j => Disjoint (ann i) (ann j) := fun i j hij => by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun z hzi hzj => hzi.2 fun μ _ => ?_
    have hμ := hzj.1 μ (Set.mem_univ _)
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
    have hdiv : R / (2 : ℝ) ^ j ≤ R / (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_left hR_pos.le (by positivity) hpow
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hann_vol (k : ℕ) : volume (ann k) = ENNReal.ofReal (15 * (R / (2 : ℝ) ^ k) ^ 4) := by
    have hsub : box (R / (2 : ℝ) ^ (k + 1)) ⊆ box (R / (2 : ℝ) ^ k) := fun z hz μ _ => by
      have hμ := hz μ (Set.mem_univ _)
      have hdiv : R / (2 : ℝ) ^ (k + 1) ≤ R / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_left hR_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    rw [measure_sdiff hsub (hbox_meas _).nullMeasurableSet
      (by rw [hbox_vol _ (by positivity)]; exact ENNReal.ofReal_ne_top),
      hbox_vol _ (by positivity), hbox_vol _ (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; rw [pow_succ]; ring
  have hann_lb (k : ℕ) :
      15 * c ≤ ∫ z in ann k, 2 * (heatKernelProp4D m z) ^ 2 := by
    let r_k : ℝ := R / (2 : ℝ) ^ k
    have hrk : 0 < r_k := by dsimp [r_k]; positivity
    have hpt (z : Momentum) (hz : z ∈ ann k) :
        c * r_k⁻¹ ^ 4 ≤ 2 * (heatKernelProp4D m z) ^ 2 := by
      have hzne : z ≠ 0 := by
        intro h0; subst h0; apply hz.2; intro μ _
        have hpos : 0 < R / (2 : ℝ) ^ (k + 1) := by positivity
        simp only [Set.mem_Icc, Pi.zero_apply]
        exact ⟨by linarith, by linarith⟩
      have hnorm_le : ‖z‖ ≤ r_k := (pi_norm_le_iff_of_nonneg hrk.le).mpr fun μ => by
        rw [Real.norm_eq_abs, abs_le]; exact hz.1 μ (Set.mem_univ _)
      have heuc_le : eucNormSq z ≤ 4 * r_k ^ 2 :=
        (eucNormSq_le_four_norm_sq z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) (by norm_num))
      have hsmall : m ^ 2 * eucNormSq z ≤ 1 := by
        have hrk_le : r_k ≤ 1 / (4 * m) :=
          (div_le_self hR_pos.le (one_le_pow₀ (by norm_num))).trans (min_le_right _ _)
        have hmr : m * r_k ≤ 1 / 4 := by
          calc m * r_k ≤ m * (1 / (4 * m)) := mul_le_mul_of_nonneg_left hrk_le hm.le
            _ = 1 / 4 := by field_simp [hm.ne']
        have hsq : m ^ 2 * (4 * r_k ^ 2) = 4 * (m * r_k) ^ 2 := by ring
        have hmr2 : (m * r_k) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [mul_nonneg hm.le hrk.le]
        nlinarith [mul_le_mul_of_nonneg_left heuc_le (sq_nonneg m)]
      have hge := heatKernelProp4D_ge_inv_sq hm hzne hsmall
      have hinv_ge : (4 * r_k ^ 2)⁻¹ ≤ (eucNormSq z)⁻¹ :=
        inv_anti₀ (eucNormSq_pos_of_ne_zero hzne) heuc_le
      have hG_ge : Real.exp (-9 / 4) / (4 * Real.pi ^ 2) * (4 * r_k ^ 2)⁻¹ ≤ heatKernelProp4D m z := by
        have h1 : Real.exp (-9 / 4) * (4 * Real.pi ^ 2 * eucNormSq z)⁻¹ =
            Real.exp (-9 / 4) / (4 * Real.pi ^ 2) * (eucNormSq z)⁻¹ := by
          rw [mul_inv]; ring
        rw [h1] at hge
        exact (mul_le_mul_of_nonneg_left hinv_ge (by positivity)).trans hge
      have hsq := pow_le_pow_left₀ (by positivity) hG_ge 2
      have h2 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)
      refine le_trans ?_ h2
      dsimp only [c]; field_simp [hrk.ne']; ring_nf; exact le_rfl
    have hconst_int : IntegrableOn (fun _ : Momentum => c * r_k⁻¹ ^ 4) (ann k) volume :=
      integrableOn_const (hs := by rw [hann_vol k]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on hconst_int (hint.mono_set (hann_sub_ball k)) (hann_meas k) hpt
    rw [setIntegral_const, Measure.real_def, hann_vol k, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmono
    refine le_trans ?_ hmono
    have heq : 15 * r_k ^ 4 * (c * r_k⁻¹ ^ 4) = 15 * c := by
      rw [inv_pow]; field_simp [hrk.ne']
    exact heq.ge
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ z in Metric.ball (0 : Momentum) 1, 2 * (heatKernelProp4D m z) ^ 2) / (15 * c))
  have hsum_le : (∑ k ∈ Finset.range N, ∫ z in ann k, 2 * (heatKernelProp4D m z) ^ 2) ≤
      ∫ z in Metric.ball (0 : Momentum) 1, 2 * (heatKernelProp4D m z) ^ 2 := by
    rw [← MeasureTheory.integral_biUnion_finset (Finset.range N) (fun k _ => hann_meas k)
      (fun i _ j _ hij => hann_disj hij) (fun k _ => hint.mono_set (hann_sub_ball k))]
    exact setIntegral_mono_set hint (ae_of_all _ fun z => by positivity)
      (Filter.Eventually.of_forall (Set.iUnion₂_subset fun k _ => hann_sub_ball k))
  have hlb_sum : (N : ℝ) * (15 * c) ≤ ∑ k ∈ Finset.range N, ∫ z in ann k, 2 * (heatKernelProp4D m z) ^ 2 := by
    calc (N : ℝ) * (15 * c) = ∑ _k ∈ Finset.range N, (15 * c) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => hann_lb k
  have hgt : (∫ z in Metric.ball (0 : Momentum) 1, 2 * (heatKernelProp4D m z) ^ 2) < (N : ℝ) * (15 * c) :=
    (div_lt_iff₀ (by positivity)).mp hN
  linarith

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
