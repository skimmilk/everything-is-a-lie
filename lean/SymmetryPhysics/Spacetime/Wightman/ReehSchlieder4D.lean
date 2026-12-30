/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.TubeHolomorphy4D
import SymmetryPhysics.Spacetime.Wightman.SpinStatistics4D
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# 4D Reeh–Schlieder Theorem: Fourier–Laplace Tube Holomorphy, Cyclicity, and Separability

1. **Multidimensional Fourier–Laplace Holomorphy (`fourierLaplace_differentiableOn_forwardTube`):**
   For any Borel measure `μ` supported on `(ClosedForwardCone)^n` and `L¹(μ)` density `g`, the
   `n`-point Fourier–Laplace transform is continuous on `ClosedForwardTube n`, Fréchet holomorphic
   (`DifferentiableOn ℂ`) on `ForwardTube n`, and vanishes identically whenever its real boundary
   vanishes on any nonempty open region `𝒪^n ⊂ (ℝ⁴)^n`.
2. **SNAG Spectral Continuation (`snagMatrixElementHolo`, `snag_matrixElement_eq_zero_of_open_vanishing`):**
   Directly from `(snagCovariantMomentumPVM U hcont).E ClosedForwardCone = 1`, every translation
   matrix element `a ↦ ⟪Ψ, U(poincareTrans a) χ⟫_ℂ` extends holomorphically to `ForwardTube 1`
   and vanishes on all of `ℝ⁴` if it vanishes on any nonempty open `V ⊆ ℝ⁴`.
3. **4D Reeh–Schlieder Cyclicity (`reeh_schlieder_bounded_cyclicity`, `reeh_schlieder_wightman_cyclicity`):**
   Unconditional all-`n` bounded-operator Reeh–Schlieder cyclicity via SNAG backward induction,
   plus `WightmanField4D` local-algebra cyclicity for `n`-point Fourier–Laplace correlations.
4. **4D Reeh–Schlieder Separability & Spin–Statistics Operator Upgrade:**
   Constructive nonempty open spacelike complement `exists_spacelike_open_ball_of_bounded`,
   separability for bounded and unbounded `WightmanField4D` operators, and the operator-level
   Spin–Statistics upgrade `spin_statistics_4d_operator_zero`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Multidimensional Fourier–Laplace Holomorphy on `ForwardTube n` -/

/-- Multidimensional Fourier–Laplace transform `F(z) = ∫ g(p) exp(i ∑_k p_k · z_k) dμ(p)`. -/
def fourierLaplace (n : ℕ) (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ)
    (z : Fin n → (Fin 4 → ℂ)) : ℂ :=
  ∫ p, g p * Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (z k)) ∂μ

private lemma abs_coord_le_zero_of_mem_closedForwardCone {p : Momentum}
    (hp : p ∈ Spacetime.WightmanTube.ClosedForwardCone) (μ : Fin 4) : |p μ| ≤ p 0 := by
  have hp0 := hp.1; have hp2 := hp.2; simp only [minkowskiQuad] at hp2
  fin_cases μ
  · change |p 0| ≤ p 0; rw [abs_of_nonneg hp0]
  · change |p 1| ≤ p 0; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)], by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]⟩
  · change |p 2| ≤ p 0; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)], by nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]⟩
  · change |p 3| ≤ p 0; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)], by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]⟩

private lemma norm_exp_I_sum_minkowskiBilinC {n : ℕ} (p : Fin n → Momentum) (z : Fin n → (Fin 4 → ℂ)) :
    ‖Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (z k))‖ =
      Real.exp (-∑ k : Fin n, minkowskiBilin (p k) (imVec (z k))) := by
  rw [Complex.norm_exp, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ => by simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec, imVec]
private lemma mul_exp_neg_le_inv {δ t : ℝ} (hδ : 0 < δ) : t * Real.exp (-δ * t) ≤ 1 / δ := by
  have h1 : δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
  have h2 : δ * t * Real.exp (-δ * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
  rw [le_div_iff₀ hδ]; linarith
private lemma continuous_exp_bilin_p {n : ℕ} (z : Fin n → (Fin 4 → ℂ)) :
    Continuous fun p : Fin n → Momentum => Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (z k)) := by
  refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
  have hp (μ : Fin 4) : Continuous fun p : Fin n → Momentum => (p k μ : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply k))
  unfold minkowskiBilinC ofRealVec
  exact (((hp 0).mul continuous_const).sub ((hp 1).mul continuous_const)).sub ((hp 2).mul continuous_const) |>.sub ((hp 3).mul continuous_const)
private lemma continuous_exp_bilin_z {n : ℕ} (p : Fin n → Momentum) :
    Continuous fun z : Fin n → (Fin 4 → ℂ) => Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (z k)) := by
  refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
  have hz (μ : Fin 4) : Continuous fun z : Fin n → (Fin 4 → ℂ) => z k μ := (continuous_apply μ).comp (continuous_apply k)
  unfold minkowskiBilinC ofRealVec
  exact ((continuous_const.mul (hz 0)).sub (continuous_const.mul (hz 1))).sub (continuous_const.mul (hz 2)) |>.sub (continuous_const.mul (hz 3))
private lemma exists_cone_margin_ball {y₀ : Momentum} (hy₀ : y₀ ∈ Spacetime.WightmanTube.ForwardCone) :
    ∃ r > 0, ∃ δ > 0, ∀ y, dist y y₀ < r → ∀ p ∈ Spacetime.WightmanTube.ClosedForwardCone, δ * p 0 ≤ minkowskiBilin p y := by
  let c : Momentum → ℝ := fun y => y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
  have hc_pos : 0 < c y₀ := (minkDot_nonneg_of_forwardCone (p := 0) ⟨le_rfl, by simp [minkNormSq_eq]⟩ (by rwa [openForwardCone_eq])).2
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    ((show Continuous c by unfold c; fun_prop).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show c y₀ / 2 < c y₀ by linarith)))
  refine ⟨r, hr_pos, c y₀ / 2, half_pos hc_pos, fun y hy p hp => ?_⟩
  have hcy : c y₀ / 2 < c y := hball hy
  have hy_open : y ∈ Spacetime.Wightman.OpenForwardCone := by
    have hsq_lt : Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) < y 0 := by
      have : 0 < c y := lt_trans (half_pos hc_pos) hcy; unfold c at this; linarith
    refine ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) hsq_lt, ?_⟩
    rw [minkNormSq_eq]; have hsq := Real.sq_sqrt (show 0 ≤ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)]
  exact le_trans (mul_le_mul_of_nonneg_right hcy.le hp.1) (minkDot_nonneg_of_forwardCone (by rwa [closedForwardCone_eq]) hy_open).1

/-- Continuity of the `n`-point Fourier–Laplace transform on `ClosedForwardTube n`. -/
theorem fourierLaplace_continuousOn_closedForwardTube {n : ℕ}
    {μ : Measure (Fin n → Momentum)} {g : (Fin n → Momentum) → ℂ}
    (hsupp : μ (ClosedForwardConeConfig n)ᶜ = 0) (hg : Integrable g μ) :
    ContinuousOn (fourierLaplace n μ g) (ClosedForwardTube n) := by
  intro z₀ _
  have hae_supp : ∀ᵐ p ∂μ, p ∈ ClosedForwardConeConfig n := by rwa [ae_iff]
  refine MeasureTheory.continuousWithinAt_of_dominated
    (F := fun (z : Fin n → (Fin 4 → ℂ)) (p : Fin n → Momentum) =>
      g p * Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (z k)))
    (bound := fun p => ‖g p‖)
    (Filter.Eventually.of_forall fun z => hg.aestronglyMeasurable.mul (continuous_exp_bilin_p z).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => by
      filter_upwards [hae_supp] with p hp
      rw [norm_mul, norm_exp_I_sum_minkowskiBilinC]
      have hnn : 0 ≤ ∑ k : Fin n, minkowskiBilin (p k) (imVec (z k)) :=
        Finset.sum_nonneg fun k _ => minkowskiBilin_nonneg_of_mem_closedForwardCone (hp k) (hz k)
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)))
    hg.norm (Filter.Eventually.of_forall fun p =>
      (continuous_const.mul (continuous_exp_bilin_z p)).continuousAt.continuousWithinAt)

/-- **Multidimensional Fourier–Laplace Holomorphy on `ForwardTube n`:** For any Borel measure `μ`
supported on `(ClosedForwardCone)^n` and `L¹(μ)` density `g`, `fourierLaplace n μ g` is Fréchet
holomorphic (`DifferentiableOn ℂ`) on `ForwardTube n`. -/
theorem fourierLaplace_differentiableOn_forwardTube {n : ℕ}
    {μ : Measure (Fin n → Momentum)} {g : (Fin n → Momentum) → ℂ}
    (hsupp : μ (ClosedForwardConeConfig n)ᶜ = 0) (hg : Integrable g μ) :
    DifferentiableOn ℂ (fourierLaplace n μ g) (Spacetime.WightmanTube.ForwardTube n) := by
  intro z₀ hz₀
  have hae_supp : ∀ᵐ p ∂μ, p ∈ ClosedForwardConeConfig n := by rwa [ae_iff]
  choose rk hrk δk hδk hbd using fun k : Fin n => exists_cone_margin_ball (hz₀ k)
  let r : ℝ := if hn : n = 0 then 1 else Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ rk
  let δ : ℝ := if hn : n = 0 then 1 else Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ δk
  have hr_pos : 0 < r := by by_cases hn : n = 0 <;> simp [r, hn]; exact (Finset.lt_inf'_iff _).mpr fun k _ => hrk k
  have hδ_pos : 0 < δ := by by_cases hn : n = 0 <;> simp [δ, hn]; exact (Finset.lt_inf'_iff _).mpr fun k _ => hδk k
  have hball_bd : ∀ z ∈ Metric.ball z₀ r, ∀ p ∈ ClosedForwardConeConfig n,
      δ * ∑ k : Fin n, p k 0 ≤ ∑ k : Fin n, minkowskiBilin (p k) (imVec (z k)) := by
    intro z hz p hp; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    have hn : n ≠ 0 := (Fin.pos k).ne'
    have hrle : r ≤ rk k := by simp only [r, dif_neg hn]; exact Finset.inf'_le _ (Finset.mem_univ k)
    have hδle : δ ≤ δk k := by simp only [δ, dif_neg hn]; exact Finset.inf'_le _ (Finset.mem_univ k)
    have hdy : dist (imVec (z k)) (imVec (z₀ k)) < rk k := by
      rw [dist_pi_lt_iff (hrk k)]; intro μ; rw [Real.dist_eq]
      change |(z k μ).im - (z₀ k μ).im| < rk k; rw [← Complex.sub_im]
      have hd : ‖z k μ - z₀ k μ‖ ≤ dist z z₀ := by
        rw [← Complex.dist_eq]; exact (dist_le_pi_dist (z k) (z₀ k) μ).trans (dist_le_pi_dist z z₀ k)
      exact lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans hd) (lt_of_lt_of_le (Metric.mem_ball.mp hz) hrle)
    exact le_trans (mul_le_mul_of_nonneg_right hδle (hp k).1) (hbd k _ hdy (p k) (hp k))
  let Llin : (Fin n → Momentum) →ₗ[ℝ] ((Fin n → (Fin 4 → ℂ)) →L[ℂ] ℂ) :=
    { toFun := fun p => LinearMap.toContinuousLinearMap
        { toFun := fun h => I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (h k)
          map_add' := fun _ _ => by rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC]; ring
          map_smul' := fun c h => by
            simp only [RingHom.id_apply, smul_eq_mul]
            calc I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) ((c • h) k)
                = I * ∑ k : Fin n, c * minkowskiBilinC (ofRealVec (p k)) (h k) := by congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC]; ring
              _ = c * (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (h k)) := by rw [← Finset.mul_sum]; ring }
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by
        change I * ∑ k : Fin n, _ = I * _ + I * _; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC, ofRealVec]; ring
      map_smul' := fun c p => ContinuousLinearMap.ext fun h => by
        change I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (c • p k)) (h k) = (c : ℂ) * (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (h k))
        calc I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (c • p k)) (h k)
            = I * ∑ k : Fin n, (c : ℂ) * minkowskiBilinC (ofRealVec (p k)) (h k) := by congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC, ofRealVec]; ring
          _ = (c : ℂ) * (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (h k)) := by rw [← Finset.mul_sum]; ring }
  have hL_norm : ∀ p ∈ ClosedForwardConeConfig n, ‖Llin p‖ ≤ 4 * ∑ k : Fin n, p k 0 := fun p hp => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => (hp k).1)) fun h => ?_
    change ‖I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (h k)‖ ≤ _
    rw [norm_mul, Complex.norm_I, one_mul, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hhk (μ : Fin 4) : ‖h k μ‖ ≤ ‖h‖ := (norm_le_pi_norm (h k) μ).trans (norm_le_pi_norm h k)
    have hpk (μ : Fin 4) : ‖(p k μ : ℂ)‖ ≤ p k 0 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_coord_le_zero_of_mem_closedForwardCone (hp k) μ
    have htri : ‖minkowskiBilinC (ofRealVec (p k)) (h k)‖ ≤
        ‖(p k 0 : ℂ) * h k 0‖ + ‖(p k 1 : ℂ) * h k 1‖ + ‖(p k 2 : ℂ) * h k 2‖ + ‖(p k 3 : ℂ) * h k 3‖ := by
      unfold minkowskiBilinC ofRealVec
      linarith [norm_sub_le ((p k 0 : ℂ) * h k 0 - (p k 1 : ℂ) * h k 1 - (p k 2 : ℂ) * h k 2) ((p k 3 : ℂ) * h k 3),
        norm_sub_le ((p k 0 : ℂ) * h k 0 - (p k 1 : ℂ) * h k 1) ((p k 2 : ℂ) * h k 2), norm_sub_le ((p k 0 : ℂ) * h k 0) ((p k 1 : ℂ) * h k 1)]
    have hle : ‖(p k 0 : ℂ) * h k 0‖ + ‖(p k 1 : ℂ) * h k 1‖ + ‖(p k 2 : ℂ) * h k 2‖ + ‖(p k 3 : ℂ) * h k 3‖ ≤ 4 * p k 0 * ‖h‖ := by
      simp only [norm_mul]; linarith [mul_le_mul (hpk 0) (hhk 0) (norm_nonneg _) (hp k).1,
        mul_le_mul (hpk 1) (hhk 1) (norm_nonneg _) (hp k).1, mul_le_mul (hpk 2) (hhk 2) (norm_nonneg _) (hp k).1,
        mul_le_mul (hpk 3) (hhk 3) (norm_nonneg _) (hp k).1]
    exact htri.trans hle
  let K : (Fin n → (Fin 4 → ℂ)) → (Fin n → Momentum) → ℂ := fun z p => g p * Complex.exp (Llin p z)
  let K' : (Fin n → (Fin 4 → ℂ)) → (Fin n → Momentum) → ((Fin n → (Fin 4 → ℂ)) →L[ℂ] ℂ) := fun z p => K z p • Llin p
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := K) (F' := K')
    (bound := fun p => (4 / δ) * ‖g p‖) (x₀ := z₀) (s := Metric.ball z₀ r) (Metric.ball_mem_nhds z₀ hr_pos)
    (Filter.Eventually.of_forall fun z => hg.aestronglyMeasurable.mul (continuous_exp_bilin_p z).aestronglyMeasurable)
    (hg.norm.mono' (hg.aestronglyMeasurable.mul (continuous_exp_bilin_p z₀).aestronglyMeasurable)
      (by filter_upwards [hae_supp] with p hp
          change ‖g p * Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (z₀ k))‖ ≤ ‖g p‖
          rw [norm_mul, norm_exp_I_sum_minkowskiBilinC]
          have hnn : 0 ≤ ∑ k : Fin n, minkowskiBilin (p k) (imVec (z₀ k)) :=
            Finset.sum_nonneg fun k _ => minkowskiBilin_nonneg_of_mem_closedForwardCone (hp k) (forwardCone_subset_closedForwardCone (hz₀ k))
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))))
    ((hg.aestronglyMeasurable.mul (continuous_exp_bilin_p z₀).aestronglyMeasurable).smul
      (LinearMap.continuous_of_finiteDimensional Llin).aestronglyMeasurable)
    (by filter_upwards [hae_supp] with p hp z hz
        simp only [K', K, norm_smul, norm_mul]
        have hexp : ‖Complex.exp (Llin p z)‖ ≤ Real.exp (-δ * ∑ k : Fin n, p k 0) := by
          change ‖Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (z k))‖ ≤ _
          rw [norm_exp_I_sum_minkowskiBilinC]; exact Real.exp_le_exp.mpr (by linarith [hball_bd z hz p hp])
        have hme := mul_exp_neg_le_inv (t := ∑ k : Fin n, p k 0) hδ_pos
        calc ‖g p‖ * ‖Complex.exp (Llin p z)‖ * ‖Llin p‖
            ≤ ‖g p‖ * Real.exp (-δ * ∑ k : Fin n, p k 0) * (4 * ∑ k : Fin n, p k 0) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) (hL_norm p hp) (norm_nonneg _) (by positivity)
          _ = 4 * ((∑ k : Fin n, p k 0) * Real.exp (-δ * ∑ k : Fin n, p k 0)) * ‖g p‖ := by ring
          _ ≤ 4 * (1 / δ) * ‖g p‖ := by nlinarith [norm_nonneg (g p)]
          _ = 4 / δ * ‖g p‖ := by ring)
    (hg.norm.const_mul (4 / δ))
    (Filter.Eventually.of_forall fun p z _ => by
      simpa [K', K, smul_smul] using ((Complex.hasDerivAt_exp (Llin p z)).comp_hasFDerivAt z (Llin p).hasFDerivAt).const_mul (g p))).differentiableAt.differentiableWithinAt

/-- **Product-Region Vanishing for `n`-Point Fourier–Laplace Functions:** Vanishing on `𝒪^n` for
any nonempty open `𝒪 ⊆ ℝ⁴` forces vanishing on all of `ForwardTube n` and all of `(ℝ⁴)^n`. -/
theorem fourierLaplace_eq_zero_of_open_region_vanishing {n : ℕ}
    {μ : Measure (Fin n → Momentum)} {g : (Fin n → Momentum) → ℂ}
    (hsupp : μ (ClosedForwardConeConfig n)ᶜ = 0) (hg : Integrable g μ)
    {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty)
    (hzero : ∀ x : Fin n → Momentum, (∀ k, x k ∈ 𝒪) → fourierLaplace n μ g (ofRealConfig x) = 0) :
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube n, fourierLaplace n μ g z = 0) ∧
    (∀ x : Fin n → Momentum, fourierLaplace n μ g (ofRealConfig x) = 0) := by
  let U : Set (Fin n → Momentum) := { x | ∀ k, x k ∈ 𝒪 }
  have hU_open : IsOpen U := by
    rw [show U = ⋂ k : Fin n, (fun x : Fin n → Momentum => x k) ⁻¹' 𝒪 by ext x; simp [U]]
    exact isOpen_iInter_of_finite fun k => h𝒪_open.preimage (continuous_apply k)
  rcases h𝒪_ne with ⟨x₀, hx₀⟩
  exact forwardTube_real_boundary_eq_zero (fourierLaplace_differentiableOn_forwardTube hsupp hg)
    hU_open ⟨fun _ => x₀, fun _ => hx₀⟩ (fourierLaplace_continuousOn_closedForwardTube hsupp hg) hzero

/-! ### Section 2: SNAG Spectral Continuation and Reeh–Schlieder Cyclicity -/

lemma eq_zero_of_orth_dense_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set H} (hdense : Dense (Submodule.span ℂ S : Set H)) {v : H}
    (horth : ∀ s ∈ S, ⟪v, s⟫_ℂ = 0) : v = 0 := by
  have hspan : ∀ χ ∈ Submodule.span ℂ S, ⟪v, χ⟫_ℂ = 0 := fun χ hχ =>
    Submodule.span_induction horth (by simp)
      (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hχ
  exact inner_self_eq_zero.mp ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset
    (closure_mono hspan (hdense.closure_eq.symm ▸ Set.mem_univ v)))

lemma dense_span_of_orth_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Set H} (h : ∀ Ψ : H, (∀ v ∈ S, ⟪Ψ, v⟫_ℂ = 0) → Ψ = 0) :
    Dense (Submodule.span ℂ S : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro Ψ hΨ; refine h Ψ fun v hv => ?_
  rw [← inner_conj_symm, hΨ v (Submodule.le_topologicalClosure _ (Submodule.subset_span hv)), map_zero]

section SNAGContinuation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
variable (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
/-- Under `P.E ClosedForwardCone = 1`, every SNAG diagonal measure is supported on `ClosedForwardCone`. -/
theorem snagDiagMeasure_support_forwardCone
    (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1) (ψ : H) :
    snagDiagMeasure U hcont ψ Spacetime.WightmanTube.ClosedForwardConeᶜ = 0 := by
  rw [← closedForwardCone_eq]
  have hcompl : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardConeᶜ ψ = 0 := by
    have h := congr_arg (fun T : H →L[ℂ] H => T ψ) (pvm_compl (snagCovariantMomentumPVM U hcont) closedForwardCone_measurable)
    rw [hspec] at h; simpa using h
  have hreal : (snagDiagMeasure U hcont ψ).real Spacetime.Wightman.ClosedForwardConeᶜ = 0 := by
    have h1 := inner_snagProj_self U hcont Spacetime.Wightman.ClosedForwardConeᶜ ψ
    change ⟪ψ, (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardConeᶜ ψ⟫_ℂ = _ at h1
    rw [hcompl, inner_zero_right] at h1; exact_mod_cast h1.symm
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal; exact hreal.resolve_right (measure_ne_top _ _)
private def embed1 (p : Momentum) : Fin 1 → Momentum := fun _ => p
/-- Holomorphic 1-point Fourier–Laplace extension of `a ↦ ⟪Ψ, U(poincareTrans a) χ⟫_ℂ` to `ForwardTube 1`. -/
def snagMatrixElementHolo (Ψ χ : H) (z : Fin 1 → (Fin 4 → ℂ)) : ℂ :=
  (1 / 4 : ℂ) *
    (fourierLaplace 1 ((snagDiagMeasure U hcont (Ψ + χ)).map embed1) (fun _ => 1) z -
     fourierLaplace 1 ((snagDiagMeasure U hcont (Ψ - χ)).map embed1) (fun _ => 1) z -
     I * (fourierLaplace 1 ((snagDiagMeasure U hcont (Ψ + I • χ)).map embed1) (fun _ => 1) z -
          fourierLaplace 1 ((snagDiagMeasure U hcont (Ψ - I • χ)).map embed1) (fun _ => 1) z))
private lemma map_embed1_support (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1)
    (φ : H) : (snagDiagMeasure U hcont φ).map embed1 (ClosedForwardConeConfig 1)ᶜ = 0 := by
  have hem : Measurable embed1 := measurable_pi_lambda _ fun _ => measurable_id
  rw [Measure.map_apply hem (closedForwardConeConfig_measurable 1).compl,
    show embed1 ⁻¹' (ClosedForwardConeConfig 1)ᶜ = Spacetime.WightmanTube.ClosedForwardConeᶜ by ext p; simp [embed1, ClosedForwardConeConfig]]
  exact snagDiagMeasure_support_forwardCone U hcont hspec φ
omit [CompleteSpace H] in
private lemma fourierLaplace_map_embed1_real (φ : H) (a : Momentum) :
    fourierLaplace 1 ((snagDiagMeasure U hcont φ).map embed1) (fun _ => 1)
      (ofRealConfig (fun _ : Fin 1 => a)) = ⟪φ, U (poincareTrans a) φ⟫_ℂ := by
  have hem : Measurable embed1 := measurable_pi_lambda _ fun _ => measurable_id
  unfold fourierLaplace
  rw [integral_map hem.aemeasurable (by simpa only [one_mul] using (continuous_exp_bilin_p (ofRealConfig (fun _ : Fin 1 => a))).aestronglyMeasurable),
    snagDiagMeasure_fourier U hcont φ a]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [embed1, ofRealConfig, one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  congr 2; simp [minkowskiBilinC, ofRealVec, minkDot]; ring
omit [CompleteSpace H] in
/-- On real vectors `a ∈ ℝ⁴`, `snagMatrixElementHolo` recovers `⟪Ψ, U(poincareTrans a) χ⟫_ℂ`. -/
theorem snagMatrixElementHolo_real (Ψ χ : H) (a : Momentum) :
    snagMatrixElementHolo U hcont Ψ χ (ofRealConfig (fun _ : Fin 1 => a)) = ⟪Ψ, U (poincareTrans a) χ⟫_ℂ := by
  unfold snagMatrixElementHolo
  simp only [fourierLaplace_map_embed1_real, map_add, map_sub, map_smul,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf; simp [Complex.I_sq]; ring
/-- `snagMatrixElementHolo` is holomorphic on `ForwardTube 1` and continuous on `ClosedForwardTube 1`. -/
theorem snagMatrixElementHolo_holo
    (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1) (Ψ χ : H) :
    DifferentiableOn ℂ (snagMatrixElementHolo U hcont Ψ χ) (Spacetime.WightmanTube.ForwardTube 1) ∧
    ContinuousOn (snagMatrixElementHolo U hcont Ψ χ) (ClosedForwardTube 1) := by
  have hint (φ : H) : Integrable (fun _ : Fin 1 → Momentum => (1 : ℂ)) ((snagDiagMeasure U hcont φ).map embed1) := by
    have : IsFiniteMeasure ((snagDiagMeasure U hcont φ).map embed1) := Measure.isFiniteMeasure_map _ embed1
    exact integrable_const (1 : ℂ)
  have hd (φ : H) := fourierLaplace_differentiableOn_forwardTube (map_embed1_support U hcont hspec φ) (hint φ)
  have hc (φ : H) := fourierLaplace_continuousOn_closedForwardTube (map_embed1_support U hcont hspec φ) (hint φ)
  exact ⟨((((hd (Ψ + χ)).sub (hd (Ψ - χ))).sub (((hd (Ψ + I • χ)).sub (hd (Ψ - I • χ))).const_mul I))).const_mul (1 / 4 : ℂ),
    ((((hc (Ψ + χ)).sub (hc (Ψ - χ))).sub (((hc (Ψ + I • χ)).sub (hc (Ψ - I • χ))).const_mul I))).const_mul (1 / 4 : ℂ)⟩
/-- **1-Point SNAG Edge-of-the-Wedge Vanishing:** Vanishing on any nonempty open `V ⊆ ℝ⁴` forces vanishing on `ℝ⁴`. -/
theorem snag_matrixElement_eq_zero_of_open_vanishing
    (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1)
    (Ψ χ : H) {V : Set Momentum} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hzero : ∀ a ∈ V, ⟪Ψ, U (poincareTrans a) χ⟫_ℂ = 0) :
    ∀ a : Momentum, ⟪Ψ, U (poincareTrans a) χ⟫_ℂ = 0 := by
  have ⟨hd, hc⟩ := snagMatrixElementHolo_holo U hcont hspec Ψ χ
  rcases hV_ne with ⟨a₀, ha₀⟩
  have hreal := (forwardTube_real_boundary_eq_zero hd (hV_open.preimage (continuous_apply 0))
    ⟨fun _ => a₀, ha₀⟩ hc (fun x hx => by
      rw [show x = fun _ : Fin 1 => x 0 from funext fun i => by fin_cases i; rfl,
        snagMatrixElementHolo_real]; exact hzero (x 0) hx)).2
  intro a; simpa [snagMatrixElementHolo_real] using hreal (fun _ : Fin 1 => a)
/-- Translation-conjugated operator `α_a(A) = U(a) A U(-a)` and `n`-fold translated product. -/
def transConjOp (a : Momentum) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (U (poincareTrans a)).toContinuousLinearMap ∘L A ∘L (U (poincareTrans (-a))).toContinuousLinearMap
def transOpProd : {n : ℕ} → (Fin n → (H →L[ℂ] H)) → (Fin n → Momentum) → H → H
  | 0, _, _, ψ => ψ
  | _ + 1, A, a, ψ => transConjOp U (a 0) (A 0) (transOpProd (fun k => A k.succ) (fun k => a k.succ) ψ)
private def shiftedGapProd : {n : ℕ} → (Fin n → (H →L[ℂ] H)) → (Fin n → Momentum) → H → H
  | 0, _, _, ψ => ψ
  | _ + 1, A, ξ, ψ => U (poincareTrans (ξ 0)) (A 0 (shiftedGapProd (fun k => A k.succ) (fun k => ξ k.succ) ψ))

omit [CompleteSpace H] in
private lemma trans_transOpProd (Ω : H) (hΩ : ∀ g : PoincareCover, U g Ω = Ω) :
    ∀ {n : ℕ} (b : Momentum) (B : Fin n → (H →L[ℂ] H)) (c : Fin n → Momentum),
      U (poincareTrans b) (transOpProd U B c Ω) = transOpProd U B (fun k => c k + b) Ω := by
  intro n; induction n with
  | zero => intro b _ _; simpa [transOpProd] using hΩ (poincareTrans b)
  | succ m ihm =>
    intro b B c
    change U (poincareTrans b) (U (poincareTrans (c 0)) (B 0 (U (poincareTrans (-c 0))
      (transOpProd U (fun k => B k.succ) (fun k => c k.succ) Ω)))) =
      U (poincareTrans (c 0 + b)) (B 0 (U (poincareTrans (-(c 0 + b)))
        (transOpProd U (fun k => B k.succ) (fun k => c k.succ + b) Ω)))
    rw [unitary_mul_apply, poincareTrans_add, show b + c 0 = c 0 + b by abel]; congr 2
    rw [← ihm b (fun k => B k.succ) (fun k => c k.succ), unitary_mul_apply, poincareTrans_add, show -(c 0 + b) + b = -c 0 by abel]

omit [CompleteSpace H] in
private lemma transOpProd_eq_shiftedGapProd (Ω : H) (hΩ : ∀ g : PoincareCover, U g Ω = Ω) :
    ∀ {n : ℕ} (A : Fin n → (H →L[ℂ] H)) (a : Fin n → Momentum),
      transOpProd U A a Ω =
        shiftedGapProd U A (fun k => if _hk : k.1 = 0 then a k else a k - a ⟨k.1 - 1, by omega⟩) Ω := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro A a
    change U (poincareTrans (a 0)) (A 0 (U (poincareTrans (-a 0))
      (transOpProd U (fun k => A k.succ) (fun k => a k.succ) Ω))) = _
    rw [trans_transOpProd U Ω hΩ (-a 0), ih]; simp only [shiftedGapProd, Fin.val_zero, ↓reduceDIte]
    congr 2; congr 1; funext k
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero]
      rw [show (⟨0 + 1 - 1, by omega⟩ : Fin (n + 1)) = 0 from rfl]; abel
    · simp only [hk, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero]
      rw [show (⟨k.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = (⟨k.1 - 1, by omega⟩ : Fin n).succ from Fin.ext (by simp; omega)]; abel

/-- **Unconditional All-`n` SNAG Reeh–Schlieder Vanishing:** Vanishing of
`⟪Ψ, U(ξ₀) A₀ ⋯ U(ξ_{n-1}) A_{n-1} Ω⟫_ℂ` on a nonempty open `V ⊆ ℝ⁴` forces vanishing on all of `(ℝ⁴)^n`. -/
theorem reeh_schlieder_gapProd_vanishing
    (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1)
    {n : ℕ} (A : Fin n → (H →L[ℂ] H)) (Ω : H) {V : Set Momentum} (hV_open : IsOpen V) (hV_ne : V.Nonempty) :
    ∀ Ψ : H, (∀ ξ : Fin n → Momentum, (∀ k, ξ k ∈ V) → ⟪Ψ, shiftedGapProd U A ξ Ω⟫_ℂ = 0) →
      ∀ ξ : Fin n → Momentum, ⟪Ψ, shiftedGapProd U A ξ Ω⟫_ℂ = 0 := by
  induction n with
  | zero => intro Ψ h0 _; exact h0 Fin.elim0 (fun k => Fin.elim0 k)
  | succ n ih =>
    intro Ψ h0 ξ
    have hall0 : ∀ (a₀ : Momentum) (ξ' : Fin n → Momentum), (∀ k, ξ' k ∈ V) →
        ⟪Ψ, U (poincareTrans a₀) (A 0 (shiftedGapProd U (fun k => A k.succ) ξ' Ω))⟫_ℂ = 0 :=
      fun a₀ ξ' hξ' => snag_matrixElement_eq_zero_of_open_vanishing U hcont hspec Ψ _ hV_open hV_ne
        (fun b hb => h0 (Fin.cons b ξ') (Fin.cases hb hξ')) a₀
    let Ψ' : H := ContinuousLinearMap.adjoint (A 0) (U (poincareTrans (-ξ 0)) Ψ)
    have hΨ'_eq (ξ' : Fin n → Momentum) :
        ⟪Ψ', shiftedGapProd U (fun k => A k.succ) ξ' Ω⟫_ℂ =
          ⟪Ψ, U (poincareTrans (ξ 0)) (A 0 (shiftedGapProd U (fun k => A k.succ) ξ' Ω))⟫_ℂ := by
      dsimp only [Ψ']; rw [ContinuousLinearMap.adjoint_inner_left, ← poincareTrans_inv, ← unitary_inner_inv_left]
    simpa [shiftedGapProd, hΨ'_eq] using
      ih (fun k => A k.succ) Ψ' (fun ξ' hξ' => by rw [hΨ'_eq]; exact hall0 (ξ 0) ξ' hξ') (fun k => ξ k.succ)

/-- Successive difference (gap) variables `(a_0, a_1 - a_0, …, a_{n-1} - a_{n-2})` of an
`n`-tuple of spacetime shifts `a : Fin n → Momentum`, matching the spectrum support `(V̄₊)^n`
of `U(a_0) φ(f_0) U(a_1 - a_0) ⋯ U(a_{n-1} - a_{n-2}) φ(f_{n-1}) Ω`. -/
def shiftGapConfig {n : ℕ} (a : Fin n → Momentum) : Fin n → Momentum :=
  fun k => if hk : k.1 = 0 then a k else a k - a ⟨k.1 - 1, by omega⟩

private lemma shiftGapConfig_prefixSum {n : ℕ} {ε : ℝ} (hε : 0 < ε) {ξ : Fin n → Momentum}
    (hξ : ∀ k, ξ k ∈ Metric.ball (0 : Momentum) (ε / (n + 1 : ℝ))) :
    let b : Fin n → Momentum := fun k => ∑ j : Fin n, if j.1 ≤ k.1 then ξ j else 0
    shiftGapConfig b = ξ ∧ ∀ k : Fin n, ‖b k‖ < ε := by
  intro b; constructor
  · funext k; unfold shiftGapConfig; by_cases hk : k.1 = 0
    · rw [dif_pos hk]; dsimp only [b]
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) = if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k <;> simp [hj, show j ≠ k → ¬ j.1 ≤ k.1 by intro h; omega]]; simp
    · rw [dif_neg hk]; dsimp only [b]; rw [← Finset.sum_sub_distrib]
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) - (if j.1 ≤ k.1 - 1 then ξ j else 0) = if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k
        · subst hj; simp [show ¬ j.1 ≤ j.1 - 1 by omega]
        · by_cases hle : j.1 ≤ k.1 <;> simp [hj, hle, show j.1 ≤ k.1 → j.1 ≤ k.1 - 1 by intro; omega,
            show ¬ j.1 ≤ k.1 → ¬ j.1 ≤ k.1 - 1 by intro; omega]]; simp
  · intro k; have hδ : 0 < ε / (n + 1 : ℝ) := by positivity
    calc ‖b k‖ ≤ ∑ j : Fin n, ‖if j.1 ≤ k.1 then ξ j else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (ε / (n + 1 : ℝ)) := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact (by simpa [Metric.mem_ball, dist_zero_right] using hξ j : ‖ξ j‖ < ε / (n + 1 : ℝ)).le
          · rw [norm_zero]; exact hδ.le
      _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith

/-- **Unconditional 4D Reeh–Schlieder Vanishing (Bounded Local Operators):** Vanishing of
`⟪Ψ, α_{a₁}(A₁) ⋯ α_{a_n}(A_n) Ω⟫_ℂ` for `‖a_k‖ < ε` forces vanishing for ALL `a_k ∈ ℝ⁴`. -/
theorem reeh_schlieder_bounded_npoint_vanishing
    (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1)
    (Ω : H) (hΩ : ∀ g : PoincareCover, U g Ω = Ω)
    {n : ℕ} (A : Fin n → (H →L[ℂ] H)) {ε : ℝ} (hε : 0 < ε) (Ψ : H)
    (hlocal : ∀ a : Fin n → Momentum, (∀ k, ‖a k‖ < ε) → ⟪Ψ, transOpProd U A a Ω⟫_ℂ = 0) :
    ∀ a : Fin n → Momentum, ⟪Ψ, transOpProd U A a Ω⟫_ℂ = 0 := by
  have hball : ∀ ξ : Fin n → Momentum, (∀ k, ξ k ∈ Metric.ball (0 : Momentum) (ε / (n + 1 : ℝ))) →
      ⟪Ψ, shiftedGapProd U A ξ Ω⟫_ℂ = 0 := fun ξ hξ => by
    obtain ⟨hgap, hbn⟩ := shiftGapConfig_prefixSum hε hξ
    rw [← hgap]; unfold shiftGapConfig; rw [← transOpProd_eq_shiftedGapProd U Ω hΩ A]; exact hlocal _ hbn
  have hvan := reeh_schlieder_gapProd_vanishing U hcont hspec A Ω Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by positivity)⟩ Ψ hball
  intro a; rw [transOpProd_eq_shiftedGapProd U Ω hΩ A a]; exact hvan _
/-- **4D Reeh–Schlieder Cyclicity Theorem (Bounded Local Algebras):** Local cyclicity follows from
global cyclicity of the translated algebra on `Ω`. -/
theorem reeh_schlieder_bounded_cyclicity
    (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1)
    (Ω : H) (hΩ : ∀ g : PoincareCover, U g Ω = Ω) {G : Set (H →L[ℂ] H)} {ε : ℝ} (hε : 0 < ε) (S_loc : Submodule ℂ H)
    (hloc : ∀ (n : ℕ) (A : Fin n → (H →L[ℂ] H)), (∀ k, A k ∈ G) → ∀ a : Fin n → Momentum, (∀ k, ‖a k‖ < ε) → transOpProd U A a Ω ∈ S_loc)
    (hglob_dense : Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (A : Fin n → (H →L[ℂ] H)) (a : Fin n → Momentum), (∀ k, A k ∈ G) ∧ v = transOpProd U A a Ω } : Set H)) :
    Dense (S_loc : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro Ψ hΨ; refine eq_zero_of_orth_dense_span hglob_dense ?_
  rintro _ ⟨n, A, a, hAG, rfl⟩
  refine reeh_schlieder_bounded_npoint_vanishing U hcont hspec Ω hΩ A hε Ψ (fun b hb => ?_) a
  have h0 : ⟪transOpProd U A b Ω, Ψ⟫_ℂ = 0 := hΨ _ (Submodule.le_topologicalClosure S_loc (hloc n A hAG b hb))
  rw [← inner_conj_symm, h0, map_zero]

end SNAGContinuation

/-! ### Section 3: Spacelike Complements, Reeh–Schlieder Separability, and Spin–Statistics Upgrade -/

/-- Every bounded spacetime region `𝒪 ⊆ ℝ⁴` admits a nonempty open ball `𝒪'` strictly spacelike
separated from `𝒪` (explicitly `Metric.ball ![0, 2 * max R 0 + 2, 0, 0] 1`). -/
theorem exists_spacelike_open_ball_of_bounded {𝒪 : Set Momentum} (hbdd : Bornology.IsBounded 𝒪) :
    ∃ 𝒪' : Set Momentum, IsOpen 𝒪' ∧ 𝒪'.Nonempty ∧ ∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Momentum)
  let R₀ : ℝ := max R 0; let y₀ : Momentum := ![0, 2 * R₀ + 2, 0, 0]
  refine ⟨Metric.ball y₀ 1, Metric.isOpen_ball, ⟨y₀, Metric.mem_ball_self zero_lt_one⟩, fun x hx y hy => ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hx_le (μ : Fin 4) : |x μ| ≤ R₀ := (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x μ).trans hxR : |x μ| ≤ R).trans (le_max_left R 0)
  have hy_lt (μ : Fin 4) : |y μ - y₀ μ| < 1 := by
    have := lt_of_le_of_lt (dist_le_pi_dist y y₀ μ) (Metric.mem_ball.mp hy); rwa [Real.dist_eq] at this
  have h0 : |x 0 - y 0| < R₀ + 1 := by
    have hy0 : |y 0| < 1 := by simpa [y₀] using hy_lt 0
    rw [abs_lt]; constructor <;> linarith [(abs_le.mp (hx_le 0)).1, (abs_le.mp (hx_le 0)).2, (abs_lt.mp hy0).1, (abs_lt.mp hy0).2]
  have h1 : R₀ + 1 < y 1 - x 1 := by
    have hy1 : |y 1 - (2 * R₀ + 2)| < 1 := by simpa [y₀] using hy_lt 1
    linarith [(abs_le.mp (hx_le 1)).2, (abs_lt.mp hy1).1]
  have hR0 : 0 ≤ R₀ := le_max_right R 0
  change minkNormSq (x - y) < 0; rw [minkNormSq_eq]; simp only [Pi.sub_apply]
  have hsq0 : (x 0 - y 0) ^ 2 < (R₀ + 1) ^ 2 := by have := abs_lt.mp h0; nlinarith
  nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3), show (R₀ + 1) ^ 2 < (x 1 - y 1) ^ 2 by nlinarith]
private lemma foldr_comm_anticomm_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (A : V →ₗ[ℂ] V) (B : ι → V →ₗ[ℂ] V) (v₀ : V) (h0 : A v₀ = 0)
    (l : List ι) (hcomm : ∀ i ∈ l, ∀ u : V, A (B i u) = B i (A u) ∨ A (B i u) = -B i (A u)) :
    A (l.foldr (fun i u => B i u) v₀) = 0 := by
  induction l with
  | nil => exact h0
  | cons i is ih =>
    simp only [List.foldr_cons]
    rcases hcomm i List.mem_cons_self (is.foldr (fun j u => B j u) v₀) with hc | ha
    · rw [hc, ih fun j hj => hcomm j (List.mem_cons_of_mem i hj), map_zero]
    · rw [ha, ih fun j hj => hcomm j (List.mem_cons_of_mem i hj), map_zero, neg_zero]
/-- **Reeh–Schlieder Separability (Bounded Operators):** Any `A : H →L[ℂ] H` with `A Ω = 0` that
commutes or anticommutes with a cyclic algebra `ℬ` on `Ω` satisfies `A = 0` on all of `H`. -/
theorem reeh_schlieder_separability_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : H) (ℬ : Set (H →L[ℂ] H)) (A : H →L[ℂ] H) (hAΩ : A Ω = 0)
    (hloc : ∀ B ∈ ℬ, (∀ ψ, A (B ψ) = B (A ψ)) ∨ (∀ ψ, A (B ψ) = -B (A ψ)))
    (hdense : Dense (Submodule.span ℂ { v : H | ∃ (l : List (H →L[ℂ] H)), (∀ B ∈ l, B ∈ ℬ) ∧ v = l.foldr (fun B u => B u) Ω } : Set H)) :
    A = 0 := by
  have hspan : ∀ v ∈ Submodule.span ℂ { v : H | ∃ (l : List (H →L[ℂ] H)), (∀ B ∈ l, B ∈ ℬ) ∧ v = l.foldr (fun B u => B u) Ω }, A v = 0 := by
    intro v hv; refine Submodule.span_induction ?_ (map_zero A)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero]) (fun _ _ _ hx => by rw [map_smul, hx, smul_zero]) hv
    rintro _ ⟨l, hl, rfl⟩
    exact foldr_comm_anticomm_zero A.toLinearMap (fun B => B.toLinearMap) Ω hAΩ l fun B hB u => (hloc B (hl B hB)).imp (fun h => h u) (fun h => h u)
  exact ContinuousLinearMap.ext fun ψ => (isClosed_eq A.continuous continuous_const).closure_subset (closure_mono hspan (hdense.closure_eq.symm ▸ Set.mem_univ ψ))

section WightmanSeparability
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Local field polynomial sets `𝒜(𝒪) Ω` and `𝒜†(𝒪) Ω` inside `H` for `F : WightmanField4D ρ H`. -/
def localFieldMonomials (F : WightmanField4D ρ H) (𝒪 : Set Momentum) : Set H :=
  { v | ∃ l : List (Fin d × TestFn4D), (∀ p ∈ l, Function.support p.2 ⊆ 𝒪) ∧
    v = (l.foldr (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1 }
def localAdjFieldMonomials (F : WightmanField4D ρ H) (𝒪 : Set Momentum) : Set H :=
  { v | ∃ l : List (Fin d × TestFn4D), (∀ p ∈ l, Function.support p.2 ⊆ 𝒪) ∧
    v = (l.foldr (fun p u => F.fieldAdj p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1 }

/-- **Reeh–Schlieder Cyclicity for `WightmanField4D` (Difference-Variable Fourier–Laplace):**
If every `n`-point shifted correlation admits an `L¹` Fourier–Laplace representation on
`(ClosedForwardCone)^n` in the successive difference variables `shiftGapConfig a`
`(a_0, a_1 - a_0, …, a_{n-1} - a_{n-2})`, then `𝒜(𝒪) Ω` is dense whenever the global translated
span is dense. -/
theorem reeh_schlieder_wightman_cyclicity (F : WightmanField4D ρ H) {𝒪 : Set Momentum}
    (hfl : ∀ (Ψ : H) (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D), (∀ k, Function.support (f k) ⊆ 𝒪) →
      ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
        μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
        ∀ a : Fin n → Momentum,
          ⟪Ψ, ((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
            (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1⟫_ℂ =
          fourierLaplace n μ g (ofRealConfig (shiftGapConfig a)))
    (hglob_dense : Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ b : Momentum, ‖b‖ < ε → Function.support (poincareTestAct (poincareTrans b) (f k)) ⊆ 𝒪) ∧
        v = ((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
          (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1 } : Set H)) :
    Dense (Submodule.span ℂ (localFieldMonomials F 𝒪) : Set H) := by
  refine dense_span_of_orth_eq_zero fun Ψ hΨ => eq_zero_of_orth_dense_span hglob_dense ?_
  rintro _ ⟨n, α, f, a, hf, ⟨ε, hε, hshift⟩, rfl⟩
  obtain ⟨μ, g, hsupp, hg, hrep⟩ := hfl Ψ n α f hf; rw [hrep a]
  have hδ : 0 < ε / (n + 1 : ℝ) := by positivity
  refine (fourierLaplace_eq_zero_of_open_region_vanishing hsupp hg Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩ fun ξ hξ => ?_).2 (shiftGapConfig a)
  obtain ⟨hgap, hb_norm⟩ := shiftGapConfig_prefixSum hε hξ
  rw [← hgap, ← hrep]
  exact hΨ _ ⟨_, fun p hp => by rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩; exact hshift k _ (hb_norm k), rfl⟩

/-- **Reeh–Schlieder Separability for Unbounded `WightmanField4D`:** Using `F.field_adj_inner`
and `OpSpacelikeComm F ∨ OpSpacelikeAnticomm F`, `F.fieldAdj α (conjTestFn f) Ω = 0` forces `F.field α f = 0`. -/
theorem reeh_schlieder_separability_wightman (F : WightmanField4D ρ H)
    (hloc : OpSpacelikeComm F ∨ OpSpacelikeAnticomm F)
    {𝒪 𝒪' : Set Momentum} (hsp : ∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet)
    {α : Fin d} {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac_adj : F.fieldAdj α (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0)
    (hdense : Dense (Submodule.span ℂ (localFieldMonomials F 𝒪') : Set H)) : F.field α f = 0 := by
  have hsp_pair : ∀ g : TestFn4D, Function.support g ⊆ 𝒪' → SpacelikeSeparated g (conjTestFn f) := fun g hg x y hx hy => by
    have hxy := hsp y (hsupp (by simpa [conjTestFn_apply] using hy)) x (hg hx)
    change minkNormSq (x - y) < 0; rwa [show minkNormSq (x - y) = minkNormSq (y - x) by simp [minkNormSq_eq]; ring]
  refine LinearMap.ext fun ψ => Subtype.ext (eq_zero_of_orth_dense_span hdense ?_)
  rintro _ ⟨l, hl, rfl⟩
  rw [F.field_adj_inner α f ψ, foldr_comm_anticomm_zero (F.fieldAdj α (conjTestFn f))
    (fun p => F.field p.1 p.2) ⟨F.Ω, F.Ω_mem_domain⟩ hvac_adj l fun p hp u => ?_]; simp
  rcases hloc with hc | ha
  · exact Or.inl (sub_eq_zero.mp (hc p.1 α p.2 (conjTestFn f) (hsp_pair p.2 (hl p hp)) u)).symm
  · exact Or.inr (eq_neg_of_add_eq_zero_right (ha p.1 α p.2 (conjTestFn f) (hsp_pair p.2 (hl p hp)) u))

/-- Adjoint counterpart of Reeh–Schlieder separability on `F.domain`. -/
theorem reeh_schlieder_separability_wightman_adj (F : WightmanField4D ρ H)
    (hloc : OpSpacelikeComm F ∨ OpSpacelikeAnticomm F)
    {𝒪 𝒪' : Set Momentum} (hsp : ∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet)
    {α : Fin d} {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : F.field α (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0)
    (hdense : Dense (Submodule.span ℂ (localAdjFieldMonomials F 𝒪') : Set H)) : F.fieldAdj α f = 0 := by
  have hsp_pair : ∀ g : TestFn4D, Function.support g ⊆ 𝒪' → SpacelikeSeparated (conjTestFn f) g :=
    fun g hg x y hx hy => hsp x (hsupp (by simpa [conjTestFn_apply] using hx)) y (hg hy)
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  refine LinearMap.ext fun ψ => Subtype.ext (eq_zero_of_orth_dense_span hdense ?_)
  rintro _ ⟨l, hl, rfl⟩
  rw [← inner_conj_symm, ← hcc, ← F.field_adj_inner α (conjTestFn f),
    foldr_comm_anticomm_zero (F.field α (conjTestFn f)) (fun p => F.fieldAdj p.1 p.2)
      ⟨F.Ω, F.Ω_mem_domain⟩ hvac l fun p hp u => ?_]; simp
  rcases hloc with hc | ha
  · exact Or.inl (sub_eq_zero.mp (hc α p.1 (conjTestFn f) p.2 (hsp_pair p.2 (hl p hp)) u))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (ha α p.1 (conjTestFn f) p.2 (hsp_pair p.2 (hl p hp)) u))

/-- **Reeh–Schlieder Spin–Statistics Operator Upgrade:** Under wrong statistics, `SpinStatistics4D`
forces `φ_α(f) Ω = 0` and `φ_α†(f) Ω = 0`; by Reeh–Schlieder separability against the nonempty open
spacelike complement `𝒪'` of any bounded support `𝒪`, `F.field α f = 0 ∧ F.fieldAdj α f = 0` on `F.domain`. -/
theorem spin_statistics_4d_operator_zero (F : WightmanField4D ρ H)
    (hwrong : (Even ρ.parity ∧ SatisfiesSpacelikeAnticomm F.twoPoint ∧ OpSpacelikeAnticomm F) ∨
              (Odd ρ.parity ∧ SatisfiesSpacelikeComm F.twoPoint ∧ OpSpacelikeComm F))
    (hcyc : ∀ 𝒪' : Set Momentum, IsOpen 𝒪' → 𝒪'.Nonempty →
      Dense (Submodule.span ℂ (localFieldMonomials F 𝒪') : Set H) ∧
      Dense (Submodule.span ℂ (localAdjFieldMonomials F 𝒪') : Set H))
    (α : Fin d) (f : TestFn4D) (hbdd : Bornology.IsBounded (Function.support f)) :
    F.field α f = 0 ∧ F.fieldAdj α f = 0 := by
  obtain ⟨𝒪', h𝒪'_open, h𝒪'_ne, hsp⟩ := exists_spacelike_open_ball_of_bounded hbdd
  have ⟨hvac, hloc⟩ : (∀ g : TestFn4D, F.field α g ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧
      F.fieldAdj α g ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧ (OpSpacelikeComm F ∨ OpSpacelikeAnticomm F) := by
    rcases hwrong with ⟨he, ha2, haop⟩ | ⟨ho, hc2, hcop⟩
    · exact ⟨fun g => spin_statistics_4d_boson_anticomm_vanishes F he ha2 α g, Or.inr haop⟩
    · exact ⟨fun g => spin_statistics_4d_fermion_comm_vanishes F ho hc2 α g, Or.inl hcop⟩
  exact ⟨reeh_schlieder_separability_wightman F hloc hsp Set.Subset.rfl (hvac (conjTestFn f)).2 (hcyc 𝒪' h𝒪'_open h𝒪'_ne).1,
    reeh_schlieder_separability_wightman_adj F hloc hsp Set.Subset.rfl (hvac (conjTestFn f)).1 (hcyc 𝒪' h𝒪'_open h𝒪'_ne).2⟩

end WightmanSeparability

end
end SymmetryPhysics.Spacetime.Wightman
