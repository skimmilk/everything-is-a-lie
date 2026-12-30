/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.TubeHolomorphy4D
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Coercive Forward-Tube Decay, Tempered Spectral Measures, and `n`-Point Laplace Kernel

Analytic and measure-theoretic foundation for the `n`-point Fourier–Laplace forward-tube
holomorphy and distributional boundary-value theorems:

1. **Sharp Coercive Light-Cone Lower Bound (`minkowski_im_pos_of_forwardCone_closedForwardCone`)**
   and uniform ball exponential decay (`exists_forwardTube_ball_decay`) on
   `WightmanTube.ForwardTube m`, together with explicit polynomial-times-exponential domination
   (`poly_mul_exp_neg_le`).
2. **Tempered Spectral Measures & Polynomially-Bounded Densities (`IsLaplaceTemperedSpectral`,
   `IsPolyTemperedSpectral`, `IsPolyBoundedDensity`):** Automatic `SigmaFinite`, polynomial-to-Laplace
   implication, finite-measure and Lebesgue-measure instances (`isPolyTemperedSpectral_volume_restrict`),
   and `SL(2, ℂ)`-invariance of Lebesgue measure on `(V̄₊)^m` (`measure_map_sl2ActConfig_volume_restrict`).
3. **`nPointLaplaceWightman` Definition & Integrability:** Defines the `m`-point Fourier–Laplace
   transform on `(ℂ⁴)^m`, proves its real-boundary Fourier representation, and proves integrability
   on `ForwardTube m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal

noncomputable section

/-! ### Section 1: Coercive Forward-Cone Lower Bound and Uniform Ball Decay -/

/-- On `ClosedForwardCone`, the `ℓ∞` norm `‖p‖` equals the energy component `p 0`. -/
lemma norm_eq_coord_zero_of_mem_closedForwardCone {p : Momentum}
    (hp : p ∈ Spacetime.WightmanTube.ClosedForwardCone) : ‖p‖ = p 0 := by
  have hp0 : 0 ≤ p 0 := hp.1
  have hp2 := hp.2
  simp only [minkowskiQuad] at hp2
  have hle : ∀ μ : Fin 4, ‖p μ‖ ≤ p 0 := by
    intro μ; rw [Real.norm_eq_abs]; fin_cases μ
    · change |p 0| ≤ p 0; exact (abs_of_nonneg hp0).le
    · change |p 1| ≤ p 0
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)],
        by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]⟩
    · change |p 2| ≤ p 0
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)],
        by nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]⟩
    · change |p 3| ≤ p 0
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)],
        by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]⟩
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hp0).mpr hle) ?_
  calc p 0 = |p 0| := (abs_of_nonneg hp0).symm
    _ = ‖p 0‖ := (Real.norm_eq_abs (p 0)).symm
    _ ≤ ‖p‖ := norm_le_pi_norm p 0

/-- **Sharp Coercive Forward-Cone Lower Bound:** For every `η ∈ ForwardCone` and
`p ∈ ClosedForwardCone`, `c(η) = η₀ - ‖η⃗‖₂ > 0` satisfies `c(η) * ‖p‖ ≤ minkowskiBilin p η`. -/
theorem minkowski_im_pos_of_forwardCone_closedForwardCone {p η : Momentum}
    (hp : p ∈ Spacetime.WightmanTube.ClosedForwardCone)
    (hη : η ∈ Spacetime.WightmanTube.ForwardCone) :
    0 < η 0 - Real.sqrt (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) ∧
    (η 0 - Real.sqrt (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2)) * ‖p‖ ≤ minkowskiBilin p η := by
  have h := minkDot_nonneg_of_forwardCone (by rwa [closedForwardCone_eq]) (by rwa [openForwardCone_eq])
  rw [norm_eq_coord_zero_of_mem_closedForwardCone hp]
  exact ⟨h.2, h.1⟩

/-- Exact norm of the `m`-point Fourier–Laplace exponential kernel on `(ℂ⁴)^m`. -/
lemma norm_exp_I_sum_minkowskiBilinC_eq {m : ℕ} (p : Fin m → Momentum) (z : Fin m → (Fin 4 → ℂ)) :
    ‖Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))‖ =
      Real.exp (-∑ k : Fin m, minkowskiBilin (p k) (imVec (z k))) := by
  rw [Complex.norm_exp, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec, imVec]

/-- Continuity of the Fourier–Laplace exponential kernel in momentum `p`. -/
lemma continuous_exp_sum_minkowskiBilinC_p {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) :
    Continuous fun p : Fin m → Momentum =>
      Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k)) := by
  refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
  have hp (μ : Fin 4) : Continuous fun p : Fin m → Momentum => (p k μ : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply k))
  unfold minkowskiBilinC ofRealVec
  exact (((hp 0).mul continuous_const).sub ((hp 1).mul continuous_const)).sub
    ((hp 2).mul continuous_const) |>.sub ((hp 3).mul continuous_const)

private lemma exists_single_cone_margin_ball {η₀ : Momentum}
    (hη₀ : η₀ ∈ Spacetime.WightmanTube.ForwardCone) :
    ∃ r > 0, ∃ δ > 0, ∀ η, dist η η₀ < r →
      η ∈ Spacetime.WightmanTube.ForwardCone ∧
      ∀ p ∈ Spacetime.WightmanTube.ClosedForwardCone, δ * ‖p‖ ≤ minkowskiBilin p η := by
  let c : Momentum → ℝ := fun η => η 0 - Real.sqrt (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2)
  have hc₀ : 0 < c η₀ :=
    (minkowski_im_pos_of_forwardCone_closedForwardCone (p := 0)
      ⟨le_rfl, by simp [minkowskiQuad]⟩ hη₀).1
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    ((show Continuous c by unfold c; fun_prop).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show c η₀ / 2 < c η₀ by linarith)))
  refine ⟨r, hr_pos, c η₀ / 2, half_pos hc₀, fun η hη => ?_⟩
  have hcη : c η₀ / 2 < c η := hball hη
  have hη_cone : η ∈ Spacetime.WightmanTube.ForwardCone := by
    have hsq_lt : Real.sqrt (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) < η 0 := by
      have : 0 < c η := lt_trans (half_pos hc₀) hcη; unfold c at this; linarith
    refine ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) hsq_lt, ?_⟩
    simp only [minkowskiQuad]
    have hsq := Real.sq_sqrt (show 0 ≤ η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2)]
  refine ⟨hη_cone, fun p hp => ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right hcη.le (norm_nonneg p))
    (minkowski_im_pos_of_forwardCone_closedForwardCone hp hη_cone).2

/-- **Uniform Forward-Tube Ball Exponential Decay:** Around every `z₀ ∈ ForwardTube m`, there is a
ball `Metric.ball z₀ r ⊆ ForwardTube m` and margin `δ > 0` such that
`‖cexp (I * ∑ p_k · z_k)‖ ≤ exp (-δ * ∑ ‖p_k‖)` uniformly for `z ∈ Metric.ball z₀ r` and
`p ∈ ClosedForwardConeConfig m`. -/
theorem exists_forwardTube_ball_decay {m : ℕ} {z₀ : Fin m → (Fin 4 → ℂ)}
    (hz₀ : z₀ ∈ Spacetime.WightmanTube.ForwardTube m) :
    ∃ r > 0, ∃ δ > 0,
      Metric.ball z₀ r ⊆ Spacetime.WightmanTube.ForwardTube m ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ p ∈ ClosedForwardConeConfig m,
        δ * ∑ k : Fin m, ‖p k‖ ≤ ∑ k : Fin m, minkowskiBilin (p k) (imVec (z k)) ∧
        ‖Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))‖ ≤
          Real.exp (-δ * ∑ k : Fin m, ‖p k‖) := by
  choose rk hrk δk hδk hbd using fun k : Fin m => exists_single_cone_margin_ball (hz₀ k)
  let r : ℝ := if hm : m = 0 then 1
    else Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ rk
  let δ : ℝ := if hm : m = 0 then 1
    else Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ δk
  have hr_pos : 0 < r := by
    by_cases hm : m = 0; · simp [r, hm]
    · simp only [r, dif_neg hm]; exact (Finset.lt_inf'_iff _).mpr fun k _ => hrk k
  have hδ_pos : 0 < δ := by
    by_cases hm : m = 0; · simp [δ, hm]
    · simp only [δ, dif_neg hm]; exact (Finset.lt_inf'_iff _).mpr fun k _ => hδk k
  have hdist_im : ∀ {z : Fin m → (Fin 4 → ℂ)}, z ∈ Metric.ball z₀ r → ∀ k : Fin m,
      dist (imVec (z k)) (imVec (z₀ k)) < rk k := by
    intro z hz k
    have hm : m ≠ 0 := (Fin.pos k).ne'
    have hrle : r ≤ rk k := by simp only [r, dif_neg hm]; exact Finset.inf'_le _ (Finset.mem_univ k)
    rw [dist_pi_lt_iff (hrk k)]; intro μ; rw [Real.dist_eq]
    change |(z k μ).im - (z₀ k μ).im| < rk k; rw [← Complex.sub_im]
    have hd : ‖z k μ - z₀ k μ‖ ≤ dist z z₀ := by
      rw [← Complex.dist_eq]
      exact (dist_le_pi_dist (z k) (z₀ k) μ).trans (dist_le_pi_dist z z₀ k)
    exact lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans hd) (lt_of_lt_of_le (Metric.mem_ball.mp hz) hrle)
  refine ⟨r, hr_pos, δ, hδ_pos, fun z hz k => (hbd k _ (hdist_im hz k)).1, fun z hz p hp => ?_⟩
  have hsum : δ * ∑ k : Fin m, ‖p k‖ ≤ ∑ k : Fin m, minkowskiBilin (p k) (imVec (z k)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    have hm : m ≠ 0 := (Fin.pos k).ne'
    have hδle : δ ≤ δk k := by simp only [δ, dif_neg hm]; exact Finset.inf'_le _ (Finset.mem_univ k)
    exact le_trans (mul_le_mul_of_nonneg_right hδle (norm_nonneg _))
      ((hbd k _ (hdist_im hz k)).2 (p k) (hp k))
  refine ⟨hsum, ?_⟩
  rw [norm_exp_I_sum_minkowskiBilinC_eq]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Explicit polynomial-times-exponential domination: `(1 + t)^N * exp(-δ t) ≤ N! * exp(δ) / δ^N`. -/
lemma poly_mul_exp_neg_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (N : ℕ) :
    (1 + t) ^ N * Real.exp (-δ * t) ≤ (Nat.factorial N : ℝ) * Real.exp δ / δ ^ N := by
  have hu : 0 ≤ δ * (1 + t) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hu (N + 1)
  have hterm : (δ * (1 + t)) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (δ * (1 + t)) :=
    (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hsum
  have hfac : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hmul : (δ * (1 + t)) ^ N ≤ (Nat.factorial N : ℝ) * Real.exp (δ * (1 + t)) := by
    linarith [(div_le_iff₀ hfac).mp hterm]
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-δ * t)).le
  have hexp : Real.exp (δ * (1 + t)) * Real.exp (-δ * t) = Real.exp δ := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_pow, mul_assoc, mul_assoc, hexp] at hmul2
  exact (le_div_iff₀' (pow_pos hδ N)).mpr hmul2

/-! ### Section 2: Tempered Spectral Measures, Polynomially-Bounded Densities, and Lebesgue Invariance -/

/-- A Borel measure `μ` on `(ℝ⁴)^m` is **Laplace-tempered with forward-cone support** if it is
supported on `(V̄₊)^m` and `exp(-δ ∑ ‖p_k‖)` is `μ`-integrable for every `δ > 0`. -/
def IsLaplaceTemperedSpectral (m : ℕ) (μ : Measure (Fin m → Momentum)) : Prop :=
  μ (ClosedForwardConeConfig m)ᶜ = 0 ∧
  ∀ δ : ℝ, 0 < δ → Integrable (fun p : Fin m → Momentum => Real.exp (-δ * ∑ k : Fin m, ‖p k‖)) μ

/-- A Borel measure `μ` on `(ℝ⁴)^m` is **polynomially tempered with forward-cone support** if it is
supported on `(V̄₊)^m` and `((1 + ∑ ‖p_k‖)^M)⁻¹` is `μ`-integrable for some `M : ℕ`. -/
def IsPolyTemperedSpectral (m : ℕ) (μ : Measure (Fin m → Momentum)) : Prop :=
  μ (ClosedForwardConeConfig m)ᶜ = 0 ∧
  ∃ M : ℕ, Integrable (fun p : Fin m → Momentum => ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹) μ

/-- A complex spectral density `f` is **polynomially bounded** relative to `μ` if it is
`AEStronglyMeasurable` and `‖f p‖ ≤ C * (1 + ∑ ‖p_k‖)^N` `μ`-a.e. -/
def IsPolyBoundedDensity {m : ℕ} (μ : Measure (Fin m → Momentum))
    (f : (Fin m → Momentum) → ℂ) : Prop :=
  AEStronglyMeasurable f μ ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ᵐ p ∂μ, ‖f p‖ ≤ C * (1 + ∑ k : Fin m, ‖p k‖) ^ N

lemma IsPolyTemperedSpectral.toLaplaceTempered {m : ℕ} {μ : Measure (Fin m → Momentum)}
    (hμ : IsPolyTemperedSpectral m μ) : IsLaplaceTemperedSpectral m μ := by
  rcases hμ with ⟨hsupp, M, hM⟩
  refine ⟨hsupp, fun δ hδ => ?_⟩
  let K : ℝ := (Nat.factorial M : ℝ) * Real.exp δ / δ ^ M
  have hmeas : AEStronglyMeasurable (fun p : Fin m → Momentum => Real.exp (-δ * ∑ k : Fin m, ‖p k‖)) μ :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine (hM.const_mul K).mono' hmeas (ae_of_all _ fun p => ?_)
  have hS : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hpos : 0 < (1 + ∑ k : Fin m, ‖p k‖) ^ M := pow_pos (by linarith) M
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbd := poly_mul_exp_neg_le hδ hS M
  calc Real.exp (-δ * ∑ k : Fin m, ‖p k‖)
      = ((1 + ∑ k : Fin m, ‖p k‖) ^ M * Real.exp (-δ * ∑ k : Fin m, ‖p k‖)) *
          ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ := by
        rw [mul_comm ((1 + _) ^ M), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    _ ≤ K * ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ := mul_le_mul_of_nonneg_right hbd (inv_nonneg.mpr hpos.le)

lemma IsPolyTemperedSpectral.sigmaFinite {m : ℕ} {μ : Measure (Fin m → Momentum)}
    (hμ : IsPolyTemperedSpectral m μ) : SigmaFinite μ := by
  rcases hμ with ⟨_, M, hM⟩
  refine ⟨⟨{
    set := fun n => { p : Fin m → Momentum | ∑ k : Fin m, ‖p k‖ ≤ (n : ℝ) }
    set_mem := fun _ => trivial
    finite := fun n => by
      let c : ℝ := ((1 + (n : ℝ)) ^ M)⁻¹
      have hc : 0 < c := inv_pos.mpr (pow_pos (by positivity) M)
      have hsub : { p : Fin m → Momentum | ∑ k : Fin m, ‖p k‖ ≤ (n : ℝ) } ⊆
          { p : Fin m → Momentum | c ≤ ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ } := by
        intro p hp
        change ∑ k : Fin m, ‖p k‖ ≤ (n : ℝ) at hp
        have hS : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
        have hpos : 0 < (1 + ∑ k : Fin m, ‖p k‖) ^ M := pow_pos (by linarith) M
        exact inv_anti₀ hpos (pow_le_pow_left₀ (by linarith) (by linarith) M)
      exact lt_of_le_of_lt (measure_mono hsub) (hM.measure_ge_lt_top hc)
    spanning := Set.eq_univ_iff_forall.mpr fun p => by
      obtain ⟨n, hn⟩ := exists_nat_ge (∑ k : Fin m, ‖p k‖)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩ }⟩⟩

lemma isPolyTemperedSpectral_of_isFiniteMeasure {m : ℕ} {μ : Measure (Fin m → Momentum)}
    [IsFiniteMeasure μ] (hsupp : μ (ClosedForwardConeConfig m)ᶜ = 0) :
    IsPolyTemperedSpectral m μ :=
  ⟨hsupp, 0, by simp⟩

/-- Polynomial-decay weight `((1 + ∑ ‖p_k‖)^(8m))⁻¹` is integrable against Lebesgue measure on `(ℝ⁴)^m`. -/
lemma integrable_inv_poly_volume (m : ℕ) :
    Integrable (fun p : Fin m → Momentum => ((1 + ∑ k : Fin m, ‖p k‖) ^ (8 * m))⁻¹) volume := by
  have h1D : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h4D : Integrable (fun q : Momentum => ∏ μ : Fin 4, (1 + q μ ^ 2)⁻¹) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 4 => (volume : Measure ℝ)) (fun _ => h1D)
  have hmD : Integrable (fun p : Fin m → Momentum => ∏ k : Fin m, ∏ μ : Fin 4, (1 + p k μ ^ 2)⁻¹) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin m => (volume : Measure Momentum)) (fun _ => h4D)
  have hcont_inv : Continuous fun p : Fin m → Momentum => ((1 + ∑ k : Fin m, ‖p k‖) ^ (8 * m))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun p =>
      (pow_pos (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (p k)]) (8 * m)).ne'
  refine hmD.mono' hcont_inv.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hS : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hpos : 0 < (1 + ∑ k : Fin m, ‖p k‖) ^ (8 * m) := pow_pos (by linarith) (8 * m)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hrhs_eq : (∏ k : Fin m, ∏ μ : Fin 4, (1 + p k μ ^ 2)⁻¹) =
      (∏ k : Fin m, ∏ μ : Fin 4, (1 + p k μ ^ 2))⁻¹ := by
    simp_rw [Finset.prod_inv_distrib]
  rw [hrhs_eq]
  refine inv_anti₀ (Finset.prod_pos fun k _ => Finset.prod_pos fun μ _ => by positivity) ?_
  have hprod_k : ∀ k : Fin m, (∏ μ : Fin 4, (1 + p k μ ^ 2)) ≤ (1 + ∑ j : Fin m, ‖p j‖) ^ 8 := fun k => by
    have hterm (μ : Fin 4) : 1 + p k μ ^ 2 ≤ (1 + ∑ j : Fin m, ‖p j‖) ^ 2 := by
      have habs : |p k μ| ≤ ∑ j : Fin m, ‖p j‖ :=
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (p k) μ : |p k μ| ≤ ‖p k‖).trans
          (Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ k))
      have hsq : p k μ ^ 2 ≤ (∑ j : Fin m, ‖p j‖) ^ 2 := by
        rw [← sq_abs (p k μ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      nlinarith [hS]
    calc ∏ μ : Fin 4, (1 + p k μ ^ 2)
        ≤ ∏ _μ : Fin 4, (1 + ∑ j : Fin m, ‖p j‖) ^ 2 :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun μ _ => hterm μ)
      _ = ((1 + ∑ j : Fin m, ‖p j‖) ^ 2) ^ 4 := by simp
      _ = (1 + ∑ j : Fin m, ‖p j‖) ^ 8 := by rw [← pow_mul]
  calc ∏ k : Fin m, ∏ μ : Fin 4, (1 + p k μ ^ 2)
      ≤ ∏ _k : Fin m, (1 + ∑ j : Fin m, ‖p j‖) ^ 8 :=
        Finset.prod_le_prod (fun k _ => Finset.prod_nonneg fun μ _ => by positivity) (fun k _ => hprod_k k)
    _ = ((1 + ∑ j : Fin m, ‖p j‖) ^ 8) ^ m := by simp
    _ = (1 + ∑ j : Fin m, ‖p j‖) ^ (8 * m) := by rw [← pow_mul]

/-- Lebesgue measure restricted to `(V̄₊)^m` is polynomially tempered (with `M = 8 * m`). -/
theorem isPolyTemperedSpectral_volume_restrict (m : ℕ) :
    IsPolyTemperedSpectral m (volume.restrict (ClosedForwardConeConfig m)) :=
  ⟨by rw [Measure.restrict_apply (closedForwardConeConfig_measurable m).compl]; simp,
   8 * m, (integrable_inv_poly_volume m).restrict⟩

/-- Every `SchwartzMap (Fin m → Momentum) ℂ` is integrable against Lebesgue measure on `(ℝ⁴)^m`. -/
lemma schwartz_config_integrable {m : ℕ} (φ : SchwartzMap (Fin m → Momentum) ℂ) :
    Integrable φ (volume : Measure (Fin m → Momentum)) := by
  obtain ⟨C₀, hC₀⟩ := φ.decay' 0 0
  obtain ⟨C₁, hC₁⟩ := φ.decay' (8 * m) 0
  let C : ℝ := ((m + 1 : ℝ) ^ (8 * m)) * (max C₀ 0 + max C₁ 0)
  refine ((integrable_inv_poly_volume m).const_mul C).mono' φ.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hS : 0 ≤ ∑ k : Fin m, ‖x k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpos : 0 < (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) := pow_pos (by linarith) (8 * m)
  have h0 : ‖φ x‖ ≤ max C₀ 0 := by
    have h := hC₀ x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  have h1 : ‖x‖ ^ (8 * m) * ‖φ x‖ ≤ max C₁ 0 := by
    have h := hC₁ x; rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  have hsum_le : ∑ k : Fin m, ‖x k‖ ≤ (m : ℝ) * ‖x‖ := by
    calc ∑ k : Fin m, ‖x k‖ ≤ ∑ _k : Fin m, ‖x‖ := Finset.sum_le_sum fun k _ => norm_le_pi_norm x k
      _ = (m : ℝ) * ‖x‖ := by simp
  have hbase : 1 + ∑ k : Fin m, ‖x k‖ ≤ (m + 1 : ℝ) * max 1 ‖x‖ := by
    have ha : 1 ≤ max 1 ‖x‖ := le_max_left _ _
    have hb : ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    nlinarith
  have hmax_pow : (max 1 ‖x‖) ^ (8 * m) ≤ 1 + ‖x‖ ^ (8 * m) := by
    rcases le_total ‖x‖ 1 with hle | hge
    · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg x) (8 * m)]
    · rw [max_eq_right hge]; linarith
  have hmul : (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) * ‖φ x‖ ≤ C := by
    calc (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) * ‖φ x‖
        ≤ (((m + 1 : ℝ) * max 1 ‖x‖) ^ (8 * m)) * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hbase (8 * m)) (norm_nonneg _)
      _ = (m + 1 : ℝ) ^ (8 * m) * ((max 1 ‖x‖) ^ (8 * m) * ‖φ x‖) := by rw [mul_pow, mul_assoc]
      _ ≤ (m + 1 : ℝ) ^ (8 * m) * ((1 + ‖x‖ ^ (8 * m)) * ‖φ x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax_pow (norm_nonneg _)) (by positivity)
      _ = (m + 1 : ℝ) ^ (8 * m) * (‖φ x‖ + ‖x‖ ^ (8 * m) * ‖φ x‖) := by ring
      _ ≤ (m + 1 : ℝ) ^ (8 * m) * (max C₀ 0 + max C₁ 0) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
  calc ‖φ x‖ = ((1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) * ‖φ x‖) * ((1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m))⁻¹ := by
        rw [mul_comm ((1 + _) ^ _), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    _ ≤ C * ((1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)

/-- Simultaneous real `SL(2, ℂ)` action on `m`-point real momentum configurations. -/
def sl2ActConfig {m : ℕ} (A : SL2C) (p : Fin m → Momentum) : Fin m → Momentum :=
  fun k => sl2Act A (p k)

lemma continuous_sl2ActConfig {m : ℕ} (A : SL2C) : Continuous (sl2ActConfig (m := m) A) :=
  continuous_pi fun k => (sl2ActCLE A).continuous.comp (continuous_apply k)

lemma sl2ActConfig_inv_left {m : ℕ} (A : SL2C) (p : Fin m → Momentum) :
    sl2ActConfig A⁻¹ (sl2ActConfig A p) = p := by
  funext k; simp [sl2ActConfig, ← sl2Act_mul, sl2Act_one]

lemma sl2ActConfig_inv_right {m : ℕ} (A : SL2C) (p : Fin m → Momentum) :
    sl2ActConfig A (sl2ActConfig A⁻¹ p) = p := by
  funext k; simp [sl2ActConfig, ← sl2Act_mul, sl2Act_one]

lemma measurePreserving_sl2Act_volume (A : SL2C) :
    MeasurePreserving (sl2Act A) (volume : Measure Momentum) volume := by
  have hmeas : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  have hdet : LinearMap.det (sl2ActCLE A).toLinearEquiv.symm.toLinearMap = 1 := by
    have hmat : (sl2ActCLE A).toLinearEquiv.symm.toLinearMap = Matrix.toLin' (lorentzMat A⁻¹) :=
      LinearMap.ext fun y => (lorentzMat_mulVec_eq_sl2Act A⁻¹ y).symm
    rw [hmat, LinearMap.det_toLin', lorentzMat_det]
  rw [Measure.map_apply hmeas hs]
  change volume ((sl2ActCLE A).toLinearEquiv ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearEquiv, hdet]; simp

lemma measure_map_sl2ActConfig_volume {m : ℕ} (A : SL2C) :
    Measure.map (sl2ActConfig (m := m) A) (volume : Measure (Fin m → Momentum)) = volume := by
  rw [volume_pi]; symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_sl2ActConfig A).measurable (MeasurableSet.univ_pi hs)]
  have hpre : sl2ActConfig A ⁻¹' Set.univ.pi s = Set.univ.pi (fun k => sl2Act A ⁻¹' s k) := by
    ext p; simp [sl2ActConfig]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_arg (fun ν : Measure Momentum => ν (s k)) (measurePreserving_sl2Act_volume A).map_eq
  have hmeasA : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
  rw [Measure.map_apply hmeasA (hs k)] at h
  exact h

lemma sl2Act_mem_closedForwardCone_iff (A : SL2C) (p : Momentum) :
    sl2Act A p ∈ Spacetime.WightmanTube.ClosedForwardCone ↔
      p ∈ Spacetime.WightmanTube.ClosedForwardCone := by
  rw [mem_closedForwardCone_iff_forall_minkDot_nonneg, mem_closedForwardCone_iff_forall_minkDot_nonneg]
  constructor
  · intro h y hy
    have h1 := h (sl2Act A y) (forwardCone_sl2Act_invariant A hy)
    rwa [minkowskiBilin_sl2Act] at h1
  · intro h y hy
    have h1 := h (sl2Act A⁻¹ y) (forwardCone_sl2Act_invariant A⁻¹ hy)
    have h2 := minkowskiBilin_sl2Act A p (sl2Act A⁻¹ y)
    rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] at h2
    linarith

/-- Lebesgue measure restricted to `(V̄₊)^m` is invariant under simultaneous `SL(2, ℂ)` Lorentz action. -/
theorem measure_map_sl2ActConfig_volume_restrict {m : ℕ} (A : SL2C) :
    Measure.map (sl2ActConfig (m := m) A) (volume.restrict (ClosedForwardConeConfig m)) =
      volume.restrict (ClosedForwardConeConfig m) := by
  have hmeas : Measurable (sl2ActConfig (m := m) A) := (continuous_sl2ActConfig A).measurable
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hpre : sl2ActConfig A ⁻¹' s ∩ ClosedForwardConeConfig m =
      sl2ActConfig A ⁻¹' (s ∩ ClosedForwardConeConfig m) := by
    ext p; simp [ClosedForwardConeConfig, sl2ActConfig, sl2Act_mem_closedForwardCone_iff]
  rw [hpre, ← Measure.map_apply hmeas (hs.inter (closedForwardConeConfig_measurable m)),
    measure_map_sl2ActConfig_volume A]

/-! ### Section 3: `nPointLaplaceWightman` Definition and Forward-Tube Integrability -/

/-- The `m`-point Fourier–Laplace Wightman transform
`W(z) = ∫ f(p) exp(i ∑_k p_k · z_k) dμ(p)` on `(ℂ⁴)^m`, matching `WightmanTube.ForwardTube m`
where `Im(z_k) ∈ V₊` gives `‖exp(i ∑_k p_k · z_k)‖ = exp(-∑_k p_k · Im(z_k))`. -/
def nPointLaplaceWightman (m : ℕ) (μ : Measure (Fin m → Momentum))
    (f : (Fin m → Momentum) → ℂ) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  ∫ p : Fin m → Momentum,
    f p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k)) ∂μ

/-- On real configurations `ofRealConfig ξ`, `nPointLaplaceWightman` equals the ordinary
`m`-point Minkowski Fourier transform. -/
theorem nPointLaplaceWightman_ofRealConfig {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (ξ : Fin m → Momentum) :
    nPointLaplaceWightman m μ f (ofRealConfig ξ) =
      ∫ p : Fin m → Momentum,
        f p * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (ξ k) : ℂ)) ∂μ := by
  unfold nPointLaplaceWightman
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  congr 3; exact Finset.sum_congr rfl fun k _ => by
    simp [ofRealConfig, ofRealVec, minkowskiBilinC, minkowskiBilin, minkDot]

/-- Integrability of the `nPointLaplaceWightman` integrand at every `z ∈ ForwardTube m` for any
Laplace-tempered spectral measure and polynomially-bounded density. -/
lemma integrable_nPointLaplaceWightman_integrand {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hμ : IsLaplaceTemperedSpectral m μ)
    (hf : IsPolyBoundedDensity μ f) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    Integrable (fun p : Fin m → Momentum =>
      f p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))) μ := by
  rcases hμ with ⟨hsupp, htemp⟩
  rcases hf with ⟨hmeas, C, hC, N, hbd⟩
  have hae_supp : ∀ᵐ p ∂μ, p ∈ ClosedForwardConeConfig m := by rwa [ae_iff]
  obtain ⟨r, hr, δ, hδ, _, hdecay⟩ := exists_forwardTube_ball_decay hz
  let K : ℝ := C * ((Nat.factorial N : ℝ) * Real.exp (δ / 2) / (δ / 2) ^ N)
  refine ((htemp (δ / 2) (half_pos hδ)).const_mul K).mono'
    (hmeas.mul (continuous_exp_sum_minkowskiBilinC_p z).aestronglyMeasurable) ?_
  filter_upwards [hae_supp, hbd] with p hp hfp
  have hS : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hexp := (hdecay z (Metric.mem_ball_self hr) p hp).2
  have hsplit : Real.exp (-δ * ∑ k : Fin m, ‖p k‖) =
      Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) * Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpoly := poly_mul_exp_neg_le (half_pos hδ) hS N
  rw [norm_mul]
  calc ‖f p‖ * ‖Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))‖
      ≤ (C * (1 + ∑ k : Fin m, ‖p k‖) ^ N) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) :=
        mul_le_mul hfp hexp (norm_nonneg _) (by positivity)
    _ = C * ((1 + ∑ k : Fin m, ‖p k‖) ^ N * Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖)) *
          Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) := by rw [hsplit]; ring
    _ ≤ C * ((Nat.factorial N : ℝ) * Real.exp (δ / 2) / (δ / 2) ^ N) *
          Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC) (Real.exp_pos _).le

end
end SymmetryPhysics.Spacetime.Wightman
