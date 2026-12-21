/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.SU2HeatKernelPositivity
import EverythingIsALie.YangMills2D.Geometry.HolonomyMeasure

/-!
# Feller–Markov Transition Semigroup, Infinitesimal Generator, Ergodicity, and Mean-Square Displacement on `SU(2)`

Establishes the analytic core of Driver's (1989) continuum Brownian motion on `SU(2) ≅ S³`:

1. **Exact Markov transition probability kernel and Feller semigroup on `SU(2)`:**
   defines `su2TransitionKernel t U V = heatKernel t (U⁻¹ * V)` and the Markov semigroup
   `su2MarkovOp`, proving strict positivity, probability normalization, positivity preservation,
   `L∞` contraction, continuity, left-translation and conjugation equivariance, exact
   Chapman–Kolmogorov semigroup composition, reversibility and invariance with respect to Haar
   measure, and pointwise Feller continuity at `t = 0⁺`.
2. **Exact infinitesimal generator and exponential ergodicity:**
   proves that every irreducible character `su2CharOnGroup n` is an exact eigenfunction of
   `su2MarkovOp t` with eigenvalue `exp(-t C₂(n/2))`, computes the exact right derivative at
   `t = 0⁺` (`-C₂(n/2) χ_n(U)`), and establishes uniform `L∞` exponential ergodicity to Haar
   equilibrium at the spectral-gap rate `exp(-3 t / 4)` for every continuous observable.
3. **Exact infinitesimal mean-square chordal displacement rate on `SU(2)`:**
   defines the chordal squared distance `su2ChordalDistSq U = 2 - χ₁(U)` (`= ‖U - I‖_HS² / 2`),
   proves `0 ≤ su2ChordalDistSq U ≤ 4` and `su2ChordalDistSq U = 0 ↔ U = 1`, evaluates the exact
   Brownian expectation `2 (1 - exp(-3 t / 4))`, and deduces the exact infinitesimal mean-square
   chordal displacement rate `3 / 2 = 2 C₂(1/2)` at `t = 0⁺`.
   (The infinite-dimensional path-space measure and continuous locally `γ`-Hölder sample-path
   modification are constructed in `YangMills2DSU2KolmogorovExtension` through
   `YangMills2DSU2ContinuousPaths`.)
-/

namespace EverythingIsALie.YangMills2D.DriverBrownian
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory Filter Topology
noncomputable section

/-! ### 1. Exact Markov Transition Kernel and Feller Semigroup on `SU(2)` -/

/-- Markov transition density on `SU(2)`: `p_t(U, V) = K_t(U⁻¹ V)`. -/
def su2TransitionKernel (t : ℝ) (U V : CompactSU 2) : ℝ :=
  heatKernel t (U⁻¹ * V)

/-- Feller–Markov transition semigroup on `SU(2)`:
`(P_t f)(U) = ∫_{SU(2)} K_t(U⁻¹ V) f(V) dμ(V)` for `t > 0`, and `f(U)` for `t ≤ 0`. -/
def su2MarkovOp (t : ℝ) (f : CompactSU 2 → ℝ) (U : CompactSU 2) : ℝ :=
  if 0 < t then ∫ V, su2TransitionKernel t U V * f V ∂su2HaarMeasure else f U

theorem su2TransitionKernel_pos {t : ℝ} (ht : 0 < t) (U V : CompactSU 2) :
    0 < su2TransitionKernel t U V :=
  heatKernel_pos ht (U⁻¹ * V)

theorem su2TransitionKernel_symm (t : ℝ) (U V : CompactSU 2) :
    su2TransitionKernel t U V = su2TransitionKernel t V U := by
  unfold su2TransitionKernel
  rw [← YangMills2DHolonomyMeasure.heatKernel_inv t (U⁻¹ * V)]
  congr 1; group

theorem integral_su2TransitionKernel {t : ℝ} (ht : 0 < t) (U : CompactSU 2) :
    ∫ V, su2TransitionKernel t U V ∂su2HaarMeasure = 1 := by
  unfold su2TransitionKernel
  rw [integral_mul_left_eq_self (μ := su2HaarMeasure) (heatKernel t) U⁻¹, integral_heatKernel_one ht]

/-- Exact Chapman–Kolmogorov convolution law for the Markov transition kernel:
`∫ V, p_{t₁}(U, V) p_{t₂}(V, W) dμ(V) = p_{t₁ + t₂}(U, W)`. -/
theorem integral_su2TransitionKernel_comp {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (U W : CompactSU 2) :
    ∫ V, su2TransitionKernel t₁ U V * su2TransitionKernel t₂ V W ∂su2HaarMeasure =
      su2TransitionKernel (t₁ + t₂) U W := by
  unfold su2TransitionKernel
  have hcont : Continuous (fun V : CompactSU 2 =>
      heatKernel t₁ (U⁻¹ * V) * heatKernel t₂ (V⁻¹ * W)) :=
    ((continuous_heatKernel ht₁).comp (continuous_const.mul continuous_id)).mul
      ((continuous_heatKernel ht₂).comp (continuous_inv.mul continuous_const))
  rw [← integral_su2_inv (fun V => heatKernel t₁ (U⁻¹ * V) * heatKernel t₂ (V⁻¹ * W)) hcont]
  have hrew : (fun V : CompactSU 2 => heatKernel t₁ (U⁻¹ * V⁻¹) * heatKernel t₂ (V⁻¹⁻¹ * W)) =
      fun V => heatKernel t₁ (U⁻¹ * V⁻¹) * heatKernel t₂ (V * W) := funext fun V => by rw [inv_inv]
  rw [hrew, YangMills2DHolonomyMeasure.integral_heatKernel_chord ht₁ ht₂ U⁻¹ W]

/-- Left-invariant shift representation of `su2MarkovOp` for `t > 0`:
`(P_t f)(U) = ∫ W, K_t(W) f(U W) dμ(W)`. -/
theorem su2MarkovOp_eq_integral_shift {t : ℝ} (ht : 0 < t) (f : CompactSU 2 → ℝ) (U : CompactSU 2) :
    su2MarkovOp t f U = ∫ W, heatKernel t W * f (U * W) ∂su2HaarMeasure := by
  rw [su2MarkovOp, if_pos ht, ← integral_mul_left_eq_self (μ := su2HaarMeasure)
      (fun V => su2TransitionKernel t U V * f V) U]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only [su2TransitionKernel]
  rw [inv_mul_cancel_left]

theorem su2MarkovOp_one (t : ℝ) (U : CompactSU 2) :
    su2MarkovOp t (fun _ => 1) U = 1 := by
  by_cases ht : 0 < t
  · simpa [su2MarkovOp, ht] using integral_su2TransitionKernel ht U
  · simp [su2MarkovOp, ht]

theorem su2MarkovOp_nonneg (t : ℝ) {f : CompactSU 2 → ℝ} (hf : ∀ V, 0 ≤ f V) (U : CompactSU 2) :
    0 ≤ su2MarkovOp t f U := by
  by_cases ht : 0 < t
  · rw [su2MarkovOp, if_pos ht]
    exact integral_nonneg fun V => mul_nonneg (su2TransitionKernel_pos ht U V).le (hf V)
  · simp [su2MarkovOp, ht, hf U]

theorem su2MarkovOp_abs_le (t : ℝ) {f : CompactSU 2 → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ V, |f V| ≤ M) (U : CompactSU 2) :
    |su2MarkovOp t f U| ≤ M := by
  by_cases ht : 0 < t
  · rw [su2MarkovOp, if_pos ht]
    have hK : Continuous (fun V : CompactSU 2 => su2TransitionKernel t U V) :=
      (continuous_heatKernel ht).comp (continuous_const.mul continuous_id)
    have hint : Integrable (fun V => su2TransitionKernel t U V * f V) su2HaarMeasure :=
      (hK.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdom : Integrable (fun V => su2TransitionKernel t U V * M) su2HaarMeasure :=
      (hK.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ V, su2TransitionKernel t U V * f V ∂su2HaarMeasure|
        = ‖∫ V, su2TransitionKernel t U V * f V ∂su2HaarMeasure‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ V, ‖su2TransitionKernel t U V * f V‖ ∂su2HaarMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ V, su2TransitionKernel t U V * M ∂su2HaarMeasure :=
          integral_mono hint.norm hdom fun V => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (su2TransitionKernel_pos ht U V)]
            exact mul_le_mul_of_nonneg_left (hM V) (su2TransitionKernel_pos ht U V).le
      _ = M := by rw [integral_mul_const, integral_su2TransitionKernel ht U, one_mul]
  · simp [su2MarkovOp, ht, hM U]

theorem continuous_su2MarkovOp (t : ℝ) {f : CompactSU 2 → ℝ} (hf : Continuous f) :
    Continuous (su2MarkovOp t f) := by
  by_cases ht : 0 < t
  · have hrew : su2MarkovOp t f = fun U => ∫ W, heatKernel t W * f (U * W) ∂su2HaarMeasure :=
      funext fun U => su2MarkovOp_eq_integral_shift ht f U
    rw [hrew]
    have hF : Continuous (fun p : CompactSU 2 × CompactSU 2 => heatKernel t p.2 * f (p.1 * p.2)) :=
      ((continuous_heatKernel ht).comp continuous_snd).mul (hf.comp (continuous_fst.mul continuous_snd))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    refine continuous_of_dominated (bound := fun _ => M)
      (fun U => ((continuous_heatKernel ht).mul (hf.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun W => hM (U, W) (Set.mem_univ _))
      (integrable_const _)
      (Eventually.of_forall fun W => continuous_const.mul (hf.comp (continuous_id.mul continuous_const)))
  · have hrew : su2MarkovOp t f = f := funext fun U => by simp [su2MarkovOp, ht]
    rw [hrew]; exact hf

/-- Exact left-translation equivariance of the `SU(2)` Brownian semigroup. -/
theorem su2MarkovOp_left_equivariant (t : ℝ) (f : CompactSU 2 → ℝ) (W U : CompactSU 2) :
    su2MarkovOp t (fun V => f (W * V)) U = su2MarkovOp t f (W * U) := by
  by_cases ht : 0 < t
  · rw [su2MarkovOp_eq_integral_shift ht, su2MarkovOp_eq_integral_shift ht]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    dsimp only; rw [mul_assoc]
  · simp [su2MarkovOp, ht]

/-- Exact conjugation equivariance of the `SU(2)` Brownian semigroup. -/
theorem su2MarkovOp_conj_equivariant (t : ℝ) (f : CompactSU 2 → ℝ) (W U : CompactSU 2) :
    su2MarkovOp t (fun V => f (W * V * W⁻¹)) U = su2MarkovOp t f (W * U * W⁻¹) := by
  by_cases ht : 0 < t
  · rw [su2MarkovOp_eq_integral_shift ht, su2MarkovOp_eq_integral_shift ht]
    have hL := integral_mul_left_eq_self (μ := su2HaarMeasure)
      (fun X => heatKernel t X * f (W * (U * X) * W⁻¹)) W⁻¹
    have hR := integral_mul_right_eq_self (μ := su2HaarMeasure)
      (fun X => heatKernel t (W⁻¹ * X) * f (W * (U * (W⁻¹ * X)) * W⁻¹)) W
    rw [← hL, ← hR]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    have h1 : W⁻¹ * (X * W) = W⁻¹ * X * W⁻¹⁻¹ := by group
    have h2 : W * (U * (W⁻¹ * (X * W))) * W⁻¹ = W * U * W⁻¹ * X := by group
    dsimp only; rw [h2, h1, heatKernel_conj]
  · simp [su2MarkovOp, ht]

/-- **Exact Chapman–Kolmogorov Semigroup Law:**
`su2MarkovOp t₁ (su2MarkovOp t₂ f) U = su2MarkovOp (t₁ + t₂) f U` for all `t₁, t₂ ≥ 0`,
every continuous `f : CompactSU 2 → ℝ`, and every `U ∈ SU(2)`. -/
theorem su2MarkovOp_semigroup {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {f : CompactSU 2 → ℝ} (hf : Continuous f) (U : CompactSU 2) :
    su2MarkovOp t₁ (su2MarkovOp t₂ f) U = su2MarkovOp (t₁ + t₂) f U := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · simp [su2MarkovOp]
  rcases ht₂.eq_or_lt with rfl | ht₂_pos
  · simp [su2MarkovOp]
  have ht12 : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
  rw [su2MarkovOp, if_pos ht₁_pos, su2MarkovOp, if_pos ht12]
  have hinner : ∀ V : CompactSU 2,
      su2TransitionKernel t₁ U V * su2MarkovOp t₂ f V =
        ∫ W, (su2TransitionKernel t₁ U V * su2TransitionKernel t₂ V W) * f W ∂su2HaarMeasure := fun V => by
    rw [su2MarkovOp, if_pos ht₂_pos, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun W => by dsimp only; ring)
  simp_rw [hinner]
  have hF_cont : Continuous (fun p : CompactSU 2 × CompactSU 2 =>
      (su2TransitionKernel t₁ U p.1 * su2TransitionKernel t₂ p.1 p.2) * f p.2) :=
    (((continuous_heatKernel ht₁_pos).comp (continuous_const.mul continuous_fst)).mul
      ((continuous_heatKernel ht₂_pos).comp (continuous_fst.inv.mul continuous_snd))).mul
      (hf.comp continuous_snd)
  rw [integral_integral_swap (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only
  rw [integral_mul_const, integral_su2TransitionKernel_comp ht₁_pos ht₂_pos U W]

/-- **Exact Reversibility / Self-Adjointness with respect to Haar Measure:**
`∫ U, g U * (P_t f)(U) dμ(U) = ∫ U, (P_t g)(U) * f U dμ(U)`. -/
theorem su2MarkovOp_selfAdjoint (t : ℝ) {f g : CompactSU 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ U, g U * su2MarkovOp t f U ∂su2HaarMeasure =
      ∫ U, su2MarkovOp t g U * f U ∂su2HaarMeasure := by
  by_cases ht : 0 < t
  · have hL : ∀ U : CompactSU 2, g U * su2MarkovOp t f U =
        ∫ V, g U * su2TransitionKernel t U V * f V ∂su2HaarMeasure := fun U => by
      rw [su2MarkovOp, if_pos ht, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun V => by dsimp only; ring)
    have hR : ∀ V : CompactSU 2, su2MarkovOp t g V * f V =
        ∫ U, g U * su2TransitionKernel t U V * f V ∂su2HaarMeasure := fun V => by
      rw [su2MarkovOp, if_pos ht, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [su2TransitionKernel_symm t V U]; ring
    simp_rw [hL, hR]
    have hF_cont : Continuous (fun p : CompactSU 2 × CompactSU 2 =>
        g p.1 * su2TransitionKernel t p.1 p.2 * f p.2) :=
      ((hg.comp continuous_fst).mul
        ((continuous_heatKernel ht).comp (continuous_fst.inv.mul continuous_snd))).mul
        (hf.comp continuous_snd)
    exact integral_integral_swap (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · simp [su2MarkovOp, ht]

/-- Exact invariance of Haar measure under the `SU(2)` Brownian semigroup. -/
theorem integral_su2MarkovOp (t : ℝ) {f : CompactSU 2 → ℝ} (hf : Continuous f) :
    ∫ U, su2MarkovOp t f U ∂su2HaarMeasure = ∫ U, f U ∂su2HaarMeasure := by
  have h := su2MarkovOp_selfAdjoint t hf continuous_const (g := fun _ => 1)
  simpa [su2MarkovOp_one] using h

/-- **Pointwise Feller Continuity at `t = 0⁺`:**
for EVERY continuous `f : CompactSU 2 → ℝ` and EVERY `U ∈ SU(2)`,
`lim_{t → 0⁺} (P_t f)(U) = f(U)`. -/
theorem tendsto_su2MarkovOp_at_zero {f : CompactSU 2 → ℝ} (hf : Continuous f) (U : CompactSU 2) :
    Tendsto (fun t : ℝ => su2MarkovOp t f U) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f U)) := by
  have hcomp : Continuous (fun W : CompactSU 2 => f (U * W)) :=
    hf.comp (continuous_const.mul continuous_id)
  have hlim := tendsto_heatKernel_integral_at_zero hcomp
  simp only [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (su2MarkovOp_eq_integral_shift ht f U).symm

/-! ### 2. Exact Infinitesimal Generator and Exponential Ergodicity -/

/-- Exact character eigenfunction law for the `SU(2)` Brownian semigroup:
`(P_t χ_n)(U) = exp(-t C₂(n/2)) χ_n(U)` for every `t ≥ 0`, `n : ℕ`, and `U ∈ SU(2)`. -/
theorem su2MarkovOp_char {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (U : CompactSU 2) :
    su2MarkovOp t (su2CharOnGroup n) U = Real.exp (-t * su2Casimir n) * su2CharOnGroup n U := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [su2MarkovOp]
  · rw [su2MarkovOp_eq_integral_shift ht_pos,
      YangMills2DHolonomyMeasure.integral_heatKernel_mul_char_shift ht_pos n U]

/-- **Exact Infinitesimal Generator on Irreducible Characters:**
the right derivative at `t = 0⁺` of `t ↦ (P_t χ_n)(U)` is `-su2Casimir n * χ_n(U)`. -/
theorem su2MarkovOp_gen_char (n : ℕ) (U : CompactSU 2) :
    HasDerivWithinAt (fun t : ℝ => su2MarkovOp t (su2CharOnGroup n) U)
      (-su2Casimir n * su2CharOnGroup n U) (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => -t * su2Casimir n) (-su2Casimir n) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const (su2Casimir n)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * su2Casimir n) * su2CharOnGroup n U)
      (-su2Casimir n * su2CharOnGroup n U) 0 := by
    simpa [mul_comm] using hlin.exp.mul_const (su2CharOnGroup n U)
  refine hexp.hasDerivWithinAt.congr (fun t ht => su2MarkovOp_char ht n U) (su2MarkovOp_char le_rfl n U)

private lemma su2Casimir_succ_ge (n : ℕ) : (3 / 4 : ℝ) ≤ su2Casimir (n + 1) := by
  unfold su2Casimir
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast; nlinarith

private lemma heatKernel_sub_one_term_bound {t₀ t : ℝ} (ht : t₀ ≤ t) (U : CompactSU 2) (n : ℕ) :
    ‖(((n + 1 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir (n + 1)) * su2CharOnGroup (n + 1) U‖ ≤
      (Real.exp ((3 / 4 : ℝ) * t₀) * Real.exp (-(3 / 4 : ℝ) * t)) *
        ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-t₀ * su2Casimir (n + 1))) := by
  have hdim : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hdim, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-t * su2Casimir (n + 1)) ≤
      Real.exp ((3 / 4 : ℝ) * t₀) * Real.exp (-(3 / 4 : ℝ) * t) * Real.exp (-t₀ * su2Casimir (n + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hgap : (t - t₀) * (3 / 4 : ℝ) ≤ (t - t₀) * su2Casimir (n + 1) :=
      mul_le_mul_of_nonneg_left (su2Casimir_succ_ge n) (by linarith)
    linarith
  have h1 : (((n + 1 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir (n + 1)) ≤
      (((n + 1 : ℕ) : ℝ) + 1) *
        (Real.exp ((3 / 4 : ℝ) * t₀) * Real.exp (-(3 / 4 : ℝ) * t) * Real.exp (-t₀ * su2Casimir (n + 1))) :=
    mul_le_mul_of_nonneg_left hexp_le hdim.le
  have h2 := mul_le_mul h1 (abs_su2CharOnGroup_le (n + 1) U) (abs_nonneg _) (by positivity)
  exact h2.trans_eq (by ring)

/-- Uniform `L∞` exponential convergence of the `SU(2)` heat kernel to Haar density `1` at the
exact spectral-gap rate `exp(-3 t / 4)` for all `t ≥ t₀ > 0`. -/
theorem heatKernel_sub_one_exp_decay {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t₀ ≤ t → ∀ U : CompactSU 2,
      |heatKernel t U - 1| ≤ C * Real.exp (-(3 / 4 : ℝ) * t) := by
  have hb_sum : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-t₀ * su2Casimir (n + 1))) :=
    (summable_nat_add_iff 1).mpr (summable_sq_weight_heatKernel ht₀)
  have hb_nn : 0 ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-t₀ * su2Casimir (n + 1)) :=
    tsum_nonneg fun _ => by positivity
  refine ⟨Real.exp ((3 / 4 : ℝ) * t₀) *
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-t₀ * su2Casimir (n + 1)),
    mul_nonneg (Real.exp_pos _).le hb_nn, fun t ht U => ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hsplit : heatKernel t U - 1 =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir (n + 1)) * su2CharOnGroup (n + 1) U := by
    have h0 := (hasSum_heatKernel ht_pos U).summable.tsum_eq_zero_add
    have hterm0 : (((0 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir 0) * su2CharOnGroup 0 U = 1 := by
      simp [su2Casimir, su2CharOnGroup_zero]
    rw [heatKernel, h0, hterm0, add_sub_cancel_left]
  have hdom : Summable (fun n : ℕ =>
      (Real.exp ((3 / 4 : ℝ) * t₀) * Real.exp (-(3 / 4 : ℝ) * t)) *
        ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-t₀ * su2Casimir (n + 1)))) :=
    hb_sum.mul_left _
  have hgn : Summable (fun n : ℕ =>
      ‖(((n + 1 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir (n + 1)) * su2CharOnGroup (n + 1) U‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (heatKernel_sub_one_term_bound ht U) hdom
  rw [hsplit]
  calc |∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir (n + 1)) * su2CharOnGroup (n + 1) U|
      = ‖∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir (n + 1)) * su2CharOnGroup (n + 1) U‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖(((n + 1 : ℕ) : ℝ) + 1) * Real.exp (-t * su2Casimir (n + 1)) * su2CharOnGroup (n + 1) U‖ :=
        norm_tsum_le_tsum_norm hgn
    _ ≤ ∑' n : ℕ, (Real.exp ((3 / 4 : ℝ) * t₀) * Real.exp (-(3 / 4 : ℝ) * t)) *
          ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-t₀ * su2Casimir (n + 1))) :=
        hgn.tsum_le_tsum (heatKernel_sub_one_term_bound ht U) hdom
    _ = (Real.exp ((3 / 4 : ℝ) * t₀) *
          ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-t₀ * su2Casimir (n + 1))) *
        Real.exp (-(3 / 4 : ℝ) * t) := by rw [tsum_mul_left]; ring

/-- **Uniform Exponential Ergodicity to Haar Equilibrium (`su2MarkovOp_ergodic`):**
for EVERY continuous observable `f : CompactSU 2 → ℝ` and every `t₀ > 0`,
`|(P_t f)(U) - ∫ f dμ| ≤ C exp(-3 t / 4)` uniformly in `U ∈ SU(2)` for all `t ≥ t₀`. -/
theorem su2MarkovOp_ergodic {f : CompactSU 2 → ℝ} (hf : Continuous f) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t₀ ≤ t → ∀ U : CompactSU 2,
      |su2MarkovOp t f U - ∫ V, f V ∂su2HaarMeasure| ≤ C * Real.exp (-(3 / 4 : ℝ) * t) := by
  obtain ⟨C₀, hC₀_nn, hK⟩ := heatKernel_sub_one_exp_decay ht₀
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (f 1)) (hM 1 (Set.mem_univ _))
  refine ⟨C₀ * M, by positivity, fun t ht U => ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [su2MarkovOp, if_pos ht_pos]
  have hint1 : Integrable (fun V => su2TransitionKernel t U V * f V) su2HaarMeasure :=
    (((continuous_heatKernel ht_pos).comp (continuous_const.mul continuous_id)).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable f su2HaarMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hint1 hint2]
  calc |∫ V, (su2TransitionKernel t U V * f V - f V) ∂su2HaarMeasure|
      = ‖∫ V, (su2TransitionKernel t U V * f V - f V) ∂su2HaarMeasure‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ V, ‖su2TransitionKernel t U V * f V - f V‖ ∂su2HaarMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ _V, C₀ * M * Real.exp (-(3 / 4 : ℝ) * t) ∂su2HaarMeasure :=
        integral_mono (hint1.sub hint2).norm (integrable_const _) fun V => by
          rw [Real.norm_eq_abs, show su2TransitionKernel t U V * f V - f V =
              (heatKernel t (U⁻¹ * V) - 1) * f V by unfold su2TransitionKernel; ring, abs_mul]
          have h1 : |heatKernel t (U⁻¹ * V) - 1| ≤ C₀ * Real.exp (-(3 / 4 : ℝ) * t) := hK t ht (U⁻¹ * V)
          have h2 : |f V| ≤ M := by simpa [Real.norm_eq_abs] using hM V (Set.mem_univ _)
          exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = C₀ * M * Real.exp (-(3 / 4 : ℝ) * t) := by simp

/-- Convergence to Haar equilibrium as `t → ∞` for every continuous `f : CompactSU 2 → ℝ`. -/
theorem tendsto_su2MarkovOp_atTop {f : CompactSU 2 → ℝ} (hf : Continuous f) (U : CompactSU 2) :
    Tendsto (fun t : ℝ => su2MarkovOp t f U) atTop (nhds (∫ V, f V ∂su2HaarMeasure)) := by
  obtain ⟨C, _, hC⟩ := su2MarkovOp_ergodic hf zero_lt_one
  have hzero : Tendsto (fun t : ℝ => C * Real.exp (-(3 / 4 : ℝ) * t)) atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ => -(3 / 4 : ℝ) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hzero)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using hC t ht U

/-! ### 3. Exact Continuum Quadratic Variation and Diffusion Rate on `SU(2)` -/

/-- Chordal squared-distance functional from the identity on `SU(2) ≅ S³`:
`su2ChordalDistSq U = 2 - χ₁(U) = ‖U - I‖_HS² / 2`. -/
def su2ChordalDistSq (U : CompactSU 2) : ℝ :=
  2 - su2CharOnGroup 1 U

theorem su2ChordalDistSq_nonneg (U : CompactSU 2) : 0 ≤ su2ChordalDistSq U := by
  unfold su2ChordalDistSq
  have h := (abs_le.mp (abs_su2CharOnGroup_le 1 U)).2
  norm_num at h; linarith

theorem su2ChordalDistSq_le_four (U : CompactSU 2) : su2ChordalDistSq U ≤ 4 := by
  unfold su2ChordalDistSq
  have h := (abs_le.mp (abs_su2CharOnGroup_le 1 U)).1
  norm_num at h; linarith

/-- Non-degeneracy of the chordal squared distance on `SU(2)`:
`su2ChordalDistSq U = 0 ↔ U = 1`. -/
theorem su2ChordalDistSq_eq_zero_iff (U : CompactSU 2) :
    su2ChordalDistSq U = 0 ↔ U = 1 := by
  constructor
  · intro h
    have hch : su2CharOnGroup 1 U = 2 := by unfold su2ChordalDistSq at h; linarith
    obtain ⟨k, hk⟩ := su2_exists_conj_torus U
    set θ : ℝ := Real.arccos (U.1 0 0).re
    have hcos : Real.cos θ = 1 := by
      have h1 : su2CharOnGroup 1 U = 2 * Real.cos θ := by
        rw [← su2CharOnGroup_conj 1 U k, hk, su2CharOnGroup_torus_one]
      linarith
    have hθ0 : θ = 0 := by
      calc θ = Real.arccos (Real.cos θ) :=
            (Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)).symm
        _ = Real.arccos 1 := by rw [hcos]
        _ = 0 := Real.arccos_one
    rw [hθ0, su2Torus_zero] at hk
    calc U = k⁻¹ * (k * U * k⁻¹) * k := by group
      _ = k⁻¹ * 1 * k := by rw [hk]
      _ = 1 := by group
  · rintro rfl
    unfold su2ChordalDistSq
    rw [su2CharOnGroup_one_unit]; norm_num

/-- **Exact Brownian Expectation of Chordal Squared Distance on `SU(2)`:**
`∫_{SU(2)} su2ChordalDistSq U * K_t(U) dμ(U) = 2 (1 - exp(-3 t / 4))` for all `t > 0`. -/
theorem integral_su2ChordalDistSq_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ U, su2ChordalDistSq U * heatKernel t U ∂su2HaarMeasure =
      2 * (1 - Real.exp (-(3 / 4 : ℝ) * t)) := by
  have h1 : Integrable (fun U => (2 : ℝ) * heatKernel t U) su2HaarMeasure :=
    (continuous_const.mul (continuous_heatKernel ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun U => heatKernel t U * su2CharOnGroup 1 U) su2HaarMeasure :=
    ((continuous_heatKernel ht).mul (continuous_su2CharOnGroup 1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrew : (fun U => su2ChordalDistSq U * heatKernel t U) =
      fun U => (2 : ℝ) * heatKernel t U - heatKernel t U * su2CharOnGroup 1 U :=
    funext fun U => by unfold su2ChordalDistSq; ring
  rw [hrew, integral_sub h1 h2, integral_const_mul, integral_heatKernel_one ht,
    integral_heatKernel_mul_char ht 1]
  have hcas : su2Casimir 1 = 3 / 4 := by unfold su2Casimir; norm_num
  rw [hcas]
  have hexp : -t * (3 / 4 : ℝ) = -(3 / 4 : ℝ) * t := by ring
  rw [hexp]; ring

/-- **Exact Infinitesimal Quadratic Variation / Diffusion Constant on `SU(2)`:**
the right derivative at `t = 0⁺` of the expected chordal squared displacement is
`3 / 2 = 2 * C₂(1/2)`. -/
theorem hasDerivWithinAt_su2ChordalDistSq_expectation :
    HasDerivWithinAt
      (fun t : ℝ => if 0 < t then ∫ U, su2ChordalDistSq U * heatKernel t U ∂su2HaarMeasure else 0)
      (3 / 2 : ℝ) (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => -(3 / 4 : ℝ) * t) (-(3 / 4 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(3 / 4 : ℝ))
  have hf : HasDerivAt (fun t : ℝ => 2 * (1 - Real.exp (-(3 / 4 : ℝ) * t))) (3 / 2 : ℝ) 0 := by
    have h := (hlin.exp.const_sub 1).const_mul 2
    have hval : 2 * -(Real.exp (-(3 / 4 : ℝ) * 0) * -(3 / 4 : ℝ)) = 3 / 2 := by norm_num
    exact hval ▸ h
  refine hf.hasDerivWithinAt.congr (fun t ht => ?_) (by norm_num)
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht_pos
  · norm_num
  · rw [if_pos ht_pos, integral_su2ChordalDistSq_heatKernel ht_pos]

end
end EverythingIsALie.YangMills2D.DriverBrownian
