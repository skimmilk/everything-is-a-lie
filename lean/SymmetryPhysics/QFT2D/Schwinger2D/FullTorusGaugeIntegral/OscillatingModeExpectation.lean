/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.OscillatingModeMeasure

/-!
# Exact Zero-Mode Exponential Expectation `𝔼[e^{±2eφ(x)}] = e^{2e²K}` on `T²(L₁, L₂)`

Derives the exact finite-cutoff and continuum `L²` Gaussian expectations of the oscillating
transverse-mode zero-mode exponential `e^{±2eφ(x)}` under `schwingerMeasureRect L₁ L₂ e`:

1. **Finite-Box Gaussian MGF (`integral_exp_linear_schwingerMeasureRect`,
   `integral_exp_oscFieldTrunc`):** proves for every `N : ℕ`, `x ∈ ℝ²`, and `t ∈ ℝ` that
   `∫ exp(t φ_N(x)) ∂schwingerMeasureRect = exp((t² / 2) K_N(L₁, L₂, e))` (strictly
   translation-invariant).
2. **Continuum `L²` Limit (`integral_exp_oscFieldTrunc_sub_sq`, `exists_expOscField_L2`,
   `expOscFieldL2`, `integral_expOscFieldL2`, `integral_oscZeroMode_plus`,
   `integral_oscZeroMode_minus`):** proves `L²`-Cauchy convergence of `exp(t φ_N(x))` to a
   continuum `L²` random variable `expOscFieldL2 L₁ L₂ hL₁ hL₂ e t x` with exact expectation
   `exp((t² / 2) K(L₁, L₂, e))`, yielding `exp(2 e² K(L₁, L₂, e))` at `t = ±2 e`.
3. **Two-Point `Q = +2` Expectation (`tendsto_integral_exp_oscFieldTrunc_twoPt`):** proves
   `∫ exp(2 e (φ_N(x) + φ_N(y))) ∂schwingerMeasureRect = exp(4 e² (K_N + G_N(x - y))) →
   exp(4 e² (K(L₁, L₂, e) + G(L₁, L₂, e; x - y)))`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section


/-! ### 3. Exact Finite-Box & Continuum `L²` Zero-Mode Exponential Expectation `𝔼[e^{±2eφ(x)}]` -/

/-- Truncated oscillating scalar field `φ_N(x) = ∑_{k ∈ box2D N} ω_k e_k(x)` on `T²(L₁, L₂)`. -/
def oscFieldTrunc (L₁ L₂ : ℝ) (N : ℕ) (x : ℝ × ℝ) (ω : GFFSample) : ℝ :=
  ∑ k ∈ box2D N, ω k * torusRealMode L₁ L₂ k x

/-- Exact Gaussian MGF for arbitrary linear mode combinations on `box2D N` under
`schwingerMeasureRect L₁ L₂ e`. -/
theorem integral_exp_linear_schwingerMeasureRect (L₁ L₂ e : ℝ) (N : ℕ) (a : (ℤ × ℤ) → ℝ) :
    ∫ ω, Real.exp (∑ k ∈ box2D N, a k * ω k) ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp ((1 / 2) * ∑ k ∈ box2D N, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by
  have hprod : (fun ω : GFFSample => Real.exp (∑ k ∈ box2D N, a k * ω k)) =
      fun ω => ∏ k : box2D N, Real.exp (a k.1 * ω k.1) := funext fun ω => by
    rw [← Real.exp_sum, Finset.univ_eq_attach, Finset.sum_attach (box2D N) (fun k => a k * ω k)]
  rw [hprod, ((schwingerMeasureRect_iIndepFun L₁ L₂ e).precomp Subtype.val_injective).integral_fun_prod_comp
      (f := fun (k : box2D N) (x : ℝ) => Real.exp (a k.1 * x))
      (fun k => (measurable_pi_apply k.1).aemeasurable)
      (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)]
  have h1d : ∀ k : box2D N,
      ∫ ω, Real.exp (a k.1 * ω k.1) ∂(schwingerMeasureRect L₁ L₂ e) =
        Real.exp ((1 / 2) * ((a k.1) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k.1 : ℝ))) := fun k => by
    have hmap := integral_map (μ := schwingerMeasureRect L₁ L₂ e) (φ := fun ω : GFFSample => ω k.1)
      (measurable_pi_apply k.1).aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Real.exp (a k.1 * x)).aestronglyMeasurable
    rw [schwingerMeasureRect_map_eval] at hmap; rw [← hmap]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := schwingerHodgeVarRect L₁ L₂ e k.1)) (a k.1)
    dsimp only [mgf, id_eq] at hmgf
    rw [hmgf]; congr 1; ring
  simp_rw [h1d]
  rw [← Real.exp_sum, Finset.univ_eq_attach,
    Finset.sum_attach (box2D N) (fun k => (1 / 2) * ((a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ))),
    ← Finset.mul_sum]

private lemma sum_box2D_var_mul_mode_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (N : ℕ) (x : ℝ × ℝ) :
    ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
      oscPointVarTrunc L₁ L₂ e N := by
  have hneg : ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
      ∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
      (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun k _ => ?_)
    rw [neg_neg, schwingerHodgeVarRect_neg]
  have h2 : 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
      2 * oscPointVarTrunc L₁ L₂ e N := by
    calc 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)
        = (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) +
          (∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by
            rw [← hneg]; ring
      _ = ∑ k ∈ box2D N, ((torusRealMode L₁ L₂ k x) ^ 2 + (torusRealMode L₁ L₂ (-k) x) ^ 2) *
            (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k ∈ box2D N, (2 / (L₁ * L₂)) * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [torusRealMode_sq_pair hL₁ hL₂ k x]
            by_cases hk : k = (0, 0)
            · subst hk; simp [schwingerHodgeVarRect_coe]
            · simp [hk]
      _ = 2 * oscPointVarTrunc L₁ L₂ e N := by
            rw [← Finset.mul_sum]; unfold oscPointVarTrunc; ring
  linarith

/-- **Exact Finite-Cutoff Oscillating-Field Exponential Expectation (Translation-Invariant):**
`∫ exp(t φ_N(x)) ∂schwingerMeasureRect = exp((t² / 2) K_N(L₁, L₂, e))` for all `N, x, t`. -/
theorem integral_exp_oscFieldTrunc {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (N : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    ∫ ω, Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp ((t ^ 2 / 2) * oscPointVarTrunc L₁ L₂ e N) := by
  have hrew : (fun ω : GFFSample => Real.exp (t * oscFieldTrunc L₁ L₂ N x ω)) =
      fun ω => Real.exp (∑ k ∈ box2D N, (t * torusRealMode L₁ L₂ k x) * ω k) := funext fun ω => by
    unfold oscFieldTrunc; rw [Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, integral_exp_linear_schwingerMeasureRect]
  congr 1
  have hsq : ∑ k ∈ box2D N, (t * torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
      t ^ 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsq, sum_box2D_var_mul_mode_sq hL₁ hL₂ e N x]; ring

/-- `MemLp` of `exp(t φ_N(x))` in `L²(schwingerMeasureRect L₁ L₂ e)`. -/
lemma memLp_exp_oscFieldTrunc {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (N : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    MemLp (fun ω : GFFSample => Real.exp (t * oscFieldTrunc L₁ L₂ N x ω)) 2
      (schwingerMeasureRect L₁ L₂ e) := by
  have hm : Measurable (fun ω : GFFSample => Real.exp (t * oscFieldTrunc L₁ L₂ N x ω)) := by
    unfold oscFieldTrunc
    exact Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul measurable_const))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hsq : (fun ω : GFFSample => (Real.exp (t * oscFieldTrunc L₁ L₂ N x ω)) ^ 2) =
      fun ω => Real.exp ((2 * t) * oscFieldTrunc L₁ L₂ N x ω) := funext fun ω => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq]
  by_contra hni
  have h0 := integral_undef hni
  rw [integral_exp_oscFieldTrunc hL₁ hL₂ e N (2 * t) x] at h0
  exact (Real.exp_pos _).ne' h0

/-- Exact `L²` increment formula for `M ≤ N`:
`𝔼[(e^{t φ_N(x)} - e^{t φ_M(x)})²] = e^{2 t² K_N} - 2 e^{(t²/2)(K_N + 3 K_M)} + e^{2 t² K_M}`. -/
theorem integral_exp_oscFieldTrunc_sub_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) {M N : ℕ} (hMN : M ≤ N) (t : ℝ) (x : ℝ × ℝ) :
    ∫ ω, (Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) - Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)) ^ 2
        ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp (2 * t ^ 2 * oscPointVarTrunc L₁ L₂ e N) -
        2 * Real.exp ((t ^ 2 / 2) * (oscPointVarTrunc L₁ L₂ e N + 3 * oscPointVarTrunc L₁ L₂ e M)) +
        Real.exp (2 * t ^ 2 * oscPointVarTrunc L₁ L₂ e M) := by
  have hsub : box2D M ⊆ box2D N := fun k hk => by
    simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
  have hN := memLp_exp_oscFieldTrunc hL₁ hL₂ e N t x
  have hM := memLp_exp_oscFieldTrunc hL₁ hL₂ e M t x
  have hexp : (fun ω => (Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) -
        Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)) ^ 2) =
      fun ω => ((Real.exp (t * oscFieldTrunc L₁ L₂ N x ω)) ^ 2 +
        (Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)) ^ 2) -
        2 * (Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) * Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)) :=
    funext fun _ => by ring
  rw [hexp, integral_sub
      (f := fun ω => (Real.exp (t * oscFieldTrunc L₁ L₂ N x ω)) ^ 2 + (Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)) ^ 2)
      (g := fun ω => 2 * (Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) * Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)))
      ((hN.integrable_sq).add (hM.integrable_sq)) ((hN.integrable_mul hM).const_mul 2),
    integral_add hN.integrable_sq hM.integrable_sq, integral_const_mul]
  have hsq_eval : ∀ K : ℕ, ∫ ω, (Real.exp (t * oscFieldTrunc L₁ L₂ K x ω)) ^ 2
      ∂(schwingerMeasureRect L₁ L₂ e) = Real.exp (2 * t ^ 2 * oscPointVarTrunc L₁ L₂ e K) := fun K => by
    have h2 : (fun ω => (Real.exp (t * oscFieldTrunc L₁ L₂ K x ω)) ^ 2) =
        fun ω => Real.exp ((2 * t) * oscFieldTrunc L₁ L₂ K x ω) := funext fun ω => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, integral_exp_oscFieldTrunc hL₁ hL₂ e K (2 * t) x]; congr 1; ring
  have hcross : ∫ ω, Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) * Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)
      ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp ((t ^ 2 / 2) * (oscPointVarTrunc L₁ L₂ e N + 3 * oscPointVarTrunc L₁ L₂ e M)) := by
    let a : (ℤ × ℤ) → ℝ := fun k => (if k ∈ box2D M then 2 * t else t) * torusRealMode L₁ L₂ k x
    have hrew : (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) * Real.exp (t * oscFieldTrunc L₁ L₂ M x ω)) =
        fun ω => Real.exp (∑ k ∈ box2D N, a k * ω k) := funext fun ω => by
      rw [← Real.exp_add]; congr 1
      unfold oscFieldTrunc
      rw [← Finset.sum_sdiff hsub, mul_add, ← Finset.sum_sdiff hsub]
      rw [add_assoc, ← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hs1 : ∑ k ∈ box2D N \ box2D M, t * (ω k * torusRealMode L₁ L₂ k x) =
          ∑ k ∈ box2D N \ box2D M, a k * ω k := Finset.sum_congr rfl fun k hk => by
        dsimp [a]; rw [if_neg (Finset.mem_sdiff.mp hk).2]; ring
      have hs2 : ∑ k ∈ box2D M, 2 * (t * (ω k * torusRealMode L₁ L₂ k x)) =
          ∑ k ∈ box2D M, a k * ω k := Finset.sum_congr rfl fun k hk => by
        dsimp [a]; rw [if_pos hk]; ring
      rw [hs1, hs2]
    rw [hrew, integral_exp_linear_schwingerMeasureRect]
    congr 1
    have hsum_a : ∑ k ∈ box2D N, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
        t ^ 2 * (oscPointVarTrunc L₁ L₂ e N + 3 * oscPointVarTrunc L₁ L₂ e M) := by
      have hsplit : ∑ k ∈ box2D N, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
          (∑ k ∈ box2D N, t ^ 2 * ((torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ))) +
          (∑ k ∈ box2D M, 3 * t ^ 2 * ((torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ))) := by
        rw [← Finset.sum_sdiff hsub (f := fun k => (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)),
          ← Finset.sum_sdiff hsub (f := fun k => t ^ 2 * ((torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)))]
        have h1 : ∑ k ∈ box2D N \ box2D M, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
            ∑ k ∈ box2D N \ box2D M, t ^ 2 * ((torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) :=
          Finset.sum_congr rfl fun k hk => by dsimp [a]; rw [if_neg (Finset.mem_sdiff.mp hk).2]; ring
        have h2 : ∑ k ∈ box2D M, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
            (∑ k ∈ box2D M, t ^ 2 * ((torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ))) +
            (∑ k ∈ box2D M, 3 * t ^ 2 * ((torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => by dsimp [a]; rw [if_pos hk]; ring
        rw [h1, h2]; ring
      rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_box2D_var_mul_mode_sq hL₁ hL₂ e N x, sum_box2D_var_mul_mode_sq hL₁ hL₂ e M x]
      ring
    rw [hsum_a]; ring
  rw [hsq_eval N, hsq_eval M, hcross]; ring

/-- **Continuum `L²` Convergence of the Oscillating-Field Exponential `e^{t φ_N(x)}`:**
there exists a continuum `L²` random variable `Y ∈ Lp ℝ 2 (schwingerMeasureRect L₁ L₂ e)`
such that `exp(t φ_N(x)) → Y` in `L²(schwingerMeasureRect L₁ L₂ e)` as `N → ∞`. -/
theorem exists_expOscField_L2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e t : ℝ) (x : ℝ × ℝ) :
    ∃ Y : Lp ℝ 2 (schwingerMeasureRect L₁ L₂ e),
      Tendsto (fun N : ℕ =>
          (memLp_exp_oscFieldTrunc hL₁ hL₂ e N t x).toLp (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ N x ω)))
        atTop (nhds Y) := by
  have hK := tendsto_oscPointVarTrunc hL₁ hL₂ e
  set K := oscPointVar L₁ L₂ e
  have hnorm_sq : ∀ {p q : ℕ}, p ≤ q →
      ‖(memLp_exp_oscFieldTrunc hL₁ hL₂ e q t x).toLp (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ q x ω)) -
        (memLp_exp_oscFieldTrunc hL₁ hL₂ e p t x).toLp (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ p x ω))‖ ^ 2 =
      Real.exp (2 * t ^ 2 * oscPointVarTrunc L₁ L₂ e q) -
        2 * Real.exp ((t ^ 2 / 2) * (oscPointVarTrunc L₁ L₂ e q + 3 * oscPointVarTrunc L₁ L₂ e p)) +
        Real.exp (2 * t ^ 2 * oscPointVarTrunc L₁ L₂ e p) := fun {p q} hpq => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun ω => inner ℝ
        (((memLp_exp_oscFieldTrunc hL₁ hL₂ e q t x).toLp _ -
          (memLp_exp_oscFieldTrunc hL₁ hL₂ e p t x).toLp _) ω)
        (((memLp_exp_oscFieldTrunc hL₁ hL₂ e q t x).toLp _ -
          (memLp_exp_oscFieldTrunc hL₁ hL₂ e p t x).toLp _) ω)) =ᵐ[schwingerMeasureRect L₁ L₂ e]
        fun ω => (Real.exp (t * oscFieldTrunc L₁ L₂ q x ω) - Real.exp (t * oscFieldTrunc L₁ L₂ p x ω)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub ((memLp_exp_oscFieldTrunc hL₁ hL₂ e q t x).toLp _)
          ((memLp_exp_oscFieldTrunc hL₁ hL₂ e p t x).toLp _),
        (memLp_exp_oscFieldTrunc hL₁ hL₂ e q t x).coeFn_toLp,
        (memLp_exp_oscFieldTrunc hL₁ hL₂ e p t x).coeFn_toLp] with ω hsub hq hp
      simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial] at hsub ⊢
      rw [hsub, hq, hp]; ring
    rw [integral_congr_ae hae]
    exact integral_exp_oscFieldTrunc_sub_sq hL₁ hL₂ e hpq t x
  have hcont : Continuous (fun z : ℝ × ℝ =>
      Real.exp (2 * t ^ 2 * z.1) - 2 * Real.exp ((t ^ 2 / 2) * (z.1 + 3 * z.2)) + Real.exp (2 * t ^ 2 * z.2)) := by
    fun_prop
  have h0 : Real.exp (2 * t ^ 2 * K) - 2 * Real.exp ((t ^ 2 / 2) * (K + 3 * K)) + Real.exp (2 * t ^ 2 * K) = 0 := by
    have : (t ^ 2 / 2) * (K + 3 * K) = 2 * t ^ 2 * K := by ring
    rw [this]; ring
  have hCauchy : CauchySeq (fun N : ℕ =>
      (memLp_exp_oscFieldTrunc hL₁ hL₂ e N t x).toLp (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ N x ω))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hK) δ hδ
    refine ⟨N₀, fun M hM N hN => ?_⟩
    have hlt_sq : ∀ {p q : ℕ}, N₀ ≤ p → N₀ ≤ q → p ≤ q →
        dist ((memLp_exp_oscFieldTrunc hL₁ hL₂ e q t x).toLp _)
          ((memLp_exp_oscFieldTrunc hL₁ hL₂ e p t x).toLp _) < ε := fun {p q} hp hq hpq => by
      have hd : dist (oscPointVarTrunc L₁ L₂ e q, oscPointVarTrunc L₁ L₂ e p) (K, K) < δ :=
        max_lt (hN₀ q hq) (hN₀ p hp)
      have hval := hδ_ball hd
      rw [h0, Real.dist_eq, sub_zero, ← hnorm_sq hpq, abs_of_nonneg (sq_nonneg _), ← dist_eq_norm] at hval
      nlinarith [dist_nonneg (x := (memLp_exp_oscFieldTrunc hL₁ hL₂ e q t x).toLp (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ q x ω)))
        (y := (memLp_exp_oscFieldTrunc hL₁ hL₂ e p t x).toLp (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ p x ω)))]
    rcases le_total M N with hMN | hNM
    · rw [dist_comm]; exact hlt_sq hM hN hMN
    · exact hlt_sq hN hM hNM
  exact cauchySeq_tendsto_of_complete hCauchy

/-- Continuum `L²` oscillating-field exponential `e^{t φ(x)} ∈ Lp ℝ 2 (schwingerMeasureRect L₁ L₂ e)`. -/
def expOscFieldL2 (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e t : ℝ) (x : ℝ × ℝ) :
    Lp ℝ 2 (schwingerMeasureRect L₁ L₂ e) :=
  Classical.choose (exists_expOscField_L2 hL₁ hL₂ e t x)

/-- **Exact Continuum Gaussian Expectation of `e^{t φ(x)}` under `schwingerMeasureRect L₁ L₂ e`:**
`∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e t x ω ∂(schwingerMeasureRect L₁ L₂ e) = exp((t² / 2) K(L₁, L₂, e))`. -/
theorem integral_expOscFieldL2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e t : ℝ) (x : ℝ × ℝ) :
    ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e t x ω ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp ((t ^ 2 / 2) * oscPointVar L₁ L₂ e) := by
  have hlimL2 := Classical.choose_spec (exists_expOscField_L2 hL₁ hL₂ e t x)
  have hlim_int : Tendsto (fun N : ℕ =>
      ∫ ω, Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) ∂(schwingerMeasureRect L₁ L₂ e))
      atTop (nhds (∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e t x ω ∂(schwingerMeasureRect L₁ L₂ e))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlimL2) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    set fN := (memLp_exp_oscFieldTrunc hL₁ hL₂ e N t x).toLp (fun ω => Real.exp (t * oscFieldTrunc L₁ L₂ N x ω))
    set Y := expOscFieldL2 L₁ L₂ hL₁ hL₂ e t x
    have hfN_int : ∫ ω, Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) ∂(schwingerMeasureRect L₁ L₂ e) =
        ∫ ω, fN ω ∂(schwingerMeasureRect L₁ L₂ e) :=
      integral_congr_ae (memLp_exp_oscFieldTrunc hL₁ hL₂ e N t x).coeFn_toLp.symm
    rw [Real.dist_eq, hfN_int,
      ← integral_sub ((Lp.memLp fN).integrable one_le_two) ((Lp.memLp Y).integrable one_le_two)]
    have h1 : |∫ ω, (fN ω - Y ω) ∂(schwingerMeasureRect L₁ L₂ e)| ≤
        ∫ ω, |fN ω - Y ω| ∂(schwingerMeasureRect L₁ L₂ e) :=
      abs_integral_le_integral_abs
    have h2 : ∫ ω, |fN ω - Y ω| ∂(schwingerMeasureRect L₁ L₂ e) ≤
        ‖fN - Y‖ := by
      have hae : (fun ω => |fN ω - Y ω|) =ᵐ[schwingerMeasureRect L₁ L₂ e] fun ω => ‖(fN - Y) ω‖ := by
        filter_upwards [Lp.coeFn_sub fN Y] with ω hω
        rw [Real.norm_eq_abs, hω, Pi.sub_apply]
      rw [integral_congr_ae hae]
      have hle := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
        (μ := schwingerMeasureRect L₁ L₂ e) (f := ⇑(fN - Y))
      have h1_eq : (eLpNorm (⇑(fN - Y)) 1 (schwingerMeasureRect L₁ L₂ e)).toReal =
          ∫ ω, ‖(fN - Y) ω‖ ∂(schwingerMeasureRect L₁ L₂ e) := by
        rw [eLpNorm_one_eq_lintegral_enorm,
          ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable (fN - Y))]
      have h2_eq : (eLpNorm (⇑(fN - Y)) 2 (schwingerMeasureRect L₁ L₂ e)).toReal = ‖fN - Y‖ :=
        (Lp.norm_def (fN - Y)).symm
      rw [← h1_eq, ← h2_eq]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (fN - Y)) (hle (Lp.aestronglyMeasurable (fN - Y)))
    have hlt : ‖fN - Y‖ < ε := by simpa [fN, Y, expOscFieldL2, dist_eq_norm] using hN₀ N hN
    exact lt_of_le_of_lt (h1.trans h2) hlt
  have hlim_rhs : Tendsto (fun N : ℕ =>
      ∫ ω, Real.exp (t * oscFieldTrunc L₁ L₂ N x ω) ∂(schwingerMeasureRect L₁ L₂ e))
      atTop (nhds (Real.exp ((t ^ 2 / 2) * oscPointVar L₁ L₂ e))) := by
    simp_rw [integral_exp_oscFieldTrunc hL₁ hL₂ e _ t x]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_oscPointVarTrunc hL₁ hL₂ e).const_mul (t ^ 2 / 2))
  exact tendsto_nhds_unique hlim_int hlim_rhs

/-- **Exact `Q = +1` Zero-Mode Oscillating-Field Expectation:**
`𝔼[e^{+2eφ(x)}] = exp(2 e² K(L₁, L₂, e))`, strictly independent of `x ∈ T²`. -/
theorem integral_oscZeroMode_plus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (x : ℝ × ℝ) :
    ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e (2 * e) x ω ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) := by
  rw [integral_expOscFieldL2]; congr 1; ring

/-- **Exact `Q = -1` Zero-Mode Oscillating-Field Expectation:**
`𝔼[e^{-2eφ(x)}] = exp(2 e² K(L₁, L₂, e))`, strictly independent of `x ∈ T²`. -/
theorem integral_oscZeroMode_minus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (x : ℝ × ℝ) :
    ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e (-(2 * e)) x ω ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) := by
  rw [integral_expOscFieldL2]; congr 1; ring

/-- **Exact Two-Point `Q = +2` Oscillating-Field Expectation:**
`∫ exp(2 e (φ_N(x) + φ_N(y))) ∂schwingerMeasureRect = exp(4 e² (K_N + G_N(x - y)))`
and converges as `N → ∞` to `exp(4 e² (K(L₁, L₂, e) + G(L₁, L₂, e; x - y)))`. -/
theorem tendsto_integral_exp_oscFieldTrunc_twoPt {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (x y : ℝ × ℝ) :
    (∀ N : ℕ, ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω + oscFieldTrunc L₁ L₂ N y ω))
        ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp (4 * e ^ 2 * (oscPointVarTrunc L₁ L₂ e N + oscGreenTrunc L₁ L₂ e N (x - y)))) ∧
    Tendsto (fun N : ℕ =>
      ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω + oscFieldTrunc L₁ L₂ N y ω))
        ∂(schwingerMeasureRect L₁ L₂ e))
      atTop (nhds (Real.exp (4 * e ^ 2 * (oscPointVar L₁ L₂ e + oscGreen L₁ L₂ e (x - y))))) := by
  have hfin : ∀ N : ℕ, ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω + oscFieldTrunc L₁ L₂ N y ω))
      ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp (4 * e ^ 2 * (oscPointVarTrunc L₁ L₂ e N + oscGreenTrunc L₁ L₂ e N (x - y))) := fun N => by
    let a : (ℤ × ℤ) → ℝ := fun k => 2 * e * (torusRealMode L₁ L₂ k x + torusRealMode L₁ L₂ k y)
    have hrew : (fun ω => Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω + oscFieldTrunc L₁ L₂ N y ω))) =
        fun ω => Real.exp (∑ k ∈ box2D N, a k * ω k) := funext fun ω => by
      unfold oscFieldTrunc
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by dsimp [a]; ring
    rw [hrew, integral_exp_linear_schwingerMeasureRect]
    congr 1
    have hcross : ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
        (schwingerHodgeVarRect L₁ L₂ e k : ℝ) = oscGreenTrunc L₁ L₂ e N (x - y) := by
      have hneg : ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
          (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
          ∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) x * torusRealMode L₁ L₂ (-k) y) *
            (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
        refine Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
          (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun k _ => ?_)
        rw [neg_neg, schwingerHodgeVarRect_neg]
      have h2 : 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
          (schwingerHodgeVarRect L₁ L₂ e k : ℝ) = 2 * oscGreenTrunc L₁ L₂ e N (x - y) := by
        calc 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
              (schwingerHodgeVarRect L₁ L₂ e k : ℝ)
            = (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
                (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) +
              (∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) x * torusRealMode L₁ L₂ (-k) y) *
                (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by rw [← hneg]; ring
          _ = ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y +
                torusRealMode L₁ L₂ (-k) x * torusRealMode L₁ L₂ (-k) y) *
                (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
                rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ k ∈ box2D N, (2 / (L₁ * L₂)) * ((schwingerHodgeVarRect L₁ L₂ e k : ℝ) *
                Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x - y).1 / L₁ + (k.2 : ℝ) * (x - y).2 / L₂))) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [torusRealMode_mul_pair hL₁ hL₂ k x y]
                by_cases hk : k = (0, 0)
                · subst hk; simp [schwingerHodgeVarRect_coe]
                · simp only [if_neg hk, Prod.fst_sub, Prod.snd_sub]; ring
          _ = 2 * oscGreenTrunc L₁ L₂ e N (x - y) := by
                rw [← Finset.mul_sum]; unfold oscGreenTrunc; ring
      linarith
    have hexp_a : ∑ k ∈ box2D N, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
        4 * e ^ 2 * ((∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) +
          (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k y) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) +
          2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
            (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [a]; ring
    rw [hexp_a, sum_box2D_var_mul_mode_sq hL₁ hL₂ e N x, sum_box2D_var_mul_mode_sq hL₁ hL₂ e N y, hcross]
    ring
  refine ⟨hfin, ?_⟩
  simp_rw [hfin]
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_oscPointVarTrunc hL₁ hL₂ e).add (tendsto_oscGreenTrunc hL₁ hL₂ e (x - y))).const_mul (4 * e ^ 2))

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
