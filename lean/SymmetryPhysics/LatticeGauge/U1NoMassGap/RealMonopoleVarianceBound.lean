/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.BoxFieldVarianceIdentity
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1SharpMonopoleDecay
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real-Argument Fröhlich–Spencer Monopole Variance Bound & Sharp Finite-Box Upper Bound (`β ≥ 170`)

Extends the sharp Kotecký–Preiss monopole curvature estimate of `U1SharpMonopoleDecay.lean`
from integer Wilson-loop currents to arbitrary real 2-form sources `t • f` (`t : ℝ`,
`f : BCochain ℝ (isoL N) 2`), deriving the exact large-`β` monopole variance bound and
two-sided finite-box field-strength quadratic bounds on `Λ_N` (`N ≥ 2`, `β ≥ 170`):

1. `monopoleCosExpectReal_ge_sharp`: for every `N ≥ 2`, `β ≥ 170`, `t : ℝ`, and `f`:
   `exp(-(sharpMonopoleCoeff β * t² * ‖f_⊥‖₂²)) ≤ 𝔼_mon[cos(2π t ⟨ρ, G₃ d₂ f⟩)]`.
2. `monopoleQuadMoment_le_sharp`: taking `t → 0` on finite subsums yields
   `4π² * monopoleQuadMoment (isoL N) β f ≤ 2 * sharpMonopoleCoeff β * ‖f_⊥‖₂²`.
3. `boxFieldQuadExpect_le_sharp`: for every `N ≥ 2`, `β ≥ 170`, and real 2-form `f`:
   `boxFieldQuadExpect (isoL N) β f ≤ (1 / β) ‖f_∥‖₂² + 2 * sharpMonopoleCoeff β * ‖f_⊥‖₂²`.
4. `two_mul_sharpMonopoleCoeff_lt_quarter_inv_beta`: for EVERY `β ≥ 170`,
   `2 * sharpMonopoleCoeff β < 1 / (4 * β)` (strictly below the `(3 / (4β))` longitudinal lower
   bound from `BoxWardIdentity.lean`), and `boxFieldQuadExpect (isoL N) β f ≤ (1 / β) ‖f‖₂²`.
-/

open scoped Real ENNReal BigOperators Topology
open MeasureTheory Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. General-Phase Monopole Cosine Expectation & AM-GM Transfer -/

section GeneralPhaseMonopole

/-- Monopole-gas cosine expectation `𝔼_mon[cos(2π ⟨ρ, φ_*⟩)]` for any real phase `φ_* : W3 L`. -/
def monopoleCosExpectReal (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ) (φs : W3 L) : ℝ :=
  (∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) φs)) / monopoleZ L β

private lemma gauss3_avg_monopoleGasF' (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (ψ : W3 L) :
    (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) (φ + ψ)) /
      (∫ φ : W3 L, gauss3Density L hβ φ) =
    ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) ψ) := by
  obtain ⟨hIntG, hPosG, hCosRatio⟩ := gauss3_integrable_and_cos_ratio L hβ
  have hα : 0 < monopoleAlpha β := monopoleAlpha_pos hβ
  let K3 := { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }
  have hSwap : (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) (φ + ψ)) =
      ∑' ρ : K3, Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
        ∫ φ : W3 L, gauss3Density L hβ φ * Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ)) := by
    have hPt : ∀ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) (φ + ψ) =
        ∑' ρ : K3, gauss3Density L hβ φ *
          (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
            Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ))) := fun φ => by
      unfold monopoleGasF; rw [← tsum_mul_left]
    simp_rw [hPt]
    have hMeas : ∀ ρ : K3, AEStronglyMeasurable (fun φ : W3 L => gauss3Density L hβ φ *
        (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
          Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ)))) volume := fun ρ =>
      (Continuous.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner (monopolePrecOp L hβ).continuous_of_finiteDimensional)))
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
          (continuous_const.inner (continuous_id.add continuous_const)))))).aestronglyMeasurable
    have hTop : (∑' ρ : K3, ∫⁻ φ : W3 L, ‖gauss3Density L hβ φ *
        (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
          Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ)))‖ₑ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_monopoleGasF_weight L hα).mul_right (∫ φ : W3 L, gauss3Density L hβ φ))]
        exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun ρ => by
          have hMeasG : Measurable (fun φ : W3 L => ENNReal.ofReal (gauss3Density L hβ φ)) :=
            (Real.continuous_exp.comp (continuous_const.mul
              (continuous_id.inner (monopolePrecOp L hβ).continuous_of_finiteDimensional))).measurable.ennreal_ofReal
          calc _ ≤ ∫⁻ φ : W3 L, ENNReal.ofReal (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ))) *
                ENNReal.ofReal (gauss3Density L hβ φ) := lintegral_mono fun φ => by
                rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gauss3Density_pos L hβ φ),
                  abs_of_pos (Real.exp_pos _)]
                have hC := Real.abs_cos_le_one (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ))
                calc gauss3Density L hβ φ * (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
                      |Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ))|)
                    ≤ gauss3Density L hβ φ * (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) * 1) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le) (gauss3Density_pos L hβ φ).le
                  _ = _ := by ring
            _ = ENNReal.ofReal (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
                  ∫ φ : W3 L, gauss3Density L hβ φ) := by
                rw [lintegral_const_mul _ hMeasG,
                  ← ofReal_integral_eq_lintegral_ofReal hIntG (Filter.Eventually.of_forall fun φ => (gauss3Density_pos L hβ φ).le),
                  ← ENNReal.ofReal_mul (Real.exp_pos _).le])
    rw [integral_tsum hMeas hTop]
    exact tsum_congr fun ρ => by rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hSwap, ← tsum_div_const]
  refine tsum_congr fun ρ => ?_
  rw [mul_div_assoc, hCosRatio (intToW3 ρ) ψ, ← mul_assoc, ← Real.exp_add]
  congr 2; linarith [monopole_action_split L β (intToW3 ρ)]

/-- General-phase AM-GM transfer from a pointwise log-lower bound on `monopoleGasF` to
`monopoleCosExpectReal L β φs`. -/
theorem monopoleCosExpectReal_ge_of_pointwise_log_bound (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (φs : W3 L) {M : ℝ}
    (hLog : ∀ φ : W3 L, -M ≤
      (1 / 2 : ℝ) * (Real.log (monopoleGasF L (monopoleAlpha β) (φ + φs)) +
        Real.log (monopoleGasF L (monopoleAlpha β) (-φ + φs))) -
      Real.log (monopoleGasF L (monopoleAlpha β) φ)) :
    Real.exp (-M) ≤ monopoleCosExpectReal L β φs := by
  let α := monopoleAlpha β
  have hα : 0 < α := monopoleAlpha_pos hβ
  obtain ⟨hIntG, hPosG, _⟩ := gauss3_integrable_and_cos_ratio L hβ
  let B : ℝ := ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }, Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ))
  have hIntGF : ∀ ψ : W3 L, Integrable (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (φ + ψ)) volume := fun ψ => by
    refine (hIntG.const_mul B).mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun φ => ?_)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner (monopolePrecOp L hβ).continuous_of_finiteDimensional))).mul
        ((monopoleGasF_continuous L hα).comp (continuous_id.add continuous_const))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss3Density_pos L hβ φ),
        Real.norm_of_nonneg (mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) (gauss3Density_pos L hβ φ).le), mul_comm B]
      exact mul_le_mul_of_nonneg_left (abs_monopoleGasF_le L hα _) (gauss3Density_pos L hβ φ).le
  have hIntGF0 : Integrable (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α φ) volume := by simpa using hIntGF 0
  have hIntGFneg : Integrable (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) volume := by
    have hMP := Measure.measurePreserving_neg (volume : Measure (W3 L))
    have hEq : (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) =
        fun φ => gauss3Density L hβ (-φ) * monopoleGasF L α (-φ + φs) := funext fun φ => by rw [gauss3Density_neg]
    rw [hEq]; exact (hMP.integrable_comp_emb (MeasurableEquiv.neg (W3 L)).measurableEmbedding).mpr (hIntGF φs)
  have hEvenInt : (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (φ + φs)) =
      ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (-φ + φs) := by
    have hMP := Measure.measurePreserving_neg (volume : Measure (W3 L))
    rw [← hMP.integral_comp' (f := MeasurableEquiv.neg (W3 L))
      (g := fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (φ + φs))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by simp [gauss3Density_neg])
  have hPtAMGM : ∀ φ : W3 L,
      Real.exp (-M) * (gauss3Density L hβ φ * monopoleGasF L α φ) ≤
      (1 / 2 : ℝ) * (gauss3Density L hβ φ * monopoleGasF L α (φ + φs) +
        gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) := fun φ => by
    have hp1 := monopoleGasF_pos L hα (φ + φs)
    have hp2 := monopoleGasF_pos L hα (-φ + φs)
    have hp0 := monopoleGasF_pos L hα φ
    have hExpLe : Real.exp (-M) * monopoleGasF L α φ ≤
        Real.sqrt (monopoleGasF L α (φ + φs) * monopoleGasF L α (-φ + φs)) := by
      have h1 := Real.exp_le_exp.mpr (hLog φ)
      have h2 : Real.exp ((1 / 2 : ℝ) * (Real.log (monopoleGasF L α (φ + φs)) + Real.log (monopoleGasF L α (-φ + φs))) -
          Real.log (monopoleGasF L α φ)) * monopoleGasF L α φ =
          Real.sqrt (monopoleGasF L α (φ + φs) * monopoleGasF L α (-φ + φs)) := by
        rw [Real.exp_sub, Real.exp_log hp0, div_mul_cancel₀ _ hp0.ne', ← Real.log_mul hp1.ne' hp2.ne',
          mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (mul_pos hp1 hp2), Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_right h1 hp0.le).trans_eq h2
    have hAMGM : Real.sqrt (monopoleGasF L α (φ + φs) * monopoleGasF L α (-φ + φs)) ≤
        (1 / 2 : ℝ) * (monopoleGasF L α (φ + φs) + monopoleGasF L α (-φ + φs)) := by
      have hSq : 0 ≤ (Real.sqrt (monopoleGasF L α (φ + φs)) - Real.sqrt (monopoleGasF L α (-φ + φs))) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul hp1.le]; nlinarith [Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le]
    have hMul := mul_le_mul_of_nonneg_left (hExpLe.trans hAMGM) (gauss3Density_pos L hβ φ).le
    linarith
  have hAvg0 := gauss3_avg_monopoleGasF' L hβ 0
  simp only [add_zero, inner_zero_right, mul_zero, Real.cos_zero, mul_one] at hAvg0
  have hRatio : monopoleCosExpectReal L β φs =
      (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (φ + φs)) /
        (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α φ) := by
    unfold monopoleCosExpectReal monopoleZ
    rw [← gauss3_avg_monopoleGasF' L hβ φs, ← hAvg0, div_div_div_cancel_right₀ hPosG.ne']
  have hDenPos : 0 < ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α φ := by
    rw [div_eq_iff hPosG.ne'] at hAvg0
    rw [show α = monopoleAlpha β from rfl, hAvg0]; exact mul_pos (monopoleZ_pos L hβ) hPosG
  rw [hRatio, le_div_iff₀ hDenPos]
  calc Real.exp (-M) * ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α φ
      = ∫ φ : W3 L, Real.exp (-M) * (gauss3Density L hβ φ * monopoleGasF L α φ) := (integral_const_mul _ _).symm
    _ ≤ ∫ φ : W3 L, (1 / 2 : ℝ) * (gauss3Density L hβ φ * monopoleGasF L α (φ + φs) +
          gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) :=
        integral_mono (hIntGF0.const_mul _) (((hIntGF φs).add hIntGFneg).const_mul _) hPtAMGM
    _ = (1 / 2 : ℝ) * ((∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (φ + φs)) +
          ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) := by
        rw [integral_const_mul, integral_add (hIntGF φs) hIntGFneg]
    _ = ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (φ + φs) := by rw [← hEvenInt]; ring

end GeneralPhaseMonopole

/-! ### 2. Real-Argument Sharp Fröhlich–Spencer Lower Bound & Monopole Variance Bound (`β ≥ 170`) -/

section RealMonopoleBounds

private lemma inner_w3_smul_right {L : Fin 4 → ℕ} (u v : W3 L) (t : ℝ) :
    inner ℝ u (t • v) = t * inner ℝ u v := by
  rw [inner_w3_eq_bDot, inner_w3_eq_bDot]; exact bDot_smul_right ℝ t u.1.ofLp v.1.ofLp

/-- **Real-Argument Sharp Pointwise Log-Lower Bound (`β ≥ 170`):**
For every `N ≥ 2`, `β ≥ 170`, `t : ℝ`, real 2-form `f : BCochain ℝ (isoL N) 2`, and `φ : W3 (isoL N)`:
`-(sharpMonopoleCoeff β * t² * ‖f_⊥‖₂²) ≤ ½ (log F(φ + t φ_f) + log F(-φ + t φ_f)) - log F(φ)`. -/
theorem monopoleGasF_pointwise_log_lower_bound_real {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (t : ℝ) (f : BCochain ℝ (isoL N) 2) (φ : W3 (isoL N)) :
    let φs : W3 (isoL N) := t • op3Inv (isoL N) (bd2ToW3 (isoL N) f);
    -(sharpMonopoleCoeff β * t ^ 2 *
        bDot ℝ (boxTransverseProj (isoL N) f) (boxTransverseProj (isoL N) f)) ≤
      (1 / 2 : ℝ) * (Real.log (monopoleGasF (isoL N) (monopoleAlpha β) (φ + φs)) +
        Real.log (monopoleGasF (isoL N) (monopoleAlpha β) (-φ + φs))) -
      Real.log (monopoleGasF (isoL N) (monopoleAlpha β) φ) := by
  intro φs
  let α := monopoleAlpha β
  have hα62 : 62 ≤ α := by
    have hpi := Real.pi_gt_three; have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    unfold α monopoleAlpha; nlinarith
  have hαPos : 0 < α := by linarith
  let B : BCochain ℝ (isoL N) 2 := t • boxTransverseProj (isoL N) f
  let E (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))
  let θ (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := 2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp
  let δ (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ :=
    2 * Real.pi * ((1 : ℤ) : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B
  let w (s : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ + s * δ γ ρ)
  let w' (s : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * (-δ γ ρ * Real.sin (θ γ ρ + s * δ γ ρ))
  let w'' (s : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ + s * δ γ ρ))
  let u (γ : Polymer3 N) : ℝ := ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ)
  let v (γ : Polymer3 N) : ℝ := polyCurv hN α 1 B γ
  have hSumU : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ)) := fun γ => summable_supp3_weight hαPos γ
  have hSumV : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2) := fun γ =>
    summable_polyCurv hN (by linarith) 1 B γ
  have hSumD : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * |δ γ ρ|) := fun γ => by
    refine ((hSumU γ).add (hSumV γ)).of_nonneg_of_le (fun _ => by positivity) fun ρ => ?_
    have h1 : |δ γ ρ| ≤ 1 + (δ γ ρ) ^ 2 := by nlinarith [sq_nonneg (|δ γ ρ| - 1), sq_abs (δ γ ρ)]
    nlinarith [(Real.exp_pos (-α * E γ ρ)).le]
  have hw1 : ∀ s : ℝ, ∀ γ : Polymer3 N, HasDerivAt (fun r => w r γ) (w' s γ) s := fun s γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun r => Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ + r * δ γ ρ))
          (Real.exp (-α * E γ ρ) * (-δ γ ρ * Real.sin (θ γ ρ + y * δ γ ρ))) y := fun ρ y => by
      have hArg : HasDerivAt (fun r => θ γ ρ + r * δ γ ρ) (δ γ ρ) y :=
        (((hasDerivAt_id y).mul_const (δ γ ρ)).const_add (θ γ ρ)).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos _).comp y hArg).const_mul (Real.exp (-α * E γ ρ))).congr_deriv (by ring)
    have hB : ∀ (ρ : Supp3 γ) (y : ℝ),
        ‖Real.exp (-α * E γ ρ) * (-δ γ ρ * Real.sin (θ γ ρ + y * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * |δ γ ρ| := fun ρ y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
    have hS0 : Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ + (0 : ℝ) * δ γ ρ)) :=
      (hSumU γ).of_norm_bounded fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact hasDerivAt_tsum (hSumD γ) hD hB hS0 s
  have hw2 : ∀ s : ℝ, ∀ γ : Polymer3 N, HasDerivAt (fun r => w' r γ) (w'' s γ) s := fun s γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun r => Real.exp (-α * E γ ρ) * (-δ γ ρ * Real.sin (θ γ ρ + r * δ γ ρ)))
          (Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ + y * δ γ ρ))) y := fun ρ y => by
      have hArg : HasDerivAt (fun r => θ γ ρ + r * δ γ ρ) (δ γ ρ) y :=
        (((hasDerivAt_id y).mul_const (δ γ ρ)).const_add (θ γ ρ)).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_sin _).comp y hArg).const_mul (-δ γ ρ)).const_mul (Real.exp (-α * E γ ρ))).congr_deriv (by ring)
    have hB : ∀ (ρ : Supp3 γ) (y : ℝ),
        ‖Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ + y * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2 := fun ρ y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    have hS0 : Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * (-δ γ ρ * Real.sin (θ γ ρ + (0 : ℝ) * δ γ ρ))) :=
      (hSumD γ).of_norm_bounded fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
    exact hasDerivAt_tsum (hSumV γ) hD hB hS0 s
  have hb0 : ∀ s : ℝ, ∀ γ : Polymer3 N, |w s γ| ≤ u γ := fun s γ => by
    have hN' : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ + s * δ γ ρ)‖ ≤ Real.exp (-α * E γ ρ) := fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact (norm_tsum_le_tsum_norm ((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hN')).trans
      (((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hN').tsum_le_tsum hN' (hSumU γ))
  have hb1 : ∀ s : ℝ, ∀ γ : Polymer3 N, |w' s γ| ≤ Real.sqrt (u γ * v γ) := fun s γ => by
    have hDle : |w' s γ| ≤ ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * |δ γ ρ| := by
      have hN' : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * (-δ γ ρ * Real.sin (θ γ ρ + s * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * |δ γ ρ| := fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
      exact (norm_tsum_le_tsum_norm ((hSumD γ).of_nonneg_of_le (fun _ => norm_nonneg _) hN')).trans
        (((hSumD γ).of_nonneg_of_le (fun _ => norm_nonneg _) hN').tsum_le_tsum hN' (hSumD γ))
    have hAMGM : ∀ r : ℝ, 0 < r → (∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * |δ γ ρ|) ≤ (1 / (2 * r)) * u γ + (r / 2) * v γ := fun r hr => by
      dsimp only [u, v, polyCurv]
      rw [← tsum_mul_left, ← tsum_mul_left, ← ((hSumU γ).mul_left (1 / (2 * r))).tsum_add ((hSumV γ).mul_left (r / 2))]
      refine (hSumD γ).tsum_le_tsum (fun ρ => ?_) (((hSumU γ).mul_left _).add ((hSumV γ).mul_left _))
      have h1 : |δ γ ρ| ≤ (1 / (2 * r)) + (r / 2) * (δ γ ρ) ^ 2 := by
        have hSq : 0 ≤ (1 - r * |δ γ ρ|) ^ 2 := sq_nonneg _
        have hAbs : |δ γ ρ| ^ 2 = (δ γ ρ) ^ 2 := sq_abs _
        have hMul : 2 * r * |δ γ ρ| ≤ 1 + r ^ 2 * (δ γ ρ) ^ 2 := by nlinarith
        have hDiv : |δ γ ρ| ≤ (1 + r ^ 2 * (δ γ ρ) ^ 2) / (2 * r) := (le_div_iff₀ (by linarith)).mpr (by linarith)
        have hEq : (1 + r ^ 2 * (δ γ ρ) ^ 2) / (2 * r) = 1 / (2 * r) + (r / 2) * (δ γ ρ) ^ 2 := by field_simp [hr.ne']
        linarith
      nlinarith [(Real.exp_pos (-α * E γ ρ)).le]
    have hu0 : 0 ≤ u γ := tsum_nonneg fun _ => (Real.exp_pos _).le
    have hv0 : 0 ≤ v γ := tsum_nonneg fun _ => by positivity
    by_cases hvZero : v γ = 0
    · rw [hvZero, mul_zero, Real.sqrt_zero]; by_contra hGt; push Not at hGt
      have h1 := hAMGM (u γ / |w' s γ| + 1) (by positivity); rw [hvZero, mul_zero, add_zero] at h1
      have h2 := hDle.trans h1
      have h3 : |w' s γ| * (2 * (u γ / |w' s γ| + 1)) ≤ u γ :=
        (le_div_iff₀ (by positivity)).mp (by rw [div_eq_mul_inv, mul_comm]; simpa [one_div] using h2)
      have h4 : |w' s γ| * (u γ / |w' s γ|) = u γ := mul_div_cancel₀ _ (by linarith)
      nlinarith
    · have hvPos : 0 < v γ := lt_of_le_of_ne hv0 (Ne.symm hvZero)
      by_cases huZero : u γ = 0
      · have hAll0 : ∀ ρ : Supp3 γ, Real.exp (-α * E γ ρ) = 0 := fun ρ =>
          le_antisymm (huZero ▸ (hSumU γ).le_tsum ρ fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
        have h0 : w' s γ = 0 := (tsum_congr fun ρ => by rw [hAll0 ρ, zero_mul]).trans tsum_zero
        rw [h0, abs_zero]; exact Real.sqrt_nonneg _
      · have huPos : 0 < u γ := lt_of_le_of_ne hu0 (Ne.symm huZero)
        have h1 := hAMGM (Real.sqrt (u γ / v γ)) (Real.sqrt_pos.mpr (div_pos huPos hvPos))
        have hEq : (1 / (2 * Real.sqrt (u γ / v γ))) * u γ + (Real.sqrt (u γ / v γ) / 2) * v γ = Real.sqrt (u γ * v γ) := by
          rw [Real.sqrt_div huPos.le, Real.sqrt_mul huPos.le]
          have hsu : 0 < Real.sqrt (u γ) := Real.sqrt_pos.mpr huPos
          have hsv : 0 < Real.sqrt (v γ) := Real.sqrt_pos.mpr hvPos
          field_simp [hsu.ne', hsv.ne']; nlinarith [Real.sq_sqrt huPos.le, Real.sq_sqrt hvPos.le]
        exact hDle.trans (h1.trans_eq hEq)
  have hb2 : ∀ s : ℝ, ∀ γ : Polymer3 N, |w'' s γ| ≤ v γ := fun s γ => by
    dsimp only [v, polyCurv]
    have hN' : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ + s * δ γ ρ))‖ ≤
        Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2 := fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    exact (norm_tsum_le_tsum_norm ((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hN')).trans
      (((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hN').tsum_le_tsum hN' (hSumV γ))
  have hPhase : ∀ (γ : Polymer3 N) (ρ : Supp3 γ),
      2 * Real.pi * inner ℝ (intToW3 (⟨ρ.1, ρ.2.1⟩ : { r : BCochain ℤ (isoL N) 3 // bd ℤ (isoL N) 3 r = 0 })) φs =
        δ γ ρ := fun γ ρ => by
    dsimp only [φs, δ, B]
    rw [inner_w3_smul_right,
      inner_intToW3_op3Inv_bd2_eq_bDot_transverse (isoL N) f ⟨ρ.1, ρ.2.1⟩ (localSpanningSurface hN γ ρ.1)
        (bd_localSpanningSurface hN γ ρ.2.1 fun c hne => (ρ.2.2 c).mp hne),
      bDot_smul_right, Int.cast_one]; ring
  have hw0 : w 0 = polyAct α φ := funext fun γ => tsum_congr fun ρ => by simp [E, θ]
  have hw1Eq : w 1 = polyAct α (φ + φs) := funext fun γ => tsum_congr fun ρ => by
    congr 1
    have hDotAdd : bDot ℝ (fun c => (ρ.1 c : ℝ)) (φ + φs).1.ofLp =
        bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp +
          inner ℝ (intToW3 (⟨ρ.1, ρ.2.1⟩ : { r : BCochain ℤ (isoL N) 3 // bd ℤ (isoL N) 3 r = 0 })) φs := by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp [intToW3]; ring
    rw [hDotAdd, mul_add, hPhase γ ρ]; dsimp only [θ]; ring_nf
  have hwNeg1Eq : w (-1) = polyAct α (-φ + φs) := funext fun γ => tsum_congr fun ρ => by
    congr 1
    have hDotAdd : bDot ℝ (fun c => (ρ.1 c : ℝ)) (-φ + φs).1.ofLp =
        -bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp +
          inner ℝ (intToW3 (⟨ρ.1, ρ.2.1⟩ : { r : BCochain ℤ (isoL N) 3 // bd ℤ (isoL N) 3 r = 0 })) φs := by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp [intToW3]; ring
    rw [hDotAdd, mul_add, hPhase γ ρ, ← Real.cos_neg]; congr 1; dsimp only [θ]; ring
  have hLog := even_log_polymerZR_lower_bound (incompat := @incompat3 N)
    (incompat3_refl hN) (fun _ _ => incompat3_symm)
    (Λ := Finset.univ) (u := u) (v := v) (a := fun γ => (γ.1.card : ℝ)) (w := w) (w' := w') (w'' := w'')
    (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
    (fun _ _ => tsum_nonneg fun _ => by positivity)
    (koteckyPreiss_monopole (by linarith))
    (fun s _ γ _ => hw1 s γ) (fun s _ γ _ => hw2 s γ)
    (fun s _ γ _ => hb0 s γ) (fun s _ γ _ => hb1 s γ) (fun s _ γ _ => hb2 s γ)
  rw [hw0, hw1Eq, hwNeg1Eq, ← monopoleGasF_eq_polymerZR hN hαPos φ,
    ← monopoleGasF_eq_polymerZR hN hαPos (φ + φs),
    ← monopoleGasF_eq_polymerZR hN hαPos (-φ + φs)] at hLog
  have hCurv := sum_exp_mul_polyCurv_le_sharp hN hα62 1 B
  have hBdot : bDot ℝ B B = t ^ 2 * bDot ℝ (boxTransverseProj (isoL N) f) (boxTransverseProj (isoL N) f) := by
    dsimp only [B]; rw [bDot_smul_left, bDot_smul_right]; ring
  rw [Int.cast_one, one_pow, mul_one, hBdot] at hCurv
  unfold sharpMonopoleCoeff; linarith

/-- **Real-Argument Sharp Monopole Cosine Lower Bound (`N ≥ 2`, `β ≥ 170`, `∀ t : ℝ`, `∀ f`):** -/
theorem monopoleCosExpectReal_ge_sharp {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (t : ℝ) (f : BCochain ℝ (isoL N) 2) :
    Real.exp (-(sharpMonopoleCoeff β * t ^ 2 *
        bDot ℝ (boxTransverseProj (isoL N) f) (boxTransverseProj (isoL N) f))) ≤
      monopoleCosExpectReal (isoL N) β (t • op3Inv (isoL N) (bd2ToW3 (isoL N) f)) :=
  monopoleCosExpectReal_ge_of_pointwise_log_bound (isoL N) (by linarith) _
    (monopoleGasF_pointwise_log_lower_bound_real hN hβ t f)

/-- **Exact Large-`β` Monopole Quadratic-Moment Upper Bound (`N ≥ 2`, `β ≥ 170`):**
`4π² * monopoleQuadMoment (isoL N) β f ≤ 2 * sharpMonopoleCoeff β * ‖f_⊥‖₂²`. -/
theorem monopoleQuadMoment_le_sharp {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (f : BCochain ℝ (isoL N) 2) :
    4 * Real.pi ^ 2 * monopoleQuadMoment (isoL N) β f ≤
      2 * sharpMonopoleCoeff β *
        bDot ℝ (boxTransverseProj (isoL N) f) (boxTransverseProj (isoL N) f) := by
  have hβPos : 0 < β := by linarith
  let K3 := { ρ : BCochain ℤ (isoL N) 3 // bd ℤ (isoL N) 3 ρ = 0 }
  let w (ρ : K3) : ℝ := Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ)))
  let X (ρ : K3) : ℝ := inner ℝ (intToW3 ρ) (op3Inv (isoL N) (bd2ToW3 (isoL N) f))
  let M : ℝ := sharpMonopoleCoeff β * bDot ℝ (boxTransverseProj (isoL N) f) (boxTransverseProj (isoL N) f)
  have hZpos : 0 < monopoleZ (isoL N) β := monopoleZ_pos (isoL N) hβPos
  have hSumW : Summable w := summable_monopole_weight (isoL N) hβPos
  have hFinBound : ∀ (S : Finset K3),
      ∑ ρ ∈ S, w ρ * (2 * Real.pi ^ 2 * (X ρ) ^ 2) ≤ monopoleZ (isoL N) β * M := fun S => by
    have hStep : ∀ (t : ℝ), 0 < t →
        ∑ ρ ∈ S, w ρ * ((1 - Real.cos (2 * Real.pi * t * X ρ)) / t ^ 2) ≤ monopoleZ (isoL N) β * M := fun t ht => by
      have hCos := monopoleCosExpectReal_ge_sharp hN hβ t f
      unfold monopoleCosExpectReal at hCos
      rw [le_div_iff₀ hZpos] at hCos
      have hSub : ∑' ρ : K3, w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ)) ≤
          monopoleZ (isoL N) β * (1 - Real.exp (-(M * t ^ 2))) := by
        have hSumC : Summable (fun ρ : K3 => w ρ * Real.cos (2 * Real.pi * t * X ρ)) :=
          hSumW.of_norm_bounded fun ρ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
        have hPt : (fun ρ : K3 => w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ))) =
            fun ρ => w ρ - w ρ * Real.cos (2 * Real.pi * t * X ρ) := funext fun _ => by ring
        rw [hPt, hSumW.tsum_sub hSumC]
        have hEqCos : (∑' ρ : K3, w ρ * Real.cos (2 * Real.pi * t * X ρ)) =
            ∑' ρ : K3, w ρ * Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (t • op3Inv (isoL N) (bd2ToW3 (isoL N) f))) :=
          tsum_congr fun ρ => by
            rw [inner_w3_smul_right]
            congr 2; dsimp only [X]; ring
        have hEqM : sharpMonopoleCoeff β * t ^ 2 * bDot ℝ (boxTransverseProj (isoL N) f) (boxTransverseProj (isoL N) f) = M * t ^ 2 := by
          dsimp only [M]; ring
        rw [hEqM] at hCos; rw [hEqCos]
        have hZeq : (∑' ρ : K3, w ρ) = monopoleZ (isoL N) β := rfl
        rw [hZeq]
        dsimp only [w] at hCos ⊢; linarith
      have hExp : 1 - Real.exp (-(M * t ^ 2)) ≤ M * t ^ 2 := by
        have h1 := Real.add_one_le_exp (-(M * t ^ 2)); linarith
      have hSumS : ∑ ρ ∈ S, w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ)) ≤
          ∑' ρ : K3, w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ)) := by
        have hS1 : Summable (fun ρ : K3 => w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ))) :=
          (hSumW.mul_right 2).of_nonneg_of_le
            (fun ρ => mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (2 * Real.pi * t * X ρ)]))
            (fun ρ => by
              have := Real.neg_one_le_cos (2 * Real.pi * t * X ρ)
              have := Real.exp_pos (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ)))
              dsimp only [w]; nlinarith)
        exact hS1.sum_le_tsum S fun ρ _ => mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (2 * Real.pi * t * X ρ)])
      have hDiv : (∑ ρ ∈ S, w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ))) / t ^ 2 ≤ monopoleZ (isoL N) β * M := by
        rw [div_le_iff₀ (sq_pos_of_pos ht)]
        calc ∑ ρ ∈ S, w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ))
            ≤ monopoleZ (isoL N) β * (1 - Real.exp (-(M * t ^ 2))) := hSumS.trans hSub
          _ ≤ monopoleZ (isoL N) β * (M * t ^ 2) := mul_le_mul_of_nonneg_left hExp hZpos.le
          _ = monopoleZ (isoL N) β * M * t ^ 2 := by ring
      calc ∑ ρ ∈ S, w ρ * ((1 - Real.cos (2 * Real.pi * t * X ρ)) / t ^ 2)
          = (∑ ρ ∈ S, w ρ * (1 - Real.cos (2 * Real.pi * t * X ρ))) / t ^ 2 := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ρ _ => by ring
        _ ≤ monopoleZ (isoL N) β * M := hDiv
    -- Take `t → 0⁺` on the finite sum `S`.
    have hLimEach : ∀ ρ ∈ S, Tendsto (fun t : ℝ => w ρ * ((1 - Real.cos (2 * Real.pi * t * X ρ)) / t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (w ρ * (2 * Real.pi ^ 2 * (X ρ) ^ 2))) := fun ρ _ => by
      refine Tendsto.const_mul (w ρ) ?_
      have hRewrite : ∀ t : ℝ, (1 - Real.cos (2 * Real.pi * t * X ρ)) / t ^ 2 =
          2 * (Real.sin (Real.pi * X ρ * t) / t) ^ 2 := fun t => by
        have hCos2 : 1 - Real.cos (2 * Real.pi * t * X ρ) = 2 * Real.sin (Real.pi * X ρ * t) ^ 2 := by
          have h := Real.cos_two_mul' (Real.pi * X ρ * t)
          have hSq := Real.sin_sq_add_cos_sq (Real.pi * X ρ * t)
          have hArg : 2 * Real.pi * t * X ρ = 2 * (Real.pi * X ρ * t) := by ring
          rw [hArg, h]; linarith
        rw [hCos2]; ring
      simp_rw [hRewrite]
      have hSinD : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * X ρ * t)) (Real.pi * X ρ) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi * X ρ)).sin).congr_deriv (by simp [Real.cos_zero])
      have hSlope : Tendsto (fun t : ℝ => Real.sin (Real.pi * X ρ * t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.pi * X ρ)) := by
        have h0 := hasDerivAt_iff_tendsto_slope.mp hSinD
        have hEqSlope : slope (fun t : ℝ => Real.sin (Real.pi * X ρ * t)) 0 =
            fun t => Real.sin (Real.pi * X ρ * t) / t := funext fun t => by
          simp [slope_def_field, Real.sin_zero]
        rwa [hEqSlope] at h0
      have hSlopePos : Tendsto (fun t : ℝ => Real.sin (Real.pi * X ρ * t) / t) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * X ρ)) :=
        hSlope.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
      simpa [mul_pow, mul_assoc] using (hSlopePos.pow 2).const_mul (2 : ℝ)
    have hLimS := tendsto_finsetSum S hLimEach
    exact le_of_tendsto hLimS (eventually_nhdsWithin_of_forall fun t ht => hStep t ht)
  -- Upgrade finite-subsum bound to the full `tsum`.
  have hSumQuad : Summable (fun ρ : K3 => w ρ * (2 * Real.pi ^ 2 * (X ρ) ^ 2)) :=
    summable_of_sum_le (fun _ => by positivity) hFinBound
  have hTsumLe : (∑' ρ : K3, w ρ * (2 * Real.pi ^ 2 * (X ρ) ^ 2)) ≤ monopoleZ (isoL N) β * M :=
    hSumQuad.tsum_le_of_sum_le hFinBound
  have hPull : (∑' ρ : K3, w ρ * (2 * Real.pi ^ 2 * (X ρ) ^ 2)) =
      2 * Real.pi ^ 2 * ∑' ρ : K3, w ρ * (X ρ) ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun ρ => by ring
  rw [hPull] at hTsumLe
  unfold monopoleQuadMoment
  rw [mul_div_assoc', div_le_iff₀ hZpos]
  dsimp only [w, X, M] at hTsumLe ⊢; linarith

/-- **Sharp Large-`β` Finite-Box Upper Bound (`N ≥ 2`, `β ≥ 170`, `∀ f`):**
`boxFieldQuadExpect (isoL N) β f ≤ (1 / β) ‖f_∥‖₂² + 2 * sharpMonopoleCoeff β * ‖f_⊥‖₂²`. -/
theorem boxFieldQuadExpect_le_sharp {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (f : BCochain ℝ (isoL N) 2) :
    boxFieldQuadExpect (isoL N) β f ≤
      (1 / β) * bDot ℝ (boxLongProj (isoL N) f) (boxLongProj (isoL N) f) +
        2 * sharpMonopoleCoeff β *
          bDot ℝ (boxTransverseProj (isoL N) f) (boxTransverseProj (isoL N) f) := by
  have hβPos : 0 < β := by linarith
  rw [boxFieldQuadExpect_eq_hodge_monopole (isoL N) hβPos f]
  have hVar0 : 0 ≤ ∑ p : BoxCell (isoL N) 2, (f p) ^ 2 * boxCondVarExpect (isoL N) β p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (boxCondVarExpect_nonneg (isoL N) hβPos p)
  linarith [monopoleQuadMoment_le_sharp hN hβ f]

/-- **Explicit Numerical Separation at `β ≥ 170`:**
`2 * sharpMonopoleCoeff β < 1 / (4 * β)` for EVERY `β ≥ 170`. -/
theorem two_mul_sharpMonopoleCoeff_lt_quarter_inv_beta {β : ℝ} (hβ : 170 ≤ β) :
    2 * sharpMonopoleCoeff β < 1 / (4 * β) := by
  have hβPos : 0 < β := by linarith
  have hPi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hPi2 : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hE1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hExp8 : Real.exp (-8 : ℝ) ≤ 1 / 2800 := by
    have hPow : (2800 : ℝ) ≤ Real.exp 8 := by
      calc (2800 : ℝ) ≤ (2.7 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hE1 8
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hPow
  have hβExp : β * Real.exp (-(0.01 : ℝ) * β) ≤ 100 := by
    have h1 : (0.01 : ℝ) * β ≤ Real.exp ((0.01 : ℝ) * β) := by linarith [Real.add_one_le_exp ((0.01 : ℝ) * β)]
    rw [show -(0.01 : ℝ) * β = -((0.01 : ℝ) * β) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hRem : 60 - monopoleAlpha β + (0.01 : ℝ) * β ≤ -8 := by
    unfold monopoleAlpha; nlinarith
  have hProd : β * (2 * sharpMonopoleCoeff β) < 1 / 4 := by
    unfold sharpMonopoleCoeff
    have hSplit : β * (2 * ((4 / 3 : ℝ) * Real.exp (60 - monopoleAlpha β))) =
        (8 / 3 : ℝ) * (β * Real.exp (-(0.01 : ℝ) * β)) * Real.exp (60 - monopoleAlpha β + (0.01 : ℝ) * β) := by
      have hE : Real.exp (-(0.01 : ℝ) * β) * Real.exp (60 - monopoleAlpha β + (0.01 : ℝ) * β) =
          Real.exp (60 - monopoleAlpha β) := by
        rw [← Real.exp_add]; congr 1; ring
      calc β * (2 * ((4 / 3 : ℝ) * Real.exp (60 - monopoleAlpha β)))
          = (8 / 3 : ℝ) * β * Real.exp (60 - monopoleAlpha β) := by ring
        _ = (8 / 3 : ℝ) * β * (Real.exp (-(0.01 : ℝ) * β) * Real.exp (60 - monopoleAlpha β + (0.01 : ℝ) * β)) := by rw [hE]
        _ = (8 / 3 : ℝ) * (β * Real.exp (-(0.01 : ℝ) * β)) * Real.exp (60 - monopoleAlpha β + (0.01 : ℝ) * β) := by ring
    calc β * (2 * ((4 / 3 : ℝ) * Real.exp (60 - monopoleAlpha β)))
        = (8 / 3 : ℝ) * (β * Real.exp (-(0.01 : ℝ) * β)) * Real.exp (60 - monopoleAlpha β + (0.01 : ℝ) * β) := hSplit
      _ ≤ (8 / 3 : ℝ) * 100 * Real.exp (-8 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hβExp (by norm_num)) (Real.exp_le_exp.mpr hRem)
            (Real.exp_pos _).le (by norm_num)
      _ ≤ (8 / 3 : ℝ) * 100 * (1 / 2800) := mul_le_mul_of_nonneg_left hExp8 (by norm_num)
      _ < 1 / 4 := by norm_num
  rw [lt_div_iff₀ (by positivity : 0 < 4 * β)]; linarith

/-- Universal `L²` upper bound `boxFieldQuadExpect (isoL N) β f ≤ (1 / β) ‖f‖₂²` for all `β ≥ 170`. -/
theorem boxFieldQuadExpect_le_inv_beta {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (f : BCochain ℝ (isoL N) 2) :
    boxFieldQuadExpect (isoL N) β f ≤ (1 / β) * bDot ℝ f f := by
  have hβPos : 0 < β := by linarith
  have hLe := boxFieldQuadExpect_le_sharp hN hβ f
  have hC : 2 * sharpMonopoleCoeff β ≤ 1 / β := by
    have h1 := two_mul_sharpMonopoleCoeff_lt_quarter_inv_beta hβ
    have h2 : 1 / (4 * β) ≤ 1 / β := by rw [div_le_div_iff₀ (by positivity) hβPos]; linarith
    linarith
  rw [bDot_eq_long_add_transverse (isoL N) f, mul_add]
  exact hLe.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC (bDot_nonneg _)))

end RealMonopoleBounds

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
