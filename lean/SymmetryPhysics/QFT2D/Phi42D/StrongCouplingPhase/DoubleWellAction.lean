/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.TorusScaling
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessboardBound

/-!
# Continuum Double-Well `φ⁴₂` Action and Uniform Nelson Integrability

Constructs the continuum 2D Euclidean double-well `φ⁴₂` interaction
`U(φ) = lam * ∫ :φ⁴: - b * ∫ :φ²: + c` on `[0, 1]²` (specializing to `V_σ(φ) = λ ∫ :(φ² - σ²)²:`)
and proves uniform Nelson exponential integrability and `L^p` convergence of Boltzmann weights:

1. **Quadratic Wick Action & Double-Well Potential (`wickQuadActionRep`, `dwAction`,
   `dwActionCutoff`):** defines the continuum and UV-cutoff double-well actions and proves the
   exact completion-of-the-square identity `wickPoly_four_two_eq` and lower bound
   `wickPoly_four_two_ge`.
2. **Nelson Exponential Integrability & `L^p` Boltzmann Convergence (`integrable_exp_neg_dwAction`,
   `integrable_exp_neg_dwActionCutoff_uniform`, `tendsto_integral_abs_exp_neg_dwAction_sub_pow`):**
   establishes uniform exponential integrability for all `α ≥ 0` and `L^p` convergence of
   `exp (-dwActionCutoff N) → exp (-dwAction)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Quadratic Wick Action, Double-Well Potential, and Pointwise Lower Bound -/

/-- Canonical measurable representative of the continuum quadratic Wick action `∫_{[0,1]²} :φ²:`. -/
def wickQuadActionRep (m : ℝ) (hm : 0 < m) : GFFSample → ℝ :=
  (Lp.aestronglyMeasurable
    (wickSmearedLimit m hm (by omega : 1 ≤ 2) (f := fun _ => 1) measurable_const zero_le_one
      (fun _ _ => by simp))).mk _

theorem measurable_wickQuadActionRep (m : ℝ) (hm : 0 < m) : Measurable (wickQuadActionRep m hm) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem wickQuadActionRep_ae_eq (m : ℝ) (hm : 0 < m) :
    wickQuadActionRep m hm =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm (by omega : 1 ≤ 2) (f := fun _ => 1) measurable_const zero_le_one
        (fun _ _ => by simp) : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-- Continuum quartic-quadratic interaction `lam * :φ⁴: - b * :φ²: + c` on `[0, 1]²`. -/
def dwAction (m : ℝ) (hm : 0 < m) (lam b c : ℝ) (ω : GFFSample) : ℝ :=
  lam * wickActionLimitRep m hm ω - b * wickQuadActionRep m hm ω + c

/-- UV-cutoff quartic-quadratic interaction `lam * :φ_N⁴: - b * :φ_N²: + c` on `[0, 1]²`. -/
def dwActionCutoff (m : ℝ) (N : ℕ) (lam b c : ℝ) (ω : GFFSample) : ℝ :=
  lam * wickAction m N 4 ω - b * wickAction m N 2 ω + c

theorem measurable_dwAction (m : ℝ) (hm : 0 < m) (lam b c : ℝ) :
    Measurable (dwAction m hm lam b c) :=
  (((measurable_wickActionLimitRep m hm).const_mul lam).sub
    ((measurable_wickQuadActionRep m hm).const_mul b)).add measurable_const

theorem measurable_dwActionCutoff (m : ℝ) (N : ℕ) (lam b c : ℝ) :
    Measurable (dwActionCutoff m N lam b c) := by
  have hm_w : ∀ d : ℕ, Measurable (wickAction m N d) := fun d => by
    obtain ⟨I, coeffs, _, he⟩ := isModePoly_wickSmeared m N d (f := fun _ => 1) measurable_const
      zero_le_one (fun _ _ => by simp)
    rw [show wickAction m N d = fun ω => ∑ α ∈ I, coeffs α * ∏ k : box2D N, (ω k.1) ^ (α k) from
      funext he]
    exact Finset.measurable_sum I fun β _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
  exact (((hm_w 4).const_mul lam).sub ((hm_w 2).const_mul b)).add measurable_const

/-- Exact algebraic completion of the square for `lam * W_4(v, t) - b * W_2(v, t)`. -/
theorem wickPoly_four_two_eq {lam : ℝ} (hlam : 0 < lam) (b v t : ℝ) :
    lam * wickPoly 4 v t - b * wickPoly 2 v t =
      lam * (t ^ 2 - 3 * v - b / (2 * lam)) ^ 2 - 6 * lam * v ^ 2 - 2 * b * v - b ^ 2 / (4 * lam) := by
  rw [wickPoly_four, wickPoly_two]; field_simp [hlam.ne']; ring

/-- Exact pointwise algebraic lower bound on `lam * W_4(v, t) - b * W_2(v, t)`. -/
theorem wickPoly_four_two_ge {lam : ℝ} (hlam : 0 < lam) (b v t : ℝ) :
    -6 * lam * v ^ 2 - 2 * b * v - b ^ 2 / (4 * lam) ≤ lam * wickPoly 4 v t - b * wickPoly 2 v t := by
  rw [wickPoly_four_two_eq hlam b v t]
  nlinarith [sq_nonneg (t ^ 2 - 3 * v - b / (2 * lam))]

/-- Logarithmic-growth constant `dwLogConst m lam b c` for `dwActionCutoff m N lam b c`. -/
def dwLogConst (m lam b c : ℝ) : ℝ :=
  (6 * lam + 2 * |b|) * ((m ^ 2)⁻¹ + 2 / Real.pi ^ 2 + 1) ^ 2 + b ^ 2 / (4 * lam) + |c| + 1

/-- Fourth-chaos `L²`-tail constant `dwTailConst m lam b` for `dwAction - dwActionCutoff`. -/
def dwTailConst (m lam b : ℝ) : ℝ :=
  max (2 * (lam ^ 2 * wickConvConst m 4 + b ^ 2 * wickConvConst m 2)) 1

theorem dwLogConst_pos {lam : ℝ} (hlam : 0 < lam) (m b c : ℝ) : 0 < dwLogConst m lam b c := by
  unfold dwLogConst; positivity

theorem one_le_dwTailConst (m lam b : ℝ) : 1 ≤ dwTailConst m lam b := le_max_right _ _

/-- Pointwise logarithmic lower bound on `dwActionCutoff m N lam b c`. -/
theorem dwActionCutoff_ge_log (m : ℝ) (hm : 0 < m) (N : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) (ω : GFFSample) :
    -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤ dwActionCutoff m N lam b c ω := by
  set v : ℝ := gffVar m N
  have hv_nn : 0 ≤ v := (gffVar_pos hm N).le
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hL1 : 1 ≤ 1 + Real.log ((N : ℝ) + 1) := by linarith
  have hLsq : 1 ≤ (1 + Real.log ((N : ℝ) + 1)) ^ 2 := by nlinarith
  set K : ℝ := (m ^ 2)⁻¹ + 2 / Real.pi ^ 2 + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [inv_nonneg.mpr (sq_nonneg m), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Real.pi)]
  have hv_le : v ≤ K * (1 + Real.log ((N : ℝ) + 1)) := by
    have h1 := gffVar_le_log m hm N
    dsimp only [v, K]; nlinarith [inv_nonneg.mpr (sq_nonneg m), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Real.pi)]
  have hv_le_sq : v ≤ K ^ 2 * (1 + Real.log ((N : ℝ) + 1)) ^ 2 := by
    have hKL : 1 ≤ K * (1 + Real.log ((N : ℝ) + 1)) := one_le_mul_of_one_le_of_one_le hK1 hL1
    exact hv_le.trans (by nlinarith)
  have hv2_le : v ^ 2 ≤ K ^ 2 * (1 + Real.log ((N : ℝ) + 1)) ^ 2 := by
    have := pow_le_pow_left₀ hv_nn hv_le 2; rwa [mul_pow] at this
  have hpt : ∀ x ∈ unitSquare,
      -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤
        lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x) + c := fun x _ => by
    have hbase := wickPoly_four_two_ge hlam b v (gffCutoff N ω x)
    have h1 : 6 * lam * v ^ 2 ≤ 6 * lam * (K ^ 2 * (1 + Real.log ((N : ℝ) + 1)) ^ 2) :=
      mul_le_mul_of_nonneg_left hv2_le (by positivity)
    have h2 : 2 * b * v ≤ 2 * |b| * (K ^ 2 * (1 + Real.log ((N : ℝ) + 1)) ^ 2) := by
      nlinarith [le_abs_self b, abs_nonneg b]
    have h3 : b ^ 2 / (4 * lam) + |c| + 1 ≤ (b ^ 2 / (4 * lam) + |c| + 1) * (1 + Real.log ((N : ℝ) + 1)) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hLsq
    have h4 : -|c| ≤ c := neg_abs_le c
    unfold dwLogConst
    have hKeq : (m ^ 2)⁻¹ + 2 / Real.pi ^ 2 + 1 = K := rfl
    rw [hKeq]; linarith
  have hcont : ∀ d : ℕ, Continuous fun x : ℝ × ℝ => wickPoly d v (gffCutoff N ω x) := fun d =>
    (continuous_wickPoly d v).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
  have hi4 : IntegrableOn (fun x => lam * wickPoly 4 v (gffCutoff N ω x)) unitSquare volume :=
    (continuous_const.mul (hcont 4)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi2 : IntegrableOn (fun x => b * wickPoly 2 v (gffCutoff N ω x)) unitSquare volume :=
    (continuous_const.mul (hcont 2)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi42 : IntegrableOn (fun x => lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x)) unitSquare volume :=
    hi4.sub hi2
  have hrew : dwActionCutoff m N lam b c ω =
      ∫ x in unitSquare, (lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x) + c) := by
    rw [integral_add hi42 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)),
      integral_sub hi4 hi2, integral_const_mul, integral_const_mul, setIntegral_const,
      Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
    unfold dwActionCutoff wickAction wickSmeared; simp [v]
  rw [hrew]
  calc -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2)
      = ∫ _x in unitSquare, -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2) := by simp [Measure.real_def]
    _ ≤ ∫ x in unitSquare, (lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x) + c) :=
        setIntegral_mono_on (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
          (hi42.add (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)))
          measurableSet_unitSquare hpt

/-! ### 2. Fourth-Chaos Tail Bounds and Nelson Exponential Integrability -/

private lemma gff_hypercontractivity_dwCutoff_sub (m : ℝ) (hm : 0 < m) {N M : ℕ} (hNM : N ≤ M)
    (lam b c : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    Integrable (fun ω => (dwActionCutoff m M lam b c ω - dwActionCutoff m N lam b c ω) ^ (2 * p)) (gffMeasure m hm) ∧
      ∫ ω, (dwActionCutoff m M lam b c ω - dwActionCutoff m N lam b c ω) ^ (2 * p) ∂gffMeasure m hm ≤
        ((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p := by
  let D : GFFSample → ℝ := fun ω => dwActionCutoff m M lam b c ω - dwActionCutoff m N lam b c ω
  have hdiff_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp D q (gffMeasure m hm) := fun q hq =>
    ((((memLp_wickSmeared m hm M 4 measurable_const zero_le_one (fun _ _ => by simp) q hq).const_mul lam).sub
      ((memLp_wickSmeared m hm M 2 measurable_const zero_le_one (fun _ _ => by simp) q hq).const_mul b)).add (memLp_const c)).sub
    ((((memLp_wickSmeared m hm N 4 measurable_const zero_le_one (fun _ _ => by simp) q hq).const_mul lam).sub
      ((memLp_wickSmeared m hm N 2 measurable_const zero_le_one (fun _ _ => by simp) q hq).const_mul b)).add (memLp_const c))
  refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hdiff_mem (2 * p) 1 (by simp)), ?_⟩
  have hpoly4 := isModePoly_wickSmeared_sub m hNM 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
  have hpoly2 : IsModePoly (box2D M) 4 (fun ω => wickSmeared m M 2 (fun _ => 1) ω - wickSmeared m N 2 (fun _ => 1) ω) := by
    obtain ⟨I, coeffs, hd, he⟩ := isModePoly_wickSmeared_sub m hNM 2 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
    exact ⟨I, coeffs, fun α hα => (hd α hα).trans (by omega), he⟩
  have hpolyD : IsModePoly (box2D M) 4 D := by
    have hcomb := isModePoly_linear_comb lam (-b) hpoly4 hpoly2
    exact ⟨hcomb.choose, hcomb.choose_spec.choose, hcomb.choose_spec.choose_spec.1, fun ω => by
      rw [← hcomb.choose_spec.choose_spec.2 ω]; dsimp only [D, dwActionCutoff, wickAction]; ring⟩
  have hhc := gff_hypercontractivity_modePoly m hm (box2D M) 4 p hp hpolyD
  have hL2_4 := integral_wickSmeared_sub_sq_le m hm hNM (by omega : 1 ≤ 4) (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
  have hL2_2 := integral_wickSmeared_sub_sq_le m hm hNM (by omega : 1 ≤ 2) (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
  simp only [one_pow, setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, mul_one] at hL2_4 hL2_2
  have hm4 : MemLp (fun ω => wickAction m M 4 ω - wickAction m N 4 ω) 2 (gffMeasure m hm) :=
    (memLp_wickSmeared m hm M 4 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).sub
      (memLp_wickSmeared m hm N 4 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp))
  have hm2 : MemLp (fun ω => wickAction m M 2 ω - wickAction m N 2 ω) 2 (gffMeasure m hm) :=
    (memLp_wickSmeared m hm M 2 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).sub
      (memLp_wickSmeared m hm N 2 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp))
  have hL2 : ∫ ω, (D ω) ^ 2 ∂gffMeasure m hm ≤ dwTailConst m lam b * ((N : ℝ) + 1)⁻¹ := by
    have h1 : ∫ ω, (D ω) ^ 2 ∂gffMeasure m hm ≤
        2 * (lam ^ 2 * ∫ ω, (wickAction m M 4 ω - wickAction m N 4 ω) ^ 2 ∂gffMeasure m hm +
          b ^ 2 * ∫ ω, (wickAction m M 2 ω - wickAction m N 2 ω) ^ 2 ∂gffMeasure m hm) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hm4.integrable_sq.const_mul (lam ^ 2)) (hm2.integrable_sq.const_mul (b ^ 2)),
        ← integral_const_mul]
      exact integral_mono (hdiff_mem 2 (by simp)).integrable_sq
        (((hm4.integrable_sq.const_mul (lam ^ 2)).add (hm2.integrable_sq.const_mul (b ^ 2))).const_mul 2) fun ω => by
          dsimp only [D, dwActionCutoff]
          nlinarith [sq_nonneg (lam * (wickAction m M 4 ω - wickAction m N 4 ω) + b * (wickAction m M 2 ω - wickAction m N 2 ω))]
    have h4w : ∫ ω, (wickAction m M 4 ω - wickAction m N 4 ω) ^ 2 ∂gffMeasure m hm ≤ wickConvConst m 4 * ((N : ℝ) + 1)⁻¹ := hL2_4
    have h2w : ∫ ω, (wickAction m M 2 ω - wickAction m N 2 ω) ^ 2 ∂gffMeasure m hm ≤ wickConvConst m 2 * ((N : ℝ) + 1)⁻¹ := hL2_2
    have h2 : 2 * (lam ^ 2 * (wickConvConst m 4 * ((N : ℝ) + 1)⁻¹) +
        b ^ 2 * (wickConvConst m 2 * ((N : ℝ) + 1)⁻¹)) ≤ dwTailConst m lam b * ((N : ℝ) + 1)⁻¹ := by
      unfold dwTailConst
      calc 2 * (lam ^ 2 * (wickConvConst m 4 * ((N : ℝ) + 1)⁻¹) + b ^ 2 * (wickConvConst m 2 * ((N : ℝ) + 1)⁻¹))
          = 2 * (lam ^ 2 * wickConvConst m 4 + b ^ 2 * wickConvConst m 2) * ((N : ℝ) + 1)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact h1.trans (le_trans (by nlinarith [sq_nonneg lam, sq_nonneg b]) h2)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := pow_nonneg (by linarith) 4
  exact hhc.trans (pow_le_pow_left₀ (mul_nonneg h2p1_nn (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left hL2 h2p1_nn) p)

private lemma gff_hypercontractivity_dwAction_sub_cutoff (m : ℝ) (hm : 0 < m) (N : ℕ)
    (lam b c : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    Integrable (fun ω => (dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω) ^ (2 * p)) (gffMeasure m hm) ∧
      ∫ ω, (dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω) ^ (2 * p) ∂gffMeasure m hm ≤
        ((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p := by
  let D : ℕ → GFFSample → ℝ := fun M ω => dwActionCutoff m M lam b c ω - dwActionCutoff m N lam b c ω
  let Dlim : GFFSample → ℝ := fun ω => dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω
  have hDlim_meas : Measurable Dlim := (measurable_dwAction m hm lam b c).sub (measurable_dwActionCutoff m N lam b c)
  have ht4 := tendsto_wickActionLp m hm (by omega : 1 ≤ 4)
  have ht2 := tendsto_wickSmearedLp m hm (by omega : 1 ≤ 2) (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
  obtain ⟨ns₁, hns₁_m, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ht4).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_m, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (ht2.comp hns₁_m.tendsto_atTop)).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ns₁ ∘ ns₂
  have hφ_mono : StrictMono φ := hns₁_m.comp hns₂_m
  have hae_lim : ∀ᵐ ω ∂gffMeasure m hm, Tendsto (fun r => (D (φ r) ω) ^ (2 * p)) atTop (nhds ((Dlim ω) ^ (2 * p))) := by
    have hcoe4 : ∀ r, (wickActionLp m hm (φ r) 4 : GFFSample → ℝ) =ᵐ[gffMeasure m hm] wickAction m (φ r) 4 := fun r =>
      (memLp_wickSmeared m hm (φ r) 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).coeFn_toLp
    have hcoe2 : ∀ r, (wickSmearedLp m hm (φ r) 2 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) : GFFSample → ℝ) =ᵐ[gffMeasure m hm]
        wickAction m (φ r) 2 := fun r =>
      (memLp_wickSmeared m hm (φ r) 2 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).coeFn_toLp
    filter_upwards [hns₁_ae, hns₂_ae, wickActionLimitRep_ae_eq m hm, wickQuadActionRep_ae_eq m hm,
      ae_all_iff.mpr hcoe4, ae_all_iff.mpr hcoe2] with ω h4 h2 hr4 hr2 hc4 hc2
    have h4' : Tendsto (fun r => wickAction m (φ r) 4 ω) atTop (nhds (wickActionLimitRep m hm ω)) := by
      rw [hr4]; exact (h4.comp hns₂_m.tendsto_atTop).congr fun r => hc4 r
    have h2' : Tendsto (fun r => wickAction m (φ r) 2 ω) atTop (nhds (wickQuadActionRep m hm ω)) := by
      rw [hr2]; exact h2.congr fun r => hc2 r
    exact ((((h4'.const_mul lam).sub (h2'.const_mul b)).add tendsto_const_nhds).sub tendsto_const_nhds).pow (2 * p)
  set B_val : ℝ := ((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p
  have hB_nn : 0 ≤ B_val := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 := one_le_dwTailConst m lam b
    exact pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4) (by positivity)) p
  have hlint : ∫⁻ ω, ENNReal.ofReal ((Dlim ω) ^ (2 * p)) ∂gffMeasure m hm ≤ ENNReal.ofReal B_val := by
    have hlim_eq : (fun ω => ENNReal.ofReal ((Dlim ω) ^ (2 * p))) =ᵐ[gffMeasure m hm]
        fun ω => liminf (fun r => ENNReal.ofReal ((D (φ r) ω) ^ (2 * p))) atTop :=
      hae_lim.mono fun ω hω => ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq).symm
    rw [lintegral_congr_ae hlim_eq]
    refine (lintegral_liminf_le fun r => ENNReal.measurable_ofReal.comp
      (((measurable_dwActionCutoff m (φ r) lam b c).sub (measurable_dwActionCutoff m N lam b c)).pow_const (2 * p))).trans ?_
    refine liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono fun r hr => ?_).frequently
    have hstep := gff_hypercontractivity_dwCutoff_sub m hm (hr.trans (hφ_mono.id_le r)) lam b c p hp
    change ∫⁻ ω, ENNReal.ofReal ((D (φ r) ω) ^ (2 * p)) ∂gffMeasure m hm ≤ ENNReal.ofReal B_val
    rw [← ofReal_integral_eq_lintegral_ofReal hstep.1 (Eventually.of_forall fun _ => (even_two_mul p).pow_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hstep.2
  have hint : Integrable (fun ω => (Dlim ω) ^ (2 * p)) (gffMeasure m hm) := by
    refine ⟨(hDlim_meas.pow_const (2 * p)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [show ∫⁻ ω, ‖(Dlim ω) ^ (2 * p)‖ₑ ∂gffMeasure m hm = ∫⁻ ω, ENNReal.ofReal ((Dlim ω) ^ (2 * p)) ∂gffMeasure m hm from
      lintegral_congr fun _ => Real.enorm_eq_ofReal ((even_two_mul p).pow_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (even_two_mul p).pow_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hlint

/-- **Continuum Double-Well Nelson Theorem:** for every `m > 0`, `lam > 0`, `b, c : ℝ`, and `α ≥ 0`,
`exp (-α * dwAction m hm lam b c)` is integrable under `gffMeasure m hm`. -/
theorem integrable_exp_neg_dwAction (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * dwAction m hm lam b c ω)) (gffMeasure m hm) ∧
      ∫ ω, Real.exp (-α * dwAction m hm lam b c ω) ∂gffMeasure m hm ≤
        nelsonExpBound (dwLogConst m lam b c) (dwTailConst m lam b) α :=
  nelson_exp_integrable_abstract m hm (dwLogConst_pos hlam m b c) (one_le_dwTailConst m lam b)
    (measurable_dwAction m hm lam b c)
    (fun N => ⟨dwActionCutoff m N lam b c, dwActionCutoff_ge_log m hm N hlam b c,
      fun p hp => gff_hypercontractivity_dwAction_sub_cutoff m hm N lam b c p hp⟩) hα

/-- **Uniform UV-Cutoff Double-Well Nelson Theorem.** -/
theorem integrable_exp_neg_dwActionCutoff_uniform (m : ℝ) (hm : 0 < m) (M : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (b c : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * dwActionCutoff m M lam b c ω)) (gffMeasure m hm) ∧
      ∫ ω, Real.exp (-α * dwActionCutoff m M lam b c ω) ∂gffMeasure m hm ≤
        nelsonExpBound (dwLogConst m lam b c) (dwTailConst m lam b) α := by
  refine nelson_exp_integrable_abstract m hm (dwLogConst_pos hlam m b c) (one_le_dwTailConst m lam b)
    (measurable_dwActionCutoff m M lam b c) (fun N => ?_) hα
  by_cases hNM : N ≤ M
  · exact ⟨dwActionCutoff m N lam b c, dwActionCutoff_ge_log m hm N hlam b c,
      fun p hp => gff_hypercontractivity_dwCutoff_sub m hm hNM lam b c p hp⟩
  · refine ⟨dwActionCutoff m M lam b c, fun ω => ?_, fun p hp => ?_⟩
    · have hlog_mono : 1 + Real.log ((M : ℝ) + 1) ≤ 1 + Real.log ((N : ℝ) + 1) := by
        linarith [Real.log_le_log (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ N + 1) : (M : ℝ) + 1 ≤ (N : ℝ) + 1)]
      have hsq := pow_le_pow_left₀
        (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M] : (1 : ℝ) ≤ (M : ℝ) + 1)]) hlog_mono 2
      exact (by nlinarith [dwLogConst_pos hlam m b c] :
        -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤
        -(dwLogConst m lam b c * (1 + Real.log ((M : ℝ) + 1)) ^ 2)).trans (dwActionCutoff_ge_log m hm M hlam b c ω)
    · rw [show (fun ω => (dwActionCutoff m M lam b c ω - dwActionCutoff m M lam b c ω) ^ (2 * p)) = fun _ => 0 from
        funext fun _ => by rw [sub_self, zero_pow (by omega)], integral_zero]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have h1 := one_le_dwTailConst m lam b
      exact ⟨integrable_zero _ _ _, pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4) (by positivity)) p⟩

/-- **`L^p` convergence of double-well Boltzmann weights:**
`∫ |exp (-dwActionCutoff N) - exp (-dwAction)|^p → 0` as `N → ∞` for every `p ≥ 1`. -/
theorem tendsto_integral_abs_exp_neg_dwAction_sub_pow (m : ℝ) (hm : 0 < m) {lam : ℝ}
    (hlam : 0 < lam) (b c : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun N : ℕ =>
      ∫ ω, |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ^ p
        ∂gffMeasure m hm) atTop (nhds 0) := by
  set C_exp : ℝ := nelsonExpBound (dwLogConst m lam b c) (dwTailConst m lam b) (2 * (p : ℝ))
  have habs_exp : ∀ x y : ℝ, |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
    have hle : ∀ u v : ℝ, u ≤ v → Real.exp v - Real.exp u ≤ (v - u) * (Real.exp u + Real.exp v) := fun u v huv => by
      have h1 := Real.add_one_le_exp (u - v)
      rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
      nlinarith [Real.exp_pos u, Real.exp_pos v, mul_le_mul_of_nonneg_left (by linarith : 1 - Real.exp (u - v) ≤ v - u) (Real.exp_pos v).le]
    intro x y; rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), neg_sub, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact hle x y h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h), add_comm (Real.exp x)]
      exact hle y x h
  have hbound : ∀ N : ℕ,
      ∫ ω, |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ^ p ∂gffMeasure m hm ≤
        (2 ^ p * Real.sqrt (2 * C_exp)) *
          Real.sqrt (((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p) := fun N => by
    obtain ⟨hdiff_int, hdiff_bd⟩ := gff_hypercontractivity_dwAction_sub_cutoff m hm N lam b c p hp
    have hpt : ∀ ω, |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ^ p ≤
        |dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω| ^ p *
          (Real.exp (-dwActionCutoff m N lam b c ω) + Real.exp (-dwAction m hm lam b c ω)) ^ p := fun ω => by
      have h1 := habs_exp (-dwActionCutoff m N lam b c ω) (-dwAction m hm lam b c ω)
      rw [show -dwActionCutoff m N lam b c ω - -dwAction m hm lam b c ω =
        dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω by ring] at h1
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 p).trans_eq (mul_pow _ _ p)
    have hdiff_L2 : MemLp (fun ω => |dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω| ^ p) 2 (gffMeasure m hm) := by
      refine (memLp_two_iff_integrable_sq
        ((((measurable_dwAction m hm lam b c).sub (measurable_dwActionCutoff m N lam b c)).abs.pow_const p).aestronglyMeasurable)).mpr ?_
      refine hdiff_int.congr (Eventually.of_forall fun ω => ?_)
      dsimp only [Pi.sub_apply]; rw [← pow_mul, mul_comm p 2, pow_mul, pow_mul, sq_abs]
    have hexp_N := integrable_exp_neg_dwActionCutoff_uniform m hm N hlam b c (α := 2 * (p : ℝ)) (by positivity)
    have hexp_L := integrable_exp_neg_dwAction m hm hlam b c (α := 2 * (p : ℝ)) (by positivity)
    have hsum_sq : ∀ ω, ((Real.exp (-dwActionCutoff m N lam b c ω) +
        Real.exp (-dwAction m hm lam b c ω)) ^ p) ^ 2 ≤
        (2 ^ (2 * p) : ℝ) * (Real.exp (-(2 * (p : ℝ)) * dwActionCutoff m N lam b c ω) +
          Real.exp (-(2 * (p : ℝ)) * dwAction m hm lam b c ω)) := fun ω => by
      have hmax : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (u ^ (2 * p) + v ^ (2 * p)) := fun u v hu hv => by
        rcases le_total u v with h | h
        · exact ((pow_le_pow_left₀ (add_nonneg hu hv) (by linarith : u + v ≤ 2 * v) _).trans_eq (mul_pow _ _ _)).trans
            (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hu (2 * p)]) (by positivity))
        · exact ((pow_le_pow_left₀ (add_nonneg hu hv) (by linarith : u + v ≤ 2 * u) _).trans_eq (mul_pow _ _ _)).trans
            (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hv (2 * p)]) (by positivity))
      have he1 : ∀ x : ℝ, Real.exp (-x) ^ (2 * p) = Real.exp (-(2 * (p : ℝ)) * x) := fun x => by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hm_e := hmax (Real.exp (-dwActionCutoff m N lam b c ω)) (Real.exp (-dwAction m hm lam b c ω))
        (Real.exp_pos _).le (Real.exp_pos _).le
      rw [he1, he1] at hm_e; simpa [← pow_mul, mul_comm p 2] using hm_e
    have hsum_meas : Measurable (fun ω => (Real.exp (-dwActionCutoff m N lam b c ω) +
        Real.exp (-dwAction m hm lam b c ω)) ^ p) :=
      ((Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m N lam b c).neg).add
        (Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c).neg)).pow_const p
    have hsum_L2 : MemLp (fun ω => (Real.exp (-dwActionCutoff m N lam b c ω) +
        Real.exp (-dwAction m hm lam b c ω)) ^ p) 2 (gffMeasure m hm) :=
      (memLp_two_iff_integrable_sq hsum_meas.aestronglyMeasurable).mpr
        (((hexp_N.1.add hexp_L.1).const_mul ((2 : ℝ) ^ (2 * p))).mono' (hsum_meas.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsum_sq ω))
    have hcs : ∫ ω, |dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω| ^ p *
        (Real.exp (-dwActionCutoff m N lam b c ω) + Real.exp (-dwAction m hm lam b c ω)) ^ p ∂gffMeasure m hm ≤
        Real.sqrt (∫ ω, (dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω) ^ (2 * p) ∂gffMeasure m hm) *
        Real.sqrt (∫ ω, ((Real.exp (-dwActionCutoff m N lam b c ω) + Real.exp (-dwAction m hm lam b c ω)) ^ p) ^ 2 ∂gffMeasure m hm) := by
      have hinner := abs_real_inner_le_norm (hdiff_L2.toLp _) (hsum_L2.toLp _)
      rw [show inner ℝ (hdiff_L2.toLp _) (hsum_L2.toLp _) = ∫ ω, |dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω| ^ p *
            (Real.exp (-dwActionCutoff m N lam b c ω) + Real.exp (-dwAction m hm lam b c ω)) ^ p ∂gffMeasure m hm by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hdiff_L2.coeFn_toLp, hsum_L2.coeFn_toLp] with ω h1 h2; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm],
        show ‖hdiff_L2.toLp _‖ = Real.sqrt (∫ ω, (dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω) ^ (2 * p) ∂gffMeasure m hm) by
          rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
          filter_upwards [hdiff_L2.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, ← sq, ← pow_mul, mul_comm p 2, pow_mul, sq_abs, ← pow_mul],
        show ‖hsum_L2.toLp _‖ = Real.sqrt (∫ ω, ((Real.exp (-dwActionCutoff m N lam b c ω) + Real.exp (-dwAction m hm lam b c ω)) ^ p) ^ 2 ∂gffMeasure m hm) by
          rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
          filter_upwards [hsum_L2.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, sq]] at hinner
      exact (le_abs_self _).trans hinner
    have hsqrt_sum : Real.sqrt (∫ ω, ((Real.exp (-dwActionCutoff m N lam b c ω) +
        Real.exp (-dwAction m hm lam b c ω)) ^ p) ^ 2 ∂gffMeasure m hm) ≤ 2 ^ p * Real.sqrt (2 * C_exp) := by
      have h1 : ∫ ω, ((Real.exp (-dwActionCutoff m N lam b c ω) +
          Real.exp (-dwAction m hm lam b c ω)) ^ p) ^ 2 ∂gffMeasure m hm ≤ (2 : ℝ) ^ (2 * p) * (2 * C_exp) :=
        (integral_mono hsum_L2.integrable_sq ((hexp_N.1.add hexp_L.1).const_mul _) hsum_sq).trans (by
          rw [integral_const_mul]; dsimp only [Pi.add_apply]; rw [integral_add hexp_N.1 hexp_L.1]; gcongr; linarith [hexp_N.2, hexp_L.2])
      exact (Real.sqrt_le_sqrt h1).trans_eq (by
        rw [Real.sqrt_mul (by positivity), show (2 : ℝ) ^ (2 * p) = ((2 : ℝ) ^ p) ^ 2 by rw [mul_comm, pow_mul], Real.sqrt_sq (by positivity)])
    have hlhs_int : Integrable (fun ω => |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ^ p) (gffMeasure m hm) :=
      (hdiff_L2.integrable_mul hsum_L2).mono'
        ((((Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m N lam b c).neg).sub
          (Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c).neg)).abs.pow_const p).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]; exact hpt ω)
    calc ∫ ω, |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ^ p ∂gffMeasure m hm
        ≤ ∫ ω, |dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω| ^ p *
            (Real.exp (-dwActionCutoff m N lam b c ω) + Real.exp (-dwAction m hm lam b c ω)) ^ p ∂gffMeasure m hm :=
          integral_mono hlhs_int (hdiff_L2.integrable_mul hsum_L2) hpt
      _ ≤ Real.sqrt (∫ ω, (dwAction m hm lam b c ω - dwActionCutoff m N lam b c ω) ^ (2 * p) ∂gffMeasure m hm) *
            (2 ^ p * Real.sqrt (2 * C_exp)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg _))
      _ ≤ (2 ^ p * Real.sqrt (2 * C_exp)) *
            Real.sqrt (((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff_bd) (by positivity)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) p) hbound ?_
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hinner : Tendsto (fun N : ℕ => ((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p)
      atTop (nhds 0) := by
    simpa [mul_zero, zero_pow (by omega : p ≠ 0)] using
      ((hinv.const_mul (dwTailConst m lam b)).const_mul ((2 * (p : ℝ) - 1) ^ 4)).pow p
  simpa [Real.sqrt_zero, mul_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hinner).const_mul (2 ^ p * Real.sqrt (2 * C_exp))

end

end SymmetryPhysics.QFT2D.Phi42D
