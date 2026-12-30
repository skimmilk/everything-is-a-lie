/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellMeasure
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.InteractingOS
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessTile

/-!
# Osterwalder–Schrader Reflection Positivity for Continuum Double-Well `φ⁴₂`

Establishes exact Osterwalder–Schrader reflection positivity for the continuum 2D Euclidean
double-well measure `dwMeasure m hm lam hlam b c` for every `m > 0`, `lam > 0`, and `b, c : ℝ`:

1. **Half-Space Splitting (`wickQuadActionPosRep`, `wickQuadActionRep_ae_split`,
   `dwActionPosRep`, `dwAction_ae_split`):** splits `dwAction = V_+ + V_+ ∘ Θ` almost
   everywhere under `gffMeasure m hm` with `V_+ ∈ InPosTimeL2Closure m hm`.
2. **Exponential Weight Membership (`integrable_exp_neg_dwActionPosRep`,
   `exp_neg_dwActionPosRep_inPosTimeL2Closure`):** proves `exp (-V_+) ∈ InPosTimeL2Closure m hm`
   via `nelson_exp_integrable_abstract` and Lipschitz truncation.
3. **OS Bilinear Form & Cauchy–Schwarz (`dw_os_reflection_positivity_unnorm`, `dwOSBilinForm`,
   `dw_os_cauchy_schwarz_bdd`, `dw_lintegral_exp_os_cauchy_schwarz`):** exact OS reflection
   positivity and Cauchy–Schwarz for bounded positive-time observables and exponentials.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Half-Space Quadratic & Double-Well Actions and Reflection Splitting -/

/-- Canonical measurable representative of the positive-time quadratic Wick action
`∫_{[0,1/2]×[0,1]} :φ²(x): dx`. -/
def wickQuadActionPosRep (m : ℝ) (hm : 0 < m) : GFFSample → ℝ :=
  wickLimitRep m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)

theorem measurable_wickQuadActionPosRep (m : ℝ) (hm : 0 < m) : Measurable (wickQuadActionPosRep m hm) :=
  measurable_wickLimitRep m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)

theorem wickQuadActionPosRep_ae_eq (m : ℝ) (hm : 0 < m) :
    wickQuadActionPosRep m hm =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) : GFFSample → ℝ) :=
  wickLimitRep_ae_eq m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)

theorem memLp_wickQuadActionPosRep (m : ℝ) (hm : 0 < m) : MemLp (wickQuadActionPosRep m hm) 2 (gffMeasure m hm) :=
  (Lp.memLp _).ae_eq (wickQuadActionPosRep_ae_eq m hm).symm

theorem wickQuadActionPosRep_inPosTimeL2Closure (m : ℝ) (hm : 0 < m) :
    InPosTimeL2Closure m hm (wickQuadActionPosRep m hm) :=
  wickSmeared2_posTime_inPosTimeL2Closure m hm measurable_posHalfInd zero_le_one
    (fun x _ => abs_posHalfInd_le x)
    (fun x _ hx => by unfold posHalfInd; rw [Set.indicator_of_notMem]; intro h; linarith [h.1.2])
    (wickQuadActionPosRep_ae_eq m hm)

/-- Exact time-reflection splitting of the continuum quadratic Wick action `W₂ = W₂,+ + W₂,+ ∘ Θ`. -/
theorem wickQuadActionRep_ae_split (m : ℝ) (hm : 0 < m) :
    wickQuadActionRep m hm =ᵐ[gffMeasure m hm]
      fun ω => wickQuadActionPosRep m hm ω + wickQuadActionPosRep m hm (gffTimeReflect ω) := by
  have htr_meas : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hsplit_N : ∀ N ω, wickAction m N 2 ω =
      wickSmeared m N 2 posHalfInd ω + wickSmeared m N 2 posHalfInd (gffTimeReflect ω) := fun N ω => by
    rw [wickSmeared_timeReflect m N 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)]
    unfold wickAction wickSmeared
    have hcont : Continuous (fun x : ℝ × ℝ => wickPoly 2 (gffVar m N) (gffCutoff N ω x)) :=
      (continuous_wickPoly 2 _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
    have hint : ∀ (g : ℝ × ℝ → ℝ), Measurable g → (∀ x, |g x| ≤ 1) →
        IntegrableOn (fun x => wickPoly 2 (gffVar m N) (gffCutoff N ω x) * g x) unitSquare volume := fun g hg hbd =>
      (integrableOn_const (C := max C 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hcont.measurable.mul hg).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hbd x)).trans ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _)))
    rw [← integral_add (hint posHalfInd measurable_posHalfInd abs_posHalfInd_le)
      (hint (fun x => posHalfInd (timeReflect x)) (measurable_posHalfInd.comp htr_meas) (fun x => abs_posHalfInd_le _))]
    have hzero : volume {x : ℝ × ℝ | x.1 = (1 / 2 : ℝ)} = 0 := by
      rw [show {x : ℝ × ℝ | x.1 = (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare,
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero : ∀ᵐ x : ℝ × ℝ, x.1 ≠ (1 / 2 : ℝ))] with x hx hne
    rw [← mul_add, mul_one]; unfold posHalfInd timeReflect
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x ∈ posHalfSquare := ⟨⟨hx.1.1, hlt.le⟩, hx.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun h : (1 - x.1, x.2) ∈ posHalfSquare => by linarith [h.1.2])]; norm_num
    · have h2 : (1 - x.1, x.2) ∈ posHalfSquare := ⟨⟨by linarith [hx.1.2], by linarith⟩, hx.2⟩
      rw [Set.indicator_of_notMem (fun h : x ∈ posHalfSquare => by linarith [h.1.2]), Set.indicator_of_mem h2]; norm_num
  have hmem_pos := memLp_wickQuadActionPosRep m hm
  have hmem_tr : MemLp (fun ω => wickQuadActionPosRep m hm (gffTimeReflect ω)) 2 (gffMeasure m hm) :=
    hmem_pos.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)
  have hL2_pos : Tendsto (fun N => ∫ ω, (wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := by
    have heq : ∀ N, ∫ ω, (wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm =
        ‖wickSmearedLp m hm N 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) -
          wickSmearedLimit m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)‖ ^ 2 := fun N => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x))
          (wickSmearedLimit m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)),
        MemLp.coeFn_toLp (memLp_wickSmeared m hm N 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)),
        wickQuadActionPosRep_ae_eq m hm] with ω hsub ha hb
      rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [heq]
    simpa [sub_self] using (((tendsto_wickSmearedLp m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)).sub
      (tendsto_const_nhds (x := wickSmearedLimit m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)))).norm).pow 2
  have hmem_sum : MemLp (fun ω => wickQuadActionPosRep m hm ω + wickQuadActionPosRep m hm (gffTimeReflect ω)) 2 (gffMeasure m hm) :=
    hmem_pos.add hmem_tr
  have hL2_sum : Tendsto (fun N => wickActionLp m hm N 2) atTop
      (nhds (hmem_sum.toLp (fun ω => wickQuadActionPosRep m hm ω + wickQuadActionPosRep m hm (gffTimeReflect ω)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL2_pos (ε ^ 2 / 4) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩; rw [dist_eq_norm]
    have hsq : ‖wickActionLp m hm N 2 - hmem_sum.toLp _‖ ^ 2 ≤
        4 * ∫ ω, (wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm := by
      have heq : ‖wickActionLp m hm N 2 - hmem_sum.toLp _‖ ^ 2 =
          ∫ ω, (wickAction m N 2 ω - (wickQuadActionPosRep m hm ω + wickQuadActionPosRep m hm (gffTimeReflect ω))) ^ 2 ∂gffMeasure m hm := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickActionLp m hm N 2) (hmem_sum.toLp _),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N 2 (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)),
          hmem_sum.coeFn_toLp] with ω hsub ha hb
        rw [hsub, Pi.sub_apply]; dsimp only [wickActionLp, wickSmearedLp] at ha ⊢
        rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
        have hws1 : wickSmeared m N 2 (fun _ => 1) ω = wickAction m N 2 ω := by unfold wickAction wickSmeared; simp
        rw [hws1]
      rw [heq]
      have hws_m := memLp_wickSmeared m hm N 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)
      have hi1 : Integrable (fun ω => (wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) ^ 2) (gffMeasure m hm) :=
        (hws_m.sub hmem_pos).integrable_sq
      have hi2 : Integrable (fun ω => (wickSmeared m N 2 posHalfInd (gffTimeReflect ω) - wickQuadActionPosRep m hm (gffTimeReflect ω)) ^ 2) (gffMeasure m hm) :=
        ((hws_m.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)).sub hmem_tr).integrable_sq
      have hi0 : Integrable (fun ω => (wickAction m N 2 ω - (wickQuadActionPosRep m hm ω + wickQuadActionPosRep m hm (gffTimeReflect ω))) ^ 2) (gffMeasure m hm) :=
        ((memLp_wickSmeared m hm N 2 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).sub hmem_sum).integrable_sq
      have htr_eq := integral_gffTimeReflect m hm (fun ω => (wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) ^ 2)
      calc _ ≤ ∫ ω, 2 * ((wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) ^ 2 +
                (wickSmeared m N 2 posHalfInd (gffTimeReflect ω) - wickQuadActionPosRep m hm (gffTimeReflect ω)) ^ 2) ∂gffMeasure m hm :=
              integral_mono hi0 ((hi1.add hi2).const_mul 2) fun ω => by
                rw [hsplit_N N ω]
                nlinarith [sq_nonneg ((wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) -
                  (wickSmeared m N 2 posHalfInd (gffTimeReflect ω) - wickQuadActionPosRep m hm (gffTimeReflect ω)))]
        _ = 4 * ∫ ω, (wickSmeared m N 2 posHalfInd ω - wickQuadActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm := by
              rw [integral_const_mul, integral_add hi1 hi2, htr_eq]; ring
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
    nlinarith [norm_nonneg (wickActionLp m hm N 2 - hmem_sum.toLp _)]
  have hEq := tendsto_nhds_unique (tendsto_wickActionLp m hm (by omega : 1 ≤ 2)) hL2_sum
  have hEq_ae : (wickSmearedLimit m hm (by omega : 1 ≤ 2) (f := fun _ => 1) measurable_const zero_le_one
      (fun _ _ => by simp) : GFFSample → ℝ) =ᵐ[gffMeasure m hm]
      (hmem_sum.toLp (fun ω => wickQuadActionPosRep m hm ω + wickQuadActionPosRep m hm (gffTimeReflect ω)) : GFFSample → ℝ) := by
    change (wickActionLimit m hm (by omega : 1 ≤ 2) : GFFSample → ℝ) =ᵐ[gffMeasure m hm] _
    rw [hEq]
  exact (wickQuadActionRep_ae_eq m hm).trans (hEq_ae.trans hmem_sum.coeFn_toLp)

/-- Positive-time half-space double-well action `V_+ = lam * :φ⁴:_{pos} - b * :φ²:_{pos} + c / 2`. -/
def dwActionPosRep (m : ℝ) (hm : 0 < m) (lam b c : ℝ) (ω : GFFSample) : ℝ :=
  lam * wickActionPosRep m hm ω - b * wickQuadActionPosRep m hm ω + c / 2

theorem measurable_dwActionPosRep (m : ℝ) (hm : 0 < m) (lam b c : ℝ) :
    Measurable (dwActionPosRep m hm lam b c) :=
  (((measurable_wickActionPosRep m hm).const_mul lam).sub
    ((measurable_wickQuadActionPosRep m hm).const_mul b)).add measurable_const

theorem dwAction_ae_split (m : ℝ) (hm : 0 < m) (lam b c : ℝ) :
    dwAction m hm lam b c =ᵐ[gffMeasure m hm]
      fun ω => dwActionPosRep m hm lam b c ω + dwActionPosRep m hm lam b c (gffTimeReflect ω) := by
  filter_upwards [wickActionLimitRep_ae_split m hm, wickQuadActionRep_ae_split m hm] with ω h4 h2
  dsimp only [dwAction, dwActionPosRep]; rw [h4, h2]; ring

theorem dwActionPosRep_inPosTimeL2Closure (m : ℝ) (hm : 0 < m) (lam b c : ℝ) :
    InPosTimeL2Closure m hm (dwActionPosRep m hm lam b c) := by
  have h1 := inPosTimeL2Closure_smul m hm lam (wickActionPosRep_inPosTimeL2Closure m hm)
  have h2 := inPosTimeL2Closure_smul m hm (-b) (wickQuadActionPosRep_inPosTimeL2Closure m hm)
  have h3 := inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm (c / 2))
  exact inPosTimeL2Closure_of_ae_eq m hm
    (Eventually.of_forall fun ω => by dsimp only [dwActionPosRep]; ring)
    (inPosTimeL2Closure_add m hm (inPosTimeL2Closure_add m hm h1 h2) h3)

/-! ### 2. Exponential Integrability and `InPosTimeL2Closure` of `exp (-dwActionPosRep)` -/

/-- Uniform Nelson exponential integrability of `exp (-α * dwActionPosRep)` for all `α ≥ 0`. -/
theorem integrable_exp_neg_dwActionPosRep (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * dwActionPosRep m hm lam b c ω)) (gffMeasure m hm) := by
  let Vpos : ℕ → GFFSample → ℝ := fun N ω =>
    lam * wickSmeared m N 4 posHalfInd ω - b * wickSmeared m N 2 posHalfInd ω + c / 2
  have hVpos_meas : ∀ N, Measurable (Vpos N) := fun N => by
    have hm_w : ∀ d : ℕ, Measurable (wickSmeared m N d posHalfInd) := fun d => by
      obtain ⟨I, coeffs, _, he⟩ := isModePoly_wickSmeared m N d measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
      rw [show wickSmeared m N d posHalfInd = fun ω => ∑ α ∈ I, coeffs α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
      exact Finset.measurable_sum I fun β _ =>
        measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
    exact (((hm_w 4).const_mul lam).sub ((hm_w 2).const_mul b)).add measurable_const
  have hlog : ∀ (N : ℕ) (ω : GFFSample), -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤ Vpos N ω := fun N ω => by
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
          (lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x)) * posHalfInd x + c / 2 := fun x _ => by
      have hbase := wickPoly_four_two_ge hlam b v (gffCutoff N ω x)
      have hp0 := posHalfInd_nonneg x
      have hp1 := posHalfInd_le_one x
      have h1 : 6 * lam * v ^ 2 ≤ 6 * lam * (K ^ 2 * (1 + Real.log ((N : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hv2_le (by positivity)
      have h2 : 2 * |b| * v ≤ 2 * |b| * (K ^ 2 * (1 + Real.log ((N : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hv_le_sq (by positivity)
      have hneg_ge : -(6 * lam * v ^ 2 + 2 * |b| * v + b ^ 2 / (4 * lam)) ≤
          (lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x)) * posHalfInd x := by
        have hB_nn : 0 ≤ 6 * lam * v ^ 2 + 2 * |b| * v + b ^ 2 / (4 * lam) := by positivity
        have hlo : -(6 * lam * v ^ 2 + 2 * |b| * v + b ^ 2 / (4 * lam)) ≤
            lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x) := by
          nlinarith [le_abs_self b, abs_nonneg b]
        have hm1 := mul_le_mul_of_nonneg_right hlo hp0
        nlinarith
      have h3 : b ^ 2 / (4 * lam) + |c| + 1 ≤ (b ^ 2 / (4 * lam) + |c| + 1) * (1 + Real.log ((N : ℝ) + 1)) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hLsq
      have h4 : -|c| ≤ c / 2 := by linarith [neg_abs_le c, abs_nonneg c]
      unfold dwLogConst
      have hKeq : (m ^ 2)⁻¹ + 2 / Real.pi ^ 2 + 1 = K := rfl
      rw [hKeq]; linarith
    have hcont : ∀ d : ℕ, Continuous fun x : ℝ × ℝ => wickPoly d v (gffCutoff N ω x) := fun d =>
      (continuous_wickPoly d v).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
    have hi : ∀ d : ℕ, IntegrableOn (fun x => wickPoly d v (gffCutoff N ω x) * posHalfInd x) unitSquare volume := fun d => by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn (hcont d).continuousOn
      exact (integrableOn_const (C := max C 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((hcont d).measurable.mul measurable_posHalfInd).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_posHalfInd_le x)).trans
            ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _)))
    have hi42 : IntegrableOn (fun x => (lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x)) * posHalfInd x)
        unitSquare volume := by
      have hsub := ((hi 4).const_mul lam).sub ((hi 2).const_mul b)
      exact hsub.congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
    have hrew : Vpos N ω = ∫ x in unitSquare, ((lam * wickPoly 4 v (gffCutoff N ω x) -
        b * wickPoly 2 v (gffCutoff N ω x)) * posHalfInd x + c / 2) := by
      rw [integral_add hi42 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)),
        show (fun x => (lam * wickPoly 4 v (gffCutoff N ω x) - b * wickPoly 2 v (gffCutoff N ω x)) * posHalfInd x) =
          fun x => lam * (wickPoly 4 v (gffCutoff N ω x) * posHalfInd x) - b * (wickPoly 2 v (gffCutoff N ω x) * posHalfInd x) from
          funext fun _ => by ring,
        integral_sub ((hi 4).const_mul lam) ((hi 2).const_mul b), integral_const_mul, integral_const_mul,
        setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
      rfl
    rw [hrew]
    calc -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2)
        = ∫ _x in unitSquare, -(dwLogConst m lam b c * (1 + Real.log ((N : ℝ) + 1)) ^ 2) := by simp [Measure.real_def]
      _ ≤ ∫ x in unitSquare, ((lam * wickPoly 4 v (gffCutoff N ω x) -
            b * wickPoly 2 v (gffCutoff N ω x)) * posHalfInd x + c / 2) :=
          setIntegral_mono_on (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            (hi42.add (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)))
            measurableSet_unitSquare hpt
  have hhc : ∀ (N p : ℕ), 1 ≤ p →
      Integrable (fun ω => (dwActionPosRep m hm lam b c ω - Vpos N ω) ^ (2 * p)) (gffMeasure m hm) ∧
      ∫ ω, (dwActionPosRep m hm lam b c ω - Vpos N ω) ^ (2 * p) ∂gffMeasure m hm ≤
        ((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p := fun N p hp => by
    have hsub_M : ∀ M, N ≤ M →
        Integrable (fun ω => (Vpos M ω - Vpos N ω) ^ (2 * p)) (gffMeasure m hm) ∧
        ∫ ω, (Vpos M ω - Vpos N ω) ^ (2 * p) ∂gffMeasure m hm ≤
          ((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p := fun M hNM => by
      let D : GFFSample → ℝ := fun ω => Vpos M ω - Vpos N ω
      have hdiff_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp D q (gffMeasure m hm) := fun q hq =>
        ((((memLp_wickSmeared m hm M 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) q hq).const_mul lam).sub
          ((memLp_wickSmeared m hm M 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) q hq).const_mul b)).add (memLp_const (c / 2))).sub
        ((((memLp_wickSmeared m hm N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) q hq).const_mul lam).sub
          ((memLp_wickSmeared m hm N 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) q hq).const_mul b)).add (memLp_const (c / 2)))
      refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hdiff_mem (2 * p) 1 (by simp)), ?_⟩
      have hpoly4 := isModePoly_wickSmeared_sub m hNM 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
      have hpoly2 : IsModePoly (box2D M) 4 (fun ω => wickSmeared m M 2 posHalfInd ω - wickSmeared m N 2 posHalfInd ω) := by
        obtain ⟨I, coeffs, hd, he⟩ := isModePoly_wickSmeared_sub m hNM 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
        exact ⟨I, coeffs, fun α hα => (hd α hα).trans (by omega), he⟩
      have hpolyD : IsModePoly (box2D M) 4 D := by
        have hcomb := isModePoly_linear_comb lam (-b) hpoly4 hpoly2
        exact ⟨hcomb.choose, hcomb.choose_spec.choose, hcomb.choose_spec.choose_spec.1, fun ω => by
          rw [← hcomb.choose_spec.choose_spec.2 ω]; dsimp only [D, Vpos]; ring⟩
      have hhc' := gff_hypercontractivity_modePoly m hm (box2D M) 4 p hp hpolyD
      have hL2_4 := integral_wickSmeared_sub_sq_le m hm hNM (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
      have hL2_2 := integral_wickSmeared_sub_sq_le m hm hNM (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
      have hm4 : MemLp (fun ω => wickSmeared m M 4 posHalfInd ω - wickSmeared m N 4 posHalfInd ω) 2 (gffMeasure m hm) :=
        (memLp_wickSmeared m hm M 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)).sub
          (memLp_wickSmeared m hm N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp))
      have hm2 : MemLp (fun ω => wickSmeared m M 2 posHalfInd ω - wickSmeared m N 2 posHalfInd ω) 2 (gffMeasure m hm) :=
        (memLp_wickSmeared m hm M 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)).sub
          (memLp_wickSmeared m hm N 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp))
      have hL2 : ∫ ω, (D ω) ^ 2 ∂gffMeasure m hm ≤ dwTailConst m lam b * ((N : ℝ) + 1)⁻¹ := by
        have hptD : ∀ ω, (D ω) ^ 2 ≤ 2 * lam ^ 2 * (wickSmeared m M 4 posHalfInd ω - wickSmeared m N 4 posHalfInd ω) ^ 2 +
            2 * b ^ 2 * (wickSmeared m M 2 posHalfInd ω - wickSmeared m N 2 posHalfInd ω) ^ 2 := fun ω => by
          have : D ω = lam * (wickSmeared m M 4 posHalfInd ω - wickSmeared m N 4 posHalfInd ω) -
              b * (wickSmeared m M 2 posHalfInd ω - wickSmeared m N 2 posHalfInd ω) := by dsimp [D, Vpos]; ring
          rw [this]; nlinarith [sq_nonneg (lam * (wickSmeared m M 4 posHalfInd ω - wickSmeared m N 4 posHalfInd ω) +
            b * (wickSmeared m M 2 posHalfInd ω - wickSmeared m N 2 posHalfInd ω))]
        have hmono := integral_mono (hdiff_mem 2 (by simp)).integrable_sq
          ((hm4.integrable_sq.const_mul (2 * lam ^ 2)).add (hm2.integrable_sq.const_mul (2 * b ^ 2))) hptD
        dsimp only [Pi.add_apply] at hmono
        rw [integral_add (hm4.integrable_sq.const_mul _) (hm2.integrable_sq.const_mul _),
          integral_const_mul, integral_const_mul] at hmono
        have hsub_le : 2 * lam ^ 2 * (wickConvConst m 4 * ((N : ℝ) + 1)⁻¹) +
            2 * b ^ 2 * (wickConvConst m 2 * ((N : ℝ) + 1)⁻¹) ≤ dwTailConst m lam b * ((N : ℝ) + 1)⁻¹ := by
          have : 2 * (lam ^ 2 * wickConvConst m 4 + b ^ 2 * wickConvConst m 2) ≤ dwTailConst m lam b := le_max_left _ _
          have hinv_nn : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
          nlinarith
        have hpos_sq_le : ∫ x in unitSquare, (posHalfInd x) ^ 2 ≤ 1 := by
          have hint_p : IntegrableOn (fun x => (posHalfInd x) ^ 2) unitSquare volume :=
            (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
              (measurable_posHalfInd.pow_const 2).aestronglyMeasurable
              ((ae_restrict_mem measurableSet_unitSquare).mono fun x _ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                nlinarith [posHalfInd_nonneg x, posHalfInd_le_one x])
          exact (setIntegral_mono_on hint_p (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            measurableSet_unitSquare fun x _ => by nlinarith [posHalfInd_nonneg x, posHalfInd_le_one x]).trans_eq
            (by simp [Measure.real_def])
        have hL4' : ∫ ω, (wickSmeared m M 4 posHalfInd ω - wickSmeared m N 4 posHalfInd ω) ^ 2 ∂gffMeasure m hm ≤
            wickConvConst m 4 * ((N : ℝ) + 1)⁻¹ :=
          hL2_4.trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (wickConvConst_nonneg m hm 4) hpos_sq_le) (by positivity))
        have hL2' : ∫ ω, (wickSmeared m M 2 posHalfInd ω - wickSmeared m N 2 posHalfInd ω) ^ 2 ∂gffMeasure m hm ≤
            wickConvConst m 2 * ((N : ℝ) + 1)⁻¹ :=
          hL2_2.trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (wickConvConst_nonneg m hm 2) hpos_sq_le) (by positivity))
        exact hmono.trans (by nlinarith [sq_nonneg lam, sq_nonneg b])
      exact hhc'.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL2 (by positivity)) p)
    -- Pass `M → ∞` along a.e.-convergent subsequence via Fatou's lemma
    have ht4 := tendsto_wickSmearedLp m hm (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
    have ht2 := tendsto_wickSmearedLp m hm (by omega : 1 ≤ 2) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
    obtain ⟨ns, hns_m, h4_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ht4).exists_seq_tendsto_ae
    obtain ⟨ns', hns'_m, h2_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (ht2.comp hns_m.tendsto_atTop)).exists_seq_tendsto_ae
    let seq : ℕ → ℕ := fun j => ns (ns' j)
    have hseq_mono : StrictMono seq := hns_m.comp hns'_m
    have hV_ae : ∀ᵐ ω ∂gffMeasure m hm, Tendsto (fun j => Vpos (seq j) ω) atTop (nhds (dwActionPosRep m hm lam b c ω)) := by
      have hc4 : ∀ᵐ ω ∂gffMeasure m hm, ∀ j, (wickSmearedLp m hm (seq j) 4 measurable_posHalfInd zero_le_one
          (fun x _ => abs_posHalfInd_le x) : GFFSample → ℝ) ω = wickSmeared m (seq j) 4 posHalfInd ω :=
        ae_all_iff.mpr fun j => (memLp_wickSmeared m hm (seq j) 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)).coeFn_toLp
      have hc2 : ∀ᵐ ω ∂gffMeasure m hm, ∀ j, (wickSmearedLp m hm (seq j) 2 measurable_posHalfInd zero_le_one
          (fun x _ => abs_posHalfInd_le x) : GFFSample → ℝ) ω = wickSmeared m (seq j) 2 posHalfInd ω :=
        ae_all_iff.mpr fun j => (memLp_wickSmeared m hm (seq j) 2 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)).coeFn_toLp
      filter_upwards [h4_ae, h2_ae, hc4, hc2, wickActionPosRep_ae_eq m hm, wickQuadActionPosRep_ae_eq m hm] with ω h4 h2 c4 c2 r4 r2
      have l4 : Tendsto (fun j => wickSmeared m (seq j) 4 posHalfInd ω) atTop (nhds (wickActionPosRep m hm ω)) := by
        rw [r4]; exact (h4.comp hns'_m.tendsto_atTop).congr fun j => c4 j
      have l2 : Tendsto (fun j => wickSmeared m (seq j) 2 posHalfInd ω) atTop (nhds (wickQuadActionPosRep m hm ω)) := by
        rw [r2]; exact h2.congr fun j => c2 j
      exact ((l4.const_mul lam).sub (l2.const_mul b)).add tendsto_const_nhds
    let bound : ℝ := ((2 * (p : ℝ) - 1) ^ 4 * (dwTailConst m lam b * ((N : ℝ) + 1)⁻¹)) ^ p
    have hbd_nn : 0 ≤ bound := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      exact pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4)
        (mul_nonneg (by linarith [one_le_dwTailConst m lam b]) (by positivity))) p
    have hfatou : ∫⁻ ω, ENNReal.ofReal ((dwActionPosRep m hm lam b c ω - Vpos N ω) ^ (2 * p)) ∂gffMeasure m hm ≤ ENNReal.ofReal bound := by
      have hae_liminf : ∀ᵐ ω ∂gffMeasure m hm, ENNReal.ofReal ((dwActionPosRep m hm lam b c ω - Vpos N ω) ^ (2 * p)) =
          liminf (fun j => ENNReal.ofReal ((Vpos (seq j) ω - Vpos N ω) ^ (2 * p))) atTop :=
        hV_ae.mono fun ω hω =>
          (((ENNReal.continuous_ofReal.tendsto _).comp ((hω.sub tendsto_const_nhds).pow (2 * p))).liminf_eq).symm
      rw [lintegral_congr_ae hae_liminf]
      refine (lintegral_liminf_le fun j => ENNReal.measurable_ofReal.comp (((hVpos_meas (seq j)).sub (hVpos_meas N)).pow_const (2 * p))).trans ?_
      refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
      obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hc
      let j := max j₀ N
      have hseq_ge : N ≤ seq j := (le_max_right j₀ N).trans (hseq_mono.id_le j)
      have hsub := hsub_M (seq j) hseq_ge
      have heven : ∀ x : ℝ, 0 ≤ x ^ (2 * p) := fun x => by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) p
      have hlint : ∫⁻ ω, ENNReal.ofReal ((Vpos (seq j) ω - Vpos N ω) ^ (2 * p)) ∂gffMeasure m hm ≤ ENNReal.ofReal bound := by
        rw [← ofReal_integral_eq_lintegral_ofReal hsub.1 (Eventually.of_forall fun _ => heven _)]
        exact ENNReal.ofReal_le_ofReal hsub.2
      exact (hj₀ j (le_max_left j₀ N)).trans hlint
    have heven : ∀ x : ℝ, 0 ≤ x ^ (2 * p) := fun x => by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) p
    have hint_lim : Integrable (fun ω => (dwActionPosRep m hm lam b c ω - Vpos N ω) ^ (2 * p)) (gffMeasure m hm) := by
      refine ⟨(((measurable_dwActionPosRep m hm lam b c).sub (hVpos_meas N)).pow_const (2 * p)).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq : (∫⁻ ω, ‖(dwActionPosRep m hm lam b c ω - Vpos N ω) ^ (2 * p)‖ₑ ∂gffMeasure m hm) =
          ∫⁻ ω, ENNReal.ofReal ((dwActionPosRep m hm lam b c ω - Vpos N ω) ^ (2 * p)) ∂gffMeasure m hm :=
        lintegral_congr fun ω => by rw [Real.enorm_eq_ofReal (heven _)]
      rw [heq]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint_lim, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lim (Eventually.of_forall fun _ => heven _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hbd_nn).mp hfatou
  exact (nelson_exp_integrable_abstract m hm (dwLogConst_pos hlam m b c) (one_le_dwTailConst m lam b)
    (measurable_dwActionPosRep m hm lam b c) (fun N => ⟨Vpos N, hlog N, fun p hp => hhc N p hp⟩) hα).1

/-- For every `m > 0`, `lam > 0`, and `b, c : ℝ`, `exp (-dwActionPosRep) ∈ InPosTimeL2Closure`. -/
theorem exp_neg_dwActionPosRep_inPosTimeL2Closure (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) :
    InPosTimeL2Closure m hm (fun ω => Real.exp (-dwActionPosRep m hm lam b c ω)) := by
  have hmem_exp : MemLp (fun ω => Real.exp (-dwActionPosRep m hm lam b c ω)) 2 (gffMeasure m hm) := by
    have hm_exp : AEStronglyMeasurable (fun ω => Real.exp (-dwActionPosRep m hm lam b c ω)) (gffMeasure m hm) :=
      (Real.continuous_exp.measurable.comp (measurable_dwActionPosRep m hm lam b c).neg).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm_exp]
    refine (integrable_exp_neg_dwActionPosRep m hm hlam b c (α := 2) (by norm_num)).congr (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have htrunc_in : ∀ R : ℕ, InPosTimeL2Closure m hm (fun ω => Real.exp (-max (dwActionPosRep m hm lam b c ω) (-(R : ℝ)))) := fun R => by
    refine inPosTimeL2Closure_comp_lipschitz_bdd m hm (dwActionPosRep_inPosTimeL2Closure m hm lam b c)
      (ψ := fun t => Real.exp (-max t (-(R : ℝ)))) (L := Real.exp (R : ℝ))
      (M := Real.exp (R : ℝ)) (Real.exp_pos _).le (fun x y => ?_) (fun x => ?_)
    · have hexp_lip : ∀ a b' : ℝ, a ≤ (R : ℝ) → b' ≤ (R : ℝ) →
          |Real.exp a - Real.exp b'| ≤ Real.exp (R : ℝ) * |a - b'| := by
        have hone : ∀ u v : ℝ, u ≤ v → v ≤ (R : ℝ) → Real.exp v - Real.exp u ≤ Real.exp (R : ℝ) * (v - u) := fun u v huv hv => by
          rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
          exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)]) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by linarith))
        intro a b' ha hb; rcases le_total a b' with hab | hba
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]; exact hone a b' hab hb
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]; exact hone b' a hba ha
      refine (hexp_lip _ _ (by linarith [le_max_right x (-(R : ℝ))]) (by linarith [le_max_right y (-(R : ℝ))])).trans ?_
      rw [show -max x (-(R : ℝ)) - (-max y (-(R : ℝ))) = -(max x (-(R : ℝ)) - max y (-(R : ℝ))) by ring, abs_neg]
      have hmax_le : ∀ u v : ℝ, max u (-(R : ℝ)) - max v (-(R : ℝ)) ≤ |u - v| := fun u v =>
        sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left v (-(R : ℝ)), le_abs_self (u - v)])
          (by linarith [le_max_right v (-(R : ℝ)), abs_nonneg (u - v)]))
      have hmax_lip : |max x (-(R : ℝ)) - max y (-(R : ℝ))| ≤ |x - y| :=
        abs_le.mpr ⟨by linarith [hmax_le y x, abs_sub_comm y x], hmax_le x y⟩
      exact mul_le_mul_of_nonneg_left hmax_lip (Real.exp_pos _).le
    · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [le_max_right x (-(R : ℝ))])
  refine inPosTimeL2Closure_of_approx m hm hmem_exp fun ε hε => ?_
  have hdom : Tendsto (fun R : ℕ => ∫ ω, (Real.exp (-dwActionPosRep m hm lam b c ω) -
      Real.exp (-max (dwActionPosRep m hm lam b c ω) (-(R : ℝ)))) ^ 2 ∂gffMeasure m hm) atTop (nhds 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun ω => (Real.exp (-dwActionPosRep m hm lam b c ω)) ^ 2)
      (fun R => ((hmem_exp.aestronglyMeasurable.sub (htrunc_in R).1.aestronglyMeasurable).pow 2))
      hmem_exp.integrable_sq (fun R => Eventually.of_forall fun ω => by
        dsimp only [Pi.pow_apply, Pi.sub_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle : Real.exp (-max (dwActionPosRep m hm lam b c ω) (-(R : ℝ))) ≤ Real.exp (-dwActionPosRep m hm lam b c ω) :=
          Real.exp_le_exp.mpr (by linarith [le_max_left (dwActionPosRep m hm lam b c ω) (-(R : ℝ))])
        nlinarith [Real.exp_pos (-dwActionPosRep m hm lam b c ω), Real.exp_pos (-max (dwActionPosRep m hm lam b c ω) (-(R : ℝ)))])
      (Eventually.of_forall fun ω => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt (-dwActionPosRep m hm lam b c ω)
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have hRle : -(R : ℝ) ≤ dwActionPosRep m hm lam b c ω := by
          have : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          linarith
        dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [max_eq_left hRle, sub_self, zero_pow (by norm_num)])
    simpa using hlim
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hdom (ε ^ 2) (sq_pos_of_pos hε)
  have hlt := hR R le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
  exact ⟨_, htrunc_in R, hlt⟩

/-! ### 3. Interacting Double-Well OS Reflection Positivity & Cauchy–Schwarz -/

/-- **Unnormalized Continuum Double-Well OS Reflection Positivity:**
for every `m > 0`, `lam > 0`, `b, c : ℝ`, and every bounded `F ∈ InPosTimeL2Closure m hm`,
`0 ≤ ∫ ω, F (Θ ω) * F ω * exp (-dwAction ω) ∂gffMeasure m hm`. -/
theorem dw_os_reflection_positivity_unnorm (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) {F : GFFSample → ℝ} (hF : InPosTimeL2Closure m hm F) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    0 ≤ ∫ ω, F (gffTimeReflect ω) * F ω * Real.exp (-dwAction m hm lam b c ω) ∂gffMeasure m hm := by
  have hcomm := inPosTimeL2Closure_mul_bdd m hm (exp_neg_dwActionPosRep_inPosTimeL2Closure m hm hlam b c) hF hB
  have hFE_in : InPosTimeL2Closure m hm (fun ω => F ω * Real.exp (-dwActionPosRep m hm lam b c ω)) :=
    inPosTimeL2Closure_of_ae_eq m hm (Eventually.of_forall fun _ => mul_comm _ _) hcomm
  refine (free_gff_os_reflection_positivity m hm hFE_in).trans_eq (integral_congr_ae ?_)
  filter_upwards [dwAction_ae_split m hm lam b c] with ω hω
  rw [hω, neg_add, Real.exp_add]; ring

/-- Normalized double-well OS bilinear form on bounded positive-time observables `PosTimeObs m hm`. -/
def dwOSBilinForm (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    OSBilinearForm (PosTimeObs m hm) where
  toFun F G := ∫ ω, F.1 (gffTimeReflect ω) * G.1 ω ∂dwMeasure m hm lam hlam b c
  symm F G := by
    have htr := (measurePreserving_gffTimeReflect_dw m hm hlam b c).integral_comp'
      (f := gffTimeReflectEquiv) (fun ω => F.1 (gffTimeReflect ω) * G.1 ω)
    rw [← htr]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      change F.1 (gffTimeReflect (gffTimeReflect ω)) * G.1 (gffTimeReflect ω) = G.1 (gffTimeReflect ω) * F.1 ω
      rw [gffTimeReflect_involutive, mul_comm])
  add_left F₁ F₂ G := by
    obtain ⟨B₁, hB₁⟩ := F₁.2.2; obtain ⟨B₂, hB₂⟩ := F₂.2.2; obtain ⟨BG, hBG⟩ := G.2.2
    have hB1nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
    have hB2nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
    have hBGnn : 0 ≤ BG := (abs_nonneg _).trans (hBG 0)
    have hint : ∀ (A : PosTimeObs m hm) (BA : ℝ), 0 ≤ BA → (∀ ω, |A.1 ω| ≤ BA) →
        Integrable (fun ω => A.1 (gffTimeReflect ω) * G.1 ω) (dwMeasure m hm lam hlam b c) := fun A BA hBA hAb => by
      have hAm : AEStronglyMeasurable (fun ω => A.1 (gffTimeReflect ω)) (dwMeasure m hm lam hlam b c) :=
        (A.2.1.1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)).mono_ac
          (by unfold dwMeasure; exact (withDensity_absolutelyContinuous _ _).smul_left _)
      have hGm : AEStronglyMeasurable G.1 (dwMeasure m hm lam hlam b c) :=
        G.2.1.1.aestronglyMeasurable.mono_ac
          (by unfold dwMeasure; exact (withDensity_absolutelyContinuous _ _).smul_left _)
      exact (integrable_const (BA * BG)).mono' (hAm.mul hGm) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hAb _) (hBG _) (abs_nonneg _) hBA)
    have hrew : (fun ω => (F₁ + F₂).1 (gffTimeReflect ω) * G.1 ω) =
        fun ω => F₁.1 (gffTimeReflect ω) * G.1 ω + F₂.1 (gffTimeReflect ω) * G.1 ω :=
      funext fun _ => by change (F₁.1 _ + F₂.1 _) * G.1 _ = _; ring
    rw [hrew, integral_add (hint F₁ B₁ hB1nn hB₁) (hint F₂ B₂ hB2nn hB₂)]
  smul_left a F G := by
    have hrew : (fun ω => (a • F).1 (gffTimeReflect ω) * G.1 ω) =
        fun ω => a * (F.1 (gffTimeReflect ω) * G.1 ω) :=
      funext fun _ => by change (a * F.1 _) * G.1 _ = _; ring
    rw [hrew, integral_const_mul]
  pos_semidef F := by
    obtain ⟨B, hB⟩ := F.2.2
    rw [integral_dwMeasure_eq]
    refine mul_nonneg (inv_nonneg.mpr (dwPartition_pos m hm hlam b c).le) ?_
    simpa only [mul_comm (Real.exp _)] using dw_os_reflection_positivity_unnorm m hm hlam b c F.2.1 hB

/-- **Bounded OS Cauchy–Schwarz for `dwMeasure`:** for any bounded `F, G ∈ InPosTimeL2Closure m hm`,
`(∫ F(Θ ω) * G ω dμ)² ≤ (∫ F(Θ ω) * F ω dμ) * (∫ G(Θ ω) * G ω dμ)`. -/
theorem dw_os_cauchy_schwarz_bdd (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {F G : GFFSample → ℝ} (hF : InPosTimeL2Closure m hm F) (hG : InPosTimeL2Closure m hm G)
    {BF BG : ℝ} (hBF : ∀ ω, |F ω| ≤ BF) (hBG : ∀ ω, |G ω| ≤ BG) :
    (∫ ω, F (gffTimeReflect ω) * G ω ∂dwMeasure m hm lam hlam b c) ^ 2 ≤
      (∫ ω, F (gffTimeReflect ω) * F ω ∂dwMeasure m hm lam hlam b c) *
      (∫ ω, G (gffTimeReflect ω) * G ω ∂dwMeasure m hm lam hlam b c) := by
  let B := (dwOSBilinForm m hm hlam b c).toMathlibBilinForm
  exact bilinForm_cauchy_schwarz B (dwOSBilinForm m hm hlam b c).toMathlibBilinForm_isSymm
    (dwOSBilinForm m hm hlam b c).toMathlibBilinForm_pos ⟨F, hF, ⟨BF, hBF⟩⟩ ⟨G, hG, ⟨BG, hBG⟩⟩

/-- **OS Cauchy–Schwarz for Exponentials in `ℝ≥0∞` under `dwMeasure`:**
for any measurable `X ∈ InPosTimeL2Closure m hm`,
`(∫⁻ exp X ∂dwMeasure)² ≤ ∫⁻ exp (X ∘ Θ + X) ∂dwMeasure`. -/
theorem dw_lintegral_exp_os_cauchy_schwarz (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) {X : GFFSample → ℝ} (hX_meas : Measurable X) (hX_pos : InPosTimeL2Closure m hm X) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂dwMeasure m hm lam hlam b c) ^ 2 ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X (gffTimeReflect ω) + X ω)) ∂dwMeasure m hm lam hlam b c := by
  let μ := dwMeasure m hm lam hlam b c
  let F : ℕ → GFFSample → ℝ := fun R ω => Real.exp (min (X ω) (R : ℝ))
  have hF_step : ∀ R : ℕ, (∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) ^ 2 ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X (gffTimeReflect ω) + X ω)) ∂μ := fun R => by
    have hlip : ∀ a b' : ℝ, |Real.exp (min a (R : ℝ)) - Real.exp (min b' (R : ℝ))| ≤ Real.exp (R : ℝ) * |a - b'| := by
      have hone : ∀ u v : ℝ, u ≤ v → v ≤ (R : ℝ) → Real.exp v - Real.exp u ≤ Real.exp (R : ℝ) * (v - u) := fun u v huv hv => by
        rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
        exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)]) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by linarith))
      have hexp : ∀ u v : ℝ, u ≤ (R : ℝ) → v ≤ (R : ℝ) → |Real.exp u - Real.exp v| ≤ Real.exp (R : ℝ) * |u - v| := fun u v hu hv => by
        rcases le_total u v with huv | hvu
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)), abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]; exact hone u v huv hv
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]; exact hone v u hvu hu
      intro a b'
      refine (hexp (min a (R : ℝ)) (min b' (R : ℝ)) (min_le_right _ _) (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have hmin : ∀ u v : ℝ, min u (R : ℝ) - min v (R : ℝ) ≤ |u - v| := fun u v => by
        simp only [min_def]; split_ifs <;> linarith [le_abs_self (u - v), abs_nonneg (u - v)]
      exact abs_le.mpr ⟨by linarith [hmin b' a, abs_sub_comm b' a], hmin a b'⟩
    have hF_bd : ∀ ω, |F R ω| ≤ Real.exp (R : ℝ) := fun ω => by
      dsimp only [F]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (min_le_right _ _)
    have hF_in : InPosTimeL2Closure m hm (F R) :=
      inPosTimeL2Closure_comp_lipschitz_bdd m hm hX_pos (Real.exp_pos _).le hlip fun x => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (min_le_right _ _)
    have hcs := dw_os_cauchy_schwarz_bdd m hm hlam b c
      (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 1)) hF_in (fun _ => by norm_num : ∀ ω, |(1 : ℝ)| ≤ 1) hF_bd
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hcs
    have hF_meas : Measurable (F R) := Real.continuous_exp.measurable.comp (hX_meas.min measurable_const)
    have hF_int : Integrable (F R) μ := (integrable_const (Real.exp (R : ℝ))).mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hF_bd ω)
    have hFF_int : Integrable (fun ω => F R (gffTimeReflect ω) * F R ω) μ :=
      (integrable_const (Real.exp (R : ℝ) * Real.exp (R : ℝ))).mono'
        ((hF_meas.comp measurable_gffTimeReflect).mul hF_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hF_bd _) (hF_bd _) (abs_nonneg _) (Real.exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_pow (integral_nonneg fun _ => (Real.exp_pos _).le)]
    refine (ENNReal.ofReal_le_ofReal hcs).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hFF_int (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    dsimp only [F]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (add_le_add (min_le_left _ _) (min_le_left _ _))
  have hsup : (fun ω => ENNReal.ofReal (Real.exp (X ω))) = fun ω => ⨆ R : ℕ, ENNReal.ofReal (F R ω) := funext fun ω => by
    refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_left _ _)))
    obtain ⟨R, hR⟩ := exists_nat_gt (X ω)
    exact le_iSup_of_le R (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by rw [min_eq_left hR.le])))
  have hmono : Monotone fun R : ℕ => fun ω => ENNReal.ofReal (F R ω) := fun R₁ R₂ hle ω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_min_left _ (by exact_mod_cast hle)))
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂μ) ^ 2 ≤ _
  rw [hsup, lintegral_iSup (f := fun R ω => ENNReal.ofReal (F R ω))
    (fun R => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hX_meas.min measurable_const))) hmono]
  have hpow_sup : (⨆ R : ℕ, ∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) ^ 2 = ⨆ R : ℕ, (∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) ^ 2 := by
    refine le_antisymm ?_ (iSup_le fun R => pow_le_pow_left' (le_iSup (fun R => ∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) R) 2)
    rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun R₁ => ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun R₂ => le_iSup_of_le (max R₁ R₂) ?_
    rw [sq]; exact mul_le_mul' (lintegral_mono fun ω => hmono (le_max_left R₁ R₂) ω) (lintegral_mono fun ω => hmono (le_max_right R₁ R₂) ω)
  rw [hpow_sup]; exact iSup_le hF_step

end

end SymmetryPhysics.QFT2D.Phi42D
