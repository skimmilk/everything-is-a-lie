/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.SSBTailBound
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.UniformMoments

/-!
# Volume-Uniform Spontaneous Magnetization and Cell-Average Long-Range Order on `T²_{2^k}`

Defines the strong-coupling threshold `dwSSBThreshold hm hlam` and proves volume-uniform
(`∀ k ≥ 3`) spontaneous `ℤ₂` symmetry breaking and cell-average long-range order on `T²_{2^k}`:

- `σ / 4 ≤ ∫ φ̄_{0,0} ∂μ_+`,
- `σ / 4 ≤ ∫ phiTorusFn k hm unitBumpR2 ∂μ_+` and `∫ phiTorusFn k hm unitBumpR2 ∂μ_- ≤ -(σ / 4)`,
- `∀ b : ℝ × ℝ, σ ^ 2 / 8 ≤ ∫ φ̄_{0,0} ω * φ̄_{0,0} (gffTranslate b ω) ∂μ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Explicit threshold `σ_ssb(m, lam) ≥ max (dwRescaleThreshold hm hlam) 2` above which
spontaneous `ℤ₂` symmetry breaking and uniform long-range order hold on every `T²_{2^k}` (`k ≥ 3`). -/
def dwSSBThreshold {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) : ℝ :=
  let σ₁ := Classical.choose (doubleWell_peierls_bounds hm hlam)
  let C_e := dwCellExpConst m lam
  let A_tail := 34 + 8 * Real.sqrt 3 * Real.sqrt C_e
  let B_err := Real.sqrt (2 * A_tail) * Real.sqrt (96 * C_e)
  let B_sq := max ((6000 / 43 : ℝ) * max 0 (Real.log (8 * A_tail)))
    ((4000 / 11 : ℝ) * max 0 (Real.log (4 * B_err)))
  max (max (dwRescaleThreshold hm hlam) σ₁) (Real.sqrt (max 0 B_sq) + 1)

theorem dwSSBThreshold_ge_rescale {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    dwRescaleThreshold hm hlam ≤ dwSSBThreshold hm hlam :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem dwSSBThreshold_ge_two {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    2 ≤ dwSSBThreshold hm hlam :=
  (dwRescaleThreshold_ge_two hm hlam).trans (dwSSBThreshold_ge_rescale hm hlam)

private lemma exp_bound_of_log_le {C c σsq : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hlog : (1 / c) * max 0 (Real.log C) ≤ σsq) :
    C * Real.exp (-c * σsq) ≤ 1 := by
  have h1 : Real.log C ≤ c * σsq := by
    have h2 : max 0 (Real.log C) ≤ c * σsq := by
      have := mul_le_mul_of_nonneg_left hlog hc.le
      rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
      exact this
    exact (le_max_right _ _).trans h2
  calc C * Real.exp (-c * σsq) = Real.exp (Real.log C) * Real.exp (-c * σsq) := by rw [Real.exp_log hC]
    _ = Real.exp (Real.log C - c * σsq) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

private lemma ssb_cellAvg_mag_helper {σ C_e A_tail : ℝ} (hσ2 : 2 ≤ σ) (hCe_pos : 0 < C_e) (hA_pos : 0 < A_tail)
    (hAtail_le : A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) ≤ 1 / 8)
    (hBerr_le : Real.sqrt (2 * A_tail) * Real.sqrt (96 * C_e) * Real.exp (-(11 / 4000 : ℝ) * σ ^ 2) ≤ 1 / 4)
    (μp : Measure GFFSample) [IsProbabilityMeasure μp]
    (φ0 : GFFSample → ℝ) (hφ0_m : Measurable φ0)
    (htail_pos : μp.real {ω | φ0 ω ≤ σ / 2} ≤ A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2))
    (hφ0_sq_p : Integrable (fun ω => (φ0 ω) ^ 2) μp ∧ ∫ ω, (φ0 ω) ^ 2 ∂μp ≤ 8 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) :
    σ / 4 ≤ ∫ ω, φ0 ω ∂μp := by
  let B := {ω : GFFSample | φ0 ω ≤ σ / 2}
  have hB_m : MeasurableSet B := measurableSet_le hφ0_m measurable_const
  have hφ0_int_p : Integrable φ0 μp := ((integrable_const (1 : ℝ)).add hφ0_sq_p.1).mono' hφ0_m.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|φ0 ω| - 1), sq_abs (φ0 ω)])
  have hpt : ∀ ω, Bᶜ.indicator (fun _ => σ / 2) ω - B.indicator (fun _ => (1 : ℝ)) ω * |φ0 ω| ≤ φ0 ω := fun ω => by
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), Set.indicator_of_mem h, zero_sub, one_mul]; linarith [neg_abs_le (φ0 ω)]
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem h, zero_mul, sub_zero]; exact (not_le.mp h).le
  have herr_int : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * |φ0 ω|) μp :=
    (hφ0_int_p.abs).mono' ((measurable_const.indicator hB_m).mul hφ0_m.abs).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul]; by_cases h : ω ∈ B <;> simp [Set.indicator, h])
  have herr_bd : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * |φ0 ω| ∂μp ≤ 1 / 4 := by
    have hB_sq_int : Integrable (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω) ^ 2) μp :=
      ((integrable_const (1 : ℝ)).indicator hB_m).congr (Eventually.of_forall fun ω => by
        dsimp only
        by_cases h : ω ∈ B
        · rw [Set.indicator_of_mem h]; ring
        · rw [Set.indicator_of_notMem h]; ring)
    have hcs := integral_mul_cauchy_schwarz (μ := μp) (measurable_const.indicator hB_m) hφ0_m.abs
      hB_sq_int (hφ0_sq_p.1.congr (Eventually.of_forall fun ω => (sq_abs _).symm))
    have h1 : ∫ ω, (B.indicator (fun _ => (1 : ℝ)) ω) ^ 2 ∂μp = μp.real B := by
      rw [show (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω) ^ 2) = B.indicator (fun _ => (1 : ℝ)) from funext fun ω => by
        by_cases h : ω ∈ B <;> [rw [Set.indicator_of_mem h]; rw [Set.indicator_of_notMem h]] <;> ring]
      exact integral_indicator_one hB_m
    have hsq : (∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * |φ0 ω| ∂μp) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      refine hcs.trans ?_; rw [h1]; simp_rw [sq_abs]
      calc μp.real B * ∫ ω, (φ0 ω) ^ 2 ∂μp
          ≤ (A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2)) * (8 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) :=
            mul_le_mul htail_pos hφ0_sq_p.2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ ≤ (2 * A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2)) * (96 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) :=
            mul_le_mul (by nlinarith [mul_pos hA_pos (Real.exp_pos (-(43 / 6000 : ℝ) * σ ^ 2))])
              (by nlinarith [mul_pos hCe_pos (Real.exp_pos ((1 / 600 : ℝ) * σ ^ 2))]) (by positivity) (by positivity)
        _ = (Real.sqrt (2 * A_tail) * Real.sqrt (96 * C_e) * Real.exp (-(11 / 4000 : ℝ) * σ ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
              ← Real.exp_nat_mul, show (2 : ℕ) * (-(11 / 4000 : ℝ) * σ ^ 2) = -(43 / 6000 : ℝ) * σ ^ 2 + (1 / 600 : ℝ) * σ ^ 2 by push_cast; ring,
              Real.exp_add]; ring
        _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hBerr_le 2
    have hnn : 0 ≤ ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * |φ0 ω| ∂μp :=
      integral_nonneg fun ω => mul_nonneg (by by_cases h : ω ∈ B <;> simp [Set.indicator, h]) (abs_nonneg _)
    nlinarith only [hsq, hnn]
  have hlow := integral_mono (((integrable_const (σ / 2)).indicator hB_m.compl).sub herr_int) hφ0_int_p hpt
  change ∫ ω, (Bᶜ.indicator (fun _ => σ / 2) ω - B.indicator (fun _ => (1 : ℝ)) ω * |φ0 ω|) ∂μp ≤ _ at hlow
  rw [integral_sub ((integrable_const _).indicator hB_m.compl) herr_int, integral_indicator_const _ hB_m.compl,
    smul_eq_mul, probReal_compl_eq_one_sub hB_m] at hlow
  have hB_le : μp.real B ≤ 1 / 8 := htail_pos.trans hAtail_le
  nlinarith only [hlow, herr_bd, hB_le, hσ2]

private lemma cellAvgRep_comp_gffNeg_ae {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    (fun ω => cellAvgRep N hN m₀ hm₀ 0 0 (gffNeg ω)) =ᵐ[gffMeasure (torusMass N m₀) (torusMass_pos hN hm₀)]
      fun ω => -cellAvgRep N hN m₀ hm₀ 0 0 ω := by
  have hNm0 : 0 < torusMass N m₀ := torusMass_pos hN hm₀
  have hbd0 : ∀ y ∈ unitSquare, |cellInd N 0 0 y| ≤ (N : ℝ) ^ 2 := fun y _ => abs_cellInd_le N 0 0 y
  have hbd0n : ∀ y ∈ unitSquare, |-1 * cellInd N 0 0 y| ≤ (N : ℝ) ^ 2 := fun y hy => by
    rw [abs_mul, abs_neg, abs_one, one_mul]; exact hbd0 y hy
  have h1 := wickSmearedLimit_comp_mp hNm0 le_rfl gffNegEquiv (measurePreserving_gffNeg _ hNm0)
    (measurable_cellInd N 0 0) ((measurable_cellInd N 0 0).const_mul (-1)) (sq_nonneg (N : ℝ)) (sq_nonneg (N : ℝ)) hbd0 hbd0n
    (fun K ω => by
      change wickSmeared _ K 1 _ (gffNeg ω) = _
      rw [wickSmeared_neg_one]; unfold wickSmeared; rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by simp only [wickPoly_one]; ring)
  have hcm := wickSmearedLimit_const_mul hNm0 le_rfl (-1) (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) hbd0
  have hcm' : wickSmearedLimit _ hNm0 le_rfl ((measurable_cellInd N 0 0).const_mul (-1)) (sq_nonneg (N : ℝ)) hbd0n =
      (-1 : ℝ) • wickSmearedLimit _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) hbd0 := by
    simpa only [abs_neg, abs_one, one_mul] using hcm
  filter_upwards [(measurePreserving_gffNeg _ hNm0).quasiMeasurePreserving.ae (wickLimitRep_ae_eq _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) hbd0),
    h1, wickLimitRep_ae_eq _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) hbd0,
    Lp.coeFn_smul (-1 : ℝ) (wickSmearedLimit _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) hbd0)] with ω a1 a2 a3 a4
  dsimp only [cellAvgRep]; rw [a1]
  have a2' : (wickSmearedLimit _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) hbd0 : GFFSample → ℝ) (gffNeg ω) =
      (wickSmearedLimit _ hNm0 le_rfl ((measurable_cellInd N 0 0).const_mul (-1)) (sq_nonneg (N : ℝ)) hbd0n : GFFSample → ℝ) ω := a2
  rw [a2', hcm', a4, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← a3]

private lemma integral_prod_sym_eq_plus {μ μp μm : Measure GFFSample}
    {φ0 : GFFSample → ℝ} (hφ0_m : Measurable φ0) (hφ0_sq : Integrable (fun ω => (φ0 ω) ^ 2) μ)
    (hμp_le : μp ≤ (2 : ℝ≥0∞) • μ)
    (hneg_ae : (fun ω => φ0 (gffNeg ω)) =ᵐ[μ] fun ω => -φ0 ω)
    (hmp_pm : MeasurePreserving gffNeg μp μm)
    (hhalf : ∀ {F : GFFSample → ℝ}, Integrable F μ → ∫ ω, F ω ∂μ = (1 / 2 : ℝ) * ∫ ω, F ω ∂μp + (1 / 2 : ℝ) * ∫ ω, F ω ∂μm)
    (b : ℝ × ℝ) (hmp_s : MeasurePreserving (gffTranslate b) μ μ)
    (hmp_p : MeasurePreserving (gffTranslate b) μp μp) :
    ∫ ω, φ0 ω * φ0 (gffTranslate b ω) ∂μ = ∫ ω, φ0 ω * φ0 (gffTranslate b ω) ∂μp := by
  have hφ0b_sq_s : Integrable (fun ω => (φ0 (gffTranslate b ω)) ^ 2) μ :=
    (hmp_s.integrable_comp_emb (gffTranslateEquiv b).measurableEmbedding).mpr hφ0_sq
  have hprod_int_s : Integrable (fun ω => φ0 ω * φ0 (gffTranslate b ω)) μ :=
    (hφ0_sq.add hφ0b_sq_s).mono'
      (hφ0_m.mul (hφ0_m.comp (measurable_gffTranslate b))).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|φ0 ω| - |φ0 (gffTranslate b ω)|), abs_mul (φ0 ω) (φ0 (gffTranslate b ω)),
          sq_abs (φ0 ω), sq_abs (φ0 (gffTranslate b ω))])
  have hcomm : ∀ ω, gffTranslate b (gffNeg ω) = gffNeg (gffTranslate b ω) := fun ω => funext fun k => by
    dsimp only [gffTranslate, gffNeg]
    by_cases h1 : isPosMode2D k <;> by_cases h2 : isPosMode2D (-k) <;> simp [h1, h2] <;> ring
  have hneg_p : (fun ω => φ0 (gffNeg ω)) =ᵐ[μp] fun ω => -φ0 ω := by
    change ∀ᵐ ω ∂μp, φ0 (gffNeg ω) = -φ0 ω
    have h0 : μ {ω | ¬φ0 (gffNeg ω) = -φ0 ω} = 0 := ae_iff.mp hneg_ae
    rw [ae_iff]
    have hle := hμp_le {ω | ¬φ0 (gffNeg ω) = -φ0 ω}
    rw [Measure.smul_apply, smul_eq_mul, h0, mul_zero] at hle; exact le_antisymm hle zero_le
  have hprod_neg : (fun ω => φ0 (gffNeg ω) * φ0 (gffTranslate b (gffNeg ω))) =ᵐ[μp]
      fun ω => φ0 ω * φ0 (gffTranslate b ω) := by
    filter_upwards [hneg_p, hmp_p.quasiMeasurePreserving.ae hneg_p] with ω h1 h2
    rw [hcomm ω, h1, h2]; ring
  have hminus_eq : ∫ ω, φ0 ω * φ0 (gffTranslate b ω) ∂μm = ∫ ω, φ0 ω * φ0 (gffTranslate b ω) ∂μp := by
    have hic := hmp_pm.integral_comp gffNegEquiv.measurableEmbedding (fun ω => φ0 ω * φ0 (gffTranslate b ω))
    rw [← hic]; exact integral_congr_ae hprod_neg
  have hsum := hhalf hprod_int_s
  linarith

/-- **Volume-Uniform Spontaneous Magnetization and Cell-Average Long-Range Order on `T²_{2^k}`:**
for every `m > 0`, `lam > 0`, and `σ ≥ dwSSBThreshold hm hlam`, there exists a dyadic refinement
`M = 2^r` (with `2 lam σ² / M² ∈ (1/2, 2]`) such that for EVERY `k ≥ 3` (`L = 2^k`, `N = M * 2^k`):
1. `σ / 4 ≤ ∫ φ̄_{0,0} ∂μ_+`,
2. `σ / 4 ≤ ∫ phiTorusFn k hm unitBumpR2 ∂μ_+` and `∫ phiTorusFn k hm unitBumpR2 ∂μ_- ≤ -(σ / 4)`,
3. For EVERY `b : ℝ × ℝ`, `σ ^ 2 / 8 ≤ ∫ φ̄_{0,0} ω * φ̄_{0,0} (gffTranslate b ω) ∂μ`. -/
theorem doubleWell_ssb_and_cellAvg_lro {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    ∃ r : ℕ,
      (1 / 2 < 2 * lam * σ ^ 2 / ((2 ^ r : ℕ) : ℝ) ^ 2 ∧
        2 * lam * σ ^ 2 / ((2 ^ r : ℕ) : ℝ) ^ 2 ≤ 2) ∧
      ∀ {k : ℕ}, 3 ≤ k →
        let L : ℕ := 2 ^ k
        let hL : 1 ≤ L := pow2_ge_one k
        let N : ℕ := 2 ^ r * L
        let hN : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos r) hL
        let μ := doubleWellMeasure L hL m hm lam hlam σ
        let μp := doubleWellMeasurePlus L hL m hm lam hlam σ
        let μm := doubleWellMeasureMinus L hL m hm lam hlam σ
        let φ0 : GFFSample → ℝ := cellAvgRep N hN dwRescaleMass dwRescaleMass_pos 0 0
        (σ / 4 ≤ ∫ ω, φ0 ω ∂μp) ∧
        (σ / 4 ≤ ∫ ω, phiTorusFn k hm unitBumpR2 ω ∂μp) ∧
        (∫ ω, phiTorusFn k hm unitBumpR2 ω ∂μm ≤ -(σ / 4)) ∧
        (∀ b : ℝ × ℝ, σ ^ 2 / 8 ≤ ∫ ω, φ0 ω * φ0 (gffTranslate b ω) ∂μ) := by
  have hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
  have hσ2 : 2 ≤ σ := (dwSSBThreshold_ge_two hm hlam).trans hσ
  have hσ1 : Classical.choose (doubleWell_peierls_bounds hm hlam) ≤ σ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hσ
  let C_e := dwCellExpConst m lam
  have hCe_pos : 0 < C_e := dwCellExpConst_pos m lam
  let A_tail := 34 + 8 * Real.sqrt 3 * Real.sqrt C_e
  have hA_pos : 0 < A_tail := by positivity
  let B_err := Real.sqrt (2 * A_tail) * Real.sqrt (96 * C_e)
  have hB_pos : 0 < B_err := by positivity
  let B_sq := max ((6000 / 43 : ℝ) * max 0 (Real.log (8 * A_tail)))
    ((4000 / 11 : ℝ) * max 0 (Real.log (4 * B_err)))
  have hσ_sq : B_sq ≤ σ ^ 2 := by
    have h1 : Real.sqrt (max 0 B_sq) + 1 ≤ σ := (le_max_right _ _).trans hσ
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (max 0 B_sq) ≤ σ) 2
    rw [Real.sq_sqrt (le_max_left _ _)] at h3; exact (le_max_right 0 B_sq).trans h3
  have hAtail_le : A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) ≤ 1 / 8 := by
    have h1 : (8 * A_tail) * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) ≤ 1 :=
      exp_bound_of_log_le (by positivity) (by norm_num : (0 : ℝ) < 43 / 6000)
        (by simpa [one_div] using (le_max_left _ _).trans hσ_sq)
    linarith
  have hBerr_le : B_err * Real.exp (-(11 / 4000 : ℝ) * σ ^ 2) ≤ 1 / 4 := by
    have h1 : (4 * B_err) * Real.exp (-(11 / 4000 : ℝ) * σ ^ 2) ≤ 1 :=
      exp_bound_of_log_le (by positivity) (by norm_num : (0 : ℝ) < 11 / 4000)
        (by simpa [one_div] using (le_max_right _ _).trans hσ_sq)
    linarith
  obtain ⟨r, ⟨ha_lo, ha_hi⟩, ⟨hlamT_pos, _⟩, hforL⟩ := dwRescaleThreshold_spec hm hlam hσ_res
  obtain ⟨r', ⟨ha'_lo, ha'_hi⟩, hpeierls⟩ := (Classical.choose_spec (doubleWell_peierls_bounds hm hlam)).2 hσ1
  have hreq : r' = r := dyadic_rescale_r_unique ha'_lo ha'_hi ha_lo ha_hi
  rcases hreq with rfl
  refine ⟨r', ⟨ha_lo, ha_hi⟩, fun {k} hk => ?_⟩
  intro L hL N hN μ μp μm φ0
  obtain ⟨⟨hb_lo, hb_hi⟩, hmeas_eq, hZ⟩ := hforL hL
  obtain ⟨_, hopp, hsmall⟩ := hpeierls hk
  let M : ℕ := 2 ^ r'
  set a : ℝ := 2 * lam * σ ^ 2 / (M : ℝ) ^ 2
  set lamTilde : ℝ := lam / (M : ℝ) ^ 2
  set δ := gffVarDiff (torusMass L m) (torusMass N dwRescaleMass)
  set bTilde : ℝ := a + 1 / 2048 + (6 * lamTilde * δ - (m / (M : ℝ)) ^ 2 / 2)
  set cTilde : ℝ := a * σ ^ 2 / 2
  have hlamT_eq : lamTilde = a / (2 * σ ^ 2) := by dsimp [lamTilde, a]; field_simp [(by linarith : σ ≠ 0)]
  have hpow_rk : (2 ^ (r' + k) : ℕ) = N := by dsimp [N, L, M]; rw [pow_add]
  have hNm0 : 0 < torusMass N dwRescaleMass := torusMass_pos hN dwRescaleMass_pos
  have hlamN : 0 < (N : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
  have hμ_eq : μ = dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
      ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) := by
    have h1 := hmeas_eq hNm0 (by positivity)
    change μ = dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) _ ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) at h1
    simpa only [hlamT_eq] using h1
  have hμp_eq : μp = dwMeasurePlus (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
      ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) := by
    change (2 : ℝ≥0∞) • μ.restrict zeroModePosSet = _; rw [hμ_eq]; rfl
  have hμm_eq : μm = dwMeasureMinus (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
      ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) := by
    change (2 : ℝ≥0∞) • μ.restrict zeroModeNegSet = _; rw [hμ_eq]; rfl
  have hZ' : Real.exp (-(((2 ^ (r' + k) : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 ^ (r' + k)) dwRescaleMass) (torusMass_pos Nat.one_le_two_pow dwRescaleMass_pos)
        (((2 ^ (r' + k) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 ^ (r' + k) : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 ^ (r' + k) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)) := by
    simp only [hpow_rk, ← hlamT_eq]; exact hZ
  have hmoms := dw_cellAvg0_moments_le (r' + k) hm hlam hσ2 ha_lo ha_hi hb_lo hb_hi hZ'
  have hφ0_sq : Integrable (fun ω => (φ0 ω) ^ 2) μ ∧ ∫ ω, (φ0 ω) ^ 2 ∂μ ≤ 4 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    rw [hμ_eq]; simpa only [hpow_rk, φ0, C_e] using hmoms.1
  have hφ0_4 : Integrable (fun ω => (φ0 ω) ^ 4) μ ∧ ∫ ω, (φ0 ω) ^ 4 ∂μ ≤ 48 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    rw [hμ_eq]; simpa only [hpow_rk, φ0, C_e] using hmoms.2
  let φbar : Fin N × Fin N → GFFSample → ℝ := fun p => cellAvgRep N hN dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1
  have hφbar_sq : ∀ p : Fin N × Fin N, Integrable (fun ω => (φbar p ω) ^ 2) μ ∧
      ∫ ω, (φbar p ω) ^ 2 ∂μ ≤ 4 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := fun p => by
    let sh : ℝ × ℝ := ((p.1.1 : ℝ) / (N : ℝ), (p.2.1 : ℝ) / (N : ℝ))
    have hmp : MeasurePreserving (gffTranslate sh) μ μ := by
      rw [hμ_eq]; exact measurePreserving_gffTranslate_dw _ hNm0 hlamN _ _ sh
    have hae : (fun ω => φ0 (gffTranslate sh ω)) =ᵐ[μ] φbar p := by
      rw [hμ_eq]; exact ae_dw_of_ae_gff hNm0 hlamN (cellAvgRep_comp_translate_origin_ae hN dwRescaleMass_pos p)
    have hi : Integrable (fun ω => (φbar p ω) ^ 2) μ :=
      ((hmp.integrable_comp_emb (gffTranslateEquiv sh).measurableEmbedding).mpr hφ0_sq.1).congr
        (hae.mono fun ω hω => by dsimp only [Function.comp_apply] at hω ⊢; rw [hω])
    refine ⟨hi, ?_⟩
    have hic := hmp.integral_comp (gffTranslateEquiv sh).measurableEmbedding (fun ω => (φ0 ω) ^ 2)
    have heq_int : ∫ ω, (φbar p ω) ^ 2 ∂μ = ∫ ω, (φ0 (gffTranslate sh ω)) ^ 2 ∂μ :=
      integral_congr_ae (hae.symm.mono fun ω hω => by change (φbar p ω) ^ 2 = (φ0 (gffTranslate sh ω)) ^ 2; rw [hω])
    rw [heq_int, hic]
    exact hφ0_sq.2
  have htail_pos : μp.real {ω | φ0 ω ≤ σ / 2} ≤ A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) :=
    ssb_tail_bound_helper hN hσ2 hCe_pos μ μp rfl (doubleWellMeasurePlus_le_two_smul L hL m hm lam hlam σ)
      φbar (fun _ => measurable_cellAvgRep _ _ _ _ _ _)
      (by rw [hμ_eq]; exact ae_dw_of_ae_gff hNm0 hlamN (cellAvgRep_sum_ae_eq_zeroMode hN dwRescaleMass_pos))
      hφbar_sq hopp hsmall
  have hφ0_sq_p : Integrable (fun ω => (φ0 ω) ^ 2) μp ∧ ∫ ω, (φ0 ω) ^ 2 ∂μp ≤ 8 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    have hi : Integrable (fun ω => (φ0 ω) ^ 2) μp :=
      (hφ0_sq.1.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure (doubleWellMeasurePlus_le_two_smul L hL m hm lam hlam σ)
    refine ⟨hi, ?_⟩
    have hlin : ∫⁻ ω, ENNReal.ofReal ((φ0 ω) ^ 2) ∂μp ≤ (2 : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal ((φ0 ω) ^ 2) ∂μ :=
      (lintegral_mono' (doubleWellMeasurePlus_le_two_smul L hL m hm lam hlam σ) le_rfl).trans_eq (lintegral_smul_measure _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hφ0_sq.1 (Eventually.of_forall fun _ => sq_nonneg _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hlin
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))).mp hlin
    linarith [hφ0_sq.2]
  have hφ0_4_p : Integrable (fun ω => (φ0 ω) ^ 4) μp ∧ ∫ ω, (φ0 ω) ^ 4 ∂μp ≤ 96 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    have hi : Integrable (fun ω => (φ0 ω) ^ 4) μp :=
      (hφ0_4.1.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure (doubleWellMeasurePlus_le_two_smul L hL m hm lam hlam σ)
    refine ⟨hi, ?_⟩
    have hlin : ∫⁻ ω, ENNReal.ofReal ((φ0 ω) ^ 4) ∂μp ≤ (2 : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal ((φ0 ω) ^ 4) ∂μ :=
      (lintegral_mono' (doubleWellMeasurePlus_le_two_smul L hL m hm lam hlam σ) le_rfl).trans_eq (lintegral_smul_measure _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hφ0_4.1 (Eventually.of_forall fun _ => by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hlin
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity))).mp hlin
    linarith [hφ0_4.2]
  have hmag_cell : σ / 4 ≤ ∫ ω, φ0 ω ∂μp :=
    ssb_cellAvg_mag_helper hσ2 hCe_pos hA_pos hAtail_le hBerr_le μp φ0 (measurable_cellAvgRep _ _ _ _ _ _) htail_pos hφ0_sq_p
  have hmag_bump_p : σ / 4 ≤ ∫ ω, phiTorusFn k hm unitBumpR2 ω ∂μp := by
    have hsupp1 : unitBumpR2.SupportedIn 1 := fun x hx => unitBumpR2_eq_zero_of_abs (by
      simp only [Nat.cast_one] at hx
      rcases hx with h | h | h | h
      · exact Or.inl (by rw [abs_of_neg (by linarith)]; linarith)
      · exact Or.inl (by rw [abs_of_nonneg (by linarith)]; linarith)
      · exact Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
      · exact Or.inr (by rw [abs_of_nonneg (by linarith)]; linarith))
    have hk4 : 2 * 1 + 2 ≤ 2 ^ k := by have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk; omega
    rw [integral_phiTorusFn_dwPlus_eq hk4 hm hlam unitBumpR2 hsupp1, unitBumpR2_integral, one_mul]
    have hcell_eq : ∫ ω, φ0 ω ∂μp = ∫ ω, ω (0, 0) ∂μp := by
      rw [hμp_eq]; exact integral_cellAvg0_dwMeasurePlus_eq hN dwRescaleMass_pos hlamN _ _
    linarith
  have hmag_bump_m : ∫ ω, phiTorusFn k hm unitBumpR2 ω ∂μm ≤ -(σ / 4) := by
    have hmp := measurePreserving_gffNeg_dwPlus_dwMinus (torusMass_pos hL hm)
      (by unfold torusCoupling; positivity : 0 < torusCoupling L lam)
      (2 * σ ^ 2 * torusCoupling L lam) (σ ^ 4 * torusCoupling L lam)
    have hdw := ae_dw_of_ae_gff (torusMass_pos hL hm) (by unfold torusCoupling; positivity : 0 < torusCoupling L lam)
      (b := 2 * σ ^ 2 * torusCoupling L lam) (c := σ ^ 4 * torusCoupling L lam) (phiTorusFn_comp_gffNeg_ae k hm unitBumpR2)
    have hneg_ae : (fun ω => phiTorusFn k hm unitBumpR2 (gffNeg ω)) =ᵐ[μp] fun ω => -phiTorusFn k hm unitBumpR2 ω := by
      change ∀ᵐ ω ∂μp, phiTorusFn k hm unitBumpR2 (gffNeg ω) = -phiTorusFn k hm unitBumpR2 ω
      have h0 : μ {a | ¬phiTorusFn k hm unitBumpR2 (gffNeg a) = -phiTorusFn k hm unitBumpR2 a} = 0 := ae_iff.mp hdw
      rw [ae_iff]
      have hle := doubleWellMeasurePlus_le_two_smul L hL m hm lam hlam σ
        {a | ¬phiTorusFn k hm unitBumpR2 (gffNeg a) = -phiTorusFn k hm unitBumpR2 a}
      change μp _ ≤ _ * μ _ at hle
      rw [h0, mul_zero] at hle; exact le_antisymm hle zero_le
    have hneg_eq : ∫ ω, phiTorusFn k hm unitBumpR2 ω ∂μm = -∫ ω, phiTorusFn k hm unitBumpR2 ω ∂μp := by
      have hic := hmp.integral_comp gffNegEquiv.measurableEmbedding (phiTorusFn k hm unitBumpR2)
      change ∫ ω, phiTorusFn k hm unitBumpR2 (gffNeg ω) ∂μp = ∫ ω, phiTorusFn k hm unitBumpR2 ω ∂μm at hic
      rw [← hic, integral_congr_ae hneg_ae, integral_neg]
    linarith
  have hlro_cell : ∀ b : ℝ × ℝ, σ ^ 2 / 8 ≤ ∫ ω, φ0 ω * φ0 (gffTranslate b ω) ∂μ := fun b => by
    have hmp_p : MeasurePreserving (gffTranslate b) μp μp := by
      rw [hμp_eq]; exact measurePreserving_gffTranslate_dwPlus hNm0 hlamN _ _ b
    have hmp_s : MeasurePreserving (gffTranslate b) μ μ := by
      rw [hμ_eq]; exact measurePreserving_gffTranslate_dw _ hNm0 hlamN _ _ b
    have hneg_ae : (fun ω => φ0 (gffNeg ω)) =ᵐ[μ] fun ω => -φ0 ω := by
      rw [hμ_eq]; exact ae_dw_of_ae_gff hNm0 hlamN (cellAvgRep_comp_gffNeg_ae hN dwRescaleMass_pos)
    have hmp_pm : MeasurePreserving gffNeg μp μm := by
      rw [hμp_eq, hμm_eq]; exact measurePreserving_gffNeg_dwPlus_dwMinus hNm0 hlamN _ _
    have hhalf_fn : ∀ {F : GFFSample → ℝ}, Integrable F μ →
        ∫ ω, F ω ∂μ = (1 / 2 : ℝ) * ∫ ω, F ω ∂μp + (1 / 2 : ℝ) * ∫ ω, F ω ∂μm := fun hF => by
      rw [hμ_eq, hμp_eq, hμm_eq]
      exact integral_dwMeasure_eq_half_plus_minus hNm0 hlamN _ _ (by rwa [← hμ_eq])
    rw [integral_prod_sym_eq_plus (measurable_cellAvgRep _ _ _ _ _ _) hφ0_sq.1
      (doubleWellMeasurePlus_le_two_smul L hL m hm lam hlam σ) hneg_ae hmp_pm hhalf_fn b hmp_s hmp_p]
    exact ssb_cellAvg_lro_plus_helper hσ2 hCe_pos hA_pos hAtail_le hBerr_le μp φ0
      (measurable_cellAvgRep _ _ _ _ _ _) htail_pos hφ0_sq_p.1 hφ0_4_p b hmp_p
  exact ⟨hmag_cell, hmag_bump_p, hmag_bump_m, hlro_cell⟩

end

end SymmetryPhysics.QFT2D.Phi42D
