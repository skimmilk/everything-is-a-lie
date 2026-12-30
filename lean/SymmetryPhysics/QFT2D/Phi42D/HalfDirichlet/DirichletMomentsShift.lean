/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletMomentsDecay
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Unconditional Exponential Decay of the Half-Dirichlet Wick-Shift Linear Moment

Proves `dirHD_moment_shiftLin_le`: for every `m > 0`, `lam > 0`, `L ≥ 4`, and `ε ∈ (0, 1]`,
`∫ (shiftLinDirSquare m hm L hL g_ε)⁴ ∂dirHDMeasure ≤ dirShiftMomentConst m lam * ε ^ (-1/3) * exp(-(L * m))`.

The proof combines:
1. Smooth uniform approximation of `dirWickShiftUnit (L * m)` on `[1/4, 3/4]²` via
   `UniformContinuous.exists_contDiff_dist_le`,
2. Test-function monotonicity `dirHDSchwinger_mono_test`,
3. Torus comparison `dirHDSchwinger_le_torusSchwinger` + `torus_scaled_wick_moment_le`, and
4. Hypercontractive `L⁸(gffMeasure)` error control of the approximation difference.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Explicit prefactor for the exponential-in-`L` bound on `E[(shiftLinDirSquare g_ε)⁴]`. -/
def dirShiftMomentConst (m lam : ℝ) : ℝ :=
  (dirShiftExpConst m) ^ 4 *
    (Real.sqrt (neuExpBound m (2 * lam) 0) *
      (8 * (diagBumpConst m unitBumpR2.supNorm + farCellSumConst m)) ^ 2)

theorem dirShiftMomentConst_nonneg {m lam : ℝ} (hm : 0 < m) : 0 ≤ dirShiftMomentConst m lam := by
  have := dirShiftExpConst_pos hm; unfold dirShiftMomentConst; positivity

private lemma pow_four_le_convex_split {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    a ^ 4 ≤ (1 + δ) ^ 3 * b ^ 4 + (1 + δ⁻¹) ^ 3 * (a - b) ^ 4 := by
  let p : ℝ := (1 + δ)⁻¹
  let q : ℝ := δ * (1 + δ)⁻¹
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [(by linarith : 1 + δ ≠ 0)]
  let u : ℝ := (1 + δ) * |b|
  let v : ℝ := (1 + δ⁻¹) * |a - b|
  have hpu : p * u = |b| := by dsimp only [p, u]; field_simp [(by linarith : 1 + δ ≠ 0)]
  have hqv : q * v = |a - b| := by dsimp only [q, v]; field_simp [hδ.ne', (by linarith : 1 + δ ≠ 0)]; ring
  have hu0 : u ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (mul_nonneg (by positivity) (abs_nonneg _))
  have hv0 : v ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (mul_nonneg (by positivity) (abs_nonneg _))
  have hconv := (convexOn_pow 4).2 hu0 hv0 hp hq hpq
  simp only [smul_eq_mul] at hconv
  have habs : |a| ≤ |b| + |a - b| := by
    have := abs_add_le b (a - b); simpa [add_sub_cancel] using this
  have h4a : a ^ 4 ≤ (|b| + |a - b|) ^ 4 := by
    calc a ^ 4 = |a| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (|b| + |a - b|) ^ 4 := pow_le_pow_left₀ (abs_nonneg a) habs 4
  have hpu4 : p * u ^ 4 = (1 + δ) ^ 3 * b ^ 4 := by
    dsimp only [p, u]
    rw [mul_pow, show |b| ^ 4 = b ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    field_simp [(by linarith : 1 + δ ≠ 0)]
  have hqv4 : q * v ^ 4 = (1 + δ⁻¹) ^ 3 * (a - b) ^ 4 := by
    dsimp only [q, v]
    rw [mul_pow, show |a - b| ^ 4 = (a - b) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    field_simp [hδ.ne', (by linarith : 1 + δ ≠ 0)]; ring
  rw [hpu, hqv, hpu4, hqv4] at hconv
  exact h4a.trans hconv

theorem dirWickLimitRep_sub_ae {m : ℝ} (hm : 0 < m)
    {u w : ℝ × ℝ → ℝ} (hu_m : Measurable u) (hu_i : IntegrableOn u unitSquare volume)
    (hu_s : IntegrableOn (fun x => (u x) ^ 2) unitSquare volume)
    (hw_m : Measurable w) (hw_i : IntegrableOn w unitSquare volume)
    (hw_s : IntegrableOn (fun x => (w x) ^ 2) unitSquare volume)
    (hsub_s : IntegrableOn (fun x => (u x - w x) ^ 2) unitSquare volume) :
    (fun ω => dirWickLimitRep m hm le_rfl hu_m hu_i hu_s ω -
        dirWickLimitRep m hm le_rfl hw_m hw_i hw_s ω) =ᵐ[gffMeasure (2 * m) (by positivity)]
      (dirWickLimit m hm le_rfl (hu_m.sub hw_m) (hu_i.sub hw_i) hsub_s : GFFSample → ℝ) := by
  let ν := gffMeasure (2 * m) (by positivity)
  have hK_eq : ∀ K, dirWickLp m hm K 1 (hu_i.sub hw_i) =
      dirWickLp m hm K 1 hu_i - dirWickLp m hm K 1 hw_i := fun K => by
    refine Lp.ext ?_
    have hc1 := MemLp.coeFn_toLp (memLp_dirWick m hm K 1 (hu_i.sub hw_i) 2 (by simp))
    have hc2 := MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hu_i 2 (by simp))
    have hc3 := MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hw_i 2 (by simp))
    filter_upwards [hc1, hc2, hc3, Lp.coeFn_sub (dirWickLp m hm K 1 hu_i) (dirWickLp m hm K 1 hw_i)] with ω h1 h2 h3 hsub
    rw [hsub, Pi.sub_apply]
    change (MemLp.toLp (dirWick m K 1 (u - w)) _ : GFFSample → ℝ) ω =
      (MemLp.toLp (dirWick m K 1 u) _ : GFFSample → ℝ) ω - (MemLp.toLp (dirWick m K 1 w) _ : GFFSample → ℝ) ω
    rw [h1, h2, h3, dirWick_one_eq_sum m K (hu_m.sub hw_m) (hu_i.sub hw_i),
      dirWick_one_eq_sum m K hu_m hu_i, dirWick_one_eq_sum m K hw_m hw_i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc_sub : dirCoeff (u - w) k = dirCoeff u k - dirCoeff w k := by
      unfold dirCoeff; simp_rw [Pi.sub_apply, sub_mul]
      exact integral_sub
        ((integrableOn_cont_mul_L1 (continuous_sin2D _) hu_i).congr_fun (fun _ _ => by dsimp only; ring) measurableSet_unitSquare)
        ((integrableOn_cont_mul_L1 (continuous_sin2D _) hw_i).congr_fun (fun _ _ => by dsimp only; ring) measurableSet_unitSquare)
    rw [hc_sub]; ring
  have hlim1 := tendsto_dirWickLp m hm le_rfl (hu_m.sub hw_m) (hu_i.sub hw_i) hsub_s
  have hlim2 := (tendsto_dirWickLp m hm le_rfl hu_m hu_i hu_s).sub (tendsto_dirWickLp m hm le_rfl hw_m hw_i hw_s)
  have hLp_eq : dirWickLimit m hm le_rfl (hu_m.sub hw_m) (hu_i.sub hw_i) hsub_s =
      dirWickLimit m hm le_rfl hu_m hu_i hu_s - dirWickLimit m hm le_rfl hw_m hw_i hw_s :=
    tendsto_nhds_unique hlim1 (hlim2.congr fun K => (hK_eq K).symm)
  filter_upwards [dirWickLimitRep_ae_eq m hm le_rfl hu_m hu_i hu_s,
    dirWickLimitRep_ae_eq m hm le_rfl hw_m hw_i hw_s,
    Lp.coeFn_sub (dirWickLimit m hm le_rfl hu_m hu_i hu_s) (dirWickLimit m hm le_rfl hw_m hw_i hw_s)] with ω h1 h2 hsub
  rw [hLp_eq, hsub, Pi.sub_apply, h1, h2]

private lemma dirWickLimitRep_const_mul_ae {m : ℝ} (hm : 0 < m) (c : ℝ)
    {u : ℝ × ℝ → ℝ} (hu_m : Measurable u) (hu_i : IntegrableOn u unitSquare volume)
    (hu_s : IntegrableOn (fun x => (u x) ^ 2) unitSquare volume)
    (hcu_m : Measurable (fun x => c * u x)) (hcu_i : IntegrableOn (fun x => c * u x) unitSquare volume)
    (hcu_s : IntegrableOn (fun x => (c * u x) ^ 2) unitSquare volume) :
    (fun ω => dirWickLimitRep m hm le_rfl hcu_m hcu_i hcu_s ω) =ᵐ[gffMeasure (2 * m) (by positivity)]
      fun ω => c * dirWickLimitRep m hm le_rfl hu_m hu_i hu_s ω := by
  have hK_eq : ∀ K, dirWickLp m hm K 1 hcu_i = c • dirWickLp m hm K 1 hu_i := fun K => by
    refine Lp.ext ?_
    have hc1 := MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hcu_i 2 (by simp))
    have hc2 := MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hu_i 2 (by simp))
    filter_upwards [hc1, hc2, Lp.coeFn_smul c (dirWickLp m hm K 1 hu_i)] with ω h1 h2 hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    change (MemLp.toLp (dirWick m K 1 fun x => c * u x) _ : GFFSample → ℝ) ω =
      c * (MemLp.toLp (dirWick m K 1 u) _ : GFFSample → ℝ) ω
    rw [h1, h2, dirWick_const_mul]
  have hlim1 := tendsto_dirWickLp m hm le_rfl hcu_m hcu_i hcu_s
  have hlim2 := (tendsto_dirWickLp m hm le_rfl hu_m hu_i hu_s).const_smul c
  have hLp_eq : dirWickLimit m hm le_rfl hcu_m hcu_i hcu_s =
      c • dirWickLimit m hm le_rfl hu_m hu_i hu_s :=
    tendsto_nhds_unique hlim1 (hlim2.congr fun K => (hK_eq K).symm)
  filter_upwards [dirWickLimitRep_ae_eq m hm le_rfl hcu_m hcu_i hcu_s,
    dirWickLimitRep_ae_eq m hm le_rfl hu_m hu_i hu_s,
    Lp.coeFn_smul c (dirWickLimit m hm le_rfl hu_m hu_i hu_s)] with ω h1 h2 hsm
  rw [h1, hLp_eq, hsm, Pi.smul_apply, smul_eq_mul, h2]

private lemma dirHD_diff_pow4_le {m lam L : ℝ} (hm : 0 < m) (hlam : 0 ≤ lam) (hL : 0 < L)
    {u w : ℝ × ℝ → ℝ} (hu_m : Measurable u) (hu_i : IntegrableOn u unitSquare volume)
    (hu_s : IntegrableOn (fun x => (u x) ^ 2) unitSquare volume)
    (hw_m : Measurable w) (hw_i : IntegrableOn w unitSquare volume)
    (hw_s : IntegrableOn (fun x => (w x) ^ 2) unitSquare volume)
    {B : ℝ} (_hB : 0 ≤ B) (hbd : ∀ y ∈ unitSquare, |u y - w y| ≤ B) :
    let hmL := mul_pos hL hm
    let ν := gffMeasure (2 * (L * m)) (by positivity)
    let μ := dirHDMeasure m hm L hL lam hlam
    let U := fun ω => L ^ 2 * dirWickLimitRep (L * m) hmL le_rfl hu_m hu_i hu_s ω
    let W := fun ω => L ^ 2 * dirWickLimitRep (L * m) hmL le_rfl hw_m hw_i hw_s ω
    ∫ ω, (U ω - W ω) ^ 4 ∂μ ≤
      (dirHDPartition m hm L hL lam)⁻¹ *
        Real.sqrt (∫ ω, Real.exp (-(2 * (L ^ 2 * lam)) * dirHDActionUnit (L * m) hmL ω) ∂ν) *
        (L ^ 8 * (28 * wickConvConst (2 * (L * m)) 1) ^ 2 * B ^ 4) := by
  intro hmL ν μ U W
  have hsub_s : IntegrableOn (fun x => (u x - w x) ^ 2) unitSquare volume :=
    ((hu_s.add hw_s).const_mul 2).mono' ((hu_m.sub hw_m).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (u x + w x)])
  have hhc := gff_hypercontractivity_dirWick_sub_limit (L * m) hmL 0 le_rfl 4 (by omega)
    (hu_m.sub hw_m) (hu_i.sub hw_i) hsub_s
    ((measurable_dirWickLimitRep _ _ _ _ _ _).sub (measurable_dirWickLimitRep _ _ _ _ _ _))
    (dirWickLimitRep_sub_ae hmL hu_m hu_i hu_s hw_m hw_i hw_s hsub_s)
  have hK0 : ∀ ω, dirWick (L * m) 0 1 (u - w) ω = 0 := fun ω => by
    have hbox0 : posBox2D 0 = ∅ := by ext ⟨a, b⟩; simp [posBox2D]
    rw [dirWick_one_eq_sum (L * m) 0 (hu_m.sub hw_m) (hu_i.sub hw_i), hbox0]; simp
  have hD8_int : Integrable (fun ω => (dirWickLimitRep (L * m) hmL le_rfl hu_m hu_i hu_s ω -
      dirWickLimitRep (L * m) hmL le_rfl hw_m hw_i hw_s ω) ^ 8) ν :=
    hhc.1.congr (Eventually.of_forall fun ω => by dsimp only; rw [hK0, sub_zero, Pi.sub_apply])
  have hsq_int_le : ∫ x in unitSquare, (u - w) x ^ 2 ≤ B ^ 2 := by
    calc ∫ x in unitSquare, (u - w) x ^ 2
        ≤ ∫ _ in unitSquare, B ^ 2 := setIntegral_mono_on hsub_s
          (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) measurableSet_unitSquare
          fun x hx => by rw [Pi.sub_apply, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2
      _ = B ^ 2 := by simp [Measure.real_def]
  have hD8_le : ∫ ω, (dirWickLimitRep (L * m) hmL le_rfl hu_m hu_i hu_s ω -
      dirWickLimitRep (L * m) hmL le_rfl hw_m hw_i hw_s ω) ^ 8 ∂ν ≤
      (28 * wickConvConst (2 * (L * m)) 1 * B ^ 2) ^ 4 := by
    have h1 := hhc.2
    simp only [hK0, sub_zero, Nat.cast_zero, zero_add, inv_one, mul_one, pow_one, Nat.cast_ofNat] at h1
    have hc_nn : 0 ≤ wickConvConst (2 * (L * m)) 1 := wickConvConst_nonneg (2 * (L * m)) (by positivity) 1
    have hbase : 0 ≤ (2 * (4 : ℝ) - 1) * (4 * wickConvConst (2 * (L * m)) 1 * ∫ x in unitSquare, (u - w) x ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hc_nn) (integral_nonneg fun _ => sq_nonneg _))
    refine h1.trans (pow_le_pow_left₀ hbase ?_ 4)
    nlinarith
  have hUW8_int : Integrable (fun ω => ((U ω - W ω) ^ 4) ^ 2) ν :=
    (hD8_int.const_mul (L ^ 16)).congr (Eventually.of_forall fun ω => by dsimp only [U, W]; ring)
  have hE2_int : Integrable (fun ω => (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hmL ω)) ^ 2) ν :=
    (integrable_exp_neg_dirHDActionUnit (L * m) hmL (α := 2 * (L ^ 2 * lam)) (by positivity)).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  rw [integral_dirHDMeasure_eq m hm L hL hlam]
  have hcs := integral_mul_cauchy_schwarz
    (Real.continuous_exp.measurable.comp ((measurable_dirHDActionUnit (L * m) hmL).const_mul (-(L ^ 2 * lam))))
    (((measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _)).sub
      (measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _))).pow_const 4) hE2_int hUW8_int
  have hle_cs : ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hmL ω) * (U ω - W ω) ^ 4 ∂ν ≤
      Real.sqrt (∫ ω, (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hmL ω)) ^ 2 ∂ν) *
        Real.sqrt (∫ ω, ((U ω - W ω) ^ 4) ^ 2 ∂ν) := by
    rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    exact (le_abs_self _).trans ((Real.sqrt_sq (abs_nonneg _)).symm.le.trans (by rw [sq_abs]; exact Real.sqrt_le_sqrt hcs))
  have hE_eq : ∫ ω, (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hmL ω)) ^ 2 ∂ν =
      ∫ ω, Real.exp (-(2 * (L ^ 2 * lam)) * dirHDActionUnit (L * m) hmL ω) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hUW_sqrt : Real.sqrt (∫ ω, ((U ω - W ω) ^ 4) ^ 2 ∂ν) ≤ L ^ 8 * (28 * wickConvConst (2 * (L * m)) 1) ^ 2 * B ^ 4 := by
    have heq : ∫ ω, ((U ω - W ω) ^ 4) ^ 2 ∂ν =
        L ^ 16 * ∫ ω, (dirWickLimitRep (L * m) hmL le_rfl hu_m hu_i hu_s ω -
          dirWickLimitRep (L * m) hmL le_rfl hw_m hw_i hw_s ω) ^ 8 ∂ν := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [U, W]; ring)
    rw [heq]
    have hbd_sq : L ^ 16 * ∫ ω, (dirWickLimitRep (L * m) hmL le_rfl hu_m hu_i hu_s ω -
          dirWickLimitRep (L * m) hmL le_rfl hw_m hw_i hw_s ω) ^ 8 ∂ν ≤
        (L ^ 8 * (28 * wickConvConst (2 * (L * m)) 1) ^ 2 * B ^ 4) ^ 2 := by
      calc L ^ 16 * ∫ ω, (dirWickLimitRep (L * m) hmL le_rfl hu_m hu_i hu_s ω -
            dirWickLimitRep (L * m) hmL le_rfl hw_m hw_i hw_s ω) ^ 8 ∂ν
          ≤ L ^ 16 * (28 * wickConvConst (2 * (L * m)) 1 * B ^ 2) ^ 4 :=
            mul_le_mul_of_nonneg_left hD8_le (by positivity)
        _ = (L ^ 8 * (28 * wickConvConst (2 * (L * m)) 1) ^ 2 * B ^ 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hbd_sq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)))
  rw [hE_eq] at hle_cs
  have hZinv : 0 ≤ (dirHDPartition m hm L hL lam)⁻¹ := inv_nonneg.mpr (dirHDPartition_pos m hm L hL hlam).le
  calc (dirHDPartition m hm L hL lam)⁻¹ *
        ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hmL ω) * (U ω - W ω) ^ 4 ∂ν
      ≤ (dirHDPartition m hm L hL lam)⁻¹ *
          (Real.sqrt (∫ ω, Real.exp (-(2 * (L ^ 2 * lam)) * dirHDActionUnit (L * m) hmL ω) ∂ν) *
            Real.sqrt (∫ ω, ((U ω - W ω) ^ 4) ^ 2 ∂ν)) := mul_le_mul_of_nonneg_left hle_cs hZinv
    _ ≤ (dirHDPartition m hm L hL lam)⁻¹ *
          (Real.sqrt (∫ ω, Real.exp (-(2 * (L ^ 2 * lam)) * dirHDActionUnit (L * m) hmL ω) ∂ν) *
            (L ^ 8 * (28 * wickConvConst (2 * (L * m)) 1) ^ 2 * B ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUW_sqrt (Real.sqrt_nonneg _)) hZinv
    _ = _ := by ring

/-- **Unconditional Exponential Decay of the Wick-Shift Linear Moment (`dirHD_moment_shiftLin_le`):**
for every `m > 0`, `lam > 0`, `L ≥ 4`, and `ε ∈ (0, 1]`,
`∫ (shiftLinDirSquare m hm L hL g_ε)⁴ ∂dirHDMeasure ≤ dirShiftMomentConst m lam * ε ^ (-1/3) * exp(-(L * m))`. -/
theorem dirHD_moment_shiftLin_le {m lam L ε : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hL4 : 4 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let hL : 0 < L := by linarith
    let g := scaledBumpR2 ε hε0
    ∫ ω, (shiftLinDirSquare m hm L hL g ω) ^ 4 ∂dirHDMeasure m hm L hL lam hlam.le ≤
      dirShiftMomentConst m lam * ε ^ (-(1 : ℝ) / 3) * Real.exp (-(L * m)) := by
  intro hL g
  let μ := dirHDMeasure m hm L hL lam hlam.le
  let M : ℝ := dirShiftExpConst m * Real.exp (-(L * m) / 4)
  have hM_nn : 0 ≤ M := mul_nonneg (dirShiftExpConst_pos hm).le (Real.exp_pos _).le
  -- Bound `∫ (phiDirSquare g)⁴ ∂μ` via `dirHDSchwinger_le_torusSchwinger` + `torus_scaled_phi4_moment_le`
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * L)
  let k : ℕ := max k₀ 3
  have hk3 : 3 ≤ k := le_max_right _ _
  have hk_R : 4 * 1 + 2 ≤ 2 ^ k := by
    have : 8 ≤ 2 ^ k := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    omega
  have hLk : L < ((2 ^ k : ℕ) : ℝ) / 2 := by
    have h1 : 2 * L < (k₀ : ℝ) := hk₀
    have h2 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ 3
    have h3 : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hg_supp : g.SupportedIn 1 := scaledBumpR2_supportedIn hε0 hε1
  have hS4_le : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g ω) ^ 4 ∂μ ≤
      Real.sqrt (neuExpBound m (2 * lam) 0) *
        (8 * (diagBumpConst m unitBumpR2.supNorm + farCellSumConst m)) ^ 2 * ε ^ (-(1 : ℝ) / 3) := by
    have hrew_HD : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g ω) ^ 4 ∂μ =
        dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![g, g, g, g] := by
      unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hrew_T : torusSchwinger k hm hlam 4 ![g, g, g, g] =
        ∫ ω, (phiTorusFn k hm g ω) ^ 4 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le := by
      unfold torusSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hle1 := dirHDSchwinger_le_torusSchwinger hm hlam hL (n := 4) hk_R hLk ![g, g, g, g]
      (fun j x => by fin_cases j <;> exact scaledBumpR2_nonneg hε0 x)
      (fun j => by fin_cases j <;> exact hg_supp)
    have htor := torus_scaled_phi4_moment_le hk3 hm hlam unitBumpR2.supNorm_nonneg zero_lt_one hε0 hε1
      (f := g) (scaledBumpR2_nonneg hε0)
      (fun _ hx => scaledBumpR2_eq_zero_outside hε0 hε1 hx) (scaledBumpR2_symm1 hε0) (scaledBumpR2_symm2 hε0)
      (scaledBumpR2_integral_one hε0) (fun x => by rw [one_mul]; exact scaledBumpR2_le hε0 x)
    rw [← hrew_HD, hrew_T] at hle1
    refine hle1.trans (htor.trans_eq ?_)
    ring
  -- Uniformly continuous compactly supported cutoff of `dirWickShiftUnit (L * m)` on `[1/4, 3/4]²`
  have hsupp_g : ∀ y : ℝ × ℝ, dirPullback 0 (0, 0) L g y ≠ 0 →
      y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun y hy => by
    unfold dirPullback unitToDirSquare euclidIsom at hy; simp only [rot2D_zero] at hy
    by_contra hnot; apply hy; apply hg_supp
    simp only [Set.mem_prod, Set.mem_Icc] at hnot; push Not at hnot
    by_cases h1 : y.1 < 1 / 4
    · exact Or.inl (by nlinarith)
    · by_cases h2 : 3 / 4 < y.1
      · exact Or.inr (Or.inl (by nlinarith))
      · push Not at h1 h2; have h3 := hnot ⟨h1, h2⟩
        by_cases h4 : y.2 < 1 / 4
        · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
        · push Not at h4; exact Or.inr (Or.inr (Or.inr (by nlinarith [h3 h4])))
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 5 / 16, by norm_num, by norm_num⟩
  let χ : ℝ × ℝ → ℝ := fun y => b (y.1 - 1 / 2) * b (y.2 - 1 / 2)
  have hχ_cont : Continuous χ :=
    (b.continuous.comp (continuous_fst.sub continuous_const)).mul (b.continuous.comp (continuous_snd.sub continuous_const))
  have hχ_one : ∀ y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4), χ y = 1 := fun y hy => by
    have h1 : b (y.1 - 1 / 2) = 1 := b.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, b]
      rw [abs_le]; exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩)
    have h2 : b (y.2 - 1 / 2) = 1 := b.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, b]
      rw [abs_le]; exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩)
    dsimp only [χ]; rw [h1, h2, mul_one]
  have hχ_supp : ∀ y, y ∉ Set.Icc (3 / 16 : ℝ) (13 / 16) ×ˢ Set.Icc (3 / 16 : ℝ) (13 / 16) → χ y = 0 := fun y hy => by
    simp only [Set.mem_prod, Set.mem_Icc] at hy; push Not at hy; dsimp only [χ]
    by_cases h1 : 5 / 16 ≤ |y.1 - 1 / 2|
    · rw [b.zero_of_le_dist (by simpa [b, Real.dist_eq] using h1), zero_mul]
    · by_cases h2 : 5 / 16 ≤ |y.2 - 1 / 2|
      · rw [b.zero_of_le_dist (x := y.2 - 1 / 2) (by simpa [b, Real.dist_eq] using h2), mul_zero]
      · push Not at h1 h2; exfalso; have ha1 := abs_lt.mp h1; have ha2 := abs_lt.mp h2
        have := hy ⟨by linarith, by linarith⟩ (by linarith); linarith
  let v : ℝ × ℝ → ℝ := fun y => χ y * dirWickShiftUnit (L * m) y
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Ioo (1 / 8 : ℝ) (7 / 8)
    · exact hχ_cont.continuousAt.mul
        ((continuousOn_dirWickShiftUnit_interior (mul_pos hL hm)).continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hy))
    · have hy_out : y ∈ (Set.Icc (3 / 16 : ℝ) (13 / 16) ×ˢ Set.Icc (3 / 16 : ℝ) (13 / 16))ᶜ := fun h =>
        hy ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
      have hopen : IsOpen (Set.Icc (3 / 16 : ℝ) (13 / 16) ×ˢ Set.Icc (3 / 16 : ℝ) (13 / 16))ᶜ :=
        (isClosed_Icc.prod isClosed_Icc).isOpen_compl
      exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hy_out, fun z hz => by
          dsimp only [v]; rw [hχ_supp z hz, zero_mul]⟩)
  have hv_csupp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun y hy => by
      by_contra hnot; exact hy (by dsimp only [v]; rw [hχ_supp y hnot, zero_mul])
  have hv_uc : UniformContinuous v := hv_csupp.uniformContinuous_of_continuous hv_cont
  -- For every `δ > 0` and `η > 0`, bound `∫ (shiftLinDirSquare g)⁴ ∂μ` via smooth approximation
  let I_g : ℝ := ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g ω) ^ 4 ∂μ
  let C_err : ℝ := (dirHDPartition m hm L hL lam)⁻¹ *
      Real.sqrt (∫ ω, Real.exp (-(2 * (L ^ 2 * lam)) * dirHDActionUnit (L * m) (mul_pos hL hm) ω)
        ∂gffMeasure (2 * (L * m)) (by positivity)) *
      (L ^ 8 * (28 * wickConvConst (2 * (L * m)) 1) ^ 2 * (2 * g.supNorm) ^ 4)
  have hstep_δη : ∀ {δ η : ℝ}, 0 < δ → 0 < η →
      ∫ ω, (shiftLinDirSquare m hm L hL g ω) ^ 4 ∂μ ≤
        (1 + δ) ^ 3 * (M + 2 * η) ^ 4 * I_g + (1 + δ⁻¹) ^ 3 * C_err * η ^ 4 := fun {δ η} hδ hη => by
    obtain ⟨w, hw_cd, hw_dist⟩ := hv_uc.exists_contDiff_dist_le hη
    let g_η : TestFnR2 :=
      { toFun := fun x => (w (x.1 / L + 1 / 2, x.2 / L + 1 / 2) + η) * g.toFun x
        contDiff := ((hw_cd.comp ((contDiff_fst.div_const L |>.add contDiff_const).prodMk
          (contDiff_snd.div_const L |>.add contDiff_const))).add contDiff_const).mul g.contDiff
        hasCompactSupport := g.hasCompactSupport.mul_left }
    let g_hi : TestFnR2 :=
      { toFun := fun x => (M + 2 * η) * g.toFun x
        contDiff := contDiff_const.mul g.contDiff
        hasCompactSupport := g.hasCompactSupport.mul_left }
    have hgη_nn : ∀ x, 0 ≤ g_η.toFun x := fun x => by
      by_cases hgx : g.toFun x = 0
      · simp [g_η, hgx]
      · let y : ℝ × ℝ := (x.1 / L + 1 / 2, x.2 / L + 1 / 2)
        have hxy : dirPullback 0 (0, 0) L g y = g.toFun x := by
          unfold dirPullback unitToDirSquare euclidIsom; simp only [rot2D_zero, y]
          congr 1; ext <;> field_simp [hL.ne'] <;> ring
        have hy_box := hsupp_g y (by rw [hxy]; exact hgx)
        have hv_eq : v y = dirWickShiftUnit (L * m) y := by dsimp only [v]; rw [hχ_one y hy_box, one_mul]
        have hdist : |w y - v y| < η := by simpa [Real.dist_eq] using hw_dist y
        have hsh := (dirWickShiftUnit_interior_exp_le hm (L := L) (by linarith) hy_box).1
        have hw_pos : 0 ≤ w y + η := by linarith [(abs_lt.mp hdist).1]
        exact mul_nonneg hw_pos (scaledBumpR2_nonneg hε0 x)
    have hgη_le : ∀ x, g_η.toFun x ≤ g_hi.toFun x := fun x => by
      by_cases hgx : g.toFun x = 0
      · simp [g_η, g_hi, hgx]
      · let y : ℝ × ℝ := (x.1 / L + 1 / 2, x.2 / L + 1 / 2)
        have hxy : dirPullback 0 (0, 0) L g y = g.toFun x := by
          unfold dirPullback unitToDirSquare euclidIsom; simp only [rot2D_zero, y]
          congr 1; ext <;> field_simp [hL.ne'] <;> ring
        have hy_box := hsupp_g y (by rw [hxy]; exact hgx)
        have hv_eq : v y = dirWickShiftUnit (L * m) y := by dsimp only [v]; rw [hχ_one y hy_box, one_mul]
        have hdist : |w y - v y| < η := by simpa [Real.dist_eq] using hw_dist y
        have hsh := (dirWickShiftUnit_interior_exp_le hm (L := L) (by linarith) hy_box).2
        have hw_le : w y + η ≤ M + 2 * η := by linarith [(abs_lt.mp hdist).2]
        exact mul_le_mul_of_nonneg_right hw_le (scaledBumpR2_nonneg hε0 x)
    have hmono : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g_η ω) ^ 4 ∂μ ≤
        (M + 2 * η) ^ 4 * I_g := by
      have h1 := dirHDSchwinger_mono_test hm hlam hL (n := 4) ![g_η, g_η, g_η, g_η] ![g_hi, g_hi, g_hi, g_hi]
        (fun j x => by fin_cases j <;> exact hgη_nn x)
        (fun j x => by fin_cases j <;> exact hgη_le x)
      have hrew1 : dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![g_η, g_η, g_η, g_η] =
          ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g_η ω) ^ 4 ∂μ := by
        unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hrew2 : dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![g_hi, g_hi, g_hi, g_hi] =
          (M + 2 * η) ^ 4 * I_g := by
        unfold dirHDSchwinger; dsimp only [I_g]
        rw [← integral_const_mul]
        have hae_ν := dirWickLimitRep_const_mul_ae (mul_pos hL hm) (M + 2 * η)
          (measurable_dirPullback 0 (0, 0) L g) (integrableOn_dirPullback 0 (0, 0) L g).1
          (integrableOn_dirPullback 0 (0, 0) L g).2
          (measurable_dirPullback 0 (0, 0) L g_hi) (integrableOn_dirPullback 0 (0, 0) L g_hi).1
          (integrableOn_dirPullback 0 (0, 0) L g_hi).2
        have hae_μ : (fun ω => phiDirSquare m hm 0 (0, 0) L hL g_hi ω) =ᵐ[μ]
            fun ω => (M + 2 * η) * phiDirSquare m hm 0 (0, 0) L hL g ω := by
          refine ae_dirHD_of_ae_gff m hm L hL hlam.le (hae_ν.mono fun ω hω => ?_)
          dsimp only [phiDirSquare, phiDirUnit]
          dsimp only at hω
          have hω' : dirWickLimitRep (L * m) (mul_pos hL hm) le_rfl (measurable_dirPullback 0 (0, 0) L g_hi)
              (integrableOn_dirPullback 0 (0, 0) L g_hi).1 (integrableOn_dirPullback 0 (0, 0) L g_hi).2 ω =
            (M + 2 * η) * dirWickLimitRep (L * m) (mul_pos hL hm) le_rfl (measurable_dirPullback 0 (0, 0) L g)
              (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2 ω := hω
          rw [hω']; ring
        refine integral_congr_ae (hae_μ.mono fun ω hω => ?_)
        dsimp only; rw [Fin.prod_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hω]; ring
      rw [hrew1, hrew2] at h1; exact h1
    have hdiff_bd : ∀ y ∈ unitSquare,
        |dirWickShiftUnit (L * m) y * dirPullback 0 (0, 0) L g y - dirPullback 0 (0, 0) L g_η y| ≤
          2 * g.supNorm * η := fun y _ => by
      have hpb_η : dirPullback 0 (0, 0) L g_η y = (w y + η) * dirPullback 0 (0, 0) L g y := by
        unfold dirPullback unitToDirSquare euclidIsom; simp only [rot2D_zero, g_η]
        have h1 : (L * (y.1 - 1 / 2) + 0) / L + 1 / 2 = y.1 := by field_simp [hL.ne']; ring
        have h2 : (L * (y.2 - 1 / 2) + 0) / L + 1 / 2 = y.2 := by field_simp [hL.ne']; ring
        rw [h1, h2]
      rw [hpb_η, ← sub_mul, abs_mul]
      by_cases hgy : dirPullback 0 (0, 0) L g y = 0
      · rw [hgy, abs_zero, mul_zero]; exact mul_nonneg (mul_nonneg (by norm_num) g.supNorm_nonneg) hη.le
      · have hy_box := hsupp_g y hgy
        have hv_eq : v y = dirWickShiftUnit (L * m) y := by dsimp only [v]; rw [hχ_one y hy_box, one_mul]
        have hdist : |dirWickShiftUnit (L * m) y - w y| < η := by
          rw [← hv_eq, abs_sub_comm]; simpa [Real.dist_eq] using hw_dist y
        have h1 : |dirWickShiftUnit (L * m) y - (w y + η)| ≤ 2 * η := by
          calc |dirWickShiftUnit (L * m) y - (w y + η)|
              = |(dirWickShiftUnit (L * m) y - w y) - η| := by ring_nf
            _ ≤ |dirWickShiftUnit (L * m) y - w y| + |η| := abs_sub _ _
            _ ≤ η + η := by rw [abs_of_pos hη]; linarith
            _ = 2 * η := by ring
        have h2 : |dirPullback 0 (0, 0) L g y| ≤ g.supNorm := g.abs_le_supNorm _
        calc |dirWickShiftUnit (L * m) y - (w y + η)| * |dirPullback 0 (0, 0) L g y|
            ≤ (2 * η) * g.supNorm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 2 * g.supNorm * η := by ring
    have hdiff4 := dirHD_diff_pow4_le hm hlam.le hL (dirPullback_shift_L2 hm hL g).1
      (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2
      (measurable_dirPullback 0 (0, 0) L g_η) (integrableOn_dirPullback 0 (0, 0) L g_η).1
      (integrableOn_dirPullback 0 (0, 0) L g_η).2 (mul_nonneg (mul_nonneg (by norm_num) g.supNorm_nonneg) hη.le) hdiff_bd
    have hdiff4' : ∫ ω, (shiftLinDirSquare m hm L hL g ω - phiDirSquare m hm 0 (0, 0) L hL g_η ω) ^ 4 ∂μ ≤
        C_err * η ^ 4 := by
      refine hdiff4.trans_eq ?_; dsimp only [C_err]; rw [mul_pow]; ring
    have hint_S : Integrable (fun ω => (shiftLinDirSquare m hm L hL g ω) ^ 4) μ :=
      integrable_dirHDMeasure_pow_shiftLinDirSquare hm hL hlam.le g 4
    have hint_P : Integrable (fun ω => (phiDirSquare m hm 0 (0, 0) L hL g_η ω) ^ 4) μ :=
      integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le g_η 4
    have hint_D : Integrable (fun ω => (shiftLinDirSquare m hm L hL g ω - phiDirSquare m hm 0 (0, 0) L hL g_η ω) ^ 4) μ :=
      integrable_sub_pow_even 2 (measurable_shiftLinDirSquare m hm L hL g)
        (measurable_phiDirSquare m hm 0 (0, 0) L hL g_η) hint_S hint_P
    have hpt := integral_mono hint_S ((hint_P.const_mul ((1 + δ) ^ 3)).add (hint_D.const_mul ((1 + δ⁻¹) ^ 3)))
      (fun ω => pow_four_le_convex_split hδ _ _)
    dsimp only [Pi.add_apply] at hpt
    rw [integral_add (hint_P.const_mul _) (hint_D.const_mul _), integral_const_mul, integral_const_mul] at hpt
    exact hpt.trans (by
      have h1 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (1 + δ) ^ 3)
      have h2 := mul_le_mul_of_nonneg_left hdiff4' (by positivity : 0 ≤ (1 + δ⁻¹) ^ 3)
      linarith)
  -- Pass `η → 0⁺`, then `δ → 0⁺`
  have hstep_δ : ∀ {δ : ℝ}, 0 < δ →
      ∫ ω, (shiftLinDirSquare m hm L hL g ω) ^ 4 ∂μ ≤ (1 + δ) ^ 3 * M ^ 4 * I_g := fun {δ} hδ => by
    have hlim : Tendsto (fun r : ℕ => (1 + δ) ^ 3 * (M + 2 * ((r : ℝ) + 1)⁻¹) ^ 4 * I_g +
        (1 + δ⁻¹) ^ 3 * C_err * ((r : ℝ) + 1)⁻¹ ^ 4) atTop (𝓝 ((1 + δ) ^ 3 * M ^ 4 * I_g)) := by
      have h0 : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := (((tendsto_const_nhds (x := M)).add (h0.const_mul 2)).pow 4).const_mul ((1 + δ) ^ 3) |>.mul_const I_g
      have h2 := (h0.pow 4).const_mul ((1 + δ⁻¹) ^ 3 * C_err)
      simpa using h1.add h2
    exact ge_of_tendsto hlim (Eventually.of_forall fun r => hstep_δη hδ (by positivity))
  have hfinal : ∫ ω, (shiftLinDirSquare m hm L hL g ω) ^ 4 ∂μ ≤ M ^ 4 * I_g := by
    have hlim : Tendsto (fun r : ℕ => (1 + ((r : ℝ) + 1)⁻¹) ^ 3 * M ^ 4 * I_g) atTop (𝓝 (M ^ 4 * I_g)) := by
      have h0 : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 3).mul_const (M ^ 4)).mul_const I_g
    exact ge_of_tendsto hlim (Eventually.of_forall fun r => hstep_δ (by positivity))
  calc ∫ ω, (shiftLinDirSquare m hm L hL g ω) ^ 4 ∂μ
      ≤ M ^ 4 * I_g := hfinal
    _ ≤ M ^ 4 * (Real.sqrt (neuExpBound m (2 * lam) 0) *
          (8 * (diagBumpConst m unitBumpR2.supNorm + farCellSumConst m)) ^ 2 * ε ^ (-(1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hS4_le (pow_nonneg hM_nn 4)
    _ = dirShiftMomentConst m lam * ε ^ (-(1 : ℝ) / 3) * Real.exp (-(L * m)) := by
        dsimp only [M, dirShiftMomentConst]
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp : (4 : ℕ) * (-(L * m) / 4) = -(L * m) := by push_cast; ring
        rw [hexp]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
