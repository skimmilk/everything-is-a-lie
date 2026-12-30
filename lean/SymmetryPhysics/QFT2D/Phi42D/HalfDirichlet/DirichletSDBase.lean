/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletSDObs

/-!
# Continuum Half-Dirichlet Schwinger–Dyson and Master Wick Stein Identities

Passes `dirHD_cutoff_stein_summed` (`DirichletIBPCutoff`) to the continuum UV limit `K → ∞` on
every Dirichlet square `dirSquare 0 (0, 0) L` (`R < L / 2`, `m > 0`, `lam ≥ 0`) to prove:

1. `dirHD_stein_const_mul_pow`, `dirHD_schwinger_dyson_2pt`, `dirHD_schwinger_dyson_4pt`:
   exact continuum Half-Dirichlet 2-point and 4-point Schwinger–Dyson identities.
2. `dirHD_stein_wick_mul_pow`: master continuum Half-Dirichlet Wick Stein identity for all
   `1 ≤ n ≤ 3`, `p : ℕ`, and `f ∈ L²([0, 1]²)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- **Continuum Half-Dirichlet Schwinger–Dyson Identity (`n = 0`, arbitrary `p : ℕ`):**
`E[φ(h)^{p+1}] + 4 lam E[φ(h)^p C_g] = p ⟨g, h⟩ E[φ(h)^{p-1}]`. -/
theorem dirHD_stein_const_mul_pow {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (p : ℕ)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam
    let h := g.massiveLap m
    let Φ := phiDirSquare m hm 0 (0, 0) L hL h
    ∫ ω, (Φ ω) ^ (p + 1) ∂μ + 4 * lam * ∫ ω, (Φ ω) ^ p * hdCubicDirSquare m hm L hL g ω ∂μ =
      (p : ℝ) * TestFnR2.l2Inner g h * ∫ ω, (Φ ω) ^ (p - 1) ∂μ := by
  intro μ h Φ
  have hmL : 0 < L * m := mul_pos hL hm
  let ν := gffMeasure (2 * (L * m)) (by positivity)
  let E_K := fun K ω => Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω)
  let E₀ := fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hmL ω)
  let u := dirPullback 0 (0, 0) L g
  let LLh := fun x => L ^ 2 * dirPullback 0 (0, 0) L h x
  let D_K := fun K ω => L ^ 2 * (dirWick (L * m) K 3 (dirPartialSum K u) ω -
      3 * dirWick (L * m) K 1 (fun x => dirWickShiftUnit (L * m) x * dirPartialSum K u x) ω)
  have h1i : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hW0 : ∀ K ω, dirWick (L * m) K 0 (fun _ => 1) ω = 1 := fun K ω => by
    unfold dirWick; simp [wickPoly, Measure.real_def]
  have hcut : ∀ K, ∫ ω, (E_K K ω * (dirWick (L * m) K 1 LLh ω) ^ (p + 1)) * 1 ∂ν +
      4 * lam * ∫ ω, (E_K K ω * (dirWick (L * m) K 1 LLh ω) ^ p) * D_K K ω ∂ν =
      (p : ℝ) * (L ^ 2 * ∑ j ∈ posBox2D K, dirCoeff u j * dirCoeff (dirPullback 0 (0, 0) L h) j) *
        ∫ ω, (E_K K ω * (dirWick (L * m) K 1 LLh ω) ^ (p - 1)) * 1 ∂ν := fun K => by
    have hst := dirHD_cutoff_stein_summed hL R hLR hm hlam K (n := 0) (by omega) p h1i g hg
    dsimp only at hst
    simp only [hW0, Nat.cast_zero, zero_mul, zero_add, mul_one] at hst
    simpa only [mul_one] using hst
  have hEp1 := tendsto_exp_mul_phiPow_L2q hL hm hlam h (p + 1) 1 le_rfl
  have hEp := tendsto_exp_mul_phiPow_L2q hL hm hlam h p 1 le_rfl
  have hEpm := tendsto_exp_mul_phiPow_L2q hL hm hlam h (p - 1) 1 le_rfl
  dsimp only at hEp1 hEp hEpm
  simp only [mul_one] at hEp1 hEp hEpm
  have hLLh_int : IntegrableOn LLh unitSquare volume := (integrableOn_dirPullback 0 (0, 0) L h).1.const_mul (L ^ 2)
  have hEm : ∀ r K, Measurable (fun ω => E_K K ω * (dirWick (L * m) K 1 LLh ω) ^ r) := fun r K =>
    (Real.continuous_exp.measurable.comp ((measurable_dirHDActionCutoff (L * m) hmL K).const_mul (-(L ^ 2 * lam)))).mul
      ((measurable_dirWick_posBox2D (L * m) K 1 hLLh_int).pow_const r)
  have hE0m : ∀ r, Measurable (fun ω => E₀ ω * (Φ ω) ^ r) := fun r =>
    (Real.continuous_exp.measurable.comp ((measurable_dirHDActionUnit (L * m) hmL).const_mul (-(L ^ 2 * lam)))).mul
      ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const r)
  have hD_m : ∀ K, Measurable (D_K K) := fun K => by
    have hPu : IntegrableOn (dirPartialSum K u) unitSquare volume :=
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hδPu : IntegrableOn (fun x => dirWickShiftUnit (L * m) x * dirPartialSum K u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
        (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _))
        (dirWickShiftUnit_integrableOn_sq hmL).2.1).congr_fun (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    exact ((measurable_dirWick_posBox2D (L * m) K 3 hPu).sub
      ((measurable_dirWick_posBox2D (L * m) K 1 hδPu).const_mul 3)).const_mul (L ^ 2)
  have hD2 : ∀ K, Integrable (fun ω => (D_K K ω) ^ 2) ν := fun K => by
    have hPu : IntegrableOn (dirPartialSum K u) unitSquare volume :=
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hδPu : IntegrableOn (fun x => dirWickShiftUnit (L * m) x * dirPartialSum K u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
        (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _))
        (dirWickShiftUnit_integrableOn_sq hmL).2.1).congr_fun (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    exact (((memLp_dirWick (L * m) hmL K 3 hPu 2 (by simp)).sub
      ((memLp_dirWick (L * m) hmL K 1 hδPu 2 (by simp)).const_mul 3)).const_mul (L ^ 2)).integrable_sq
  have hC2 : Integrable (fun ω => (hdCubicDirSquare m hm L hL g ω) ^ 2) ν := by
    have hc := (tendsto_dirWick_pow2q (L * m) hmL (by omega : 1 ≤ 3) 1 le_rfl (measurable_dirPullback 0 (0, 0) L g)
      (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2
      (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
    have hs := (tendsto_dirWick_pow2q (L * m) hmL (by omega : 1 ≤ 1) 1 le_rfl (dirPullback_shift_L2 hm hL g).1
      (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2
      (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
    simpa only [mul_one, hdCubicDirSquare] using integrable_sub_pow_even 1 (measurable_cubicDirSquare m hm L hL g)
      ((measurable_shiftLinDirSquare m hm L hL g).const_mul 3)
      ((hc.const_mul (L ^ 4)).congr (Eventually.of_forall fun ω => by dsimp only [cubicDirSquare]; rw [mul_one]; ring))
      ((hs.const_mul (9 * L ^ 4)).congr (Eventually.of_forall fun ω => by dsimp only [shiftLinDirSquare]; rw [mul_one]; ring))
  have h0lim : Tendsto (fun _ : ℕ => ∫ _ : GFFSample, ((1 : ℝ) - 1) ^ 2 ∂ν) atTop (nhds 0) := by simp
  have hlim1 := tendsto_integral_mul_of_L2 (hEm (p + 1)) (hE0m (p + 1)) (fun _ => measurable_const) measurable_const
    hEp1.2.1 hEp1.1 (fun _ => integrable_const _) (integrable_const _) hEp1.2.2 h0lim
  have hlim2 := tendsto_integral_mul_of_L2 (hEm p) (hE0m p) hD_m (measurable_hdCubicDirSquare m hm L hL g)
    hEp.2.1 hEp.1 hD2 hC2 hEp.2.2 (tendsto_hdCubic_cutoff_L2 hL R hLR hm g hg)
  have hlim4 := tendsto_integral_mul_of_L2 (hEm (p - 1)) (hE0m (p - 1)) (fun _ => measurable_const) measurable_const
    hEpm.2.1 hEpm.1 (fun _ => integrable_const _) (integrable_const _) hEpm.2.2 h0lim
  have hparseval := tendsto_sum_dirCoeff_mul hL R hLR g h hg (TestFnR2.massiveLap_supportedIn m hg)
  have hgff := tendsto_nhds_unique
    ((hlim1.add (hlim2.const_mul (4 * lam))).congr hcut)
    ((hparseval.const_mul (p : ℝ)).mul hlim4)
  simp only [mul_one, mul_assoc] at hgff
  rw [integral_dirHDMeasure_eq, integral_dirHDMeasure_eq, integral_dirHDMeasure_eq]
  have hmul := congrArg ((dirHDPartition m hm L hL lam)⁻¹ * ·) hgff
  change (dirHDPartition m hm L hL lam)⁻¹ * ∫ ω, E₀ ω * (Φ ω) ^ (p + 1) ∂ν +
      4 * lam * ((dirHDPartition m hm L hL lam)⁻¹ * ∫ ω, E₀ ω * ((Φ ω) ^ p * hdCubicDirSquare m hm L hL g ω) ∂ν) =
    (p : ℝ) * TestFnR2.l2Inner g h * ((dirHDPartition m hm L hL lam)⁻¹ * ∫ ω, E₀ ω * (Φ ω) ^ (p - 1) ∂ν)
  dsimp only [ν]; linarith

/-- **Continuum Half-Dirichlet 2-Point Schwinger–Dyson Identity (`dirHD_schwinger_dyson_2pt`):**
`S₂^{HD}(h, h) + 4 lam E[φ(h) C_g] = ⟨g, h⟩`. -/
theorem dirHD_schwinger_dyson_2pt {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam
    let h := g.massiveLap m
    dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![h, h] +
      4 * lam * ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * hdCubicDirSquare m hm L hL g ω ∂μ =
      TestFnR2.l2Inner g h := by
  intro μ h
  have h1 := dirHD_stein_const_mul_pow hL R hLR hm hlam 1 g hg
  have hS2 : dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![h, h] =
      ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ := by
    unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [Fin.prod_univ_two]; simp [sq]
  simpa [hS2, probReal_univ] using h1

/-- **Continuum Half-Dirichlet 4-Point Schwinger–Dyson Identity (`dirHD_schwinger_dyson_4pt`):**
`S₄^{HD}(h, h, h, h) + 4 lam E[φ(h)³ C_g] = 3 ⟨g, h⟩ S₂^{HD}(h, h)`. -/
theorem dirHD_schwinger_dyson_4pt {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam
    let h := g.massiveLap m
    dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 4 ![h, h, h, h] +
      4 * lam * ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 3 * hdCubicDirSquare m hm L hL g ω ∂μ =
      3 * TestFnR2.l2Inner g h * dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![h, h] := by
  intro μ h
  have h3 := dirHD_stein_const_mul_pow hL R hLR hm hlam 3 g hg
  have hS4 : dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 4 ![h, h, h, h] =
      ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ := by
    unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hS2 : dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![h, h] =
      ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ := by
    unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [Fin.prod_univ_two]; simp [sq]
  simpa [hS4, hS2] using h3

/-- **Continuum Half-Dirichlet Wick Stein Identity (`1 ≤ n ≤ 3`, arbitrary `p : ℕ`, any `f ∈ L²([0, 1]²)`):**
passes `dirHD_cutoff_stein_summed` to `K → ∞` for every `1 ≤ n ≤ 3`. -/
theorem dirHD_stein_wick_mul_pow {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (p : ℕ)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) (hf_int : IntegrableOn f unitSquare volume)
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) unitSquare volume)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let mL := L * m
    let hmL : 0 < mL := mul_pos hL hm
    let μ := dirHDMeasure m hm L hL lam hlam
    let u := dirPullback 0 (0, 0) L g
    let h := g.massiveLap m
    let Φ := phiDirSquare m hm 0 (0, 0) L hL h
    let W := dirWickLimitRep mL hmL hn1 hf_m hf_int hf_sq
    let hfu_m : Measurable (fun x => f x * u x) := hf_m.mul (measurable_dirPullback 0 (0, 0) L g)
    let hfu_int : IntegrableOn (fun x => f x * u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (continuous_dirPullback 0 (0, 0) L g) hf_int).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    let hfu_sq : IntegrableOn (fun x => (f x * u x) ^ 2) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := fun x => (u x) ^ 2) ((continuous_dirPullback 0 (0, 0) L g).pow 2) hf_sq).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    let R_n : GFFSample → ℝ :=
      if h2 : 1 ≤ n - 1 then dirWickLimitRep mL hmL h2 hfu_m hfu_int hfu_sq
      else fun _ => ∫ x in unitSquare, f x * u x
    ∫ ω, (Φ ω) ^ (p + 1) * W ω ∂μ +
      4 * lam * ∫ ω, (Φ ω) ^ p * W ω * hdCubicDirSquare m hm L hL g ω ∂μ =
    (n : ℝ) * ∫ ω, (Φ ω) ^ p * R_n ω ∂μ +
    (p : ℝ) * TestFnR2.l2Inner g h * ∫ ω, (Φ ω) ^ (p - 1) * W ω ∂μ := by
  intro mL hmL μ u h Φ W hfu_m hfu_int hfu_sq R_n
  let ν := gffMeasure (2 * mL) (by positivity)
  let E_K := fun K ω => Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff mL K ω)
  let E₀ := fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit mL hmL ω)
  let LLh := fun x => L ^ 2 * dirPullback 0 (0, 0) L h x
  let D_K := fun K ω => L ^ 2 * (dirWick mL K 3 (dirPartialSum K u) ω -
      3 * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) ω)
  have hLLh_int : IntegrableOn LLh unitSquare volume := (integrableOn_dirPullback 0 (0, 0) L h).1.const_mul (L ^ 2)
  have hEp1 := tendsto_exp_mul_phiPow_L2q hL hm hlam h (p + 1) 1 le_rfl
  have hEp2 := tendsto_exp_mul_phiPow_L2q hL hm hlam h p 2 (by omega)
  have hEp1' := tendsto_exp_mul_phiPow_L2q hL hm hlam h p 1 le_rfl
  have hEpm := tendsto_exp_mul_phiPow_L2q hL hm hlam h (p - 1) 1 le_rfl
  dsimp only at hEp1 hEp2 hEp1' hEpm
  simp only [mul_one, show 2 * 2 = 4 by rfl] at hEp1 hEp2 hEp1' hEpm
  have hW_L2 := tendsto_dirWick_pow2q mL hmL hn1 1 le_rfl hf_m hf_int hf_sq
    (measurable_dirWickLimitRep mL hmL hn1 hf_m hf_int hf_sq) (dirWickLimitRep_ae_eq mL hmL hn1 hf_m hf_int hf_sq)
  have hW_L4 := tendsto_dirWick_pow2q mL hmL hn1 2 (by omega) hf_m hf_int hf_sq
    (measurable_dirWickLimitRep mL hmL hn1 hf_m hf_int hf_sq) (dirWickLimitRep_ae_eq mL hmL hn1 hf_m hf_int hf_sq)
  simp only [mul_one, show 2 * 2 = 4 by rfl] at hW_L2 hW_L4
  have hEm : ∀ r K, Measurable (fun ω => E_K K ω * (dirWick mL K 1 LLh ω) ^ r) := fun r K =>
    (Real.continuous_exp.measurable.comp ((measurable_dirHDActionCutoff mL hmL K).const_mul (-(L ^ 2 * lam)))).mul
      ((measurable_dirWick_posBox2D mL K 1 hLLh_int).pow_const r)
  have hE0m : ∀ r, Measurable (fun ω => E₀ ω * (Φ ω) ^ r) := fun r =>
    (Real.continuous_exp.measurable.comp ((measurable_dirHDActionUnit mL hmL).const_mul (-(L ^ 2 * lam)))).mul
      ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const r)
  have hWm : Measurable W := measurable_dirWickLimitRep mL hmL hn1 hf_m hf_int hf_sq
  have hlim1 := tendsto_integral_mul_of_L2 (hEm (p + 1)) (hE0m (p + 1))
    (fun K => measurable_dirWick_posBox2D mL K n hf_int) hWm
    hEp1.2.1 hEp1.1 (fun K => (memLp_dirWick mL hmL K n hf_int 2 (by simp)).integrable_sq) hW_L2.1
    hEp1.2.2 hW_L2.2
  have hEW_L2 := tendsto_L2_mul_of_L4 (μ := ν) (hEm p) (hE0m p)
    (fun K => measurable_dirWick_posBox2D mL K n hf_int) hWm
    hEp2.2.1 hEp2.1
    (fun K => memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirWick mL hmL K n hf_int) 4 1 (by simp)))
    hW_L4.1 hEp2.2.2 hW_L4.2
  have hD_m : ∀ K, Measurable (D_K K) := fun K => by
    have hPu : IntegrableOn (dirPartialSum K u) unitSquare volume :=
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hδPu : IntegrableOn (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
        (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _))
        (dirWickShiftUnit_integrableOn_sq hmL).2.1).congr_fun (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    exact ((measurable_dirWick_posBox2D mL K 3 hPu).sub
      ((measurable_dirWick_posBox2D mL K 1 hδPu).const_mul 3)).const_mul (L ^ 2)
  have hD2 : ∀ K, Integrable (fun ω => (D_K K ω) ^ 2) ν := fun K => by
    have hPu : IntegrableOn (dirPartialSum K u) unitSquare volume :=
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hδPu : IntegrableOn (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
        (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _))
        (dirWickShiftUnit_integrableOn_sq hmL).2.1).congr_fun (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    exact (((memLp_dirWick mL hmL K 3 hPu 2 (by simp)).sub
      ((memLp_dirWick mL hmL K 1 hδPu 2 (by simp)).const_mul 3)).const_mul (L ^ 2)).integrable_sq
  have hC2 : Integrable (fun ω => (hdCubicDirSquare m hm L hL g ω) ^ 2) ν := by
    have hc := (tendsto_dirWick_pow2q mL hmL (by omega : 1 ≤ 3) 1 le_rfl (measurable_dirPullback 0 (0, 0) L g)
      (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2
      (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
    have hs := (tendsto_dirWick_pow2q mL hmL (by omega : 1 ≤ 1) 1 le_rfl (dirPullback_shift_L2 hm hL g).1
      (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2
      (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
    simpa only [mul_one, hdCubicDirSquare] using integrable_sub_pow_even 1 (measurable_cubicDirSquare m hm L hL g)
      ((measurable_shiftLinDirSquare m hm L hL g).const_mul 3)
      ((hc.const_mul (L ^ 4)).congr (Eventually.of_forall fun ω => by dsimp only [cubicDirSquare]; rw [mul_one]; ring))
      ((hs.const_mul (9 * L ^ 4)).congr (Eventually.of_forall fun ω => by dsimp only [shiftLinDirSquare]; rw [mul_one]; ring))
  have hEW_sq : ∀ K, Integrable (fun ω => ((E_K K ω * (dirWick mL K 1 LLh ω) ^ p) * dirWick mL K n f ω) ^ 2) ν := fun K =>
    (integrable_mul_of_sq' ((hEm p K).pow_const 2) ((measurable_dirWick_posBox2D mL K n hf_int).pow_const 2)
      ((hEp2.2.1 K).congr (Eventually.of_forall fun _ => by ring))
      ((memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirWick mL hmL K n hf_int) 4 1 (by simp))).congr
        (Eventually.of_forall fun _ => by ring))).congr (Eventually.of_forall fun _ => by ring)
  have hEW0_sq : Integrable (fun ω => ((E₀ ω * (Φ ω) ^ p) * W ω) ^ 2) ν :=
    (integrable_mul_of_sq' ((hE0m p).pow_const 2) (hWm.pow_const 2)
      (hEp2.1.congr (Eventually.of_forall fun _ => by ring))
      (hW_L4.1.congr (Eventually.of_forall fun _ => by ring))).congr (Eventually.of_forall fun _ => by ring)
  have hlim2 := tendsto_integral_mul_of_L2
    (fun K => (hEm p K).mul (measurable_dirWick_posBox2D mL K n hf_int)) ((hE0m p).mul hWm)
    hD_m (measurable_hdCubicDirSquare m hm L hL g) hEW_sq hEW0_sq hD2 hC2
    hEW_L2 (tendsto_hdCubic_cutoff_L2 hL R hLR hm g hg)
  have hlim3 : Tendsto (fun K => ∫ ω, (E_K K ω * (dirWick mL K 1 LLh ω) ^ p) *
      dirWick mL K (n - 1) (fun x => f x * dirPartialSum K u x) ω ∂ν) atTop
      (nhds (∫ ω, (E₀ ω * (Φ ω) ^ p) * R_n ω ∂ν)) := by
    by_cases h2 : 1 ≤ n - 1
    · have hRn_eq : R_n = dirWickLimitRep mL hmL h2 hfu_m hfu_int hfu_sq := dif_pos h2
      rw [hRn_eq]
      have hfP : ∀ K, IntegrableOn (fun x => f x * dirPartialSum K u x) unitSquare volume := fun K =>
        (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
          (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)) hf_int).congr_fun
          (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
      have hRn2 := (tendsto_dirWick_pow2q mL hmL h2 1 le_rfl hfu_m hfu_int hfu_sq
        (measurable_dirWickLimitRep mL hmL h2 hfu_m hfu_int hfu_sq)
        (dirWickLimitRep_ae_eq mL hmL h2 hfu_m hfu_int hfu_sq)).1
      exact tendsto_integral_mul_of_L2 (hEm p) (hE0m p)
        (fun K => measurable_dirWick_posBox2D mL K (n - 1) (hfP K))
        (measurable_dirWickLimitRep mL hmL h2 hfu_m hfu_int hfu_sq)
        hEp1'.2.1 hEp1'.1
        (fun K => (memLp_dirWick mL hmL K (n - 1) (hfP K) 2 (by simp)).integrable_sq)
        (by simpa only [mul_one] using hRn2)
        hEp1'.2.2 (tendsto_dirWick_mul_partialSum_L2 hL R hLR hm h2 hf_m hf_int hf_sq g hg)
    · have hn_eq : n - 1 = 0 := by omega
      have hRn_eq : R_n = fun _ => ∫ x in unitSquare, f x * u x := dif_neg h2
      rw [hRn_eq]
      have hW0_eq : ∀ K ω, dirWick mL K (n - 1) (fun x => f x * dirPartialSum K u x) ω =
          ∫ x in unitSquare, f x * dirPartialSum K u x := fun K ω => by
        rw [hn_eq]; unfold dirWick; simp [wickPoly]
      have h0lim : Tendsto (fun _ : ℕ => ∫ _ : GFFSample, ((1 : ℝ) - 1) ^ 2 ∂ν) atTop (nhds 0) := by simp
      have hEp_int : Tendsto (fun K => ∫ ω, (E_K K ω * (dirWick mL K 1 LLh ω) ^ p) * 1 ∂ν) atTop
          (nhds (∫ ω, (E₀ ω * (Φ ω) ^ p) * 1 ∂ν)) :=
        tendsto_integral_mul_of_L2 (hEm p) (hE0m p) (fun _ => measurable_const) measurable_const
          hEp1'.2.1 hEp1'.1 (fun _ => integrable_const _) (integrable_const _) hEp1'.2.2 h0lim
      have hc_lim := tendsto_integral_mul_dirPartialSum hL R hLR hf_int g hg
      simp_rw [hW0_eq]
      have hprod : Tendsto (fun K => ∫ ω, (E_K K ω * (dirWick mL K 1 LLh ω) ^ p) *
          (∫ x in unitSquare, f x * dirPartialSum K u x) ∂ν) atTop
          (nhds ((∫ ω, (E₀ ω * (Φ ω) ^ p) * 1 ∂ν) * ∫ x in unitSquare, f x * u x)) :=
        (hEp_int.mul hc_lim).congr fun K => by
          rw [← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [mul_one])
      simpa only [mul_one, ← integral_mul_const] using hprod
  have hlim4 := tendsto_integral_mul_of_L2 (hEm (p - 1)) (hE0m (p - 1))
    (fun K => measurable_dirWick_posBox2D mL K n hf_int) hWm
    hEpm.2.1 hEpm.1 (fun K => (memLp_dirWick mL hmL K n hf_int 2 (by simp)).integrable_sq) hW_L2.1
    hEpm.2.2 hW_L2.2
  have hparseval := tendsto_sum_dirCoeff_mul hL R hLR g h hg (TestFnR2.massiveLap_supportedIn m hg)
  have hgff := tendsto_nhds_unique
    ((hlim1.add (hlim2.const_mul (4 * lam))).congr fun K => dirHD_cutoff_stein_summed hL R hLR hm hlam K hn3 p hf_int g hg)
    ((hlim3.const_mul (n : ℝ)).add ((hparseval.const_mul (p : ℝ)).mul hlim4))
  rw [integral_dirHDMeasure_eq, integral_dirHDMeasure_eq, integral_dirHDMeasure_eq, integral_dirHDMeasure_eq]
  have hmul := congrArg ((dirHDPartition m hm L hL lam)⁻¹ * ·) hgff
  simp only [Pi.mul_apply] at hmul
  have heq1 : ∫ ω, E₀ ω * ((Φ ω) ^ (p + 1) * W ω) ∂ν = ∫ ω, (E₀ ω * (Φ ω) ^ (p + 1)) * W ω ∂ν :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have heq2 : ∫ ω, E₀ ω * ((Φ ω) ^ p * W ω * hdCubicDirSquare m hm L hL g ω) ∂ν =
      ∫ ω, ((E₀ ω * (Φ ω) ^ p) * W ω) * hdCubicDirSquare m hm L hL g ω ∂ν :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have heq3 : ∫ ω, E₀ ω * ((Φ ω) ^ p * R_n ω) ∂ν = ∫ ω, (E₀ ω * (Φ ω) ^ p) * R_n ω ∂ν :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have heq4 : ∫ ω, E₀ ω * ((Φ ω) ^ (p - 1) * W ω) ∂ν = ∫ ω, (E₀ ω * (Φ ω) ^ (p - 1)) * W ω ∂ν :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  change (dirHDPartition m hm L hL lam)⁻¹ * ∫ ω, E₀ ω * ((Φ ω) ^ (p + 1) * W ω) ∂ν +
      4 * lam * ((dirHDPartition m hm L hL lam)⁻¹ * ∫ ω, E₀ ω * ((Φ ω) ^ p * W ω * hdCubicDirSquare m hm L hL g ω) ∂ν) =
    (n : ℝ) * ((dirHDPartition m hm L hL lam)⁻¹ * ∫ ω, E₀ ω * ((Φ ω) ^ p * R_n ω) ∂ν) +
    (p : ℝ) * TestFnR2.l2Inner g h * ((dirHDPartition m hm L hL lam)⁻¹ * ∫ ω, E₀ ω * ((Φ ω) ^ (p - 1) * W ω) ∂ν)
  rw [heq1, heq2, heq3, heq4]; linarith

end

end SymmetryPhysics.QFT2D.Phi42D
