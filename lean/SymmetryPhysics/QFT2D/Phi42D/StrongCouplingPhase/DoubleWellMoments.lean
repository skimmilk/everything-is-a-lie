/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellUniformExp
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.SchwingerUniform

/-!
# Volume-Uniform Moments and `L^∞`-Equicontinuity for Double-Well `φ⁴₂` Measures

From `doubleWell_exp_phiTorus_uniform_le`, establishes `k`-independent `n`-th moment bounds,
`n`-point correlation bounds, and `L^∞`-equicontinuity for EVERY probability measure
`ν ≤ 2 • doubleWellMeasure (2^k) m lam σ` on `T²_{2^k}` (`σ ≥ dwRescaleThreshold hm hlam`),
simultaneously covering the periodic measure `μ` and its zero-mode sign-conditioned components `μ_±`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Explicit `k`-independent `n`-th moment constant on `[-R, R]²` for `doubleWellMeasure`. -/
def dwMomentConst (m lam σ : ℝ) (R n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (2 * dwExpBoundConst m lam σ R 1)

theorem dwMomentConst_pos (m lam σ : ℝ) (R n : ℕ) : 0 < dwMomentConst m lam σ R n := by
  unfold dwMomentConst
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (mul_pos (by norm_num) (dwExpBoundConst_pos _ _ _ _ _))

private lemma dw_abs_pow_le_factorial_mul_exp (n : ℕ) (x : ℝ) :
    |x| ^ n ≤ (n.factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by
  have h1 : |x| ^ n / (n.factorial : ℝ) ≤ Real.exp |x| := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
  have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp (h1.trans h2) |>.trans_eq (mul_comm _ _)

private lemma ae_of_le_two_smul {ν μ : Measure GFFSample} (hν_le : ν ≤ (2 : ℝ≥0∞) • μ)
    {P : GFFSample → Prop} (h : ∀ᵐ ω ∂μ, P ω) : ∀ᵐ ω ∂ν, P ω := by
  rw [ae_iff] at h ⊢
  have hle : ν {ω | ¬ P ω} ≤ (2 : ℝ≥0∞) * μ {ω | ¬ P ω} := hν_le {ω | ¬ P ω}
  rw [h, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- **Volume-Uniform `n`-th Moment Bound for Every Probability Measure `ν ≤ 2 • doubleWellMeasure`:**
covers `μ = doubleWellMeasure` as well as its zero-mode sign-conditioned components `μ_+`, `μ_-`. -/
theorem doubleWell_phiTorusFn_moment_le_of_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    {ν : Measure GFFSample} [IsProbabilityMeasure ν]
    (hν_le : ν ≤ (2 : ℝ≥0∞) • doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ)
    (f : TestFnR2) (hf : f.SupportedIn R) (n : ℕ) :
    Integrable (fun ω => |phiTorusFn k hm f ω| ^ n) ν ∧
      ∫ ω, |phiTorusFn k hm f ω| ^ n ∂ν ≤ 2 * dwMomentConst m lam σ R n * f.supNorm ^ n := by
  let μ := doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ
  have hmu_moment : Integrable (fun ω => |phiTorusFn k hm f ω| ^ n) μ ∧
      ∫ ω, |phiTorusFn k hm f ω| ^ n ∂μ ≤ dwMomentConst m lam σ R n * f.supNorm ^ n := by
    rcases eq_or_lt_of_le f.supNorm_nonneg with hM0 | hMpos
    · have hf0 : ∀ x, f.toFun x = 0 := (TestFnR2.supNorm_eq_zero_iff f).mp hM0.symm
      have hzero : phiTorusFn k hm f =ᵐ[μ] fun _ => (0 : ℝ) := by
        have hsm := phiTorusFn_smul_ae k hm 0 f
        rw [show (0 : ℝ) • f = f by ext x; rw [TestFnR2.smul_toFun, zero_mul, hf0 x]] at hsm
        exact ae_dw_of_ae_gff (torusMass_pos (pow2_ge_one k) hm) (by unfold torusCoupling; positivity)
          (hsm.mono fun ω hω => by dsimp only at hω; linarith)
      have hae : (fun ω => |phiTorusFn k hm f ω| ^ n) =ᵐ[μ] fun _ => (0 : ℝ) ^ n :=
        hzero.mono fun ω hω => by simp [hω]
      refine ⟨(integrable_const ((0 : ℝ) ^ n)).congr hae.symm, ?_⟩
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, ← hM0]
      cases n with
      | zero =>
        simp only [pow_zero, mul_one]; unfold dwMomentConst dwExpBoundConst
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
        have h1 : 1 ≤ Real.exp (m ^ 2 / (2 * lam)) := Real.one_le_exp (by positivity)
        have h2 : 1 ≤ Real.sqrt neuDwNelsonConst := by
          rw [← Real.sqrt_one]; apply Real.sqrt_le_sqrt
          unfold neuDwNelsonConst nelsonExpBound neuDwLogConst
          exact le_add_of_le_of_nonneg (Real.one_le_exp (by positivity)) (tsum_nonneg fun _ => by positivity)
        have h3 : 1 ≤ Real.exp ((1 / 600 : ℝ) * σ ^ 2) := Real.one_le_exp (by positivity)
        have h4 : 1 ≤ Real.exp ((((2 * R) ^ 2 : ℝ) * 1 / dwRescaleMass) ^ 2) := Real.one_le_exp (sq_nonneg _)
        nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity), mul_le_mul h3 h4 zero_le_one (by positivity)]
      | succ d => simp
    · let f₁ : TestFnR2 := f.supNorm⁻¹ • f
      have hf₁_supp : f₁.SupportedIn R := TestFnR2.supportedIn_smul _ hf
      have hf₁_sn : f₁.supNorm ≤ 1 := f₁.supNorm_le fun x => by
        dsimp only [f₁]; rw [TestFnR2.smul_toFun, abs_mul, abs_of_pos (inv_pos.mpr hMpos)]
        exact (mul_le_mul_of_nonneg_left (f.abs_le_supNorm x) (inv_pos.mpr hMpos).le).trans (by rw [inv_mul_cancel₀ hMpos.ne'])
      have hpos := doubleWell_exp_phiTorus_uniform_le hR hk hm hlam hσ f₁.measurable f₁.supNorm_nonneg f₁.abs_le_supNorm hf₁_supp
      have hneg := doubleWell_exp_phiTorus_uniform_le hR hk hm hlam hσ (-f₁).measurable (-f₁).supNorm_nonneg (-f₁).abs_le_supNorm
        (fun x hx => by simp [hf₁_supp x hx])
      have hneg_ae : phiTorusFn k hm (-f₁) =ᵐ[μ] fun ω => -phiTorusFn k hm f₁ ω := by
        have : -f₁ = (-1 : ℝ) • f₁ := by ext x; simp
        rw [this]
        exact ae_dw_of_ae_gff (torusMass_pos (pow2_ge_one k) hm) (by unfold torusCoupling; positivity)
          ((phiTorusFn_smul_ae k hm (-1) f₁).mono fun ω hω => by linarith)
      have hsc_ae : phiTorusFn k hm f =ᵐ[μ] fun ω => f.supNorm * phiTorusFn k hm f₁ ω := by
        have : f = f.supNorm • f₁ := by ext x; dsimp [f₁]; rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
        conv_lhs => rw [this]
        exact ae_dw_of_ae_gff (torusMass_pos (pow2_ge_one k) hm) (by unfold torusCoupling; positivity)
          (phiTorusFn_smul_ae k hm f.supNorm f₁)
      have hpos_int : Integrable (fun ω => Real.exp (phiTorusFn k hm f₁ ω)) μ := hpos.1
      have hneg_int : Integrable (fun ω => Real.exp (-phiTorusFn k hm f₁ ω)) μ :=
        hneg.1.congr (hneg_ae.mono fun ω hω => by dsimp only [phiTorusFn] at hω ⊢; rw [hω])
      have hdom_int : Integrable (fun ω => f.supNorm ^ n * ((n.factorial : ℝ) * (Real.exp (phiTorusFn k hm f₁ ω) + Real.exp (-phiTorusFn k hm f₁ ω)))) μ :=
        ((hpos_int.add hneg_int).const_mul (n.factorial : ℝ)).const_mul (f.supNorm ^ n)
      have hpt : ∀ᵐ ω ∂μ, ‖|phiTorusFn k hm f ω| ^ n‖ ≤ f.supNorm ^ n * ((n.factorial : ℝ) * (Real.exp (phiTorusFn k hm f₁ ω) + Real.exp (-phiTorusFn k hm f₁ ω))) := by
        filter_upwards [hsc_ae] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) n), hω, abs_mul, abs_of_pos hMpos, mul_pow]
        exact mul_le_mul_of_nonneg_left (dw_abs_pow_le_factorial_mul_exp n _) (pow_nonneg hMpos.le n)
      have hint : Integrable (fun ω => |phiTorusFn k hm f ω| ^ n) μ :=
        hdom_int.mono' ((measurable_phiTorusFn k hm f).abs.pow_const n).aestronglyMeasurable hpt
      refine ⟨hint, ?_⟩
      have hmono : ∀ (B' : ℝ), 0 ≤ B' → B' ≤ 1 → dwExpBoundConst m lam σ R B' ≤ dwExpBoundConst m lam σ R 1 := fun B' hB0 hB1 => by
        unfold dwExpBoundConst
        have hm0 := dwRescaleMass_pos
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB1 (sq_nonneg _)) hm0.le) 2)) (by positivity)
      have hsn_neg : (-f₁).supNorm = f₁.supNorm := by
        have : -f₁ = (-1 : ℝ) • f₁ := by ext x; simp
        rw [this, TestFnR2.supNorm_smul]; simp
      have hbd_pos : ∫ ω, Real.exp (phiTorusFn k hm f₁ ω) ∂μ ≤ dwExpBoundConst m lam σ R 1 :=
        hpos.2.trans (hmono _ f₁.supNorm_nonneg hf₁_sn)
      have hbd_neg : ∫ ω, Real.exp (-phiTorusFn k hm f₁ ω) ∂μ ≤ dwExpBoundConst m lam σ R 1 := by
        rw [← integral_congr_ae (hneg_ae.mono fun ω hω => congrArg Real.exp hω)]
        exact hneg.2.trans (by rw [hsn_neg]; exact hmono _ f₁.supNorm_nonneg hf₁_sn)
      calc ∫ ω, |phiTorusFn k hm f ω| ^ n ∂μ
          ≤ ∫ ω, f.supNorm ^ n * ((n.factorial : ℝ) * (Real.exp (phiTorusFn k hm f₁ ω) + Real.exp (-phiTorusFn k hm f₁ ω))) ∂μ :=
            integral_mono_ae hint hdom_int (hpt.mono fun ω hω => by rwa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) n)] at hω)
        _ = f.supNorm ^ n * ((n.factorial : ℝ) * (∫ ω, Real.exp (phiTorusFn k hm f₁ ω) ∂μ + ∫ ω, Real.exp (-phiTorusFn k hm f₁ ω) ∂μ)) := by
            rw [integral_const_mul, integral_const_mul, integral_add hpos_int hneg_int]
        _ ≤ f.supNorm ^ n * ((n.factorial : ℝ) * (2 * dwExpBoundConst m lam σ R 1)) := by gcongr; linarith
        _ = dwMomentConst m lam σ R n * f.supNorm ^ n := by unfold dwMomentConst; ring
  have hi_ν : Integrable (fun ω => |phiTorusFn k hm f ω| ^ n) ν :=
    (hmu_moment.1.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure hν_le
  refine ⟨hi_ν, ?_⟩
  have hlin : ∫⁻ ω, ENNReal.ofReal (|phiTorusFn k hm f ω| ^ n) ∂ν ≤
      (2 : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (|phiTorusFn k hm f ω| ^ n) ∂μ :=
    (lintegral_mono' hν_le le_rfl).trans_eq (lintegral_smul_measure _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi_ν (Eventually.of_forall fun _ => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hmu_moment.1 (Eventually.of_forall fun _ => by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hlin
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity))).mp hlin
  exact hreal.trans (by nlinarith [hmu_moment.2])

/-- Uniform integrability and `n`-point correlation bound for every probability measure `ν ≤ 2 • μ`. -/
theorem doubleWell_prod_integrable_and_abs_le_of_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    {ν : Measure GFFSample} [IsProbabilityMeasure ν]
    (hν_le : ν ≤ (2 : ℝ≥0∞) • doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ)
    {n : ℕ} (f : Fin n → TestFnR2) (hf : ∀ i, (f i).SupportedIn R) :
    Integrable (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω) ν ∧
      |∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) ω) ∂ν| ≤
        if n = 0 then 1 else 2 * dwMomentConst m lam σ R n * ∑ i : Fin n, (f i).supNorm ^ n := by
  cases n with
  | zero => simp [probReal_univ]
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero d)]
    have hdom_int : Integrable (fun ω => ∑ i : Fin (d + 1), |phiTorusFn k hm (f i) ω| ^ (d + 1)) ν :=
      integrable_finsetSum Finset.univ fun i _ =>
        (doubleWell_phiTorusFn_moment_le_of_le hR hk hm hlam hσ hν_le (f i) (hf i) (d + 1)).1
    have hpt : ∀ ω, |∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω| ≤ ∑ i : Fin (d + 1), |phiTorusFn k hm (f i) ω| ^ (d + 1) := fun ω => by
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1))) (fun i => |phiTorusFn k hm (f i) ω|)
        ⟨⟨0, Nat.succ_pos d⟩, Finset.mem_univ _⟩
      rw [Finset.abs_prod]
      calc ∏ i : Fin (d + 1), |phiTorusFn k hm (f i) ω|
          ≤ ∏ _i : Fin (d + 1), |phiTorusFn k hm (f j) ω| := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => hj i hi
        _ = |phiTorusFn k hm (f j) ω| ^ (d + 1) := by simp
        _ ≤ ∑ i : Fin (d + 1), |phiTorusFn k hm (f i) ω| ^ (d + 1) :=
            Finset.single_le_sum (f := fun i => |phiTorusFn k hm (f i) ω| ^ (d + 1)) (fun _ _ => by positivity) (Finset.mem_univ j)
    have hint : Integrable (fun ω => ∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω) ν :=
      hdom_int.mono' (Finset.measurable_prod _ fun i _ => measurable_phiTorusFn k hm (f i)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
    refine ⟨hint, ?_⟩
    calc |∫ ω, (∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω) ∂ν|
        ≤ ∫ ω, |∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ∑ i : Fin (d + 1), |phiTorusFn k hm (f i) ω| ^ (d + 1) ∂ν := integral_mono hint.abs hdom_int hpt
      _ = ∑ i : Fin (d + 1), ∫ ω, |phiTorusFn k hm (f i) ω| ^ (d + 1) ∂ν :=
          integral_finsetSum Finset.univ fun i _ =>
            (doubleWell_phiTorusFn_moment_le_of_le hR hk hm hlam hσ hν_le (f i) (hf i) (d + 1)).1
      _ ≤ ∑ i : Fin (d + 1), (2 * dwMomentConst m lam σ R (d + 1) * (f i).supNorm ^ (d + 1)) :=
          Finset.sum_le_sum fun i _ => (doubleWell_phiTorusFn_moment_le_of_le hR hk hm hlam hσ hν_le (f i) (hf i) (d + 1)).2
      _ = 2 * dwMomentConst m lam σ R (d + 1) * ∑ i : Fin (d + 1), (f i).supNorm ^ (d + 1) := (Finset.mul_sum _ _ _).symm

/-- **Volume-Uniform `L^∞`-Equicontinuity for Every Probability Measure `ν ≤ 2 • doubleWellMeasure`:**
enables simultaneous diagonal subsequence extension of `μ`, `μ_+`, and `μ_-` to all `TestFnR2`. -/
theorem doubleWell_schwinger_sub_abs_le_of_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    {ν : Measure GFFSample} [IsProbabilityMeasure ν]
    (hν_le : ν ≤ (2 : ℝ≥0∞) • doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ)
    {n : ℕ} (f g : Fin n → TestFnR2) (hf : ∀ i, (f i).SupportedIn R) (hg : ∀ i, (g i).SupportedIn R)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ i, (f i).supNorm ≤ M) (hgM : ∀ i, (g i).supNorm ≤ M) :
    |(∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) ω) ∂ν) - (∫ ω, (∏ i : Fin n, phiTorusFn k hm (g i) ω) ∂ν)| ≤
      if n = 0 then 0 else
        Real.sqrt (2 * dwMomentConst m lam σ R 2) *
          Real.sqrt (2 * dwMomentConst m lam σ R (2 * (n - 1)) * (n - 1 : ℝ) * M ^ (2 * (n - 1)) + 1) *
          (∑ i : Fin n, (f i - g i).supNorm) := by
  cases n with
  | zero => simp
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero d)]
    let μ := doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ
    let hfun : Fin (d + 1) → Fin (d + 1) → TestFnR2 := fun j i => if i < j then g i else f i
    have htele : ∀ ω, (∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω) - (∏ i : Fin (d + 1), phiTorusFn k hm (g i) ω) =
        ∑ j : Fin (d + 1), (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω := fun ω => by
      let P : ℕ → ℝ := fun r => ∏ i : Fin (d + 1), if i.1 < r then phiTorusFn k hm (g i) ω else phiTorusFn k hm (f i) ω
      have hP0 : P 0 = ∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω := by simp [P]
      have hPd : P (d + 1) = ∏ i : Fin (d + 1), phiTorusFn k hm (g i) ω :=
        Finset.prod_congr rfl fun i _ => if_pos i.isLt
      rw [← hP0, ← hPd, ← Finset.sum_range_sub' P (d + 1), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_eq : ∀ (r : ℕ), P r = (if j.1 < r then phiTorusFn k hm (g j) ω else phiTorusFn k hm (f j) ω) *
          ∏ i ∈ Finset.univ.erase j, if i.1 < r then phiTorusFn k hm (g i) ω else phiTorusFn k hm (f i) ω := fun r =>
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hj_eq j.1, hj_eq (j.1 + 1), if_neg (lt_irrefl j.1), if_pos (Nat.lt_succ_self j.1)]
      have hprod_eq : ∀ (r : ℕ), (r = j.1 ∨ r = j.1 + 1) →
          ∏ i ∈ Finset.univ.erase j, (if i.1 < r then phiTorusFn k hm (g i) ω else phiTorusFn k hm (f i) ω) =
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω := fun r hr =>
        Finset.prod_congr rfl fun i hi => by
          have hne' : i.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          dsimp only [hfun]
          rcases hr with rfl | rfl
          · by_cases hlt : i.1 < j.1 <;> [rw [if_pos hlt, if_pos (show i < j from hlt)]; rw [if_neg hlt, if_neg (show ¬ i < j from hlt)]]
          · by_cases hlt : i.1 < j.1 <;> [rw [if_pos (by omega : i.1 < j.1 + 1), if_pos (show i < j from hlt)]; rw [if_neg (by omega : ¬ i.1 < j.1 + 1), if_neg (show ¬ i < j from hlt)]]
      rw [hprod_eq j.1 (Or.inl rfl), hprod_eq (j.1 + 1) (Or.inr rfl), ← sub_mul]
    have hterm_bd : ∀ j : Fin (d + 1),
        Integrable (fun ω => (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω) ν ∧
        |∫ ω, (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω ∂ν| ≤
          Real.sqrt (2 * dwMomentConst m lam σ R 2) *
          Real.sqrt (2 * dwMomentConst m lam σ R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) * (f j - g j).supNorm := fun j => by
      let X : GFFSample → ℝ := fun ω => phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω
      let Y : GFFSample → ℝ := fun ω => ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω
      have hX_ae : X =ᵐ[ν] phiTorusFn k hm (f j - g j) :=
        ae_of_le_two_smul hν_le ((ae_dw_of_ae_gff (torusMass_pos (pow2_ge_one k) hm)
          (by unfold torusCoupling; positivity : 0 < torusCoupling (2 ^ k) lam)
          (phiTorusFn_sub_ae k hm (f j) (g j))).mono fun _ hω => hω.symm)
      have hXm := doubleWell_phiTorusFn_moment_le_of_le hR hk hm hlam hσ hν_le (f j - g j)
        (TestFnR2.supportedIn_sub (hf j) (hg j)) 2
      have hX_sq_int : Integrable (fun ω => X ω ^ 2) ν := hXm.1.congr (hX_ae.symm.mono fun _ hω => by simp only [sq_abs, hω])
      have hX_sq_bd : ∫ ω, X ω ^ 2 ∂ν ≤ 2 * dwMomentConst m lam σ R 2 * (f j - g j).supNorm ^ 2 := by
        rw [integral_congr_ae (hX_ae.mono fun _ hω => by rw [hω, ← sq_abs])]; exact hXm.2
      have hY_meas : Measurable Y := Finset.measurable_prod _ fun i _ => measurable_phiTorusFn k hm (hfun j i)
      have hY_sq : Integrable (fun ω => Y ω ^ 2) ν ∧
          ∫ ω, Y ω ^ 2 ∂ν ≤ 2 * dwMomentConst m lam σ R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1 := by
        cases d with
        | zero =>
          have hY1 : Y = fun _ => 1 := funext fun ω => by
            dsimp [Y]
            have hemp : (Finset.univ.erase j : Finset (Fin 1)) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun i hi => (Finset.mem_erase.mp hi).1 (Subsingleton.elim i j)
            rw [hemp]; simp
          rw [hY1]; refine ⟨by simp, ?_⟩; simp [probReal_univ]
        | succ d' =>
          have hcard : (Finset.univ.erase j : Finset (Fin (d' + 2))).card = d' + 1 := by simp
          have hdom_int : Integrable (fun ω => ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1))) ν :=
            integrable_finsetSum _ fun i _ => (doubleWell_phiTorusFn_moment_le_of_le hR hk hm hlam hσ hν_le (hfun j i)
              (by dsimp [hfun]; split_ifs; exact hg i; exact hf i) (2 * (d' + 1))).1
          have hpt_Y : ∀ ω, Y ω ^ 2 ≤ ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) := fun ω => by
            obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.univ.erase j) (fun i => |phiTorusFn k hm (hfun j i) ω|) (Finset.card_pos.mp (by omega))
            rw [← sq_abs, Finset.abs_prod]
            calc (∏ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω|) ^ 2
                ≤ (∏ _i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i₀) ω|) ^ 2 :=
                  pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => hmax i hi) 2
              _ = |phiTorusFn k hm (hfun j i₀) ω| ^ (2 * (d' + 1)) := by rw [Finset.prod_const, hcard, ← pow_mul, mul_comm]
              _ ≤ ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) :=
                  Finset.single_le_sum (f := fun i => |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1))) (fun _ _ => by positivity) hi₀
          have hYi : Integrable (fun ω => Y ω ^ 2) ν := hdom_int.mono' (hY_meas.pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_Y ω)
          refine ⟨hYi, ?_⟩
          calc ∫ ω, Y ω ^ 2 ∂ν ≤ ∫ ω, ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) ∂ν := integral_mono hYi hdom_int hpt_Y
            _ = ∑ i ∈ Finset.univ.erase j, ∫ ω, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) ∂ν :=
                integral_finsetSum _ fun i _ => (doubleWell_phiTorusFn_moment_le_of_le hR hk hm hlam hσ hν_le (hfun j i)
                  (by dsimp [hfun]; split_ifs; exact hg i; exact hf i) (2 * (d' + 1))).1
            _ ≤ ∑ _i ∈ Finset.univ.erase j, (2 * dwMomentConst m lam σ R (2 * (d' + 1)) * M ^ (2 * (d' + 1))) :=
                Finset.sum_le_sum fun i _ => ((doubleWell_phiTorusFn_moment_le_of_le hR hk hm hlam hσ hν_le (hfun j i)
                  (by dsimp [hfun]; split_ifs; exact hg i; exact hf i) (2 * (d' + 1))).2).trans
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hfun j i).supNorm_nonneg
                    (by dsimp [hfun]; split_ifs; exact hgM i; exact hfM i) _) (by have := dwMomentConst_pos m lam σ R (2 * (d' + 1)); positivity))
            _ = 2 * dwMomentConst m lam σ R (2 * (d' + 1)) * ((d' + 1 : ℕ) : ℝ) * M ^ (2 * (d' + 1)) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
            _ ≤ _ := by linarith
      have hXY_int : Integrable (fun ω => X ω * Y ω) ν :=
        integrable_mul_of_sq ((measurable_phiTorusFn k hm (f j)).sub (measurable_phiTorusFn k hm (g j))) hY_meas
          (by simpa only [sq_abs] using hX_sq_int) (by simpa only [sq_abs] using hY_sq.1)
      have hcs := integral_mul_cauchy_schwarz ((measurable_phiTorusFn k hm (f j)).sub (measurable_phiTorusFn k hm (g j)))
        hY_meas hX_sq_int hY_sq.1
      refine ⟨hXY_int, ?_⟩
      have hmc2 := dwMomentConst_pos m lam σ R 2
      have hY_rhs_nn : 0 ≤ 2 * dwMomentConst m lam σ R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1 := by
        have := dwMomentConst_pos m lam σ R (2 * d); positivity
      have hsq_le : |∫ ω, X ω * Y ω ∂ν| ^ 2 ≤
          (Real.sqrt (2 * dwMomentConst m lam σ R 2) *
            Real.sqrt (2 * dwMomentConst m lam σ R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) * (f j - g j).supNorm) ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hY_rhs_nn]
        calc (∫ ω, X ω * Y ω ∂ν) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂ν) * (∫ ω, Y ω ^ 2 ∂ν) := hcs
          _ ≤ (2 * dwMomentConst m lam σ R 2 * (f j - g j).supNorm ^ 2) *
                (2 * dwMomentConst m lam σ R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) :=
              mul_le_mul hX_sq_bd hY_sq.2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
          _ = _ := by ring
      nlinarith [abs_nonneg (∫ ω, X ω * Y ω ∂ν), mul_nonneg (mul_nonneg (Real.sqrt_nonneg (2 * dwMomentConst m lam σ R 2))
        (Real.sqrt_nonneg (2 * dwMomentConst m lam σ R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1))) (f j - g j).supNorm_nonneg]
    have hdiff : (∫ ω, (∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω) ∂ν) -
        (∫ ω, (∏ i : Fin (d + 1), phiTorusFn k hm (g i) ω) ∂ν) =
        ∑ j : Fin (d + 1), ∫ ω, (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω ∂ν := by
      rw [← integral_sub (doubleWell_prod_integrable_and_abs_le_of_le hR hk hm hlam hσ hν_le f hf).1
          (doubleWell_prod_integrable_and_abs_le_of_le hR hk hm hlam hσ hν_le g hg).1,
        ← integral_finsetSum Finset.univ fun j _ => (hterm_bd j).1]
      exact integral_congr_ae (Eventually.of_forall htele)
    rw [hdiff]
    calc |∑ j : Fin (d + 1), _|
        ≤ ∑ j : Fin (d + 1), |∫ ω, (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
            ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω ∂ν| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (d + 1), (Real.sqrt (2 * dwMomentConst m lam σ R 2) *
            Real.sqrt (2 * dwMomentConst m lam σ R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) * (f j - g j).supNorm) :=
          Finset.sum_le_sum fun j _ => (hterm_bd j).2
      _ = _ := by rw [← Finset.mul_sum]; simp

end

end SymmetryPhysics.QFT2D.Phi42D
