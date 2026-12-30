/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.CellMollifier
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellExpBound

/-!
# Linearity, `L²` Continuity, and Cell-Indicator Embedding for `phiSmeared`

Provides the analytic helpers used to transfer cell-average long-range order to smooth compactly
supported test functions:

1. `gff_phiSmeared_const_mul_ae`, `gff_phiSmeared_add_ae`, `gff_phiSmeared_sub_ae`,
   `gff_phiSmeared_zero_ae`, `gff_phiSmeared_finset_sum_ae`: almost-everywhere linearity of
   `phiSmeared` under `gffMeasure`.
2. `torusGFF_fourth_moment_phiSmeared_le` and `dw_second_moment_phiSmeared_le`: Gaussian 4th-moment
   and interacting `L²(dwMeasure)` continuity bounds in terms of `sup |h|`.
3. `torusEmbed_cellBoxInd_shift_ae` and `gffTranslate_comp_eq`: identification of
   `L² * torusEmbed L (cellBoxInd M (· - c))` with the shifted unit-cell indicator
   `cellInd (M * L) 0 0 (fractPt (· - c / L))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Almost-Everywhere Linearity of `phiSmeared` -/

theorem gff_phiSmeared_const_mul_ae {m : ℝ} (hm : 0 < m) (c : ℝ)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ B)
    (hcg_bd : ∀ y ∈ unitSquare, |c * g y| ≤ |c| * B) :
    phiSmeared m hm (hg_meas.const_mul c) (mul_nonneg (abs_nonneg c) hB) hcg_bd =ᵐ[gffMeasure m hm]
      fun ω => c * phiSmeared m hm hg_meas hB hg_bd ω := by
  have hcm := wickSmearedLimit_const_mul hm le_rfl c hg_meas hB hg_bd
  filter_upwards [phiSmeared_ae_eq m hm (hg_meas.const_mul c) (mul_nonneg (abs_nonneg c) hB) hcg_bd,
    phiSmeared_ae_eq m hm hg_meas hB hg_bd,
    Lp.coeFn_smul c (wickSmearedLimit m hm le_rfl hg_meas hB hg_bd)] with ω h1 h2 h3
  rw [h1, hcm, h3, Pi.smul_apply, smul_eq_mul, ← h2]

theorem gff_phiSmeared_add_ae {m : ℝ} (hm : 0 < m)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbd₁ : ∀ y ∈ unitSquare, |g₁ y| ≤ B₁) (hbd₂ : ∀ y ∈ unitSquare, |g₂ y| ≤ B₂)
    (hbd12 : ∀ y ∈ unitSquare, |(g₁ + g₂) y| ≤ B₁ + B₂) :
    phiSmeared m hm (hg₁.add hg₂) (add_nonneg hB₁ hB₂) hbd12 =ᵐ[gffMeasure m hm]
      fun ω => phiSmeared m hm hg₁ hB₁ hbd₁ ω + phiSmeared m hm hg₂ hB₂ hbd₂ ω := by
  have hadd := wickSmearedLimit_add_ae hm le_rfl hg₁ hg₂ hB₁ hB₂ hbd₁ hbd₂
  filter_upwards [phiSmeared_ae_eq m hm (hg₁.add hg₂) (add_nonneg hB₁ hB₂) hbd12,
    phiSmeared_ae_eq m hm hg₁ hB₁ hbd₁, phiSmeared_ae_eq m hm hg₂ hB₂ hbd₂, hadd] with ω h1 h2 h3 h4
  rw [h1, h4, ← h2, ← h3]

theorem gff_phiSmeared_sub_ae {m : ℝ} (hm : 0 < m)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbd₁ : ∀ y ∈ unitSquare, |g₁ y| ≤ B₁) (hbd₂ : ∀ y ∈ unitSquare, |g₂ y| ≤ B₂)
    (hbd12 : ∀ y ∈ unitSquare, |(fun y => g₁ y - g₂ y) y| ≤ B₁ + B₂) :
    phiSmeared m hm (hg₁.sub hg₂) (add_nonneg hB₁ hB₂) hbd12 =ᵐ[gffMeasure m hm]
      fun ω => phiSmeared m hm hg₁ hB₁ hbd₁ ω - phiSmeared m hm hg₂ hB₂ hbd₂ ω := by
  have hneg_bd : ∀ y ∈ unitSquare, |(-1 : ℝ) * g₂ y| ≤ |-1| * B₂ := fun y hy => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd₂ y hy) (abs_nonneg _)
  have hadd_bd : ∀ y ∈ unitSquare, |(g₁ + fun y => (-1 : ℝ) * g₂ y) y| ≤ B₁ + |-1| * B₂ := fun y hy => by
    dsimp only [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hbd₁ y hy) (hneg_bd y hy))
  have heq : wickSmearedLimit m hm le_rfl (hg₁.sub hg₂) (add_nonneg hB₁ hB₂) hbd12 =
      wickSmearedLimit m hm le_rfl (hg₁.add (hg₂.const_mul (-1))) (add_nonneg hB₁ (mul_nonneg (abs_nonneg _) hB₂)) hadd_bd :=
    wickSmearedLimit_ae_eq_of_ae_test hm le_rfl _ _ _ _ _ _ (Eventually.of_forall fun y => by dsimp [Pi.add_apply]; ring)
  filter_upwards [phiSmeared_ae_eq m hm (hg₁.sub hg₂) (add_nonneg hB₁ hB₂) hbd12,
    phiSmeared_ae_eq m hm (hg₁.add (hg₂.const_mul (-1))) (add_nonneg hB₁ (mul_nonneg (abs_nonneg _) hB₂)) hadd_bd,
    gff_phiSmeared_add_ae hm hg₁ (hg₂.const_mul (-1)) hB₁ (mul_nonneg (abs_nonneg _) hB₂) hbd₁ hneg_bd hadd_bd,
    gff_phiSmeared_const_mul_ae hm (-1) hg₂ hB₂ hbd₂ hneg_bd] with ω h1 h2 h3 h4
  rw [h1, heq, ← h2, h3, h4]; ring

theorem gff_phiSmeared_zero_ae {m : ℝ} (hm : 0 < m)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg0 : ∀ y ∈ unitSquare, |g y| ≤ 0) :
    phiSmeared m hm hg_meas le_rfl hg0 =ᵐ[gffMeasure m hm] fun _ => (0 : ℝ) := by
  have hbd0 : ∀ y ∈ unitSquare, |(0 : ℝ) * g y| ≤ |(0 : ℝ)| * 0 := fun y hy => by simp
  have heq : wickSmearedLimit m hm le_rfl hg_meas le_rfl hg0 =
      wickSmearedLimit m hm le_rfl (hg_meas.const_mul 0) (mul_nonneg (abs_nonneg _) le_rfl) hbd0 :=
    wickSmearedLimit_ae_eq_of_ae_test hm le_rfl _ _ _ _ _ _
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        have hgy : g y = 0 := abs_nonpos_iff.mp (hg0 y hy)
        simp [hgy])
  filter_upwards [phiSmeared_ae_eq m hm hg_meas le_rfl hg0,
    phiSmeared_ae_eq m hm (hg_meas.const_mul 0) (mul_nonneg (abs_nonneg _) le_rfl) hbd0,
    gff_phiSmeared_const_mul_ae hm 0 hg_meas le_rfl hg0 hbd0] with ω h1 h2 h3
  rw [h1, heq, ← h2, h3, zero_mul]

theorem gff_phiSmeared_finset_sum_ae {ι : Type*} (s : Finset ι) {m : ℝ} (hm : 0 < m)
    {g : ι → ℝ × ℝ → ℝ} (hg_m : ∀ i, Measurable (g i)) {w : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_bd : ∀ i, ∀ y ∈ unitSquare, |g i y| ≤ B)
    (hsum_bd : ∀ y ∈ unitSquare, |∑ i ∈ s, w i * g i y| ≤ (∑ i ∈ s, |w i|) * B) :
    phiSmeared m hm (Finset.measurable_sum s fun i _ => (hg_m i).const_mul (w i))
      (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB) hsum_bd =ᵐ[gffMeasure m hm]
      fun ω => ∑ i ∈ s, w i * phiSmeared m hm (hg_m i) hB (hg_bd i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul] at hsum_bd ⊢
    exact gff_phiSmeared_zero_ae hm measurable_const hsum_bd
  | @insert a t hat ih =>
    have hbd_a : ∀ y ∈ unitSquare, |w a * g a y| ≤ |w a| * B := fun y hy => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bd a y hy) (abs_nonneg _)
    have hbd_t : ∀ y ∈ unitSquare, |∑ i ∈ t, w i * g i y| ≤ (∑ i ∈ t, |w i|) * B := fun y hy => by
      calc |∑ i ∈ t, w i * g i y| ≤ ∑ i ∈ t, |w i * g i y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ t, |w i| * B := Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bd i y hy) (abs_nonneg _)
        _ = (∑ i ∈ t, |w i|) * B := (Finset.sum_mul _ _ _).symm
    have hbd_at : ∀ y ∈ unitSquare, |((fun y => w a * g a y) + (fun y => ∑ i ∈ t, w i * g i y)) y| ≤
        |w a| * B + (∑ i ∈ t, |w i|) * B := fun y hy =>
      (abs_add_le _ _).trans (add_le_add (hbd_a y hy) (hbd_t y hy))
    have heq := wickSmearedLimit_ae_eq_of_ae_test hm le_rfl
      (Finset.measurable_sum (insert a t) fun i _ => (hg_m i).const_mul (w i))
      (((hg_m a).const_mul (w a)).add (Finset.measurable_sum t fun i _ => (hg_m i).const_mul (w i)))
      (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB)
      (add_nonneg (mul_nonneg (abs_nonneg _) hB) (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB))
      hsum_bd hbd_at (Eventually.of_forall fun y => by simp [Finset.sum_insert hat])
    filter_upwards [phiSmeared_ae_eq m hm _ _ hsum_bd,
      phiSmeared_ae_eq m hm (((hg_m a).const_mul (w a)).add (Finset.measurable_sum t fun i _ => (hg_m i).const_mul (w i))) _ hbd_at,
      gff_phiSmeared_add_ae hm ((hg_m a).const_mul (w a)) (Finset.measurable_sum t fun i _ => (hg_m i).const_mul (w i))
        (mul_nonneg (abs_nonneg _) hB) (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB) hbd_a hbd_t hbd_at,
      gff_phiSmeared_const_mul_ae hm (w a) (hg_m a) hB (hg_bd a) hbd_a, ih hbd_t] with ω h1 h2 h3 h4 h5
    rw [h1, heq, ← h2, h3, h4, h5, Finset.sum_insert hat]

/-! ### 2. Gaussian 4th-Moment and Interacting `L²` Continuity for `phiSmeared` -/

/-- **Gaussian 4th-Moment Bound on `T²_L`:** for any bounded measurable `h` with `|h| ≤ B` on
`unitSquare`, `∫ (phiSmeared (torusMass L m) (L² h))⁴ ∂torusGFFMeasure L m ≤ 3 exp 2 * (L * B / m)⁴`. -/
theorem torusGFF_fourth_moment_phiSmeared_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : 0 ≤ B) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ B) :
    let hLm : 0 < torusMass L m := torusMass_pos hL hm
    let f : ℝ × ℝ → ℝ := fun y => (L : ℝ) ^ 2 * h y
    let hf_meas : Measurable f := measurable_const.mul hh_meas
    let hf_bd : ∀ y ∈ unitSquare, |f y| ≤ (L : ℝ) ^ 2 * B := fun y hy => by
      dsimp only [f]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) (sq_nonneg _)
    Integrable (fun ω => (phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd ω) ^ 4)
      (torusGFFMeasure L hL m hm) ∧
      ∫ ω, (phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd ω) ^ 4 ∂torusGFFMeasure L hL m hm ≤
        3 * Real.exp 2 * ((L : ℝ) * B / m) ^ 4 := by
  intro hLm f hf_meas hf_bd
  let ν := torusGFFMeasure L hL m hm
  let X := phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd
  rcases hB.eq_or_lt with rfl | hBpos
  · have hzero : X =ᵐ[ν] fun _ => (0 : ℝ) := by
      have hf0 : ∀ y ∈ unitSquare, |f y| ≤ 0 := fun y hy => by simpa using hf_bd y hy
      have heq : wickSmearedLimit (torusMass L m) hLm le_rfl hf_meas (by positivity) hf_bd =
          wickSmearedLimit (torusMass L m) hLm le_rfl hf_meas le_rfl hf0 :=
        wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl _ _ _ _ _ _ (Eventually.of_forall fun _ => rfl)
      filter_upwards [phiSmeared_ae_eq (torusMass L m) hLm hf_meas (by positivity) hf_bd,
        phiSmeared_ae_eq (torusMass L m) hLm hf_meas le_rfl hf0,
        gff_phiSmeared_zero_ae hLm hf_meas hf0] with ω h1 h2 h3
      dsimp only [X]; rw [h1, heq, ← h2, h3]
    have h4 : (fun ω => (X ω) ^ 4) =ᵐ[ν] fun _ => (0 : ℝ) := hzero.mono fun ω hω => by dsimp only at hω ⊢; rw [hω]; norm_num
    refine ⟨(integrable_const (0 : ℝ)).congr h4.symm, ?_⟩
    rw [integral_congr_ae h4, integral_zero]; positivity
  · have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    let t : ℝ := m / ((L : ℝ) * B)
    have ht_pos : 0 < t := by positivity
    have htB_eq : t * B = m / (L : ℝ) := by dsimp [t]; field_simp [hLpos.ne', hBpos.ne']
    have hbd_p : ∀ y ∈ unitSquare, |t * h y| ≤ t * B := fun y hy => by
      rw [abs_mul, abs_of_pos ht_pos]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) ht_pos.le
    have hbd_n : ∀ y ∈ unitSquare, |-t * h y| ≤ t * B := fun y hy => by
      rw [abs_mul, abs_neg, abs_of_pos ht_pos]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) ht_pos.le
    have hmgf_p := torusGFF_exp_two_phiSmeared_le hL hm (hh_meas.const_mul t) (by positivity) hbd_p
    have hmgf_n := torusGFF_exp_two_phiSmeared_le hL hm (hh_meas.const_mul (-t)) (by positivity) hbd_n
    have hexp_val : 2 * ((L : ℝ) ^ 2 * (t * B / m) ^ 2) = 2 := by rw [htB_eq]; field_simp [hLpos.ne', hm.ne']
    rw [hexp_val] at hmgf_p hmgf_n
    have hbd_Lp : ∀ y ∈ unitSquare, |(L : ℝ) ^ 2 * (t * h y)| ≤ (L : ℝ) ^ 2 * (t * B) := fun y hy => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hbd_p y hy) (sq_nonneg _)
    have hbd_Ln : ∀ y ∈ unitSquare, |(L : ℝ) ^ 2 * (-t * h y)| ≤ (L : ℝ) ^ 2 * (t * B) := fun y hy => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hbd_n y hy) (sq_nonneg _)
    have hfp_ae : phiSmeared (torusMass L m) hLm ((hh_meas.const_mul t).const_mul ((L : ℝ) ^ 2))
        (by positivity : 0 ≤ (L : ℝ) ^ 2 * (t * B)) hbd_Lp =ᵐ[ν] fun ω => t * X ω := by
      have hbd_tf : ∀ y ∈ unitSquare, |t * f y| ≤ |t| * ((L : ℝ) ^ 2 * B) := fun y hy => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bd y hy) (abs_nonneg _)
      have heq := wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl ((hh_meas.const_mul t).const_mul ((L : ℝ) ^ 2)) (hf_meas.const_mul t)
        (by positivity) (mul_nonneg (abs_nonneg t) (by positivity)) hbd_Lp hbd_tf
        (Eventually.of_forall fun y => by dsimp only [f]; ring)
      filter_upwards [phiSmeared_ae_eq (torusMass L m) hLm ((hh_meas.const_mul t).const_mul ((L : ℝ) ^ 2)) _ hbd_Lp,
        phiSmeared_ae_eq (torusMass L m) hLm (hf_meas.const_mul t) _ hbd_tf,
        gff_phiSmeared_const_mul_ae hLm t hf_meas (by positivity) hf_bd hbd_tf] with ω h1 h2 h3
      rw [h1, heq, ← h2, h3]
    have hfn_ae : phiSmeared (torusMass L m) hLm ((hh_meas.const_mul (-t)).const_mul ((L : ℝ) ^ 2))
        (by positivity : 0 ≤ (L : ℝ) ^ 2 * (t * B)) hbd_Ln =ᵐ[ν] fun ω => -t * X ω := by
      have hbd_tf : ∀ y ∈ unitSquare, |-t * f y| ≤ |-t| * ((L : ℝ) ^ 2 * B) := fun y hy => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bd y hy) (abs_nonneg _)
      have heq := wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl ((hh_meas.const_mul (-t)).const_mul ((L : ℝ) ^ 2)) (hf_meas.const_mul (-t))
        (by positivity) (mul_nonneg (abs_nonneg (-t)) (by positivity)) hbd_Ln hbd_tf
        (Eventually.of_forall fun y => by dsimp only [f]; ring)
      filter_upwards [phiSmeared_ae_eq (torusMass L m) hLm ((hh_meas.const_mul (-t)).const_mul ((L : ℝ) ^ 2)) _ hbd_Ln,
        phiSmeared_ae_eq (torusMass L m) hLm (hf_meas.const_mul (-t)) _ hbd_tf,
        gff_phiSmeared_const_mul_ae hLm (-t) hf_meas (by positivity) hf_bd hbd_tf] with ω h1 h2 h3
      rw [h1, heq, ← h2, h3]
    have hp_int : Integrable (fun ω => Real.exp (2 * t * X ω)) ν :=
      hmgf_p.1.congr (hfp_ae.mono fun ω hω => by dsimp only at hω ⊢; rw [hω]; ring_nf)
    have hn_int : Integrable (fun ω => Real.exp (-(2 * t * X ω))) ν :=
      hmgf_n.1.congr (hfn_ae.mono fun ω hω => by dsimp only at hω ⊢; rw [hω]; ring_nf)
    have hp_bd : ∫ ω, Real.exp (2 * t * X ω) ∂ν ≤ Real.exp 2 := by
      have hce : ∫ ω, Real.exp (2 * phiSmeared (torusMass L m) hLm ((hh_meas.const_mul t).const_mul ((L : ℝ) ^ 2))
          (by positivity : 0 ≤ (L : ℝ) ^ 2 * (t * B)) hbd_Lp ω) ∂ν = ∫ ω, Real.exp (2 * t * X ω) ∂ν :=
        integral_congr_ae (hfp_ae.mono fun ω hω => congrArg Real.exp (by dsimp only at hω; rw [hω]; ring))
      rw [← hce]; exact hmgf_p.2
    have hn_bd : ∫ ω, Real.exp (-(2 * t * X ω)) ∂ν ≤ Real.exp 2 := by
      have hce : ∫ ω, Real.exp (2 * phiSmeared (torusMass L m) hLm ((hh_meas.const_mul (-t)).const_mul ((L : ℝ) ^ 2))
          (by positivity : 0 ≤ (L : ℝ) ^ 2 * (t * B)) hbd_Ln ω) ∂ν = ∫ ω, Real.exp (-(2 * t * X ω)) ∂ν :=
        integral_congr_ae (hfn_ae.mono fun ω hω => congrArg Real.exp (by dsimp only at hω; rw [hω]; ring))
      rw [← hce]; exact hmgf_n.2
    have hpt : ∀ ω, (X ω) ^ 4 ≤ (3 / (2 * t ^ 4)) * (Real.exp (2 * t * X ω) + Real.exp (-(2 * t * X ω))) := fun ω => by
      have hpow : (2 * t * |X ω|) ^ 4 / 24 ≤ Real.exp (2 * t * |X ω|) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * t * |X ω|) 5
        have hterm : (2 * t * |X ω|) ^ 4 / (4 : ℕ).factorial ≤ ∑ i ∈ Finset.range 5, (2 * t * |X ω|) ^ i / i.factorial :=
          Finset.single_le_sum (f := fun i : ℕ => (2 * t * |X ω|) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) (by norm_num : 4 ∈ Finset.range 5)
        norm_num [Nat.factorial] at hterm; linarith
      have hexp_le : Real.exp (2 * t * |X ω|) ≤ Real.exp (2 * t * X ω) + Real.exp (-(2 * t * X ω)) := by
        rcases le_or_gt 0 (X ω) with hnn | hneg
        · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (-(2 * t * X ω))]
        · rw [abs_of_neg hneg, show 2 * t * -X ω = -(2 * t * X ω) by ring]; linarith [Real.exp_pos (2 * t * X ω)]
      have h4eq : (2 * t * |X ω|) ^ 4 / 24 = (2 * t ^ 4 / 3) * (X ω) ^ 4 := by
        rw [mul_pow, mul_pow, show |X ω| ^ 4 = (X ω) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]; ring
      rw [h4eq] at hpow
      have h1 : (2 * t ^ 4 / 3) * (X ω) ^ 4 ≤ Real.exp (2 * t * X ω) + Real.exp (-(2 * t * X ω)) := hpow.trans hexp_le
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 / (2 * t ^ 4))
      have hcancel : (3 / (2 * t ^ 4)) * ((2 * t ^ 4 / 3) * (X ω) ^ 4) = (X ω) ^ 4 := by field_simp [ht_pos.ne']
      linarith
    have hX4_int : Integrable (fun ω => (X ω) ^ 4) ν :=
      ((hp_int.add hn_int).const_mul (3 / (2 * t ^ 4))).mono'
        ((measurable_phiSmeared _ _ _ _ _).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (X ω) ^ 4)]
          exact hpt ω)
    refine ⟨hX4_int, ?_⟩
    calc ∫ ω, (X ω) ^ 4 ∂ν
        ≤ ∫ ω, (3 / (2 * t ^ 4)) * (Real.exp (2 * t * X ω) + Real.exp (-(2 * t * X ω))) ∂ν :=
          integral_mono hX4_int ((hp_int.add hn_int).const_mul _) hpt
      _ = (3 / (2 * t ^ 4)) * (∫ ω, Real.exp (2 * t * X ω) ∂ν + ∫ ω, Real.exp (-(2 * t * X ω)) ∂ν) := by
          rw [integral_const_mul, integral_add hp_int hn_int]
      _ ≤ (3 / (2 * t ^ 4)) * (Real.exp 2 + Real.exp 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hp_bd hn_bd) (by positivity)
      _ = 3 * Real.exp 2 * ((L : ℝ) * B / m) ^ 4 := by dsimp [t]; field_simp [hLpos.ne', hBpos.ne', hm.ne']; ring

/-- **Interacting `L²` Continuity for `phiSmeared` under `dwMeasure`:** at fixed `(L, m, lam, b, c)`,
there exists `C ≥ 0` (independent of `h` and `B`) such that for every bounded measurable `h` on
`unitSquare` with `|h| ≤ B`, `∫ (phiSmeared (torusMass L m) (L² h))² ∂dwMeasure ≤ C * (L * B / m)²`. -/
theorem dw_second_moment_phiSmeared_le {L : ℕ} (hL : 1 ≤ L) {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (b c : ℝ) :
    let hLm : 0 < torusMass L m := torusMass_pos hL hm
    let μ := dwMeasure (torusMass L m) hLm (torusCoupling L lam) (by unfold torusCoupling; positivity) b c
    ∃ C_dw : ℝ, 0 ≤ C_dw ∧
      ∀ {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : 0 ≤ B) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ B),
        let f : ℝ × ℝ → ℝ := fun y => (L : ℝ) ^ 2 * h y
        let hf_meas : Measurable f := measurable_const.mul hh_meas
        let hf_bd : ∀ y ∈ unitSquare, |f y| ≤ (L : ℝ) ^ 2 * B := fun y hy => by
          dsimp only [f]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) (sq_nonneg _)
        Integrable (fun ω => (phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd ω) ^ 2) μ ∧
          ∫ ω, (phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd ω) ^ 2 ∂μ ≤
            C_dw * ((L : ℝ) * B / m) ^ 2 := by
  intro hLm μ
  have hlamL : 0 < torusCoupling L lam := by unfold torusCoupling; positivity
  have hZpos : 0 < dwPartition (torusMass L m) hLm (torusCoupling L lam) b c :=
    dwPartition_pos (torusMass L m) hLm hlamL b c
  have hW2 := integrable_exp_neg_dwAction (torusMass L m) hLm hlamL b c (by norm_num : (0 : ℝ) ≤ 2)
  let I2 : ℝ := ∫ ω, Real.exp (-2 * dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) ∂gffMeasure (torusMass L m) hLm
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(dwPartition (torusMass L m) hLm (torusCoupling L lam) b c)⁻¹ * Real.sqrt I2 * Real.sqrt (3 * Real.exp 2),
    by positivity, fun {h} hh_meas {B} hB hh_bd => ?_⟩
  intro f hf_meas hf_bd
  let ν := gffMeasure (torusMass L m) hLm
  let X := phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd
  have hX4 := torusGFF_fourth_moment_phiSmeared_le hL hm hh_meas hB hh_bd
  have hX4' : Integrable (fun ω => (X ω) ^ 4) ν ∧ ∫ ω, (X ω) ^ 4 ∂ν ≤ 3 * Real.exp 2 * ((L : ℝ) * B / m) ^ 4 := hX4
  have hprod_int : Integrable (fun ω => Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) * (X ω) ^ 2) ν := by
    refine (hW2.1.add hX4'.1).mono'
      (((Real.continuous_exp.measurable.comp ((measurable_dwAction _ _ _ _ _).neg)).mul
        ((measurable_phiSmeared _ _ _ _ _).pow_const 2))).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), Pi.add_apply]
        have hsq : Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) ^ 2 =
            Real.exp (-2 * dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hx4 : ((X ω) ^ 2) ^ 2 = (X ω) ^ 4 := by ring
        nlinarith [sq_nonneg (Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) - (X ω) ^ 2)])
  have hX2_int_μ : Integrable (fun ω => (X ω) ^ 2) μ := by
    dsimp only [μ]; unfold dwMeasure
    refine ((integrable_withDensity_iff_integrable_smul₀
      (f := fun ω => Real.toNNReal (Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω)))
      (Real.continuous_exp.measurable.comp (measurable_dwAction _ _ _ _ _).neg).real_toNNReal.aemeasurable).mpr
      (hprod_int.congr (Eventually.of_forall fun ω => by
        simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]))).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hX2_int_μ, ?_⟩
  rw [integral_dwMeasure_eq (torusMass L m) hLm hlamL b c]
  have hcs := integral_mul_cauchy_schwarz (μ := ν)
    (Real.continuous_exp.measurable.comp ((measurable_dwAction (torusMass L m) hLm (torusCoupling L lam) b c).neg))
    ((measurable_phiSmeared _ _ _ _ _).pow_const 2)
    (hW2.1.congr (Eventually.of_forall fun ω => by
      dsimp only [Function.comp_apply, Pi.neg_apply]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring))
    (hX4'.1.congr (Eventually.of_forall fun ω => by ring))
  dsimp only [Function.comp_apply, Pi.neg_apply] at hcs
  have hI2_eq : ∫ ω, Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) ^ 2 ∂ν = I2 :=
    integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hX4_eq : ∫ ω, ((X ω) ^ 2) ^ 2 ∂ν = ∫ ω, (X ω) ^ 4 ∂ν := integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [hI2_eq, hX4_eq] at hcs
  have hnn : 0 ≤ ∫ ω, Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) * (X ω) ^ 2 ∂ν :=
    integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hprod_le : ∫ ω, Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) * (X ω) ^ 2 ∂ν ≤
      Real.sqrt I2 * (Real.sqrt (3 * Real.exp 2) * ((L : ℝ) * B / m) ^ 2) := by
    have hsq_le : (∫ ω, Real.exp (-dwAction (torusMass L m) hLm (torusCoupling L lam) b c ω) * (X ω) ^ 2 ∂ν) ^ 2 ≤
        (Real.sqrt I2 * (Real.sqrt (3 * Real.exp 2) * ((L : ℝ) * B / m) ^ 2)) ^ 2 := by
      refine hcs.trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hI2_nn, Real.sq_sqrt (by positivity), show (((L : ℝ) * B / m) ^ 2) ^ 2 = ((L : ℝ) * B / m) ^ 4 by ring]
      exact mul_le_mul_of_nonneg_left hX4'.2 hI2_nn
    nlinarith [mul_nonneg (Real.sqrt_nonneg I2) (mul_nonneg (Real.sqrt_nonneg (3 * Real.exp 2)) (sq_nonneg ((L : ℝ) * B / m)))]
  have hmul := mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hZpos.le)
  linarith

/-! ### 3. `torusEmbed` of Translated `cellBoxInd` and Translation Composition -/

theorem torusEmbed_cellBoxInd_shift_ae {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) (c : ℝ × ℝ)
    (hc1 : |c.1| + 1 ≤ (L : ℝ) / 2) (hc2 : |c.2| + 1 ≤ (L : ℝ) / 2) :
    (fun y => (L : ℝ) ^ 2 * torusEmbed L (fun x => cellBoxInd M (x - c)) y) =ᵐ[volume.restrict unitSquare]
      fun y => cellInd (M * L) 0 0 (fractPt (y.1 - c.1 / (L : ℝ), y.2 - c.2 / (L : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMinv : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by linarith [abs_nonneg c.1]
  have hNinv_lt : (((M * L : ℕ) : ℝ))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; push_cast; nlinarith
  have hz1 : ∀ d : ℝ, volume {y : ℝ × ℝ | y.1 = d} = 0 := fun d => by
    rw [show {y : ℝ × ℝ | y.1 = d} = {d} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : ∀ d : ℝ, volume {y : ℝ × ℝ | y.2 = d} = 0 := fun d => by
    rw [show {y : ℝ × ℝ | y.2 = d} = (Set.univ : Set ℝ) ×ˢ {d} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hcount1 : ∀ r : ℝ, volume {y : ℝ × ℝ | Int.fract (y.1 - c.1 / (L : ℝ)) = r} = 0 := fun r => by
    have hsub : {y : ℝ × ℝ | Int.fract (y.1 - c.1 / (L : ℝ)) = r} ⊆ ⋃ z : ℤ, {y : ℝ × ℝ | y.1 = r + (z : ℝ) + c.1 / (L : ℝ)} := by
      intro y hy; simp only [Set.mem_ofPred_eq] at hy
      exact Set.mem_iUnion.mpr ⟨⌊y.1 - c.1 / (L : ℝ)⌋, by dsimp [Set.mem_ofPred_eq]; rw [← hy, Int.fract]; ring⟩
    exact measure_mono_null hsub (measure_iUnion_null fun z => hz1 _)
  have hcount2 : ∀ r : ℝ, volume {y : ℝ × ℝ | Int.fract (y.2 - c.2 / (L : ℝ)) = r} = 0 := fun r => by
    have hsub : {y : ℝ × ℝ | Int.fract (y.2 - c.2 / (L : ℝ)) = r} ⊆ ⋃ z : ℤ, {y : ℝ × ℝ | y.2 = r + (z : ℝ) + c.2 / (L : ℝ)} := by
      intro y hy; simp only [Set.mem_ofPred_eq] at hy
      exact Set.mem_iUnion.mpr ⟨⌊y.2 - c.2 / (L : ℝ)⌋, by dsimp [Set.mem_ofPred_eq]; rw [← hy, Int.fract]; ring⟩
    exact measure_mono_null hsub (measure_iUnion_null fun z => hz2 _)
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 0 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 0 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 0),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 1 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hcount1 (((M * L : ℕ) : ℝ))⁻¹ : ∀ᵐ y : ℝ × ℝ, Int.fract (y.1 - c.1 / (L : ℝ)) ≠ (((M * L : ℕ) : ℝ))⁻¹),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hcount2 (((M * L : ℕ) : ℝ))⁻¹ : ∀ᵐ y : ℝ × ℝ, Int.fract (y.2 - c.2 / (L : ℝ)) ≠ (((M * L : ℕ) : ℝ))⁻¹)]
    with y hy hy10 hy11 hy20 hy21 hfr1 hfr2
  have h1d : ∀ (t s : ℝ), 0 < t → t < 1 → |s| + 1 ≤ (L : ℝ) / 2 →
      Int.fract (t - s / (L : ℝ)) ≠ (((M * L : ℕ) : ℝ))⁻¹ →
      ((0 ≤ (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) - s ∧
        (if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)) - s ≤ (M : ℝ)⁻¹) ↔
       (0 ≤ Int.fract (t - s / (L : ℝ)) ∧ Int.fract (t - s / (L : ℝ)) < (((M * L : ℕ) : ℝ))⁻¹)) := fun t s ht0 ht1 hs hne => by
    let x := if t ≤ 1 / 2 then (L : ℝ) * t else (L : ℝ) * (t - 1)
    let u := Int.fract (t - s / (L : ℝ))
    have hML : (((M * L : ℕ) : ℝ))⁻¹ = (M : ℝ)⁻¹ / (L : ℝ) := by push_cast; field_simp [hMpos.ne', hLpos.ne']
    constructor
    · rintro ⟨hxa, hxb⟩
      have hratio_nn : 0 ≤ (x - s) / (L : ℝ) := div_nonneg hxa hLpos.le
      have hratio_le : (x - s) / (L : ℝ) ≤ (((M * L : ℕ) : ℝ))⁻¹ := by rw [hML]; exact div_le_div_of_nonneg_right hxb hLpos.le
      have hratio_lt1 : (x - s) / (L : ℝ) < 1 := hratio_le.trans_lt hNinv_lt
      have hu_eq : u = (x - s) / (L : ℝ) := by
        have hmod : ∃ z : ℤ, t - s / (L : ℝ) = (x - s) / (L : ℝ) + (z : ℝ) := by
          dsimp only [x]; split_ifs
          · exact ⟨0, by push_cast; field_simp [hLpos.ne']; ring⟩
          · exact ⟨1, by push_cast; field_simp [hLpos.ne']; ring⟩
        obtain ⟨z, hz⟩ := hmod
        dsimp only [u]; rw [hz, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hratio_nn, hratio_lt1⟩]
      change 0 ≤ u ∧ u < (((M * L : ℕ) : ℝ))⁻¹
      rw [hu_eq]; exact ⟨hratio_nn, lt_of_le_of_ne hratio_le (hu_eq ▸ hne)⟩
    · rintro ⟨hu0, hu1⟩
      let x' := s + (L : ℝ) * u
      have hx'_lt : (L : ℝ) * u < (M : ℝ)⁻¹ := by
        rw [hML] at hu1; rw [mul_comm]; exact (lt_div_iff₀ hLpos).mp hu1
      have hs_ab := abs_le.mp (by linarith : |s| ≤ (L : ℝ) / 2 - 1)
      have hx'_bd : -(L : ℝ) / 2 < x' ∧ x' < (L : ℝ) / 2 := ⟨by dsimp [x']; nlinarith, by dsimp [x']; linarith⟩
      have hx_bd : -(L : ℝ) / 2 < x ∧ x ≤ (L : ℝ) / 2 := by
        dsimp only [x]; split_ifs with hle
        · exact ⟨by nlinarith, by nlinarith⟩
        · push Not at hle; exact ⟨by nlinarith, by nlinarith⟩
      have hmod : ∃ z : ℤ, x - x' = (L : ℝ) * (z : ℝ) := by
        dsimp only [x, x', u]; split_ifs
        · exact ⟨⌊t - s / (L : ℝ)⌋, by rw [Int.fract]; field_simp [hLpos.ne']; ring⟩
        · exact ⟨⌊t - s / (L : ℝ)⌋ - 1, by rw [Int.fract]; push_cast; field_simp [hLpos.ne']; ring⟩
      obtain ⟨z, hz⟩ := hmod
      have hdiff_lt : |x - x'| < (L : ℝ) := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [hz, abs_mul, abs_of_pos hLpos] at hdiff_lt
      have hz1 : |(z : ℝ)| < 1 := by nlinarith
      have hz0 : z = 0 := by
        have ha : (z : ℤ) < 1 := by exact_mod_cast (abs_lt.mp hz1).2
        have hb : (-1 : ℤ) < (z : ℤ) := by exact_mod_cast (abs_lt.mp hz1).1
        omega
      rw [hz0, Int.cast_zero, mul_zero] at hz
      have hxx' : x = x' := by linarith
      change 0 ≤ x - s ∧ x - s ≤ (M : ℝ)⁻¹
      rw [hxx']; dsimp only [x']; exact ⟨by nlinarith, by linarith⟩
  have heq1 := h1d y.1 c.1 (lt_of_le_of_ne hy.1.1 hy10.symm) (lt_of_le_of_ne hy.1.2 hy11) hc1 hfr1
  have heq2 := h1d y.2 c.2 (lt_of_le_of_ne hy.2.1 hy20.symm) (lt_of_le_of_ne hy.2.2 hy21) hc2 hfr2
  dsimp only [torusEmbed, cellBoxInd, cellInd, fractPt]
  simp only [Nat.cast_zero, zero_add, zero_mul, one_mul, one_div]
  have hiff : ((if y.1 ≤ 2⁻¹ then (L : ℝ) * y.1 else (L : ℝ) * (y.1 - 1),
      if y.2 ≤ 2⁻¹ then (L : ℝ) * y.2 else (L : ℝ) * (y.2 - 1)) - c ∈
      Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹)) ↔
      (0 ≤ Int.fract (y.1 - c.1 / (L : ℝ)) ∧ Int.fract (y.1 - c.1 / (L : ℝ)) ≤ ((M * L : ℕ) : ℝ)⁻¹ ∧
       0 ≤ Int.fract (y.2 - c.2 / (L : ℝ)) ∧ Int.fract (y.2 - c.2 / (L : ℝ)) ≤ ((M * L : ℕ) : ℝ)⁻¹) := by
    simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_sub, Prod.snd_sub]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, heq1, heq2]
    exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨a1, a2.le, b1, b2.le⟩,
      fun ⟨a1, a2, b1, b2⟩ => ⟨⟨a1, lt_of_le_of_ne a2 hfr1⟩, ⟨b1, lt_of_le_of_ne b2 hfr2⟩⟩⟩
  by_cases hm : (0 ≤ Int.fract (y.1 - c.1 / (L : ℝ)) ∧ Int.fract (y.1 - c.1 / (L : ℝ)) ≤ ((M * L : ℕ) : ℝ)⁻¹ ∧
      0 ≤ Int.fract (y.2 - c.2 / (L : ℝ)) ∧ Int.fract (y.2 - c.2 / (L : ℝ)) ≤ ((M * L : ℕ) : ℝ)⁻¹)
  · rw [Set.indicator_of_mem (hiff.mpr hm), if_pos hm]; push_cast; ring
  · rw [Set.indicator_of_notMem (fun h => hm (hiff.mp h)), if_neg hm, mul_zero]

theorem gffTranslate_comp_eq (a b : ℝ × ℝ) (ω : GFFSample) :
    gffTranslate a (gffTranslate b ω) = gffTranslate (a.1 + b.1, a.2 + b.2) ω := by
  ext k
  have hneg_pos : ∀ k : ℤ × ℤ, isPosMode2D k → ¬isPosMode2D (-k) := fun ⟨k1, k2⟩ h1 h2 => by
    unfold isPosMode2D at h1 h2; dsimp at h1 h2; omega
  dsimp only [gffTranslate]
  by_cases h1 : isPosMode2D k
  · have h2 : ¬isPosMode2D (-k) := hneg_pos k h1
    simp only [h1, h2, ↓reduceIte, neg_neg]
    have hθ : 2 * Real.pi * ((k.1 : ℝ) * (a.1 + b.1) + (k.2 : ℝ) * (a.2 + b.2)) =
        2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2) + 2 * Real.pi * ((k.1 : ℝ) * b.1 + (k.2 : ℝ) * b.2) := by ring
    have hneg_θ : 2 * Real.pi * (((-k).1 : ℝ) * b.1 + ((-k).2 : ℝ) * b.2) = -(2 * Real.pi * ((k.1 : ℝ) * b.1 + (k.2 : ℝ) * b.2)) := by
      simp; ring
    rw [hθ, Real.cos_add, Real.sin_add]
    have h1a : Real.cos (2 * Real.pi * (((-k).1 : ℝ) * b.1 + ((-k).2 : ℝ) * b.2)) =
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * b.1 + (k.2 : ℝ) * b.2)) := by rw [hneg_θ, Real.cos_neg]
    have h1b : Real.sin (2 * Real.pi * (((-k).1 : ℝ) * b.1 + ((-k).2 : ℝ) * b.2)) =
        -Real.sin (2 * Real.pi * ((k.1 : ℝ) * b.1 + (k.2 : ℝ) * b.2)) := by rw [hneg_θ, Real.sin_neg]
    ring
  · by_cases h2 : isPosMode2D (-k)
    · simp only [h1, h2, ↓reduceIte, neg_neg]
      have hθ : 2 * Real.pi * (((-k).1 : ℝ) * (a.1 + b.1) + ((-k).2 : ℝ) * (a.2 + b.2)) =
          2 * Real.pi * (((-k).1 : ℝ) * a.1 + ((-k).2 : ℝ) * a.2) + 2 * Real.pi * (((-k).1 : ℝ) * b.1 + ((-k).2 : ℝ) * b.2) := by ring
      rw [hθ, Real.cos_add, Real.sin_add]; ring
    · simp only [h1, h2, ↓reduceIte]

end
