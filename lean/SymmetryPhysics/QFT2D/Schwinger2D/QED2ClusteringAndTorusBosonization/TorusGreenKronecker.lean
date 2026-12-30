/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.LaplaceGaussianFourier

/-!
# Exact Kronecker Heat-Kernel Integral for the 2D Massless Torus Green's Function

Proves the exact Kronecker heat-kernel integral identity on every rectangular torus `T²(L₁, L₂)`
(`L₁, L₂ > 0`) for EVERY `d ∉ L₁ ℤ × L₂ ℤ`:
`torusMasslessGreen L₁ L₂ d = ∫ t in Set.Ioi 0, (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂))`,
together with integrability on `(0, ∞)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

private lemma integrableOn_tsum_of_lintegral_ne_top {ι : Type*} [Countable ι]
    {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) (volume.restrict s))
    (hne : (∑' i, ∫⁻ t in s, ‖f i t‖ₑ) ≠ ⊤) :
    IntegrableOn (fun t => ∑' i, f i t) s volume := by
  refine ⟨AEStronglyMeasurable.tsum hf, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ hne.lt_top
  calc ∫⁻ t in s, ‖∑' i, f i t‖ₑ
      ≤ ∫⁻ t in s, ∑' i, ‖f i t‖ₑ := lintegral_mono fun t => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ t in s, ‖f i t‖ₑ := lintegral_tsum fun i => (hf i).enorm

private lemma torusHeatKernel_shift_int {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (d : ℝ × ℝ) (n₁ n₂ : ℤ) (t : ℝ) :
    torusHeatKernel L₁ L₂ (d.1 + (n₁ : ℝ) * L₁, d.2 + (n₂ : ℝ) * L₂) t =
      torusHeatKernel L₁ L₂ d t := by
  unfold torusHeatKernel
  congr 1; refine tsum_congr fun k => ?_; congr 1
  have harg : 2 * Real.pi * ((k.1 : ℝ) * (d.1 + (n₁ : ℝ) * L₁) / L₁ + (k.2 : ℝ) * (d.2 + (n₂ : ℝ) * L₂) / L₂) =
      2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂) +
        ((k.1 * n₁ + k.2 * n₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma torusMasslessGreen_shift_fst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (m : ℤ) (p : ℝ × ℝ) :
    torusMasslessGreen L₁ L₂ (p.1 + (m : ℝ) * L₁, p.2) = torusMasslessGreen L₁ L₂ p := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : p.1 + (((k : ℤ) + 1 : ℤ) : ℝ) * L₁ = (p.1 + ((k : ℤ) : ℝ) * L₁) + L₁ := by push_cast; ring
    rw [heq, (torusMasslessGreen_periodic hL₁ hL₂ (p.1 + ((k : ℤ) : ℝ) * L₁, p.2)).1, ih]
  | pred k ih =>
    have hback := (torusMasslessGreen_periodic hL₁ hL₂ (p.1 + (((-k - 1 : ℤ) : ℝ)) * L₁, p.2)).1
    have heq : p.1 + (((-k - 1 : ℤ) : ℝ)) * L₁ + L₁ = p.1 + ((-k : ℤ) : ℝ) * L₁ := by push_cast; ring
    rw [heq, ih] at hback; exact hback.symm

private lemma torusMasslessGreen_shift_int {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (d : ℝ × ℝ) (n₁ n₂ : ℤ) :
    torusMasslessGreen L₁ L₂ (d.1 + (n₁ : ℝ) * L₁, d.2 + (n₂ : ℝ) * L₂) =
      torusMasslessGreen L₁ L₂ d := by
  have h2 : torusMasslessGreen L₁ L₂ (d.1 + (n₁ : ℝ) * L₁, d.2 + (n₂ : ℝ) * L₂) =
      torusMasslessGreen L₁ L₂ (d.1 + (n₁ : ℝ) * L₁, d.2) := by
    rw [torusMasslessGreen_modular_S hL₁ hL₂ (d.1 + (n₁ : ℝ) * L₁, d.2 + (n₂ : ℝ) * L₂),
      torusMasslessGreen_modular_S hL₁ hL₂ (d.1 + (n₁ : ℝ) * L₁, d.2)]
    exact torusMasslessGreen_shift_fst hL₂ hL₁ n₂ (d.2, d.1 + (n₁ : ℝ) * L₁)
  exact h2.trans (torusMasslessGreen_shift_fst hL₁ hL₂ n₁ d)

private lemma heatKernel1D_split_nat {L : ℝ} (hL : 0 < L) (d : ℝ) {t : ℝ} (ht : 0 < t) :
    heatKernel1D L d t =
      1 / L + ∑' m : ℕ, (2 / L) * Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (d / L)) := by
  unfold heatKernel1D
  rw [tsum_int_eq_zero_add_tsum_pnat (summable_heatKernel1D_terms hL d ht)]
  have h0 : Real.exp (-(2 * Real.pi * ((0 : ℤ) : ℝ) / L) ^ 2 * t) *
      Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * d / L) = 1 := by simp
  have hp1 : (∑' n : ℕ+, Real.exp (-(2 * Real.pi * (((n : ℕ) : ℤ) : ℝ) / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * (((n : ℕ) : ℤ) : ℝ) * d / L)) =
      ∑' m : ℕ, Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (d / L)) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun m => ?_
    have hcoe : ((((Equiv.pnatEquivNat.symm m : ℕ+) : ℕ) : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      simp [Equiv.pnatEquivNat]
    rw [hcoe]; congr 2; ring
  have hp2 : (∑' n : ℕ+, Real.exp (-(2 * Real.pi * ((-((n : ℕ) : ℤ) : ℤ) : ℝ) / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * ((-((n : ℕ) : ℤ) : ℤ) : ℝ) * d / L)) =
      ∑' m : ℕ, Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (d / L)) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun m => ?_
    have hcoe : ((-(((Equiv.pnatEquivNat.symm m : ℕ+) : ℕ) : ℤ) : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by
      simp [Equiv.pnatEquivNat]
    rw [hcoe]
    have h1 : -(2 * Real.pi * -((m + 1 : ℕ) : ℝ) / L) ^ 2 * t = -(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 * t := by ring
    have h2 : 2 * Real.pi * -((m + 1 : ℕ) : ℝ) * d / L = -(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (d / L)) := by ring
    rw [h1, h2, Real.cos_neg]
  rw [h0, hp1, hp2, mul_add, mul_add, mul_one, add_assoc, ← two_mul, ← mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun m => by ring

private lemma integral_g0_strip {L₁ L₂ d₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hd2_pos : 0 < d₂) (hd2_lt : d₂ < L₂) :
    let g0 : ℝ → ℝ := fun t => (1 / L₁) * (heatKernel1D L₂ d₂ t - 1 / L₂)
    IntegrableOn g0 (Set.Ioi (0 : ℝ)) volume ∧
    4 * Real.pi * ∫ t in Set.Ioi (0 : ℝ), g0 t =
      2 * Real.pi * (L₂ / L₁) * ((d₂ / L₂) ^ 2 - (d₂ / L₂) + 1 / 6) := by
  intro g0
  set y : ℝ := d₂ / L₂
  have hy0 : 0 < y := div_pos hd2_pos hL₂
  have hy1 : y < 1 := (div_lt_one hL₂).mpr hd2_lt
  let h0m : ℕ → ℝ → ℝ := fun m t =>
    (2 / (L₁ * L₂)) * Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₂) ^ 2 * t) *
      Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)
  have hg0_eq : ∀ t ∈ Set.Ioi (0 : ℝ), g0 t = ∑' m : ℕ, h0m m t := fun t ht => by
    dsimp [g0]; rw [heatKernel1D_split_nat hL₂ d₂ ht, add_sub_cancel_left, ← tsum_mul_left]
    refine tsum_congr fun m => by dsimp [h0m, y]; ring
  have hh0m_lin : ∀ m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖h0m m t‖ₑ ≤
      ENNReal.ofReal ((L₂ / (2 * Real.pi ^ 2 * L₁)) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun m => by
    set lam : ℝ := (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₂) ^ 2
    have hlam : 0 < lam := by dsimp [lam]; positivity
    have hint_exp : IntegrableOn (fun t : ℝ => (2 / (L₁ * L₂)) * Real.exp (-lam * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).const_mul _
    calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖h0m m t‖ₑ
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ‖(2 / (L₁ * L₂)) * Real.exp (-lam * t)‖ₑ := by
          refine lintegral_mono fun t => ?_
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_; dsimp [h0m, lam]
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), (2 / (L₁ * L₂)) * Real.exp (-lam * t)) := by
          rw [← ofReal_integral_norm_eq_lintegral_enorm hint_exp]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => Real.norm_of_nonneg (by positivity)
      _ = ENNReal.ofReal ((L₂ / (2 * Real.pi ^ 2 * L₁)) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          congr 1
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -lam < 0) 0]
          simp only [mul_zero, Real.exp_zero]; dsimp [lam]; field_simp [hL₁.ne', hL₂.ne', Real.pi_ne_zero]
  have hsum_bd : Summable (fun m : ℕ => (L₂ / (2 * Real.pi ^ 2 * L₁)) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    refine Summable.mul_left _ ?_
    rw [summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1]
    exact Real.summable_nat_pow_inv.mpr (by norm_num)
  have hne_top : (∑' m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖h0m m t‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hh0m_lin)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_bd]; exact ENNReal.ofReal_ne_top
  refine ⟨(integrableOn_tsum_of_lintegral_ne_top
      (fun m => (by dsimp [h0m]; fun_prop : Continuous _).aestronglyMeasurable) hne_top).congr_fun
      (fun t ht => (hg0_eq t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hg0_eq,
    integral_tsum (fun m => (by dsimp [h0m]; fun_prop : Continuous _).aestronglyMeasurable) hne_top]
  have hterm_int : ∀ m : ℕ, ∫ t in Set.Ioi (0 : ℝ), h0m m t =
      (L₂ / (2 * Real.pi ^ 2 * L₁)) * (Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) / ((m + 1 : ℕ) : ℝ) ^ 2) := fun m => by
    set lam : ℝ := (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₂) ^ 2
    have hlam : 0 < lam := by dsimp [lam]; positivity
    have hrew : h0m m = fun t => ((2 / (L₁ * L₂)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)) * Real.exp (-lam * t) :=
      funext fun t => by dsimp [h0m, lam]; ring
    rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by linarith : -lam < 0) 0]
    simp only [mul_zero, Real.exp_zero]; dsimp [lam]; field_simp [hL₁.ne', hL₂.ne', Real.pi_ne_zero]
  simp_rw [hterm_int, tsum_mul_left]
  have hshift0 : (∑' m : ℕ, Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) / ((m + 1 : ℕ) : ℝ) ^ 2) =
      ∑' n : ℕ, Real.cos (2 * Real.pi * (n : ℝ) * y) / (n : ℝ) ^ 2 := by
    have hs : Summable (fun n : ℕ => Real.cos (2 * Real.pi * (n : ℝ) * y) / (n : ℝ) ^ 2) :=
      (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero ⟨hy0.le, hy1.le⟩).summable.congr fun n => by ring
    rw [hs.tsum_eq_zero_add]; simp
  rw [hshift0, tsum_cos_div_sq ⟨hy0.le, hy1.le⟩]
  field_simp [hL₁.ne', Real.pi_ne_zero]; ring

private lemma integral_gm_strip {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (d₁ : ℝ) {d₂ : ℝ} (hd2_pos : 0 < d₂) (hd2_lt : d₂ < L₂) (m : ℕ) :
    let ρ : ℝ := L₂ / L₁
    let x : ℝ := d₁ / L₁
    let y : ℝ := d₂ / L₂
    let gm : ℝ → ℝ := fun t =>
      (2 / L₁) * Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₁) ^ 2 * t) *
        Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) * heatKernel1D L₂ d₂ t
    (∫⁻ t in Set.Ioi (0 : ℝ), ‖gm t‖ₑ) ≤
      ENNReal.ofReal ((1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ))) *
        ((Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y) +
          Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y))) /
          (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))))) ∧
    4 * Real.pi * ∫ t in Set.Ioi (0 : ℝ), gm t =
      (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + y)) +
         ∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y))) := by
  intro ρ x y gm
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hy0 : 0 < y := div_pos hd2_pos hL₂
  have hy1 : y < 1 := (div_lt_one hL₂).mpr hd2_lt
  set a : ℝ := 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₁
  have ha : 0 < a := by dsimp [a]; positivity
  let f : ℤ → ℝ → ℝ := fun n t =>
    (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(a ^ 2) * t - (d₂ + (n : ℝ) * L₂) ^ 2 / (4 * t))
  have hf_pos : ∀ n : ℤ, 0 < |d₂ + (n : ℝ) * L₂| := fun n => by
    rw [abs_pos]; intro h0
    have hn : (n : ℝ) = -y := by dsimp [y]; field_simp [hL₂.ne']; linarith
    have h1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
    have h2 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
    omega
  have hf_int : ∀ n : ℤ, ∫ t in Set.Ioi (0 : ℝ), f n t = Real.exp (-(a * |d₂ + (n : ℝ) * L₂|)) / (2 * a) := fun n => by
    have hfun : f n = fun t : ℝ =>
        (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(a ^ 2) * t - |d₂ + (n : ℝ) * L₂| ^ 2 / (4 * t)) :=
      funext fun t => by dsimp [f]; rw [sq_abs]
    rw [hfun]; exact integral_inv_sqrt_exp_neg_quad ha (hf_pos n)
  have hf_integrable : ∀ n : ℤ, IntegrableOn (f n) (Set.Ioi (0 : ℝ)) volume := fun n => by
    by_contra hni; have h0 := integral_undef hni
    rw [hf_int n] at h0; exact (div_pos (Real.exp_pos _) (by positivity)).ne' h0
  have hq1 : Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) by positivity])
  have hsum_pos : Summable (fun n : ℕ => Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + y))) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hq1).mul_left
      (Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y))).congr fun n => by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hsum_neg : Summable (fun n : ℕ => Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y))) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hq1).mul_left
      (Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y)))).congr fun n => by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hsum_int : Summable (fun n : ℤ => Real.exp (-(a * |d₂ + (n : ℝ) * L₂|)) / (2 * a)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine (hsum_pos.div_const (2 * a)).congr fun n => ?_
      congr 2; rw [abs_of_nonneg (by positivity)]; dsimp [a, ρ, y]; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
    · rw [← summable_nat_add_iff (f := fun n : ℕ => Real.exp (-(a * |d₂ + ((-((n : ℕ) : ℤ) : ℤ) : ℝ) * L₂|)) / (2 * a)) 1]
      refine (hsum_neg.div_const (2 * a)).congr fun n => ?_
      congr 2
      have hle : d₂ + ((-(((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * L₂ ≤ 0 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_nonpos hle]; dsimp [a, ρ, y]; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
  have hf_ne_top : (∑' n : ℤ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ) ≠ ⊤ := by
    have hlin : ∀ n : ℤ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ =
        ENNReal.ofReal (Real.exp (-(a * |d₂ + (n : ℝ) * L₂|)) / (2 * a)) := fun n => by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hf_integrable n)]
      congr 1; rw [setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]; exact hf_int n
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_int]; exact ENNReal.ofReal_ne_top
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), Real.exp (-(a ^ 2) * t) * heatKernel1D L₂ d₂ t = ∑' n : ℤ, f n t :=
    fun t ht => by
      rw [heatKernel1D_eq_poisson hL₂ d₂ ht, ← mul_assoc, ← tsum_mul_left]
      refine tsum_congr fun n => ?_; dsimp [f]
      calc Real.exp (-(a ^ 2) * t) * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(d₂ + (n : ℝ) * L₂) ^ 2 / (4 * t))
          = (1 / Real.sqrt (4 * Real.pi * t)) * (Real.exp (-(a ^ 2) * t) * Real.exp (-(d₂ + (n : ℝ) * L₂) ^ 2 / (4 * t))) := by ring
        _ = (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(a ^ 2) * t - (d₂ + (n : ℝ) * L₂) ^ 2 / (4 * t)) := by
            rw [← Real.exp_add]; congr 2; ring
  have hpos_int : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a ^ 2) * t) * heatKernel1D L₂ d₂ t =
      ∑' n : ℤ, Real.exp (-(a * |d₂ + (n : ℝ) * L₂|)) / (2 * a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_tsum (fun n => (hf_integrable n).aestronglyMeasurable) hf_ne_top]
    exact tsum_congr hf_int
  have htsum_split : (∑' n : ℤ, Real.exp (-(a * |d₂ + (n : ℝ) * L₂|))) =
      (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + y))) +
      (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y))) := by
    have hsZ : Summable (fun n : ℤ => Real.exp (-(a * |d₂ + (n : ℝ) * L₂|))) :=
      (hsum_int.mul_left (2 * a)).congr fun n => mul_div_cancel₀ _ (by positivity)
    rw [tsum_int_eq_zero_add_tsum_pnat hsZ, hsum_pos.tsum_eq_zero_add]
    have h0 : Real.exp (-(a * |d₂ + ((0 : ℤ) : ℝ) * L₂|)) =
        Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + y)) := by
      simp only [Int.cast_zero, zero_mul, add_zero, Nat.cast_zero, abs_of_pos hd2_pos]
      dsimp [a, ρ, y]; congr 1; field_simp [hL₁.ne', hL₂.ne']; ring
    have hp : (∑' n : ℕ+, Real.exp (-(a * |d₂ + (((n : ℕ) : ℤ) : ℝ) * L₂|))) =
        ∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + y)) := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      refine tsum_congr fun n => ?_
      have hcoe : ((((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        simp [Equiv.pnatEquivNat]
      rw [hcoe, abs_of_nonneg (by positivity)]
      dsimp [a, ρ, y]; congr 1; field_simp [hL₁.ne', hL₂.ne']; ring
    have hn : (∑' n : ℕ+, Real.exp (-(a * |d₂ + ((-((n : ℕ) : ℤ) : ℤ) : ℝ) * L₂|))) =
        ∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y)) := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      refine tsum_congr fun n => ?_
      have hcoe : ((-(((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) : ℤ) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
        simp [Equiv.pnatEquivNat]
      rw [hcoe]
      have hle : d₂ + -((n + 1 : ℕ) : ℝ) * L₂ ≤ 0 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_nonpos hle]
      dsimp [a, ρ, y]; congr 1; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
    rw [h0, hp, hn]
  have hgeom_val : (∑' n : ℤ, Real.exp (-(a * |d₂ + (n : ℝ) * L₂|))) =
      (Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y) +
        Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y))) /
        (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) := by
    rw [htsum_split]
    set q : ℝ := Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))
    have h1 : (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + y))) =
        Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y) * (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hq1, ← tsum_mul_left]
      refine tsum_congr fun n => ?_; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y))) =
        Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y)) * (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hq1, ← tsum_mul_left]
      refine tsum_congr fun n => ?_; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, ← add_mul, div_eq_mul_inv]
  constructor
  · have hint_pos : IntegrableOn (fun t : ℝ => (2 / L₁) * (Real.exp (-(a ^ 2) * t) * heatKernel1D L₂ d₂ t))
        (Set.Ioi (0 : ℝ)) volume :=
      ((integrableOn_tsum_of_lintegral_ne_top (fun n => (hf_integrable n).aestronglyMeasurable) hf_ne_top).congr_fun
        (fun t ht => (hpt t ht).symm) measurableSet_Ioi).const_mul (2 / L₁)
    have hhk_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ heatKernel1D L₂ d₂ t := fun t ht => by
      rw [heatKernel1D_eq_poisson hL₂ d₂ ht]
      exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)
    calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖gm t‖ₑ
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ‖(2 / L₁) * (Real.exp (-(a ^ 2) * t) * heatKernel1D L₂ d₂ t)‖ₑ := by
          refine setLIntegral_mono_ae hint_pos.aestronglyMeasurable.enorm
            (ae_of_all _ fun t ht => ?_)
          have hnn := hhk_nn t ht
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_; dsimp [gm, a]
          rw [show 2 / L₁ * Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₁) ^ 2 * t) *
              Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) * heatKernel1D L₂ d₂ t =
            (2 / L₁ * (Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₁) ^ 2 * t) * heatKernel1D L₂ d₂ t)) *
              Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), (2 / L₁) * (Real.exp (-(a ^ 2) * t) * heatKernel1D L₂ d₂ t)) := by
          rw [← ofReal_integral_norm_eq_lintegral_enorm hint_pos]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t ht =>
            Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hhk_nn t ht)))
      _ = ENNReal.ofReal ((1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ))) *
            ((Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y) +
              Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y))) /
              (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))))) := by
          congr 1; rw [integral_const_mul, hpos_int, tsum_div_const, hgeom_val]
          dsimp [a]; field_simp [hL₁.ne', Real.pi_ne_zero]
  · have hrew : gm = fun t => ((2 / L₁) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x)) *
        (Real.exp (-(a ^ 2) * t) * heatKernel1D L₂ d₂ t) := funext fun t => by dsimp [gm, a]; ring
    rw [hrew, integral_const_mul, hpos_int, tsum_div_const, htsum_split]
    dsimp [a]; field_simp [hL₁.ne', Real.pi_ne_zero]; ring

private lemma summable_strip_P {ρ x a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) :
    Summable (fun p : ℕ × ℕ =>
      (2 / ((p.1 + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((p.1 + 1 : ℕ) : ℝ) * x) *
        Real.exp (-2 * Real.pi * ρ * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 : ℝ) + a))) := by
  set r1 : ℝ := Real.exp (-2 * Real.pi * ρ * a)
  set r2 : ℝ := Real.exp (-2 * Real.pi * ρ)
  have hr1_lt : r1 < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * ρ * a by positivity])
  have hr2_lt : r2 < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * ρ by positivity])
  have h1 : Summable (fun m : ℕ => r1 ^ (m + 1)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr1_lt).mul_left r1).congr fun m => (pow_succ' r1 m).symm
  have h2 : Summable (fun n : ℕ => r2 ^ n) := summable_geometric_of_lt_one (Real.exp_pos _).le hr2_lt
  have hdom : Summable (fun p : ℕ × ℕ => 2 * (r1 ^ (p.1 + 1) * r2 ^ p.2)) :=
    (h1.mul_of_nonneg h2 (fun _ => pow_nonneg (Real.exp_pos _).le _) (fun _ => pow_nonneg (Real.exp_pos _).le _)).mul_left 2
  refine hdom.of_norm_bounded fun ⟨m, n⟩ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hdiv : 2 / ((m + 1 : ℕ) : ℝ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hexp : Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + a)) ≤ r1 ^ (m + 1) * r2 ^ n := by
    dsimp [r1, r2]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmn : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (n : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg n) hm1
    have h2piρ : 0 < 2 * Real.pi * ρ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmn h2piρ.le
    have hrew1 : -2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + a) =
        -((2 * Real.pi * ρ) * (((m + 1 : ℕ) : ℝ) * (n : ℝ))) + ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * ρ * a) := by ring
    have hrew2 : ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * ρ * a) + (n : ℝ) * (-2 * Real.pi * ρ) =
        -((2 * Real.pi * ρ) * (n : ℝ)) + ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * ρ * a) := by ring
    rw [hrew1, hrew2]; linarith
  calc 2 / ((m + 1 : ℕ) : ℝ) * |Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x)| *
        Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + a))
      ≤ 2 * 1 * (r1 ^ (m + 1) * r2 ^ n) :=
        mul_le_mul (mul_le_mul hdiv (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_two) hexp
          (Real.exp_pos _).le (by positivity)
    _ = 2 * (r1 ^ (m + 1) * r2 ^ n) := by ring

private lemma summable_strip_gm_bd {ρ y : ℝ} (hρ : 0 < ρ) (hy0 : 0 < y) (hy1 : y < 1) :
    Summable (fun m : ℕ =>
      (1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ))) *
        ((Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y) +
          Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y))) /
          (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))))) := by
  set δ : ℝ := min y (1 - y)
  have hδ : 0 < δ := lt_min hy0 (by linarith)
  set r : ℝ := Real.exp (-2 * Real.pi * ρ * δ)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * ρ * δ by positivity])
  set C : ℝ := 2 / (2 * Real.pi * (1 - Real.exp (-2 * Real.pi * ρ)))
  refine Summable.of_nonneg_of_le (fun m => by
    have hq : Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) by positivity])
    exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))) (fun m => ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left (C * r))
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have h2piρ : 0 < 2 * Real.pi * ρ := by positivity
  have hden1 : 0 < 1 - Real.exp (-2 * Real.pi * ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden_le : 1 - Real.exp (-2 * Real.pi * ρ) ≤ 1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) := by
    linarith [Real.exp_le_exp.mpr (show -2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) ≤ -2 * Real.pi * ρ by nlinarith)]
  have hnum : Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y) +
      Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y)) ≤
      2 * Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * δ) := by
    have h2m : 0 < 2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) := by positivity
    linarith [Real.exp_le_exp.mpr (show -2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y ≤ -2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * δ by nlinarith [min_le_left y (1 - y)]),
      Real.exp_le_exp.mpr (show -2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y) ≤ -2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * δ by nlinarith [min_le_right y (1 - y)])]
  have hpow : Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * δ) = r * r ^ m := by
    dsimp [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h1 : 1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) ≤ 1 / (2 * Real.pi) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_pos])
  calc (1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ))) *
        ((Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * y) +
          Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (1 - y))) /
          (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))))
      ≤ (1 / (2 * Real.pi)) * ((2 * (r * r ^ m)) / (1 - Real.exp (-2 * Real.pi * ρ))) := by
        rw [← hpow]; refine mul_le_mul h1 (div_le_div₀ (by positivity) hnum hden1 hden_le)
          (div_nonneg (by positivity) (by linarith)) (by positivity)
    _ = C * r * r ^ m := by dsimp [C]; field_simp [Real.pi_ne_zero, hden1.ne']

private lemma torusMasslessGreen_eq_heat_integral_strip {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {d : ℝ × ℝ} (hd2_pos : 0 < d.2) (hd2_lt : d.2 < L₂) :
    IntegrableOn (fun t : ℝ => torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) (Set.Ioi (0 : ℝ)) volume ∧
    torusMasslessGreen L₁ L₂ d =
      ∫ t in Set.Ioi (0 : ℝ), (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) := by
  set ρ : ℝ := L₂ / L₁
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  set x : ℝ := d.1 / L₁
  set y : ℝ := d.2 / L₂
  have hy0 : 0 < y := div_pos hd2_pos hL₂
  have hy1 : y < 1 := (div_lt_one hL₂).mpr hd2_lt
  have hd_lat : NotInTorusLattice L₁ L₂ d := fun n h0 => by
    have h2 : d.2 + (n.2 : ℝ) * L₂ = 0 := congrArg Prod.snd h0
    have hn2 : (n.2 : ℝ) = -y := by dsimp [y]; field_simp [hL₂.ne']; linarith
    have h1z : (-1 : ℤ) < n.2 := by exact_mod_cast (show (-1 : ℝ) < (n.2 : ℝ) by linarith)
    have h2z : n.2 < 0 := by exact_mod_cast (show (n.2 : ℝ) < 0 by linarith)
    omega
  let g0 : ℝ → ℝ := fun t => (1 / L₁) * (heatKernel1D L₂ d.2 t - 1 / L₂)
  let gm : ℕ → ℝ → ℝ := fun m t =>
    (2 / L₁) * Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L₁) ^ 2 * t) *
      Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) * heatKernel1D L₂ d.2 t
  have hheat_split : ∀ t ∈ Set.Ioi (0 : ℝ),
      torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂) = g0 t + ∑' m : ℕ, gm m t := fun t ht => by
    rw [torusHeatKernel_eq_mul hL₁ hL₂ d ht, heatKernel1D_split_nat hL₁ d.1 ht, add_mul, ← tsum_mul_right]
    dsimp [g0, gm, x]; ring
  have hg0_int := integral_g0_strip hL₁ hL₂ hd2_pos hd2_lt
  have hgm_eval := fun m => integral_gm_strip hL₁ hL₂ d.1 hd2_pos hd2_lt m
  have hgm_ne_top : (∑' m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖gm m t‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m => (hgm_eval m).1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by
      have hq : Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) by positivity])
      exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))
      (summable_strip_gm_bd hρ hy0 hy1)]
    exact ENNReal.ofReal_ne_top
  have hgm_meas : ∀ m : ℕ, AEStronglyMeasurable (gm m) (volume.restrict (Set.Ioi (0 : ℝ))) := fun m => by
    refine AEStronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable ?_
    refine AEStronglyMeasurable.congr ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      (heatKernel1D_eq_poisson hL₂ d.2 ht).symm)
    exact ((measurable_const.div (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id))).mul
      (Measurable.tsum fun n => Real.continuous_exp.measurable.comp
        (measurable_const.div (measurable_const.mul measurable_id)))).aestronglyMeasurable
  have hsum_int_gm : IntegrableOn (fun t => ∑' m : ℕ, gm m t) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_tsum_of_lintegral_ne_top hgm_meas hgm_ne_top
  refine ⟨(hg0_int.1.add hsum_int_gm).congr_fun (fun t ht => (hheat_split t ht).symm) measurableSet_Ioi, ?_⟩
  suffices h4pi : 4 * Real.pi * ∫ t in Set.Ioi (0 : ℝ), (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) =
      4 * Real.pi * torusMasslessGreen L₁ L₂ d from
    mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) h4pi.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hheat_split,
    integral_add hg0_int.1 hsum_int_gm, mul_add, hg0_int.2,
    integral_tsum hgm_meas hgm_ne_top, ← tsum_mul_left]
  have hgm2 : ∀ m : ℕ, 4 * Real.pi * ∫ t in Set.Ioi (0 : ℝ), gm m t =
      (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + y)) +
         ∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y))) :=
    fun m => (hgm_eval m).2
  simp_rw [hgm2]
  let P1 : ℕ × ℕ → ℝ := fun p =>
    (2 / ((p.1 + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((p.1 + 1 : ℕ) : ℝ) * x) *
      Real.exp (-2 * Real.pi * ρ * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 : ℝ) + y))
  let P2 : ℕ × ℕ → ℝ := fun p =>
    (2 / ((p.1 + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((p.1 + 1 : ℕ) : ℝ) * x) *
      Real.exp (-2 * Real.pi * ρ * ((p.1 + 1 : ℕ) : ℝ) * (((p.2 + 1 : ℕ) : ℝ) - y))
  have hP1_sum : Summable P1 := summable_strip_P hρ hy0
  have hP2_sum : Summable P2 := (summable_strip_P hρ (by linarith : 0 < 1 - y)).congr fun ⟨m, n⟩ => by
    dsimp [P2]; congr 2; push_cast; ring
  have hswap12 : (∑' m : ℕ, (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + y)) +
         ∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y)))) =
      (∑' n : ℕ, -2 * Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
          ((2 * Real.pi * ρ * ((n : ℝ) + y) : ℝ) : ℂ))‖) +
      (∑' n : ℕ, -2 * Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
          ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) : ℝ) : ℂ))‖) := by
    have hsplit_m : ∀ m : ℕ,
        (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
          (∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + y)) +
           ∑' n : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - y))) =
        (∑' n : ℕ, P1 (m, n)) + (∑' n : ℕ, P2 (m, n)) := fun m => by
      rw [mul_add, ← tsum_mul_left, ← tsum_mul_left]
    simp_rw [hsplit_m]
    rw [((hP1_sum.hasSum.prod_fiberwise fun m => (hP1_sum.prod_factor m).hasSum).summable).tsum_add
        ((hP2_sum.hasSum.prod_fiberwise fun m => (hP2_sum.prod_factor m).hasSum).summable)]
    have hcomm1 : (∑' m : ℕ, ∑' n : ℕ, P1 (m, n)) = ∑' n : ℕ, ∑' m : ℕ, P1 (m, n) := by
      rw [← hP1_sum.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq P1]
      exact (hP1_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective).tsum_prod
    have hcomm2 : (∑' m : ℕ, ∑' n : ℕ, P2 (m, n)) = ∑' n : ℕ, ∑' m : ℕ, P2 (m, n) := by
      rw [← hP2_sum.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq P2]
      exact (hP2_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective).tsum_prod
    rw [hcomm1, hcomm2]
    congr 1
    · refine tsum_congr fun n => ?_
      rw [← tsum_cos_exp_div_nat x (show 0 < 2 * Real.pi * ρ * ((n : ℝ) + y) by positivity)]
      refine tsum_congr fun m => by dsimp [P1]; congr 2; ring
    · refine tsum_congr fun n => ?_
      have hny : 0 < ((n + 1 : ℕ) : ℝ) - y := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [← tsum_cos_exp_div_nat x (show 0 < 2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) by positivity)]
      refine tsum_congr fun m => by dsimp [P2]; congr 2; ring
  rw [hswap12, torusMasslessGreen_eq_theta_eta hL₁ hL₂ hd_lat]
  have hz_eq : ((d.1 : ℂ) + Complex.I * (d.2 : ℂ)) / (L₁ : ℂ) = (x : ℂ) + Complex.I * (ρ : ℂ) * (y : ℂ) := by
    dsimp [x, ρ, y]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL₁.ne', Complex.ofReal_ne_zero.mpr hL₂.ne']
  rw [hz_eq, log_norm_jacobiTheta1Rect_div_eta hρ x hy0 hy1, tsum_mul_left, tsum_mul_left]
  have hquad : 2 * Real.pi * d.2 ^ 2 / (L₁ * L₂) = 2 * Real.pi * ρ * y ^ 2 := by
    dsimp [ρ, y]; field_simp [hL₁.ne', hL₂.ne']
  rw [hquad]; ring

/-- **Exact Kronecker Heat-Kernel Integral for `torusMasslessGreen` on ALL of `T² \ {0}`:**
for EVERY `L₁, L₂ > 0` and EVERY `d ∉ L₁ ℤ × L₂ ℤ`, `torusHeatKernel L₁ L₂ d t - 1 / (L₁ L₂)`
is integrable on `(0, ∞)` and integrates to `torusMasslessGreen L₁ L₂ d`. -/
theorem torusMasslessGreen_eq_heat_integral {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {d : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ d) :
    IntegrableOn (fun t : ℝ => torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) (Set.Ioi (0 : ℝ)) volume ∧
    torusMasslessGreen L₁ L₂ d =
      ∫ t in Set.Ioi (0 : ℝ), (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) := by
  by_cases hd2 : ∃ k : ℤ, d.2 = (k : ℝ) * L₂
  · rcases hd2 with ⟨k₂, hk₂⟩
    have hd1_ne : ∀ k : ℤ, d.1 ≠ (k : ℝ) * L₁ := fun k hk =>
      hd (-k, -k₂) (Prod.ext (by push_cast; linarith) (by push_cast; linarith))
    set n₁ : ℤ := ⌊d.1 / L₁⌋
    set d₁' : ℝ := d.1 - (n₁ : ℝ) * L₁
    have hd1_pos : 0 < d₁' := by
      have hlt : (n₁ : ℝ) < d.1 / L₁ := lt_of_le_of_ne (Int.floor_le _)
        (fun heq => hd1_ne n₁ ((div_eq_iff hL₁.ne').mp heq.symm))
      dsimp [d₁']; nlinarith [(lt_div_iff₀ hL₁).mp hlt]
    have hd1_lt : d₁' < L₁ := by
      dsimp [d₁']; nlinarith [(div_lt_iff₀ hL₁).mp (Int.lt_floor_add_one (d.1 / L₁))]
    have hstrip := torusMasslessGreen_eq_heat_integral_strip hL₂ hL₁ (d := (d.2, d₁')) hd1_pos hd1_lt
    have hker : ∀ t ∈ Set.Ioi (0 : ℝ),
        torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂) =
        torusHeatKernel L₂ L₁ (d.2, d₁') t - 1 / (L₂ * L₁) := fun t ht => by
      rw [torusHeatKernel_eq_mul hL₁ hL₂ d ht, mul_comm (heatKernel1D L₁ d.1 t),
        ← torusHeatKernel_eq_mul hL₂ hL₁ (d.2, d.1) ht, mul_comm L₁ L₂]
      have h := torusHeatKernel_shift_int hL₂ hL₁ (d.2, d₁') 0 n₁ t
      have heq : d₁' + (n₁ : ℝ) * L₁ = d.1 := by dsimp [d₁']; ring
      simp only [Int.cast_zero, zero_mul, add_zero, heq] at h; rw [h]
    have hgreen : torusMasslessGreen L₁ L₂ d = torusMasslessGreen L₂ L₁ (d.2, d₁') := by
      rw [torusMasslessGreen_modular_S hL₁ hL₂]
      have h := torusMasslessGreen_shift_int hL₂ hL₁ (d.2, d₁') 0 n₁
      have heq : d₁' + (n₁ : ℝ) * L₁ = d.1 := by dsimp [d₁']; ring
      simp only [Int.cast_zero, zero_mul, add_zero, heq] at h; exact h
    refine ⟨hstrip.1.congr_fun (fun t ht => (hker t ht).symm) measurableSet_Ioi, ?_⟩
    rw [hgreen, hstrip.2, setIntegral_congr_fun measurableSet_Ioi fun t ht => (hker t ht).symm]
  · push Not at hd2
    set n₂ : ℤ := ⌊d.2 / L₂⌋
    set d₂' : ℝ := d.2 - (n₂ : ℝ) * L₂
    have hd2_pos : 0 < d₂' := by
      have hlt : (n₂ : ℝ) < d.2 / L₂ := lt_of_le_of_ne (Int.floor_le _)
        (fun heq => hd2 n₂ ((div_eq_iff hL₂.ne').mp heq.symm))
      dsimp [d₂']; nlinarith [(lt_div_iff₀ hL₂).mp hlt]
    have hd2_lt : d₂' < L₂ := by
      dsimp [d₂']; nlinarith [(div_lt_iff₀ hL₂).mp (Int.lt_floor_add_one (d.2 / L₂))]
    have hstrip := torusMasslessGreen_eq_heat_integral_strip hL₁ hL₂ (d := (d.1, d₂')) hd2_pos hd2_lt
    have hker : ∀ t : ℝ, torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂) =
        torusHeatKernel L₁ L₂ (d.1, d₂') t - 1 / (L₁ * L₂) := fun t => by
      have h := torusHeatKernel_shift_int hL₁ hL₂ (d.1, d₂') 0 n₂ t
      have heq : d₂' + (n₂ : ℝ) * L₂ = d.2 := by dsimp [d₂']; ring
      simp only [Int.cast_zero, zero_mul, add_zero, heq] at h; rw [h]
    have hgreen : torusMasslessGreen L₁ L₂ d = torusMasslessGreen L₁ L₂ (d.1, d₂') := by
      have h := torusMasslessGreen_shift_int hL₁ hL₂ (d.1, d₂') 0 n₂
      have heq : d₂' + (n₂ : ℝ) * L₂ = d.2 := by dsimp [d₂']; ring
      simp only [Int.cast_zero, zero_mul, add_zero, heq] at h; exact h
    refine ⟨hstrip.1.congr_fun (fun t _ => (hker t).symm) measurableSet_Ioi, ?_⟩
    rw [hgreen, hstrip.2, setIntegral_congr_fun measurableSet_Ioi fun t _ => (hker t).symm]

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
