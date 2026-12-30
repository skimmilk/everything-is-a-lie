/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernelBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharp Logarithmic Upper Bound and Subcritical `β² < 4π` Exponential Integrability on `T²`

Establishes the sharp `-(1/(2π)) log d` pointwise upper bound on the periodic heat-kernel Green's
function `unitGreenHeat m δ x y` on the unit square torus `T²` (`m > 0`, `δ ≥ 0`), and deduces
`L¹(T² × T²)` integrability and `δ → 0⁺` dominated convergence of `exp(β² unitGreenHeat m δ x y)`
for every subcritical coupling `0 ≤ β² < 4π`:

1. **Sharp logarithmic upper bound (`greenLogConst`, `unitGreenHeat_log_bound`):**
   `unitGreenHeat m δ x y ≤ -(1 / (2π)) log (physTorusDist 1 x y) + greenLogConst m`
   for all `m > 0`, `δ ≥ 0`, and `physTorusDist 1 x y > 0`.
2. **Subcritical exponential integrability (`integrableOn_exp_beta_sq_unitGreenHeat`):**
   for all `m > 0` and `β² < 4π` (`β² / (2π) < 2`), `exp(β² unitGreenHeat m 0 x y)` is
   integrable on `unitSquare ×ˢ unitSquare`.
3. **UV limit of exponential covariance integrals (`tendsto_unitGreenHeat_zero`,
   `tendsto_integral_exp_beta_sq_unitGreenHeat`, `tendsto_integral_exp_neg_beta_sq_unitGreenHeat`):**
   as `δ → 0⁺`, `unitGreenHeat m δ x y → unitGreenHeat m 0 x y` for all `physTorusDist 1 x y > 0`,
   and the `T² × T²` integrals of `exp(±β² unitGreenHeat m δ x y)` converge to their `δ = 0`
   continuum values for every `β² < 4π`.

**Scope:** The massive Schwinger model sits at the critical Coleman threshold `β² = 4π`
(`colemanBeta = 2√π`), so the `β² < 4π` integrability established here is strictly subcritical
and does not reach the massive Schwinger point `β² = 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Sharp `-(1 / (2π)) log d` Upper Bound on `unitGreenHeat` -/

/-- Explicit mass-dependent constant in the sharp logarithmic upper bound
`unitGreenHeat m δ x y ≤ -(1 / (2π)) log (physTorusDist 1 x y) + greenLogConst m`. -/
def greenLogConst (m : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ + Real.log 4 / (4 * Real.pi) + (4 * Real.pi * m ^ 2)⁻¹ + wrapConst m

theorem greenLogConst_pos {m : ℝ} (hm : 0 < m) : 0 < greenLogConst m := by
  unfold greenLogConst
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hw := wrapConst_pos hm
  positivity

private lemma physTorusDist_one_sq_le_half (x y : ℝ × ℝ) :
    (physTorusDist 1 x y) ^ 2 ≤ 1 / 2 := by
  rw [physTorusDist_sq, Nat.cast_one, one_mul, one_mul]
  have h1 := torusDist1D_le_half (x.1 - y.1)
  have h2 := torusDist1D_le_half (x.2 - y.2)
  have h1nn := torusDist1D_nonneg (x.1 - y.1)
  have h2nn := torusDist1D_nonneg (x.2 - y.2)
  nlinarith

private lemma exp_neg_le_four_div_sq {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 4 / u ^ 2 := by
  have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (u / 2) ^ 2 ≤ Real.exp u := by
    have h2 := mul_self_le_mul_self (by positivity) h1
    rw [← sq, ← Real.exp_add, add_halves] at h2
    exact h2
  rw [Real.exp_neg, show 4 / u ^ 2 = ((u / 2) ^ 2)⁻¹ by field_simp [hu.ne']; ring]
  exact inv_anti₀ (by positivity) hsq

private lemma heatIntegrand_one_dom {m : ℝ} {x y : ℝ × ℝ} {s : ℝ} (hs : 0 < s) :
    Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
        (∑' n₁ : ℤ, Real.exp (-((1 : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
        (∑' n₂ : ℤ, Real.exp (-((1 : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) ≤
      Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
        Real.exp (-(physTorusDist 1 x y) ^ 2 / (4 * s)) +
      (2 / Real.sqrt Real.pi) * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s)) +
      4 * Real.exp (-(m ^ 2) * s) := by
  set d := physTorusDist 1 x y
  set e₁ := Real.exp (-((1 : ℝ) * torusDist1D (x.1 - y.1)) ^ 2 / (4 * s))
  set e₂ := Real.exp (-((1 : ℝ) * torusDist1D (x.2 - y.2)) ^ 2 / (4 * s))
  set R := Real.sqrt (16 * Real.pi * s)
  have he1 : e₁ ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have he2 : e₂ ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hprod : (∑' n₁ : ℤ, Real.exp (-((1 : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
      (∑' n₂ : ℤ, Real.exp (-((1 : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) ≤
      Real.exp (-d ^ 2 / (4 * s)) + 2 * R + 16 * Real.pi * s := by
    have hm1 := heatSum1D_le hs (L := 1) le_rfl (x.1 - y.1)
    have hm2 := heatSum1D_le hs (L := 1) le_rfl (x.2 - y.2)
    rw [Nat.cast_one] at hm1 hm2
    have hm := mul_le_mul hm1 hm2 (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
    have he12 : e₁ * e₂ = Real.exp (-d ^ 2 / (4 * s)) := by
      dsimp only [e₁, e₂, d]; rw [← Real.exp_add, physTorusDist_sq, Nat.cast_one]; congr 1; ring
    have hRsq : R * R = 16 * Real.pi * s := Real.mul_self_sqrt (by positivity)
    have hRnn : 0 ≤ R := Real.sqrt_nonneg _
    nlinarith
  have hmid : (4 * Real.pi * s)⁻¹ * (2 * R) = (2 / Real.sqrt Real.pi) * s ^ (-(1 : ℝ) / 2) := by
    have hR : R = 4 * Real.sqrt Real.pi * Real.sqrt s := by
      dsimp [R]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hR, Real.sqrt_eq_rpow s, mul_inv, mul_inv]
    have hspi : Real.pi⁻¹ * Real.sqrt Real.pi = (Real.sqrt Real.pi)⁻¹ := by
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']; linarith
    have hs12 : s⁻¹ * s ^ ((1 : ℝ) / 2) = s ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; norm_num
    calc (4 : ℝ)⁻¹ * Real.pi⁻¹ * s⁻¹ * (2 * (4 * Real.sqrt Real.pi * s ^ ((1 : ℝ) / 2)))
        = 2 * (Real.pi⁻¹ * Real.sqrt Real.pi) * (s⁻¹ * s ^ ((1 : ℝ) / 2)) := by ring
      _ = (2 / Real.sqrt Real.pi) * s ^ (-(1 : ℝ) / 2) := by rw [hspi, hs12, ← div_eq_mul_inv]
  have hlast : (4 * Real.pi * s)⁻¹ * (16 * Real.pi * s) = 4 := by
    field_simp [Real.pi_ne_zero, hs.ne']; norm_num
  have hfac := mul_le_mul_of_nonneg_left hprod
    (by positivity : 0 ≤ Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹)
  calc Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          (∑' n₁ : ℤ, Real.exp (-((1 : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
          (∑' n₂ : ℤ, Real.exp (-((1 : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))
      = Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          ((∑' n₁ : ℤ, Real.exp (-((1 : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
           (∑' n₂ : ℤ, Real.exp (-((1 : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))) := by ring
    _ ≤ Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ * (Real.exp (-d ^ 2 / (4 * s)) + 2 * R + 16 * Real.pi * s) := hfac
    _ = Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ * Real.exp (-d ^ 2 / (4 * s)) +
        Real.exp (-(m ^ 2) * s) * ((4 * Real.pi * s)⁻¹ * (2 * R)) +
        Real.exp (-(m ^ 2) * s) * ((4 * Real.pi * s)⁻¹ * (16 * Real.pi * s)) := by ring
    _ = _ := by rw [hmid, hlast]; ring

/-- **Sharp Logarithmic Upper Bound on `unitGreenHeat m δ x y`:**
for every `m > 0`, `δ ≥ 0`, and `x, y ∈ ℝ²` with `physTorusDist 1 x y > 0`,
`unitGreenHeat m δ x y ≤ -(1 / (2π)) log (physTorusDist 1 x y) + greenLogConst m`. -/
theorem unitGreenHeat_log_bound {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    {x y : ℝ × ℝ} (hd : 0 < physTorusDist 1 x y) :
    unitGreenHeat m δ x y ≤ -(1 / (2 * Real.pi)) * Real.log (physTorusDist 1 x y) + greenLogConst m := by
  have hmono : unitGreenHeat m δ x y ≤ unitGreenHeat m 0 x y :=
    unitGreenHeat_anti hm le_rfl hδ (Or.inr hd)
  refine hmono.trans ?_
  set d := physTorusDist 1 x y
  set a := d ^ 2 / 4
  have ha_pos : 0 < a := by positivity
  have ha_lt1 : a < 1 := by
    have hsq := physTorusDist_one_sq_le_half x y
    dsimp [a]; linarith
  have hscale := unitGreenHeat_scale (L := 1) le_rfl m le_rfl x y
  simp only [Nat.cast_one, one_mul, one_pow, mul_zero] at hscale
  let f1 : ℝ → ℝ := fun s => Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ * Real.exp (-d ^ 2 / (4 * s))
  let f2 : ℝ → ℝ := fun s => (2 / Real.sqrt Real.pi) * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s))
  let f3 : ℝ → ℝ := fun s => 4 * Real.exp (-(m ^ 2) * s)
  have hf1_meas : Measurable f1 := by unfold f1; fun_prop
  have hf1_bd0 : ∀ s : ℝ, 0 < s → f1 s ≤ (4 * Real.pi)⁻¹ * (4 / a ^ 2) * s := fun s hs0 => by
    have hexp1 : Real.exp (-(m ^ 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])
    have hexp2 : Real.exp (-d ^ 2 / (4 * s)) ≤ 4 / (d ^ 2 / (4 * s)) ^ 2 := by
      rw [show -d ^ 2 / (4 * s) = -(d ^ 2 / (4 * s)) by ring]
      exact exp_neg_le_four_div_sq (by positivity)
    have hsimp : (4 * Real.pi * s)⁻¹ * (4 / (d ^ 2 / (4 * s)) ^ 2) = (4 * Real.pi)⁻¹ * (4 / a ^ 2) * s := by
      dsimp [a]; field_simp [Real.pi_ne_zero, hs0.ne', hd.ne']
    calc f1 s ≤ 1 * (4 * Real.pi * s)⁻¹ * (4 / (d ^ 2 / (4 * s)) ^ 2) := by unfold f1; gcongr
      _ = (4 * Real.pi)⁻¹ * (4 / a ^ 2) * s := by rw [one_mul, hsimp]
  have hf1_bd1 : ∀ s : ℝ, 0 < s → f1 s ≤ (4 * Real.pi)⁻¹ * s⁻¹ := fun s hs0 => by
    have hexp1 : Real.exp (-(m ^ 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])
    have hexp2 : Real.exp (-d ^ 2 / (4 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc f1 s ≤ 1 * (4 * Real.pi * s)⁻¹ * 1 := by unfold f1; gcongr
      _ = (4 * Real.pi)⁻¹ * s⁻¹ := by rw [one_mul, mul_one, mul_inv]
  have hf1_bd2 : ∀ s : ℝ, 1 < s → f1 s ≤ (4 * Real.pi)⁻¹ * Real.exp (-(m ^ 2) * s) := fun s hs1 => by
    have hs0 : 0 < s := by linarith
    have hexp2 : Real.exp (-d ^ 2 / (4 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hinv : (4 * Real.pi * s)⁻¹ ≤ (4 * Real.pi)⁻¹ := by
      rw [mul_inv]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hs1.le)
    calc f1 s ≤ Real.exp (-(m ^ 2) * s) * (4 * Real.pi)⁻¹ * 1 := by unfold f1; gcongr
      _ = (4 * Real.pi)⁻¹ * Real.exp (-(m ^ 2) * s) := by ring
  have hdom0 : IntegrableOn (fun s : ℝ => (4 * Real.pi)⁻¹ * (4 / a ^ 2) * s) (Set.Ioc 0 a) volume :=
    (intervalIntegral.intervalIntegrable_id.const_mul _).1
  have hdom1 : IntegrableOn (fun s : ℝ => (4 * Real.pi)⁻¹ * s⁻¹) (Set.Ioc a 1) volume :=
    ((intervalIntegral.intervalIntegrable_inv (fun s hs => by
      rw [Set.uIcc_of_le ha_lt1.le] at hs; exact (lt_of_lt_of_le ha_pos hs.1).ne') continuousOn_id).const_mul _).1
  have hdom2 : IntegrableOn (fun s : ℝ => (4 * Real.pi)⁻¹ * Real.exp (-(m ^ 2) * s)) (Set.Ioi 1) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 1).const_mul _
  have hf1_int_Ioc0 : IntegrableOn f1 (Set.Ioc 0 a) volume :=
    hdom0.mono' hf1_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
      have hs0 : 0 < s := hs.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold f1; positivity)]; exact hf1_bd0 s hs0)
  have hf1_int_Ioc1 : IntegrableOn f1 (Set.Ioc a 1) volume :=
    hdom1.mono' hf1_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
      have hs0 : 0 < s := lt_trans ha_pos hs.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold f1; positivity)]; exact hf1_bd1 s hs0)
  have hf1_int_Ioi1 : IntegrableOn f1 (Set.Ioi 1) volume :=
    hdom2.mono' hf1_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      have hs1 : (1 : ℝ) < s := hs; have hs0 : 0 < s := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold f1; positivity)]; exact hf1_bd2 s hs1)
  have hunion1 : Set.Ioc (0 : ℝ) a ∪ Set.Ioc a 1 = Set.Ioc 0 1 := Set.Ioc_union_Ioc_eq_Ioc ha_pos.le ha_lt1.le
  have hunion2 : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hf1_int : IntegrableOn f1 (Set.Ioi 0) volume := by
    rw [← hunion2, ← hunion1]; exact (hf1_int_Ioc0.union hf1_int_Ioc1).union hf1_int_Ioi1
  have hf2_pair := integral_Ioi_rpow_exp_le (p := -(1 : ℝ) / 2) (by norm_num) (by norm_num) hm
  have hf2_int : IntegrableOn f2 (Set.Ioi 0) volume := hf2_pair.1.const_mul _
  have hf3_int : IntegrableOn f3 (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul _
  have hLHS_int : IntegrableOn (fun s => Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
      (∑' n₁ : ℤ, Real.exp (-((1 : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
      (∑' n₂ : ℤ, Real.exp (-((1 : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))) (Set.Ioi 0) volume := by
    refine (integrableOn_heatIntegrand_Ioi_zero hm hd).congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hs0 : 0 < s := hs
    unfold heatKernel1D
    have hsqrt : Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * s) = 4 * Real.pi * s :=
      Real.mul_self_sqrt (by positivity)
    have hinv : (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * s))⁻¹ = (4 * Real.pi * s)⁻¹ := by
      rw [← mul_inv, hsqrt]
    simp only [one_mul]
    linear_combination Real.exp (-(m ^ 2) * s) *
      (∑' n₁ : ℤ, Real.exp (-((n₁ : ℝ) - (x.1 - y.1)) ^ 2 / (4 * s))) *
      (∑' n₂ : ℤ, Real.exp (-((n₂ : ℝ) - (x.2 - y.2)) ^ 2 / (4 * s))) * hinv
  have hI1_0 : ∫ s in Set.Ioc 0 a, f1 s ≤ (2 * Real.pi)⁻¹ := by
    calc ∫ s in Set.Ioc 0 a, f1 s
        ≤ ∫ s in Set.Ioc 0 a, (4 * Real.pi)⁻¹ * (4 / a ^ 2) * s :=
          setIntegral_mono_on hf1_int_Ioc0 hdom0 measurableSet_Ioc fun s hs => hf1_bd0 s hs.1
      _ = (4 * Real.pi)⁻¹ * (4 / a ^ 2) * (∫ s in (0 : ℝ)..a, s) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le ha_pos.le]
      _ = (4 * Real.pi)⁻¹ * (4 / a ^ 2) * (a ^ 2 / 2) := by rw [integral_id]; ring
      _ = (2 * Real.pi)⁻¹ := by field_simp [Real.pi_ne_zero, ha_pos.ne']
  have hI1_1 : ∫ s in Set.Ioc a 1, f1 s ≤ -(1 / (2 * Real.pi)) * Real.log d + Real.log 4 / (4 * Real.pi) := by
    calc ∫ s in Set.Ioc a 1, f1 s
        ≤ ∫ s in Set.Ioc a 1, (4 * Real.pi)⁻¹ * s⁻¹ :=
          setIntegral_mono_on hf1_int_Ioc1 hdom1 measurableSet_Ioc fun s hs => hf1_bd1 s (lt_trans ha_pos hs.1)
      _ = (4 * Real.pi)⁻¹ * (∫ s in a..1, s⁻¹) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le ha_lt1.le]
      _ = (4 * Real.pi)⁻¹ * Real.log (1 / a) := by rw [integral_inv_of_pos ha_pos zero_lt_one]
      _ = -(1 / (2 * Real.pi)) * Real.log d + Real.log 4 / (4 * Real.pi) := by
          dsimp [a]
          rw [one_div, Real.log_inv, Real.log_div (pow_ne_zero 2 hd.ne') (by norm_num),
            Real.log_pow, Nat.cast_ofNat]; ring
  have hI1_2 : ∫ s in Set.Ioi 1, f1 s ≤ (4 * Real.pi * m ^ 2)⁻¹ := by
    calc ∫ s in Set.Ioi 1, f1 s
        ≤ ∫ s in Set.Ioi 1, (4 * Real.pi)⁻¹ * Real.exp (-(m ^ 2) * s) :=
          setIntegral_mono_on hf1_int_Ioi1 hdom2 measurableSet_Ioi fun s hs => hf1_bd2 s hs
      _ = (4 * Real.pi)⁻¹ * (Real.exp (-(m ^ 2) * 1) * (m ^ 2)⁻¹) := by
          rw [integral_const_mul, integral_Ioi_exp_neg_mul (sq_pos_of_pos hm) 1]
      _ ≤ (4 * Real.pi)⁻¹ * (1 * (m ^ 2)⁻¹) := by
          gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])
      _ = (4 * Real.pi * m ^ 2)⁻¹ := by rw [one_mul, ← mul_inv]
  have hI1 : ∫ s in Set.Ioi 0, f1 s ≤
      -(1 / (2 * Real.pi)) * Real.log d + (2 * Real.pi)⁻¹ + Real.log 4 / (4 * Real.pi) + (4 * Real.pi * m ^ 2)⁻¹ := by
    rw [← hunion2, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (by rw [← hunion1]; exact hf1_int_Ioc0.union hf1_int_Ioc1) hf1_int_Ioi1,
      ← hunion1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hf1_int_Ioc0 hf1_int_Ioc1]
    linarith
  have hI2 : ∫ s in Set.Ioi 0, f2 s ≤ (2 / Real.sqrt Real.pi) * (2 + (m ^ 2)⁻¹) := by
    change ∫ s in Set.Ioi 0, (2 / Real.sqrt Real.pi) * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s)) ≤ _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hf2_pair.2.trans_eq (by norm_num)) (by positivity)
  have hI3 : ∫ s in Set.Ioi 0, f3 s ≤ 4 * (m ^ 2)⁻¹ := by
    change ∫ s in Set.Ioi 0, 4 * Real.exp (-(m ^ 2) * s) ≤ _
    rw [integral_const_mul, integral_Ioi_exp_neg_mul (sq_pos_of_pos hm) 0, mul_zero, Real.exp_zero, one_mul]
  rw [hscale]
  have hscale_one :
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          (∑' n₁ : ℤ, Real.exp (-((n₁ : ℝ) - (x.1 - y.1)) ^ 2 / (4 * s))) *
          (∑' n₂ : ℤ, Real.exp (-((n₂ : ℝ) - (x.2 - y.2)) ^ 2 / (4 * s)))) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          (∑' n₁ : ℤ, Real.exp (-((1 : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
          (∑' n₂ : ℤ, Real.exp (-((1 : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) := by
    simp_rw [one_mul]
  rw [hscale_one]
  calc ∫ s in Set.Ioi 0, Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          (∑' n₁ : ℤ, Real.exp (-((1 : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
          (∑' n₂ : ℤ, Real.exp (-((1 : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))
      ≤ ∫ s in Set.Ioi 0, (f1 s + f2 s + f3 s) :=
        setIntegral_mono_on hLHS_int ((hf1_int.add hf2_int).add hf3_int) measurableSet_Ioi
          fun s hs => heatIntegrand_one_dom hs
    _ = (∫ s in Set.Ioi 0, f1 s) + (∫ s in Set.Ioi 0, f2 s) + (∫ s in Set.Ioi 0, f3 s) := by
        rw [integral_add (f := fun s => f1 s + f2 s) (g := f3) (hf1_int.add hf2_int) hf3_int,
          integral_add hf1_int hf2_int]
    _ ≤ -(1 / (2 * Real.pi)) * Real.log d + greenLogConst m := by
        unfold greenLogConst wrapConst; linarith

/-- Consequent power-law upper bound on `exp(β² unitGreenHeat m δ x y)`. -/
theorem exp_beta_sq_unitGreenHeat_le {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) (β : ℝ)
    {x y : ℝ × ℝ} (hd : 0 < physTorusDist 1 x y) :
    Real.exp (β ^ 2 * unitGreenHeat m δ x y) ≤
      Real.exp (β ^ 2 * greenLogConst m) * (physTorusDist 1 x y) ^ (-(β ^ 2 / (2 * Real.pi))) := by
  have hlog := unitGreenHeat_log_bound hm hδ hd
  calc Real.exp (β ^ 2 * unitGreenHeat m δ x y)
      ≤ Real.exp (β ^ 2 * (-(1 / (2 * Real.pi)) * Real.log (physTorusDist 1 x y) + greenLogConst m)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (sq_nonneg β))
    _ = Real.exp (β ^ 2 * greenLogConst m) *
        Real.exp (Real.log (physTorusDist 1 x y) * (-(β ^ 2 / (2 * Real.pi)))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (β ^ 2 * greenLogConst m) * (physTorusDist 1 x y) ^ (-(β ^ 2 / (2 * Real.pi))) := by
        rw [Real.rpow_def_of_pos hd]

/-! ### 2. Subcritical `β² < 4π` Exponential Integrability on `T² × T²` -/

private lemma integral_Icc_abs_sub_rpow (c : ℝ) {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => |t - c| ^ p) (Set.Icc (c - r) (c + r)) volume ∧
      ∫ t in Set.Icc (c - r) (c + r), |t - c| ^ p = 2 * r ^ (p + 1) / (p + 1) := by
  have h0r : IntervalIntegrable (fun u : ℝ => |u| ^ p) volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' hp).congr_ae
      ((ae_restrict_mem measurableSet_uIoc).mono fun u hu => by
        rw [Set.uIoc_of_le hr.le] at hu; dsimp only; rw [abs_of_pos hu.1])
  have hr0 : IntervalIntegrable (fun u : ℝ => |u| ^ p) volume (-r) 0 := by
    have h := h0r.comp_sub_left 0
    simpa [sub_zero, zero_sub, abs_neg] using h.symm
  have hcr : IntervalIntegrable (fun t : ℝ => |t - c| ^ p) volume (c - r) (c + r) := by
    have h := (hr0.trans h0r).comp_sub_right c
    rwa [show -r + c = c - r by ring, show r + c = c + r by ring] at h
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hcr, ?_⟩
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c - r ≤ c + r),
    intervalIntegral.integral_comp_sub_right (fun u : ℝ => |u| ^ p) c,
    show c - r - c = -r by ring, show c + r - c = r by ring,
    ← intervalIntegral.integral_add_adjacent_intervals hr0 h0r]
  have hv1 : ∫ u in (0 : ℝ)..r, |u| ^ p = r ^ (p + 1) / (p + 1) := by
    have hcongr : ∫ u in (0 : ℝ)..r, |u| ^ p = ∫ u in (0 : ℝ)..r, u ^ p :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => by
        rw [Set.uIoc_of_le hr.le] at hu; rw [abs_of_pos hu.1])
    rw [hcongr, integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
  have hv2 : ∫ u in (-r)..(0 : ℝ), |u| ^ p = r ^ (p + 1) / (p + 1) := by
    have hneg := intervalIntegral.integral_comp_neg (a := -r) (b := 0) (f := fun u : ℝ => |u| ^ p)
    simp only [abs_neg, neg_neg, neg_zero] at hneg; rw [hneg, hv1]
  rw [hv1, hv2]; ring

private lemma integrableOn_prod_abs_sub_rpow (c₁ c₂ : ℝ) {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => |q.1.1 - q.2.1 - c₁| ^ p * |q.1.2 - q.2.2 - c₂| ^ p)
      (unitSquare ×ˢ unitSquare) volume := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      |q.1.1 - q.2.1 - c₁| ^ p * |q.1.2 - q.2.2 - c₂| ^ p)
      ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) :=
    (((((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).sub measurable_const).abs.pow_const p).mul
     ((((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).sub measurable_const).abs.pow_const p)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  have h1d_slice : ∀ (c u : ℝ),
      Integrable (fun v : ℝ => |u - v - c| ^ p) (volume.restrict (Set.Icc 0 1)) ∧
      (u ∈ Set.Icc (0 : ℝ) 1 → ∫ v in Set.Icc (0 : ℝ) 1, |u - v - c| ^ p ≤
        2 * (|c| + 2) ^ (p + 1) / (p + 1)) := fun c u => by
    have hI := integral_Icc_abs_sub_rpow (u - c) hp (r := |u - c| + 2) (by positivity)
    have hsub_u : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc ((u - c) - (|u - c| + 2)) ((u - c) + (|u - c| + 2)) :=
      fun v hv => ⟨by linarith [le_abs_self (u - c), hv.1], by linarith [neg_abs_le (u - c), hv.2]⟩
    have hint : Integrable (fun v : ℝ => |u - v - c| ^ p) (volume.restrict (Set.Icc 0 1)) :=
      (hI.1.mono_set hsub_u).congr (Eventually.of_forall fun v => by
        dsimp only; rw [show u - v - c = -(v - (u - c)) by ring, abs_neg])
    refine ⟨hint, fun hu => ?_⟩
    have hIc := integral_Icc_abs_sub_rpow (u - c) hp (r := |c| + 2) (by positivity)
    have hsub_c : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc ((u - c) - (|c| + 2)) ((u - c) + (|c| + 2)) :=
      fun v hv => ⟨by linarith [le_abs_self c, neg_abs_le c, hu.1, hu.2, hv.1],
        by linarith [le_abs_self c, neg_abs_le c, hu.1, hu.2, hv.2]⟩
    have heq : (fun v : ℝ => |u - v - c| ^ p) = fun v => |v - (u - c)| ^ p := funext fun v => by
      rw [show u - v - c = -(v - (u - c)) by ring, abs_neg]
    rw [heq]
    exact (setIntegral_mono_set hIc.1 (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall hsub_c)).trans_eq hIc.2
  refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (h1d_slice c₁ x.1).1.mul_prod (h1d_slice c₂ x.2).1
  · let C : ℝ := (2 * (|c₁| + 2) ^ (p + 1) / (p + 1)) * (2 * (|c₂| + 2) ^ (p + 1) / (p + 1))
    refine (integrableOn_const (C := C) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnorm : (fun y : ℝ × ℝ => ‖|x.1 - y.1 - c₁| ^ p * |x.2 - y.2 - c₂| ^ p‖) =
        fun y => |x.1 - y.1 - c₁| ^ p * |x.2 - y.2 - c₂| ^ p := funext fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
    rw [hnorm, unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun y₁ : ℝ => |x.1 - y₁ - c₁| ^ p) (g := fun y₂ : ℝ => |x.2 - y₂ - c₂| ^ p)]
    exact mul_le_mul ((h1d_slice c₁ x.1).2 hx.1) ((h1d_slice c₂ x.2).2 hx.2)
      (setIntegral_nonneg measurableSet_Icc fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _)) (by linarith))

private lemma ae_axis_ne (c : ℝ) :
    (∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ), p.1.1 - p.2.1 ≠ c) ∧
    (∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ), p.1.2 - p.2.2 ≠ c) := by
  constructor
  · rw [ae_iff]; simp only [not_not]; rw [Measure.volume_eq_prod]
    have hms : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.2.1 = c} :=
      measurableSet_eq_fun ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)) measurable_const
    rw [Measure.prod_apply hms]
    have hz : ∀ x : ℝ × ℝ, volume {a : ℝ × ℝ | x.1 - a.1 = c} = 0 := fun x => by
      rw [show {a : ℝ × ℝ | x.1 - a.1 = c} = {x.1 - c} ×ˢ Set.univ by
        ext ⟨y₁, y₂⟩; simp only [Set.mem_ofPred, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
        constructor <;> intro h <;> linarith,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    simp_rw [show ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.2.1 = c} =
      {a : ℝ × ℝ | x.1 - a.1 = c} from fun _ => rfl, hz]; simp
  · rw [ae_iff]; simp only [not_not]; rw [Measure.volume_eq_prod]
    have hms : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 - p.2.2 = c} :=
      measurableSet_eq_fun ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)) measurable_const
    rw [Measure.prod_apply hms]
    have hz : ∀ x : ℝ × ℝ, volume {a : ℝ × ℝ | x.2 - a.2 = c} = 0 := fun x => by
      rw [show {a : ℝ × ℝ | x.2 - a.2 = c} = Set.univ ×ˢ {x.2 - c} by
        ext ⟨y₁, y₂⟩; simp only [Set.mem_ofPred, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, true_and]
        constructor <;> intro h <;> linarith,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    simp_rw [show ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 - p.2.2 = c} =
      {a : ℝ × ℝ | x.2 - a.2 = c} from fun _ => rfl, hz]; simp

private lemma round_eq_zero_or_one_or_neg_one {u : ℝ} (hu : |u| ≤ 1) :
    round u = 0 ∨ round u = 1 ∨ round u = -1 := by
  have habs : |(round u : ℝ)| ≤ 3 / 2 := by
    have h2' := abs_add_le u (-(u - (round u : ℝ)))
    rw [abs_neg, show u + -(u - (round u : ℝ)) = (round u : ℝ) by ring] at h2'
    linarith [abs_sub_round u]
  have hi : |round u| < 2 := by
    by_contra hc; push Not at hc
    linarith [show (2 : ℝ) ≤ |(round u : ℝ)| by exact_mod_cast hc]
  rcases abs_lt.mp hi with ⟨ha, hb⟩; omega

/-- Almost every pair `(x, y) ∈ unitSquare ×ˢ unitSquare` satisfies `0 < physTorusDist 1 x y`. -/
theorem ae_physTorusDist_one_pos :
    ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(volume.restrict (unitSquare ×ˢ unitSquare)),
      0 < physTorusDist 1 p.1 p.2 := by
  filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare),
    ae_restrict_of_ae (ae_axis_ne 0).1, ae_restrict_of_ae (ae_axis_ne 1).1,
    ae_restrict_of_ae (ae_axis_ne (-1)).1] with p hp h0 h1 hm1
  have hround := round_eq_zero_or_one_or_neg_one (u := p.1.1 - p.2.1)
    (abs_le.mpr ⟨by linarith [hp.1.1.1, hp.2.1.2], by linarith [hp.1.1.2, hp.2.1.1]⟩)
  have htd : 0 < torusDist1D (p.1.1 - p.2.1) := by
    unfold torusDist1D; rcases hround with hr | hr | hr <;> rw [hr]
    · simpa using abs_pos.mpr h0
    · simp only [Int.cast_one]; exact abs_pos.mpr (sub_ne_zero.mpr h1)
    · simp only [Int.cast_neg, Int.cast_one]; exact abs_pos.mpr (sub_ne_zero.mpr hm1)
  unfold physTorusDist; rw [Nat.cast_one, one_mul]
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Subcritical Exponential Integrability (`β² < 4π`):**
for every `m > 0` and every `β : ℝ` with `β² < 4π`, the continuum exponential covariance kernel
`exp(β² unitGreenHeat m 0 x y)` is integrable on `T² × T²`. -/
theorem integrableOn_exp_beta_sq_unitGreenHeat {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (β ^ 2 * unitGreenHeat m 0 p.1 p.2))
      (unitSquare ×ˢ unitSquare) volume := by
  let α : ℝ := β ^ 2 / (2 * Real.pi)
  have hα_nn : 0 ≤ α := div_nonneg (sq_nonneg β) (by positivity)
  have hα_lt2 : α < 2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith)
  have hp_gt : -(1 : ℝ) < -(α / 2) := by linarith
  let shifts : Finset ℝ := {0, 1, -1}
  let dom : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun p =>
    Real.exp (β ^ 2 * greenLogConst m) *
      ∑ c₁ ∈ shifts, ∑ c₂ ∈ shifts,
        |p.1.1 - p.2.1 - c₁| ^ (-(α / 2)) * |p.1.2 - p.2.2 - c₂| ^ (-(α / 2))
  have hdom_int : IntegrableOn dom (unitSquare ×ˢ unitSquare) volume :=
    (integrable_finsetSum shifts fun c₁ _ =>
      integrable_finsetSum shifts fun c₂ _ =>
        integrableOn_prod_abs_sub_rpow c₁ c₂ hp_gt).const_mul _
  refine hdom_int.mono'
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_unitGreenHeat_zero m))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare),
    ae_restrict_of_ae (ae_axis_ne 0).1, ae_restrict_of_ae (ae_axis_ne 1).1,
    ae_restrict_of_ae (ae_axis_ne (-1)).1,
    ae_restrict_of_ae (ae_axis_ne 0).2, ae_restrict_of_ae (ae_axis_ne 1).2,
    ae_restrict_of_ae (ae_axis_ne (-1)).2] with p hp h10 h11 h1m h20 h21 h2m
  have hround_mem : ∀ u : ℝ, |u| ≤ 1 → (round u : ℝ) ∈ shifts := fun u hu => by
    rcases round_eq_zero_or_one_or_neg_one hu with hr | hr | hr <;> simp [shifts, hr]
  have h1_mem : (round (p.1.1 - p.2.1) : ℝ) ∈ shifts :=
    hround_mem _ (abs_le.mpr ⟨by linarith [hp.1.1.1, hp.2.1.2], by linarith [hp.1.1.2, hp.2.1.1]⟩)
  have h2_mem : (round (p.1.2 - p.2.2) : ℝ) ∈ shifts :=
    hround_mem _ (abs_le.mpr ⟨by linarith [hp.1.2.1, hp.2.2.2], by linarith [hp.1.2.2, hp.2.2.1]⟩)
  have hd1_pos : 0 < torusDist1D (p.1.1 - p.2.1) := by
    unfold torusDist1D
    simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at h1_mem
    rcases h1_mem with hr | hr | hr <;> rw [hr]
    · simpa using abs_pos.mpr h10
    · exact abs_pos.mpr (sub_ne_zero.mpr h11)
    · exact abs_pos.mpr (sub_ne_zero.mpr h1m)
  have hd2_pos : 0 < torusDist1D (p.1.2 - p.2.2) := by
    unfold torusDist1D
    simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at h2_mem
    rcases h2_mem with hr | hr | hr <;> rw [hr]
    · simpa using abs_pos.mpr h20
    · exact abs_pos.mpr (sub_ne_zero.mpr h21)
    · exact abs_pos.mpr (sub_ne_zero.mpr h2m)
  set d1 := torusDist1D (p.1.1 - p.2.1)
  set d2 := torusDist1D (p.1.2 - p.2.2)
  have hsqrt_le : Real.sqrt (d1 * d2) ≤ physTorusDist 1 p.1 p.2 := by
    unfold physTorusDist; rw [Nat.cast_one, one_mul]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d1 - d2), hd1_pos, hd2_pos])
  have hd_pos : 0 < physTorusDist 1 p.1 p.2 := lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hd1_pos hd2_pos)) hsqrt_le
  have hpow_le : (physTorusDist 1 p.1 p.2) ^ (-α) ≤ d1 ^ (-(α / 2)) * d2 ^ (-(α / 2)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (mul_pos hd1_pos hd2_pos)) hsqrt_le
      (neg_nonpos.mpr hα_nn)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hd1_pos hd2_pos).le,
      Real.mul_rpow hd1_pos.le hd2_pos.le, show (1 : ℝ) / 2 * -α = -(α / 2) by ring] at h1
    exact h1
  have hsum_ge : d1 ^ (-(α / 2)) * d2 ^ (-(α / 2)) ≤
      ∑ c₁ ∈ shifts, ∑ c₂ ∈ shifts,
        |p.1.1 - p.2.1 - c₁| ^ (-(α / 2)) * |p.1.2 - p.2.2 - c₂| ^ (-(α / 2)) := by
    have hterm : d1 ^ (-(α / 2)) * d2 ^ (-(α / 2)) ≤
        ∑ c₂ ∈ shifts, |p.1.1 - p.2.1 - (round (p.1.1 - p.2.1) : ℝ)| ^ (-(α / 2)) *
          |p.1.2 - p.2.2 - c₂| ^ (-(α / 2)) :=
      Finset.single_le_sum (f := fun c₂ => |p.1.1 - p.2.1 - (round (p.1.1 - p.2.1) : ℝ)| ^ (-(α / 2)) *
          |p.1.2 - p.2.2 - c₂| ^ (-(α / 2)))
        (fun _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) h2_mem
    exact hterm.trans (Finset.single_le_sum
      (f := fun c₁ => ∑ c₂ ∈ shifts, |p.1.1 - p.2.1 - c₁| ^ (-(α / 2)) * |p.1.2 - p.2.2 - c₂| ^ (-(α / 2)))
      (fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) h1_mem)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (β ^ 2 * unitGreenHeat m 0 p.1 p.2)
      ≤ Real.exp (β ^ 2 * greenLogConst m) * (physTorusDist 1 p.1 p.2) ^ (-α) :=
        exp_beta_sq_unitGreenHeat_le hm le_rfl β hd_pos
    _ ≤ Real.exp (β ^ 2 * greenLogConst m) * (d1 ^ (-(α / 2)) * d2 ^ (-(α / 2))) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ ≤ dom p := mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos _).le

/-! ### 3. Pointwise and Dominated `δ → 0⁺` Convergence of Exponential Covariance Integrals -/

/-- Pointwise convergence `unitGreenHeat m δ x y → unitGreenHeat m 0 x y` as `δ → 0⁺`
for every off-diagonal pair `physTorusDist 1 x y > 0`. -/
theorem tendsto_unitGreenHeat_zero {m : ℝ} (hm : 0 < m) {x y : ℝ × ℝ}
    (hd : 0 < physTorusDist 1 x y) :
    Tendsto (fun δ : ℝ => unitGreenHeat m δ x y) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (unitGreenHeat m 0 x y)) := by
  let g : ℝ → ℝ := fun t => Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := integrableOn_heatIntegrand_Ioi_zero hm hd
  have hrew : ∀ δ : ℝ, 0 < δ →
      unitGreenHeat m δ x y = ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi δ).indicator g t := fun δ hδ => by
    unfold unitGreenHeat
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hδ.le]
  have hev : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      unitGreenHeat m δ x y = ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi δ).indicator g t :=
    eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => hrew δ hδ
  refine (tendsto_congr' hev).mpr ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖) ?_ ?_ hg_int.norm ?_
  · exact eventually_nhdsWithin_of_forall fun δ _ =>
      (hg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
  · exact eventually_nhdsWithin_of_forall fun δ _ => Eventually.of_forall fun t => by
      by_cases ht : t ∈ Set.Ioi δ
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with δ hδ
    exact (Set.indicator_of_mem hδ.2 g).symm

/-- Subcritical `δ → 0⁺` convergence of `∫_{T² × T²} exp(β² unitGreenHeat m δ x y) dx dy`
for every `m > 0` and `β² < 4π`. -/
theorem tendsto_integral_exp_beta_sq_unitGreenHeat {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) :
    Tendsto (fun δ : ℝ => ∫ p in unitSquare ×ˢ unitSquare, Real.exp (β ^ 2 * unitGreenHeat m δ p.1 p.2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ p in unitSquare ×ˢ unitSquare, Real.exp (β ^ 2 * unitGreenHeat m 0 p.1 p.2))) := by
  have hdom := integrableOn_exp_beta_sq_unitGreenHeat hm hβ
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (β ^ 2 * unitGreenHeat m 0 p.1 p.2)) ?_ ?_ hdom ?_
  · exact eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) =>
      (Real.continuous_exp.comp (continuous_const.mul (continuous_unitGreenHeat hm hδ))).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_
    filter_upwards [ae_physTorusDist_one_pos] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (unitGreenHeat_anti hm le_rfl hδ.le (Or.inr hp)) (sq_nonneg β))
  · filter_upwards [ae_physTorusDist_one_pos] with p hp
    exact (Real.continuous_exp.tendsto _).comp ((tendsto_unitGreenHeat_zero hm hp).const_mul (β ^ 2))

/-- `δ → 0⁺` convergence of `∫_{T² × T²} exp(-β² unitGreenHeat m δ x y) dx dy` (valid for ALL `β : ℝ`). -/
theorem tendsto_integral_exp_neg_beta_sq_unitGreenHeat {m : ℝ} (hm : 0 < m) (β : ℝ) :
    Tendsto (fun δ : ℝ => ∫ p in unitSquare ×ˢ unitSquare, Real.exp (-(β ^ 2 * unitGreenHeat m δ p.1 p.2)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ p in unitSquare ×ˢ unitSquare, Real.exp (-(β ^ 2 * unitGreenHeat m 0 p.1 p.2)))) := by
  have hdom : IntegrableOn (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (1 : ℝ)) (unitSquare ×ˢ unitSquare) volume :=
    integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ hdom ?_
  · exact eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) =>
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_unitGreenHeat hm hδ)).neg)).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun δ _ => Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg β) (unitGreenHeat_nonneg m δ p.1 p.2)))
  · filter_upwards [ae_physTorusDist_one_pos] with p hp
    exact (Real.continuous_exp.tendsto _).comp ((tendsto_unitGreenHeat_zero hm hp).const_mul (β ^ 2)).neg

end

end SymmetryPhysics.QFT2D.Schwinger2D
