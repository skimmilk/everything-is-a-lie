/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonWrapDom

/-!
# Uniform Positive-Definite Kernel Domination on `quarterSquare = [-1/8, 1/8]²`

Constructs the `δ`- and `N`-independent symmetric positive-definite excess kernel
`sgDomPlusKernel m` with uniformly bounded diagonal on `quarterSquare = [-1/8, 1/8]²`, proving
that for ALL `m > 0`, ALL `δ ∈ (0, 1]`, and ALL `N : ℕ`:
`sgDomBigKernel m δ - heatCov m δ N ≥_PD 0` on `quarterSquare`, where
`sgDomBigKernel m δ = smoothMasslessGreen2D δ + sgDomPlusKernel m`.

1. **Long-Time `t > 1` Tail Domination (`tailAuxH`, `isPDOn_tail_dom`):** uses the exact
   rank-2 square identity
   `(1 + t) h(x) h(y) - h(x) - h(y) + t⁻¹ = h(x) h(y) + (√t h(x) - t^{-1/2})(√t h(y) - t^{-1/2})`
   and the power series of `exp(⟨x, y⟩ / (2 t))` to prove
   `(gauss2D t (x - y) - refHeat t) + (4π)⁻¹ (h_t(x) h_t(y) + t⁻²) ≥_PD 0`.
2. **Uniform Diagonal Bound (`sgDomPlusKernel_diag_le`) & Symmetry (`sgDomBigKernel_symm`):**
   bounds `sgDomPlusKernel m x x ≤ M_+(m)` uniformly on `quarterSquare`, independently of `δ, N`.
3. **Final Uniform PD Domination (`isPDOn_sgDomBigKernel_sub_heatCov`, `isPDOn_sgDomBigKernel`):**
   combines Fourier tail domination, `t > 1` massive heat kernel, `t ∈ (δ, 1]` wrapping domination,
   and `smoothMasslessGreen2D_eq_heat_decomp`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Long-Time `t > 1` Tail Domination -/

/-- Auxiliary function `tailAuxH t x = 1 - exp(-(x₁² + x₂²) / (4 t))` for `t > 1` tail domination. -/
def tailAuxH (t : ℝ) (x : ℝ × ℝ) : ℝ :=
  1 - Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t))

theorem isPDOn_tail_dom {t : ℝ} (ht : 1 < t) :
    IsPDOn (fun x y => (gauss2D t (x - y) - refHeat t) +
      (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t y + (t ^ 2)⁻¹)) Set.univ := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hc_nn : 0 ≤ (4 * Real.pi * t)⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * t))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))))
  have hpd_c := IsPDOn.const hc_nn Set.univ
  have hpd_h := (IsPDOn.rankOne (tailAuxH t) Set.univ).smul (show 0 ≤ (4 * Real.pi * t)⁻¹ by positivity)
  have hpd_r := (IsPDOn.rankOne (fun x => Real.sqrt t * tailAuxH t x - (Real.sqrt t)⁻¹) Set.univ).smul
    (show 0 ≤ (4 * Real.pi * t)⁻¹ by positivity)
  have hpd_pow : ∀ k : ℕ, IsPDOn (fun x y =>
      Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
        (x.1 * y.1 + x.2 * y.2) ^ k) Set.univ := fun k => by
    have hfin : IsPDOn (fun x y => ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) *
          ((Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * x.1 ^ r * x.2 ^ (k - r)) *
           (Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) * y.1 ^ r * y.2 ^ (k - r)))) Set.univ := by
      intro m pts c _
      have hswap : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * ((Real.exp (-((pts i).1 ^ 2 + (pts i).2 ^ 2) / (4 * t)) * (pts i).1 ^ r * (pts i).2 ^ (k - r)) *
            (Real.exp (-((pts j).1 ^ 2 + (pts j).2 ^ 2) / (4 * t)) * (pts j).1 ^ r * (pts j).2 ^ (k - r))) =
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
            (∑ i : Fin m, c i * (Real.exp (-((pts i).1 ^ 2 + (pts i).2 ^ 2) / (4 * t)) * (pts i).1 ^ r * (pts i).2 ^ (k - r))) ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hswap]; exact Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    refine hfin.congr fun x _ y _ => ?_
    rw [add_pow]
    have hmul : Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
        ∑ r ∈ Finset.range (k + 1), (x.1 * y.1) ^ r * (x.2 * y.2) ^ (k - r) * (k.choose r : ℝ) =
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
          ((Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * x.1 ^ r * x.2 ^ (k - r)) *
           (Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) * y.1 ^ r * y.2 ^ (k - r))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
    exact hmul.symm
  have hsum_ser : ∀ x y : ℝ × ℝ, Summable (fun j : ℕ =>
      (4 * Real.pi * t)⁻¹ * (((j + 1).factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ (j + 1)) *
        (Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
          (x.1 * y.1 + x.2 * y.2) ^ (j + 1))) := fun x y => by
    have hs := ((Real.summable_pow_div_factorial ((x.1 * y.1 + x.2 * y.2) / (2 * t))).comp_injective Nat.succ_injective).mul_left
      ((4 * Real.pi * t)⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)))
    refine hs.congr fun j => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, div_eq_mul_inv, mul_pow]; ring
  have hpd_ser := IsPDOn.tsum
    (fun j : ℕ => (hpd_pow (j + 1)).smul
      (show 0 ≤ (4 * Real.pi * t)⁻¹ * (((j + 1).factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ (j + 1)) by positivity))
    (fun x _ y _ => hsum_ser x y)
  refine (((hpd_c.add hpd_h).add hpd_r).add hpd_ser).congr fun x _ y _ => ?_
  have hexp_ser : Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
      (Real.exp ((x.1 * y.1 + x.2 * y.2) / (2 * t)) - 1) =
      ∑' j : ℕ, (((j + 1).factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ (j + 1)) *
        (Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
          (x.1 * y.1 + x.2 * y.2) ^ (j + 1)) := by
    have h0 := (Real.summable_pow_div_factorial ((x.1 * y.1 + x.2 * y.2) / (2 * t))).tsum_eq_zero_add
    have he : Real.exp ((x.1 * y.1 + x.2 * y.2) / (2 * t)) =
        1 + ∑' j : ℕ, ((x.1 * y.1 + x.2 * y.2) / (2 * t)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only; rw [h0]; simp
    rw [he, add_sub_cancel_left, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [div_eq_mul_inv _ ((j + 1).factorial : ℝ), div_eq_mul_inv _ (2 * t), mul_pow]; ring
  have hser_eq : ∑' j : ℕ, (4 * Real.pi * t)⁻¹ * (((j + 1).factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ (j + 1)) *
        (Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
          (x.1 * y.1 + x.2 * y.2) ^ (j + 1)) =
      (4 * Real.pi * t)⁻¹ * (Real.exp (-((x - y).1 ^ 2 + (x - y).2 ^ 2) / (4 * t)) -
        Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t))) := by
    rw [show (fun j : ℕ => (4 * Real.pi * t)⁻¹ * (((j + 1).factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ (j + 1)) *
        (Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
          (x.1 * y.1 + x.2 * y.2) ^ (j + 1))) =
        fun j => (4 * Real.pi * t)⁻¹ * ((((j + 1).factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ (j + 1)) *
          (Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) *
            (x.1 * y.1 + x.2 * y.2) ^ (j + 1))) from funext fun _ => by ring,
      tsum_mul_left, ← hexp_ser]
    congr 1; rw [mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add]
    congr 2; simp only [Prod.fst_sub, Prod.snd_sub]; field_simp [ht0.ne']; ring
  rw [hser_eq, gauss2D_eq ht0, refHeat]
  have hsq_t : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hinv_t : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by rw [← mul_inv, hsq_t]
  have hcan_t : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ht0)
  have hrank : (Real.sqrt t * tailAuxH t x - (Real.sqrt t)⁻¹) * (Real.sqrt t * tailAuxH t y - (Real.sqrt t)⁻¹) =
      t * tailAuxH t x * tailAuxH t y - tailAuxH t x - tailAuxH t y + t⁻¹ := by
    linear_combination tailAuxH t x * tailAuxH t y * hsq_t + hinv_t - (tailAuxH t x + tailAuxH t y) * hcan_t
  rw [hrank]
  have ha : Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) = 1 - tailAuxH t x := by unfold tailAuxH; ring
  have hb : Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / (4 * t)) = 1 - tailAuxH t y := by unfold tailAuxH; ring
  rw [ha, hb]; field_simp [ht0.ne', Real.pi_ne_zero]; ring

/-! ### 2. `sgDomPlusKernel`, `sgDomBigKernel`, Uniform Diagonal Bound & Final PD Domination -/

/-- `δ`- and `N`-independent symmetric positive-definite excess kernel `K_+(m; x, y)`. -/
def sgDomPlusKernel (m : ℝ) (x y : ℝ × ℝ) : ℝ :=
  unitGreenHeat m 1 x y +
  (∫ t in Set.Ioc (0 : ℝ) 1, wrapDom2D t x y) +
  sgRefConst0 +
  ∫ t in Set.Ioi (1 : ℝ), (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t y + (t ^ 2)⁻¹)

/-- Dominating covariance kernel `C_big(m, δ; x, y) = smoothMasslessGreen2D δ x y + K_+(m; x, y)`. -/
def sgDomBigKernel (m δ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  smoothMasslessGreen2D δ x y + sgDomPlusKernel m x y

private lemma measurable_wrapDom2D (x y : ℝ × ℝ) : Measurable (fun t : ℝ => wrapDom2D t x y) := by
  have hm_w : ∀ (φ : ℝ → ℝ), Measurable φ → ∀ u v,
      Measurable (fun t : ℝ => 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
          φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))) := fun φ hφ u v => by
    refine Measurable.mul (by fun_prop) (Measurable.tsum fun k => ?_)
    have h1 : Measurable (fun t : ℝ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t))) := by
      fun_prop
    exact (h1.mul (hφ.comp (by fun_prop))).mul (hφ.comp (by fun_prop))
  unfold wrapDom2D wrapPos1D wrapNeg1D gauss1D
  have h1 := hm_w Real.cosh Real.continuous_cosh.measurable
  have h2 := hm_w Real.sinh Real.continuous_sinh.measurable
  exact ((((by fun_prop : Measurable _).mul (h1 x.2 y.2)).add ((h1 x.1 y.1).mul (by fun_prop))).add
    ((h1 x.1 y.1).mul (h1 x.2 y.2))).add ((h2 x.1 y.1).mul (h2 x.2 y.2))

private lemma integrableOn_wrapDom2D {x y : ℝ × ℝ} (hx : x ∈ quarterSquare) (hy : y ∈ quarterSquare) :
    IntegrableOn (fun t : ℝ => wrapDom2D t x y) (Set.Ioc (0 : ℝ) 1) volume := by
  refine (integrableOn_const (C := (4 / Real.pi) * (4 * wrapConst + 8 * wrapConst ^ 2)) (by simp)).mono'
    (measurable_wrapDom2D x y).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  rw [Real.norm_eq_abs]; exact abs_wrapDom2D_le ht.1 ht.2 hx hy

private lemma integrableOn_tailPlus (x y : ℝ × ℝ) :
    IntegrableOn (fun t : ℝ => (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t y + (t ^ 2)⁻¹))
      (Set.Ioi (1 : ℝ)) volume := by
  let C : ℝ := (4 * Real.pi)⁻¹ * (((x.1 ^ 2 + x.2 ^ 2) / 4) * ((y.1 ^ 2 + y.2 ^ 2) / 4) + 1)
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C).mono'
    (by unfold tailAuxH; fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hbd : ∀ z : ℝ × ℝ, 0 ≤ tailAuxH t z ∧ tailAuxH t z ≤ (z.1 ^ 2 + z.2 ^ 2) / (4 * t) := fun z => by
    unfold tailAuxH
    refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]) (by positivity))), ?_⟩
    rw [show -(z.1 ^ 2 + z.2 ^ 2) / (4 * t) = -((z.1 ^ 2 + z.2 ^ 2) / (4 * t)) by ring]
    linarith [Real.add_one_le_exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t)))]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hbd x).1 (hbd y).1) (by positivity))),
    show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
  have hmul := mul_le_mul (hbd x).2 (hbd y).2 (hbd y).1 (by positivity)
  have hmul' : ((x.1 ^ 2 + x.2 ^ 2) / (4 * t)) * ((y.1 ^ 2 + y.2 ^ 2) / (4 * t)) =
      (((x.1 ^ 2 + x.2 ^ 2) / 4) * ((y.1 ^ 2 + y.2 ^ 2) / 4)) * (t ^ 2)⁻¹ := by
    field_simp [ht0.ne']
  dsimp [C]
  calc (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t y + (t ^ 2)⁻¹)
      ≤ (4 * Real.pi)⁻¹ * ((((x.1 ^ 2 + x.2 ^ 2) / 4) * ((y.1 ^ 2 + y.2 ^ 2) / 4)) * (t ^ 2)⁻¹ + (t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (hmul.trans hmul'.le) le_rfl) (by positivity)
    _ = _ := by ring

private lemma integrableOn_heatKernel2D_Ioc {m δ : ℝ} (hδ : 0 < δ) {x y : ℝ × ℝ}
    (hx : x ∈ quarterSquare) (hy : y ∈ quarterSquare) :
    IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))
      (Set.Ioc δ 1) volume := by
  let B1 : ℝ := (Real.sqrt (4 * Real.pi * δ))⁻¹ * (1 + 4 * wrapConst)
  have hmeas_hk : ∀ u : ℝ, Measurable (fun t : ℝ => heatKernel1D t u) := fun u => by
    unfold heatKernel1D; exact (by fun_prop : Measurable _).mul (Measurable.tsum fun _ => by fun_prop)
  refine (integrableOn_const (C := B1 * B1) (by simp)).mono'
    (((by fun_prop : Measurable _).mul (hmeas_hk _)).mul (hmeas_hk _)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have ht0 : 0 < t := lt_trans hδ ht.1
  have h1d_bd : ∀ {u v : ℝ}, u ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) → v ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) →
      heatKernel1D t (u - v) ≤ B1 := fun {u v} hu hv => by
    rw [heatKernel1D_sub_eq_gauss_add_wrap ht0 u v]
    obtain ⟨hp, hn⟩ := abs_wrap_1D_le ht0 ht.2 hu hv
    have hsq_le : (Real.sqrt (4 * Real.pi * t))⁻¹ ≤ (Real.sqrt (4 * Real.pi * δ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by nlinarith [ht.1, Real.pi_pos]))
    have hg_le : gauss1D t (u - v) ≤ (Real.sqrt (4 * Real.pi * δ))⁻¹ := by
      unfold gauss1D
      exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u - v)]) (by positivity)))).trans hsq_le
    have he1 : Real.exp (-1 / (16 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hstep : 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst ≤
        2 * (Real.sqrt (4 * Real.pi * δ))⁻¹ * wrapConst := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsq_le zero_le_two) he1
        (Real.exp_pos _).le (by positivity)) wrapConst_nonneg
      linarith
    have hwp : wrapPos1D t u v ≤ 2 * (Real.sqrt (4 * Real.pi * δ))⁻¹ * wrapConst := ((le_abs_self _).trans hp).trans hstep
    have hwn : -wrapNeg1D t u v ≤ 2 * (Real.sqrt (4 * Real.pi * δ))⁻¹ * wrapConst := ((neg_le_abs _).trans hn).trans hstep
    dsimp [B1]; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg _ _)) (heatKernel1D_nonneg _ _))]
  have hmul := mul_le_mul (h1d_bd hx.1 hy.1) (h1d_bd hx.2 hy.2) (heatKernel1D_nonneg _ _) (by dsimp [B1]; positivity [wrapConst_nonneg])
  have hexp : Real.exp (-(m ^ 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m, ht0])
  calc Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)
      = Real.exp (-(m ^ 2) * t) * (heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)) := by ring
    _ ≤ 1 * (B1 * B1) := mul_le_mul hexp hmul (mul_nonneg (heatKernel1D_nonneg _ _) (heatKernel1D_nonneg _ _)) zero_le_one
    _ = B1 * B1 := one_mul _

theorem isPDOn_sgDomPlusKernel {m : ℝ} (hm : 0 < m) : IsPDOn (sgDomPlusKernel m) quarterSquare := by
  have h1 : IsPDOn (unitGreenHeat m 1) quarterSquare := by
    have hfull : IsPDOn (unitGreenHeat m 1) Set.univ := (IsPDOn.tsum (fun k : ℤ × ℤ => (IsPDOn.rankOne (fourierBasis2D k) Set.univ).smul
      (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le))) (fun x _ y _ => by
        refine Summable.of_norm_bounded ((summable_exp_neg_mul_gffEig_inv hm zero_lt_one).mul_left 2) fun k => ?_
        have hg : 0 ≤ Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ :=
          mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg, abs_mul]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ * (|fourierBasis2D k x| * |fourierBasis2D k y|)
            ≤ Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (abs_fourierBasis2D_le k x) (abs_fourierBasis2D_le k y)
                (abs_nonneg _) (Real.sqrt_nonneg _)) hg
          _ = 2 * (Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹) := by
              linear_combination (Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹) * hsq)).congr
      (fun x _ y _ => by
        rw [unitGreenHeat_eq_tsum_fourierBasis2D hm zero_lt_one x y]; exact tsum_congr fun k => by ring)
    exact hfull.mono (Set.subset_univ _)
  have h2 : IsPDOn (fun x y => ∫ t in Set.Ioc (0 : ℝ) 1, wrapDom2D t x y) quarterSquare :=
    IsPDOn.setIntegral measurableSet_Ioc (fun t ht => (isPDOn_wrapDom2D ht.1).mono (Set.subset_univ _))
      (fun x hx y hy => integrableOn_wrapDom2D hx hy)
  have h3 := IsPDOn.const sgRefConst0_nonneg quarterSquare
  have h4 : IsPDOn (fun x y => ∫ t in Set.Ioi (1 : ℝ), (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t y + (t ^ 2)⁻¹))
      quarterSquare :=
    IsPDOn.setIntegral measurableSet_Ioi
      (fun t _ => ((IsPDOn.rankOne (tailAuxH t) quarterSquare).add (IsPDOn.const (by positivity) quarterSquare)).smul (by positivity))
      (fun x _ y _ => integrableOn_tailPlus x y)
  exact ((h1.add h2).add h3).add h4

/-- Uniform `δ`- and `N`-independent diagonal upper bound for `sgDomPlusKernel m` on `quarterSquare`. -/
theorem sgDomPlusKernel_diag_le {m : ℝ} (hm : 0 < m) :
    ∃ M > 0, ∀ x ∈ quarterSquare, sgDomPlusKernel m x x ≤ M := by
  let M₁ : ℝ := 2 * ∑' k : ℤ × ℤ, Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹
  let M₂ : ℝ := (4 / Real.pi) * (4 * wrapConst + 8 * wrapConst ^ 2)
  let M₄ : ℝ := (4 * Real.pi)⁻¹ * 2
  refine ⟨M₁ + M₂ + sgRefConst0 + M₄ + 1, by
    have hM₁ : 0 ≤ M₁ := mul_nonneg zero_le_two (tsum_nonneg fun k => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le))
    have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity [wrapConst_nonneg]
    have hM₄ : 0 ≤ M₄ := by dsimp [M₄]; positivity
    linarith [sgRefConst0_nonneg], fun x hx => ?_⟩
  have hb1 : unitGreenHeat m 1 x x ≤ M₁ := by
    rw [unitGreenHeat_eq_tsum_fourierBasis2D hm zero_lt_one x x]
    have hsum := summable_exp_neg_mul_gffEig_inv hm zero_lt_one
    have hle_k : ∀ k : ℤ × ℤ, |Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k x| ≤
        2 * (Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹) := fun k => by
      have hg : 0 ≤ Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ := mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
      rw [abs_mul, abs_mul, abs_of_nonneg hg]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ * |fourierBasis2D k x| * |fourierBasis2D k x|
          ≤ Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ * Real.sqrt 2 * Real.sqrt 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k x) hg) (abs_fourierBasis2D_le k x) (abs_nonneg _) (by positivity)
        _ = 2 * (Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹) := by linear_combination (Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹) * hsq
    have hsf : Summable (fun k : ℤ × ℤ => Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k x) :=
      Summable.of_norm_bounded (hsum.mul_left 2) fun k => by simpa [Real.norm_eq_abs] using hle_k k
    calc ∑' k : ℤ × ℤ, Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k x
        ≤ ∑' k : ℤ × ℤ, 2 * (Real.exp (-1 * gffEig m k) * (gffEig m k)⁻¹) :=
          hsf.tsum_le_tsum (fun k => (le_abs_self _).trans (hle_k k)) (hsum.mul_left 2)
      _ = M₁ := tsum_mul_left
  have hb2 : ∫ t in Set.Ioc (0 : ℝ) 1, wrapDom2D t x x ≤ M₂ := by
    calc ∫ t in Set.Ioc (0 : ℝ) 1, wrapDom2D t x x
        ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, M₂ :=
          setIntegral_mono_on (integrableOn_wrapDom2D hx hx) (integrableOn_const (by simp)) measurableSet_Ioc
            fun t ht => (le_abs_self _).trans (abs_wrapDom2D_le ht.1 ht.2 hx hx)
      _ = M₂ := by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]; simp
  have hb4 : ∫ t in Set.Ioi (1 : ℝ), (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t x + (t ^ 2)⁻¹) ≤ M₄ := by
    have hpow_int : ∫ t in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ) = 1 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]; norm_num
    have hbd : ∀ t ∈ Set.Ioi (1 : ℝ),
        (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t x + (t ^ 2)⁻¹) ≤ M₄ * t ^ (-2 : ℝ) := fun t ht => by
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hx2 : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := by
        have h1 : |x.1| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
        have h2 : |x.2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hx.2.1], hx.2.2⟩
        have hs1 : x.1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_abs x.1, abs_nonneg x.1]
        have hs2 : x.2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_abs x.2, abs_nonneg x.2]
        linarith
      have hH_nn : 0 ≤ tailAuxH t x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by positivity)))
      have hH_le : tailAuxH t x ≤ t⁻¹ := by
        unfold tailAuxH
        rw [show -(x.1 ^ 2 + x.2 ^ 2) / (4 * t) = -((x.1 ^ 2 + x.2 ^ 2) / (4 * t)) by ring]
        have h1 : 1 - Real.exp (-((x.1 ^ 2 + x.2 ^ 2) / (4 * t))) ≤ (x.1 ^ 2 + x.2 ^ 2) / (4 * t) := by
          linarith [Real.add_one_le_exp (-((x.1 ^ 2 + x.2 ^ 2) / (4 * t)))]
        have h2 : (x.1 ^ 2 + x.2 ^ 2) / (4 * t) ≤ t⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; nlinarith [inv_pos.mpr ht0]
        linarith
      have hsq_le : tailAuxH t x * tailAuxH t x ≤ (t ^ 2)⁻¹ :=
        (mul_le_mul hH_le hH_le hH_nn (inv_nonneg.mpr ht0.le)).trans (by rw [← mul_inv, sq])
      rw [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
      dsimp [M₄]
      calc (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t x + (t ^ 2)⁻¹)
          ≤ (4 * Real.pi)⁻¹ * ((t ^ 2)⁻¹ + (t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (add_le_add hsq_le le_rfl) (by positivity)
        _ = (4 * Real.pi)⁻¹ * 2 * (t ^ 2)⁻¹ := by ring
    calc ∫ t in Set.Ioi (1 : ℝ), (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t x + (t ^ 2)⁻¹)
        ≤ ∫ t in Set.Ioi (1 : ℝ), M₄ * t ^ (-2 : ℝ) :=
          setIntegral_mono_on (integrableOn_tailPlus x x)
            ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul M₄)
            measurableSet_Ioi hbd
      _ = M₄ := by rw [integral_const_mul, hpow_int, mul_one]
  unfold sgDomPlusKernel; linarith

/-- **Headline Uniform PD Domination Theorem on `quarterSquare = [-1/8, 1/8]²`:**
for ALL `m > 0`, ALL `δ ∈ (0, 1]`, and ALL `N : ℕ`,
`sgDomBigKernel m δ - heatCov m δ N` is positive semidefinite on `quarterSquare`. -/
theorem isPDOn_sgDomBigKernel_sub_heatCov {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    IsPDOn (fun x y => sgDomBigKernel m δ x y - heatCov m δ N x y) quarterSquare := by
  have h1 : IsPDOn (fun x y => unitGreenHeat m δ x y - heatCov m δ N x y) quarterSquare :=
    (isPDOn_unitGreenHeat_sub_heatCov hm hδ N).mono (Set.subset_univ _)
  have hpd_w1 : IsPDOn (fun x y => ∫ t in Set.Ioc (0 : ℝ) δ, wrapDom2D t x y) quarterSquare :=
    IsPDOn.setIntegral measurableSet_Ioc (fun t ht => (isPDOn_wrapDom2D ht.1).mono (Set.subset_univ _))
      (fun x hx y hy => (integrableOn_wrapDom2D hx hy).mono_set (Set.Ioc_subset_Ioc_right hδ1))
  have hg_d1 : ∀ x y : ℝ × ℝ, IntegrableOn (fun t => gauss2D t (x - y)) (Set.Ioc δ 1) volume := fun x y => by
    refine (integrableOn_const (C := (4 * Real.pi * δ)⁻¹) (by simp)).mono'
      (by unfold gauss2D gauss1D; fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gauss2D_nonneg _ _)]
        exact (gauss2D_le_inv (lt_trans hδ ht.1) _).trans (inv_anti₀ (by positivity) (by nlinarith [ht.1, Real.pi_pos])))
  have hpd_short : IsPDOn (fun x y => ∫ t in Set.Ioc δ 1,
      (gauss2D t (x - y) + wrapDom2D t x y - Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)))
      quarterSquare := by
    refine IsPDOn.setIntegral measurableSet_Ioc (fun t ht => ?_)
      (fun x hx y hy => ((hg_d1 x y).add ((integrableOn_wrapDom2D hx hy).mono_set (Set.Ioc_subset_Ioc_left hδ.le))).sub
        (integrableOn_heatKernel2D_Ioc hδ hx hy))
    have ht0 : 0 < t := lt_trans hδ ht.1
    have hA := (isPDOn_gauss_add_wrap_sub_heatKernel2D ht0).mono (Set.subset_univ quarterSquare)
    have hB : IsPDOn (fun x y => (1 - Real.exp (-(m ^ 2) * t)) *
        (heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))) quarterSquare := by
      have h1m : 0 ≤ 1 - Real.exp (-(m ^ 2) * t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m, ht0]))
      have hhk : IsPDOn (fun x y => heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)) Set.univ := by
        have hpd_k := IsPDOn.tsum (fun k : ℤ × ℤ => (IsPDOn.rankOne (fourierBasis2D k) Set.univ).smul
          (Real.exp_pos (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * t)).le)
          (fun x _ y _ => by
            have hw : Summable (fun k : ℤ × ℤ => Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * t)) :=
              ((summable_exp_neg_mode_sq ht0).mul_of_nonneg (summable_exp_neg_mode_sq ht0)
                (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr fun k => by
                  rw [← Real.exp_add]; congr 1; ring
            refine Summable.of_norm_bounded (hw.mul_left 2) fun k => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            calc Real.exp _ * (|fourierBasis2D k x| * |fourierBasis2D k y|)
                ≤ Real.exp _ * (Real.sqrt 2 * Real.sqrt 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (abs_fourierBasis2D_le k x) (abs_fourierBasis2D_le k y)
                    (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
              _ = 2 * Real.exp _ := by linear_combination Real.exp _ * hsq)
        refine hpd_k.congr fun x _ y _ => ?_
        rw [← heatKernel2D_eq_tsum_fourierBasis2D ht0 x y]; exact tsum_congr fun k => by ring
      exact (hhk.mono (Set.subset_univ _)).smul h1m
    exact (hA.add hB).congr fun x _ y _ => by ring
  have hpd_tail : IsPDOn (fun x y => ∫ t in Set.Ioi (1 : ℝ),
      ((gauss2D t (x - y) - refHeat t) + (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t y + (t ^ 2)⁻¹)))
      quarterSquare :=
    IsPDOn.setIntegral measurableSet_Ioi (fun t ht => (isPDOn_tail_dom ht).mono (Set.subset_univ _))
      (fun x _ y _ => (integrableOn_gauss2D_sub_refHeat_Ioi (x - y)).add (integrableOn_tailPlus x y))
  have h2 : IsPDOn (fun x y => sgDomBigKernel m δ x y - unitGreenHeat m δ x y) quarterSquare := by
    refine ((hpd_w1.add hpd_short).add hpd_tail).congr fun x hx y hy => ?_
    have hhk_1 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))
        (Set.Ioi (1 : ℝ)) volume := by
      let C1 : ℝ := ∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * 1)
      have hC1_nn : 0 ≤ C1 := tsum_nonneg fun _ => (Real.exp_pos _).le
      have hmeas_hk : ∀ u : ℝ, Measurable (fun t : ℝ => heatKernel1D t u) := fun u => by
        unfold heatKernel1D; exact (by fun_prop : Measurable _).mul (Measurable.tsum fun _ => by fun_prop)
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 1).mul_const (C1 * C1)).mono'
        (((by fun_prop : Measurable _).mul (hmeas_hk _)).mul (hmeas_hk _)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hhk_le : ∀ u : ℝ, heatKernel1D t u ≤ C1 := fun u => by
        rw [← heatKernel1D_eq_tsum_cos ht0 u]
        have hs1 : Summable (fun n : ℤ => Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t) * Real.cos (2 * Real.pi * (n : ℝ) * u)) :=
          Summable.of_norm_bounded (summable_exp_neg_mode_sq ht0) fun n => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
        refine hs1.tsum_le_tsum (fun n => ?_) (summable_exp_neg_mode_sq zero_lt_one)
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ)), ht.out]))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg _ _)) (heatKernel1D_nonneg _ _)),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hhk_le _) (hhk_le _) (heatKernel1D_nonneg _ _) hC1_nn) (Real.exp_pos _).le
    have hunit_split : unitGreenHeat m δ x y =
        (∫ t in Set.Ioc δ 1, Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)) +
        unitGreenHeat m 1 x y := by
      unfold unitGreenHeat
      rw [← Set.Ioc_union_Ioi_eq_Ioi hδ1,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (integrableOn_heatKernel2D_Ioc hδ hx hy) hhk_1]
    have hw_split : ∫ t in Set.Ioc (0 : ℝ) 1, wrapDom2D t x y =
        (∫ t in Set.Ioc (0 : ℝ) δ, wrapDom2D t x y) + ∫ t in Set.Ioc δ 1, wrapDom2D t x y := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc hδ.le hδ1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((integrableOn_wrapDom2D hx hy).mono_set (Set.Ioc_subset_Ioc_right hδ1))
        ((integrableOn_wrapDom2D hx hy).mono_set (Set.Ioc_subset_Ioc_left hδ.le))]
    have hsum_gw : IntegrableOn (fun t => gauss2D t (x - y) + wrapDom2D t x y) (Set.Ioc δ 1) volume :=
      (hg_d1 x y).add ((integrableOn_wrapDom2D hx hy).mono_set (Set.Ioc_subset_Ioc_left hδ.le))
    rw [integral_sub hsum_gw (integrableOn_heatKernel2D_Ioc hδ hx hy),
      integral_add (hg_d1 x y) ((integrableOn_wrapDom2D hx hy).mono_set (Set.Ioc_subset_Ioc_left hδ.le)),
      integral_add (integrableOn_gauss2D_sub_refHeat_Ioi (x - y)) (integrableOn_tailPlus x y),
      sgDomBigKernel, smoothMasslessGreen2D_eq_heat_decomp hδ hδ1 x y, sgDomPlusKernel, hunit_split, hw_split]
    ring
  exact (h1.add h2).congr fun x _ y _ => by ring

theorem isPDOn_heatCov {m : ℝ} (hm : 0 < m) (δ : ℝ) (N : ℕ) :
    IsPDOn (heatCov m δ N) Set.univ := by
  intro k pts c _
  unfold heatCov
  have hswap : ∑ i : Fin k, ∑ j : Fin k, c i * c j *
      ∑ n ∈ box2D N, Real.exp (-δ * gffEig m n) * (gffEig m n)⁻¹ * fourierBasis2D n (pts i) * fourierBasis2D n (pts j) =
      ∑ n ∈ box2D N, (Real.exp (-δ * gffEig m n) * (gffEig m n)⁻¹) *
        (∑ i : Fin k, c i * fourierBasis2D n (pts i)) ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm n).le)) (sq_nonneg _)

theorem isPDOn_sgDomBigKernel {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsPDOn (sgDomBigKernel m δ) quarterSquare :=
  (((isPDOn_heatCov hm δ 0).mono (Set.subset_univ _)).add
    (isPDOn_sgDomBigKernel_sub_heatCov hm hδ hδ1 0)).congr fun _ _ _ _ => by ring

theorem sgDomPlusKernel_symm (m : ℝ) (x y : ℝ × ℝ) :
    sgDomPlusKernel m x y = sgDomPlusKernel m y x := by
  have h1 : unitGreenHeat m 1 x y = unitGreenHeat m 1 y x := by
    unfold unitGreenHeat; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show y.1 - x.1 = -(x.1 - y.1) by ring, show y.2 - x.2 = -(x.2 - y.2) by ring,
      heatKernel1D_symm, heatKernel1D_symm]
  have hwp : ∀ t u v, wrapPos1D t u v = wrapPos1D t v u := fun t u v => by
    unfold wrapPos1D; congr 1; refine tsum_congr fun k => ?_; rw [show (v - u) ^ 2 = (u - v) ^ 2 by ring]; ring
  have hwn : ∀ t u v, wrapNeg1D t u v = wrapNeg1D t v u := fun t u v => by
    unfold wrapNeg1D; congr 1; refine tsum_congr fun k => ?_; rw [show (v - u) ^ 2 = (u - v) ^ 2 by ring]; ring
  have hw : ∀ t, wrapDom2D t x y = wrapDom2D t y x := fun t => by
    unfold wrapDom2D gauss1D
    rw [hwp t x.2 y.2, hwp t x.1 y.1, hwn t x.1 y.1, hwn t x.2 y.2,
      show (y.1 - x.1) ^ 2 = (x.1 - y.1) ^ 2 by ring, show (y.2 - x.2) ^ 2 = (x.2 - y.2) ^ 2 by ring]
  have htail_symm : ∀ t, (4 * Real.pi)⁻¹ * (tailAuxH t x * tailAuxH t y + (t ^ 2)⁻¹) =
      (4 * Real.pi)⁻¹ * (tailAuxH t y * tailAuxH t x + (t ^ 2)⁻¹) := fun t => by ring
  unfold sgDomPlusKernel
  rw [h1, setIntegral_congr_fun measurableSet_Ioc fun t _ => hw t,
    setIntegral_congr_fun measurableSet_Ioi fun t _ => htail_symm t]

theorem smoothMasslessGreen2D_symm {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : ℝ × ℝ) :
    smoothMasslessGreen2D δ x y = smoothMasslessGreen2D δ y x := by
  rw [smoothMasslessGreen2D_eq_heat_decomp hδ hδ1 x y, smoothMasslessGreen2D_eq_heat_decomp hδ hδ1 y x]
  have hg : ∀ t, gauss2D t (x - y) = gauss2D t (y - x) := fun t => by
    unfold gauss2D gauss1D; simp only [Prod.fst_sub, Prod.snd_sub]
    rw [show (y.1 - x.1) ^ 2 = (x.1 - y.1) ^ 2 by ring, show (y.2 - x.2) ^ 2 = (x.2 - y.2) ^ 2 by ring]
  rw [setIntegral_congr_fun measurableSet_Ioc fun t _ => hg t,
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [hg t]]

theorem sgDomBigKernel_symm {m δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : ℝ × ℝ) :
    sgDomBigKernel m δ x y = sgDomBigKernel m δ y x := by
  unfold sgDomBigKernel; rw [smoothMasslessGreen2D_symm hδ hδ1 x y, sgDomPlusKernel_symm m x y]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
