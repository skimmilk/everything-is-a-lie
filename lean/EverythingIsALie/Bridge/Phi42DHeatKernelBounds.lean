/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DHeatKernel

/-!
# Volume-Uniform Pointwise Bounds for the Periodic Green's Function on `T²_L`

Establishes `L`-independent physical-space pointwise bounds for `unitGreenHeat (L * m) 0`
on the scaled periodic torus `T²_L` (`L ≥ 1`, `m > 0`):

1. **Rescaled integral, measurability, `δ = 0` integrability & monotonicity (`unitGreenHeat_scale`,
   `measurable_unitGreenHeat_zero`, `integrableOn_heatIntegrand_Ioi_zero`, `unitGreenHeat_anti`).**
2. **Short-distance bound (`unitGreenHeat_short_dist_le`):**
   `L`-independent `d^{-1/6}` short-distance bound for `physTorusDist L x y > 0`.
3. **Off-cell decay (`unitGreenHeat_off_cell_exp_le`, `unitGreenHeat_off_cell_poly_le`):**
   `L`-independent exponential `exp(-m d / 4)` and polynomial `(1 + d)^{-3}` off-cell decay for
   `physTorusDist L x y ≥ 1 / 2`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. Rescaled Integral Identity, Measurability, Integrability, and Monotonicity -/

private lemma heatIntegrand_scale_pt {L : ℕ} (hL : 1 ≤ L) (m : ℝ) (x y : ℝ × ℝ) {s : ℝ} (hs : 0 < s) :
    ((L : ℝ) ^ 2)⁻¹ * (Real.exp (-(((L : ℝ) * m) ^ 2) * (((L : ℝ) ^ 2)⁻¹ * s)) *
        heatKernel1D (((L : ℝ) ^ 2)⁻¹ * s) (x.1 - y.1) *
        heatKernel1D (((L : ℝ) ^ 2)⁻¹ * s) (x.2 - y.2)) =
      Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
        (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
        (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  unfold heatKernel1D
  have hsqrt : Real.sqrt (4 * Real.pi * (((L : ℝ) ^ 2)⁻¹ * s)) = Real.sqrt (4 * Real.pi * s) / (L : ℝ) := by
    rw [show 4 * Real.pi * (((L : ℝ) ^ 2)⁻¹ * s) = (4 * Real.pi * s) / (L : ℝ) ^ 2 by ring,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hLpos.le]
  have hsq : Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * s) = 4 * Real.pi * s :=
    Real.mul_self_sqrt (by positivity)
  have hsum : ∀ u : ℝ, (∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / (4 * (((L : ℝ) ^ 2)⁻¹ * s)))) =
      ∑' n : ℤ, Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s)) := fun u =>
    tsum_congr fun n => by congr 1; field_simp [hLpos.ne', hs.ne']
  rw [hsqrt, hsum (x.1 - y.1), hsum (x.2 - y.2),
    show -(((L : ℝ) * m) ^ 2) * (((L : ℝ) ^ 2)⁻¹ * s) = -(m ^ 2) * s by field_simp [hLpos.ne']]
  have hrhs : ((L : ℝ) ^ 2)⁻¹ * ((Real.sqrt (4 * Real.pi * s) / (L : ℝ))⁻¹ * (Real.sqrt (4 * Real.pi * s) / (L : ℝ))⁻¹) =
      (4 * Real.pi * s)⁻¹ := by
    have hsne : Real.sqrt (4 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [inv_div]; field_simp [hLpos.ne', hs.ne', Real.pi_ne_zero, hsne]; rw [Real.sq_sqrt (by positivity)]
  linear_combination Real.exp (-(m ^ 2) * s) *
    (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
    (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) * hrhs

theorem unitGreenHeat_scale {L : ℕ} (hL : 1 ≤ L) (m : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (x y : ℝ × ℝ) :
    unitGreenHeat ((L : ℝ) * m) δ x y =
      ∫ s in Set.Ioi ((L : ℝ) ^ 2 * δ),
        Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
          (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc : (0 : ℝ) < ((L : ℝ) ^ 2)⁻¹ := by positivity
  unfold unitGreenHeat
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (L : ℝ) ^ 2 * δ) (hb := hc)
    (g := fun t => Real.exp (-(((L : ℝ) * m) ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))
  rw [show ((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2 * δ) = δ by field_simp [hLpos.ne'], smul_eq_mul, inv_inv] at hsub
  have hmul := congrArg (((L : ℝ) ^ 2)⁻¹ * ·) hsub
  simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hLpos.ne'), one_mul] at hmul
  rw [← hmul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simpa [mul_assoc] using heatIntegrand_scale_pt hL m x y (lt_of_le_of_lt (mul_nonneg (sq_nonneg _) hδ) hs)

theorem measurable_heatKernel1D_pos :
    Measurable (fun p : ℝ × ℝ => if 0 < p.1 then heatKernel1D p.1 p.2 else 0) := by
  let S : ℕ → ℝ × ℝ → ℝ := fun N p =>
    if 0 < p.1 then (Real.sqrt (4 * Real.pi * p.1))⁻¹ *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-((n : ℝ) - p.2) ^ 2 / (4 * p.1)) else 0
  have hS_meas : ∀ N, Measurable (S N) := fun N => by
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    refine ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_fst)).inv).mul ?_
    exact Finset.measurable_sum _ fun n _ => Real.continuous_exp.measurable.comp
      ((((measurable_const.sub measurable_snd).pow_const 2).neg).div (measurable_const.mul measurable_fst))
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases hp : 0 < p.1
  · simp only [S, hp, ↓reduceIte]
    have ht : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-((n : ℝ) - p.2) ^ 2 / (4 * p.1)))
        atTop (nhds (∑' n : ℤ, Real.exp (-((n : ℝ) - p.2) ^ 2 / (4 * p.1)))) := by
      refine (summable_exp_neg_sub_sq hp p.2).hasSum.comp (tendsto_atTop_atTop.mpr fun s => ?_)
      refine ⟨s.sup Int.natAbs, fun N hN k hk => ?_⟩
      simp only [Finset.mem_Icc]
      have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
      omega
    exact ht.const_mul _
  · simp [S, hp]

theorem measurable_unitGreenHeat_zero (mL : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat mL 0 p.1 p.2) := by
  let F : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ → ℝ := fun p t =>
    Real.exp (-(mL ^ 2) * t) *
      (if 0 < t then heatKernel1D t (p.1.1 - p.2.1) else 0) *
      (if 0 < t then heatKernel1D t (p.1.2 - p.2.2) else 0)
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => Real.exp (-(mL ^ 2) * q.2)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)
    have h2 : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        if 0 < q.2 then heatKernel1D q.2 (q.1.1.1 - q.1.2.1) else 0) :=
      measurable_heatKernel1D_pos.comp (measurable_snd.prodMk
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
          (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    have h3 : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        if 0 < q.2 then heatKernel1D q.2 (q.1.1.2 - q.1.2.2) else 0) :=
      measurable_heatKernel1D_pos.comp (measurable_snd.prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    exact (h1.mul h2).mul h3
  have hint_meas := hF_meas.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioi (0 : ℝ)))
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat mL 0 p.1 p.2) =
      fun p => ∫ t in Set.Ioi (0 : ℝ), F p t := funext fun p =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht0 : 0 < t := ht; simp [F, ht0]
  rw [heq]; exact hint_meas.measurable

theorem integral_Ioi_rpow_exp_le {p m : ℝ} (hp1 : -1 < p) (hp0 : p ≤ 0) (hm : 0 < m) :
    IntegrableOn (fun s : ℝ => s ^ p * Real.exp (-(m ^ 2) * s)) (Set.Ioi 0) volume ∧
      ∫ s in Set.Ioi (0 : ℝ), s ^ p * Real.exp (-(m ^ 2) * s) ≤ (p + 1)⁻¹ + (m ^ 2)⁻¹ := by
  have hi01 : IntegrableOn (fun s : ℝ => s ^ p * Real.exp (-(m ^ 2) * s)) (Set.Ioc 0 1) volume := by
    refine (intervalIntegral.intervalIntegrable_rpow' hp1).1.mono'
      ((measurable_id.pow_const p).mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs.1.le p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsp (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hsp (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, sq_nonneg m]))
  have hi1 : IntegrableOn (fun s : ℝ => s ^ p * Real.exp (-(m ^ 2) * s)) (Set.Ioi 1) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 1).mono'
      ((measurable_id.pow_const p).mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : (1 : ℝ) < s := hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) p) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos hs1.le hp0)
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  refine ⟨by rw [← hunion]; exact hi01.union hi1, ?_⟩
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi01 hi1]
  have h1 : ∫ s in Set.Ioc (0 : ℝ) 1, s ^ p * Real.exp (-(m ^ 2) * s) ≤ (p + 1)⁻¹ := by
    calc ∫ s in Set.Ioc (0 : ℝ) 1, s ^ p * Real.exp (-(m ^ 2) * s)
        ≤ ∫ s in Set.Ioc (0 : ℝ) 1, s ^ p :=
          setIntegral_mono_on hi01 (intervalIntegral.intervalIntegrable_rpow' hp1).1 measurableSet_Ioc fun s hs =>
            mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le p) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, sq_nonneg m]))
      _ = ∫ s in (0 : ℝ)..1, s ^ p := (intervalIntegral.integral_of_le zero_le_one).symm
      _ = (1 ^ (p + 1) - 0 ^ (p + 1)) / (p + 1) := integral_rpow (Or.inl hp1)
      _ = (p + 1)⁻¹ := by rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
  have h2 : ∫ s in Set.Ioi (1 : ℝ), s ^ p * Real.exp (-(m ^ 2) * s) ≤ (m ^ 2)⁻¹ := by
    calc ∫ s in Set.Ioi (1 : ℝ), s ^ p * Real.exp (-(m ^ 2) * s)
        ≤ ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(m ^ 2) * s) :=
          setIntegral_mono_on hi1 (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 1)
            measurableSet_Ioi fun s hs => mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos hs.le hp0)
      _ = Real.exp (-(m ^ 2) * 1) * (m ^ 2)⁻¹ := integral_Ioi_exp_neg_mul (sq_pos_of_pos hm) 1
      _ ≤ 1 * (m ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])) (by positivity)
      _ = (m ^ 2)⁻¹ := one_mul _
  linarith

/-! ### 2. Volume-Uniform Short-Distance Bound -/

/-- Explicit `L`-independent short-distance constant for `d^{-1/6}` at mass `m > 0`. -/
def shortDistConst (m : ℝ) : ℝ := (4 * Real.pi)⁻¹ * (4 : ℝ) ^ ((1 : ℝ) / 12) * (12 + (m ^ 2)⁻¹)
/-- Explicit `L`-independent wrap-around constant at mass `m > 0`. -/
def wrapConst (m : ℝ) : ℝ := (2 / Real.sqrt Real.pi) * (2 + (m ^ 2)⁻¹) + 4 * (m ^ 2)⁻¹

theorem shortDistConst_pos {m : ℝ} (hm : 0 < m) : 0 < shortDistConst m := by unfold shortDistConst; positivity
theorem wrapConst_pos {m : ℝ} (hm : 0 < m) : 0 < wrapConst m := by unfold wrapConst; positivity

private lemma exp_neg_le_rpow_neg_twelfth {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ u ^ (-(1 : ℝ) / 12) := by
  have h1 : u ^ ((1 : ℝ) / 12) ≤ Real.exp u := by
    calc u ^ ((1 : ℝ) / 12) ≤ (Real.exp u) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow hu.le (by linarith [Real.add_one_le_exp u]) (by norm_num)
      _ = Real.exp (u * (1 / 12)) := (Real.exp_mul u _).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  rw [show -(1 : ℝ) / 12 = -((1 : ℝ) / 12) by ring, Real.rpow_neg hu.le, Real.exp_neg]
  exact inv_anti₀ (Real.rpow_pos_of_pos hu _) h1

private lemma heatIntegrand_short_dom {L : ℕ} (hL : 1 ≤ L) (m : ℝ) {x y : ℝ × ℝ}
    (hd : 0 < physTorusDist L x y) {s : ℝ} (hs : 0 < s) :
    Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
        (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
        (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) ≤
      (4 * Real.pi)⁻¹ * (4 : ℝ) ^ ((1 : ℝ) / 12) * (physTorusDist L x y) ^ (-(1 : ℝ) / 6) *
        (s ^ (-(11 : ℝ) / 12) * Real.exp (-(m ^ 2) * s)) +
      (2 / Real.sqrt Real.pi) * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s)) +
      4 * Real.exp (-(m ^ 2) * s) := by
  set d := physTorusDist L x y
  set e₁ := Real.exp (-((L : ℝ) * torusDist1D (x.1 - y.1)) ^ 2 / (4 * s))
  set e₂ := Real.exp (-((L : ℝ) * torusDist1D (x.2 - y.2)) ^ 2 / (4 * s))
  set R := Real.sqrt (16 * Real.pi * s)
  have he1 : e₁ ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have he2 : e₂ ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hprod : (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
      (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) ≤
      Real.exp (-d ^ 2 / (4 * s)) + 2 * R + 16 * Real.pi * s := by
    have hm := mul_le_mul (heatSum1D_le hs hL (x.1 - y.1)) (heatSum1D_le hs hL (x.2 - y.2))
      (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
    have he12 : e₁ * e₂ = Real.exp (-d ^ 2 / (4 * s)) := by
      dsimp only [e₁, e₂, d]; rw [← Real.exp_add, physTorusDist_sq]; congr 1; ring
    have hRsq : R * R = 16 * Real.pi * s := Real.mul_self_sqrt (by positivity)
    have hRnn : 0 ≤ R := Real.sqrt_nonneg _
    nlinarith
  have hmain : (4 * Real.pi * s)⁻¹ * Real.exp (-d ^ 2 / (4 * s)) ≤
      (4 * Real.pi)⁻¹ * (4 : ℝ) ^ ((1 : ℝ) / 12) * d ^ (-(1 : ℝ) / 6) * s ^ (-(11 : ℝ) / 12) := by
    have hexp := exp_neg_le_rpow_neg_twelfth (show 0 < d ^ 2 / (4 * s) by positivity)
    rw [show -d ^ 2 / (4 * s) = -(d ^ 2 / (4 * s)) by ring]
    have hpow : (d ^ 2 / (4 * s)) ^ (-(1 : ℝ) / 12) = (4 : ℝ) ^ ((1 : ℝ) / 12) * d ^ (-(1 : ℝ) / 6) * s ^ ((1 : ℝ) / 12) := by
      rw [Real.div_rpow (sq_nonneg d) (by positivity), Real.mul_rpow (by norm_num) hs.le,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hs.le,
        neg_div, neg_neg, ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]; norm_num; ring
    rw [hpow] at hexp
    have hs_comb : s⁻¹ * s ^ ((1 : ℝ) / 12) = s ^ (-(11 : ℝ) / 12) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; norm_num
    calc (4 * Real.pi * s)⁻¹ * Real.exp (-(d ^ 2 / (4 * s)))
        ≤ (4 * Real.pi * s)⁻¹ * ((4 : ℝ) ^ ((1 : ℝ) / 12) * d ^ (-(1 : ℝ) / 6) * s ^ ((1 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (4 * Real.pi)⁻¹ * (4 : ℝ) ^ ((1 : ℝ) / 12) * d ^ (-(1 : ℝ) / 6) * (s⁻¹ * s ^ ((1 : ℝ) / 12)) := by rw [mul_inv]; ring
      _ = _ := by rw [hs_comb]
  have hmid : (4 * Real.pi * s)⁻¹ * (2 * R) = (2 / Real.sqrt Real.pi) * s ^ (-(1 : ℝ) / 2) := by
    have hR : R = 4 * Real.sqrt Real.pi * Real.sqrt s := by
      dsimp [R]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hR, Real.sqrt_eq_rpow s, mul_inv, mul_inv]
    have hspi : Real.pi⁻¹ * Real.sqrt Real.pi = (Real.sqrt Real.pi)⁻¹ := by
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']; linarith
    have hs12 : s⁻¹ * s ^ ((1 : ℝ) / 2) = s ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; norm_num
    calc (4 : ℝ)⁻¹ * Real.pi⁻¹ * s⁻¹ * (2 * (4 * Real.sqrt Real.pi * s ^ ((1 : ℝ) / 2)))
        = 2 * (Real.pi⁻¹ * Real.sqrt Real.pi) * (s⁻¹ * s ^ ((1 : ℝ) / 2)) := by ring
      _ = (2 / Real.sqrt Real.pi) * s ^ (-(1 : ℝ) / 2) := by rw [hspi, hs12, ← div_eq_mul_inv]
  have hlast : (4 * Real.pi * s)⁻¹ * (16 * Real.pi * s) = 4 := by field_simp [Real.pi_ne_zero, hs.ne']; norm_num
  have hfac := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹)
  calc Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
          (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))
      = Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          ((∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
           (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))) := by ring
    _ ≤ Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ * (Real.exp (-d ^ 2 / (4 * s)) + 2 * R + 16 * Real.pi * s) := hfac
    _ = Real.exp (-(m ^ 2) * s) * ((4 * Real.pi * s)⁻¹ * Real.exp (-d ^ 2 / (4 * s))) +
        Real.exp (-(m ^ 2) * s) * ((4 * Real.pi * s)⁻¹ * (2 * R)) +
        Real.exp (-(m ^ 2) * s) * ((4 * Real.pi * s)⁻¹ * (16 * Real.pi * s)) := by ring
    _ ≤ Real.exp (-(m ^ 2) * s) * ((4 * Real.pi)⁻¹ * (4 : ℝ) ^ ((1 : ℝ) / 12) * d ^ (-(1 : ℝ) / 6) * s ^ (-(11 : ℝ) / 12)) +
        Real.exp (-(m ^ 2) * s) * ((2 / Real.sqrt Real.pi) * s ^ (-(1 : ℝ) / 2)) + Real.exp (-(m ^ 2) * s) * 4 := by
          rw [hmid, hlast]; gcongr
    _ = _ := by ring

private lemma integrableOn_scaled_heatIntegrand {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    {x y : ℝ × ℝ} (hd : 0 < physTorusDist L x y) :
    IntegrableOn (fun s : ℝ =>
      Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
        (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
        (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))) (Set.Ioi 0) volume := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmeas : AEStronglyMeasurable (fun s : ℝ =>
      Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
        (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
        (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))) (volume.restrict (Set.Ioi 0)) := by
    have hm' : Measurable (fun s : ℝ => ((L : ℝ) ^ 2)⁻¹ *
        (Real.exp (-(((L : ℝ) * m) ^ 2) * (((L : ℝ) ^ 2)⁻¹ * s)) *
          (if 0 < ((L : ℝ) ^ 2)⁻¹ * s then heatKernel1D (((L : ℝ) ^ 2)⁻¹ * s) (x.1 - y.1) else 0) *
          (if 0 < ((L : ℝ) ^ 2)⁻¹ * s then heatKernel1D (((L : ℝ) ^ 2)⁻¹ * s) (x.2 - y.2) else 0))) :=
      measurable_const.mul (((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul measurable_id))).mul
        (measurable_heatKernel1D_pos.comp ((measurable_const.mul measurable_id).prodMk measurable_const))).mul
        (measurable_heatKernel1D_pos.comp ((measurable_const.mul measurable_id).prodMk measurable_const)))
    refine hm'.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hts : 0 < ((L : ℝ) ^ 2)⁻¹ * s := by positivity
    simpa [hts] using heatIntegrand_scale_pt hL m x y hs0
  have h1 := (integral_Ioi_rpow_exp_le (p := -(11 : ℝ) / 12) (by norm_num) (by norm_num) hm).1
  have h2 := (integral_Ioi_rpow_exp_le (p := -(1 : ℝ) / 2) (by norm_num) (by norm_num) hm).1
  have h3 : IntegrableOn (fun s : ℝ => Real.exp (-(m ^ 2) * s)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0
  refine (((h1.const_mul ((4 * Real.pi)⁻¹ * (4 : ℝ) ^ ((1 : ℝ) / 12) * (physTorusDist L x y) ^ (-(1 : ℝ) / 6))).add
    (h2.const_mul (2 / Real.sqrt Real.pi))).add (h3.const_mul 4)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
    (tsum_nonneg fun _ => (Real.exp_pos _).le)) (tsum_nonneg fun _ => (Real.exp_pos _).le))]
  exact heatIntegrand_short_dom hL m hd hs0

theorem integrableOn_heatIntegrand_Ioi_zero {mL : ℝ} (hmL : 0 < mL) {x y : ℝ × ℝ}
    (hd : 0 < physTorusDist 1 x y) :
    IntegrableOn (fun t => Real.exp (-(mL ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))
      (Set.Ioi 0) volume := by
  refine (integrableOn_scaled_heatIntegrand (L := 1) le_rfl hmL hd).congr_fun (fun s hs => ?_) measurableSet_Ioi
  have hs0 : 0 < s := hs
  have heq := heatIntegrand_scale_pt (L := 1) le_rfl mL x y hs0
  simpa only [Nat.cast_one, one_pow, inv_one, one_mul] using heq.symm

/-- Monotonicity of `unitGreenHeat mL δ x y` in `δ ≥ 0` (including `δ₁ = 0` when `x ≠ y mod ℤ²`). -/
theorem unitGreenHeat_anti {mL δ₁ δ₂ : ℝ} (hmL : 0 < mL) (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂)
    {x y : ℝ × ℝ} (hxy : 0 < δ₁ ∨ 0 < physTorusDist 1 x y) :
    unitGreenHeat mL δ₂ x y ≤ unitGreenHeat mL δ₁ x y := by
  refine unitGreenHeat_anti_of_integrableOn hδ ?_
  rcases hxy with hpos | hd
  · have hmeas : AEStronglyMeasurable
        (fun t => Real.exp (-(mL ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))
        (volume.restrict (Set.Ioi δ₁)) := by
      have hm : Measurable (fun t : ℝ => Real.exp (-(mL ^ 2) * t) *
          (if 0 < t then heatKernel1D t (x.1 - y.1) else 0) *
          (if 0 < t then heatKernel1D t (x.2 - y.2) else 0)) :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          (measurable_heatKernel1D_pos.comp (measurable_id.prodMk measurable_const))).mul
          (measurable_heatKernel1D_pos.comp (measurable_id.prodMk measurable_const))
      exact hm.aestronglyMeasurable.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans hpos ht; simp [ht0])
    have he := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hmL)) δ₁
    have hte : IntegrableOn (fun t : ℝ => t * Real.exp (-(mL ^ 2) * t)) (Set.Ioi δ₁) volume := by
      have h1 := (integrableOn_exp_mul_Ioi (show -(mL ^ 2 / 2) < 0 by nlinarith [sq_pos_of_pos hmL]) δ₁).const_mul (2 / mL ^ 2)
      refine h1.mono' (measurable_id.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hpos ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le)]
      have hlin : mL ^ 2 / 2 * t ≤ Real.exp (mL ^ 2 / 2 * t) := by linarith [Real.add_one_le_exp (mL ^ 2 / 2 * t)]
      have hexp : Real.exp (-(mL ^ 2) * t) = Real.exp (-(mL ^ 2 / 2) * t) * (Real.exp (mL ^ 2 / 2 * t))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hinv : t * (Real.exp (mL ^ 2 / 2 * t))⁻¹ ≤ 2 / mL ^ 2 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hmL)]; linarith
      calc t * (Real.exp (-(mL ^ 2 / 2) * t) * (Real.exp (mL ^ 2 / 2 * t))⁻¹)
          = (t * (Real.exp (mL ^ 2 / 2 * t))⁻¹) * Real.exp (-(mL ^ 2 / 2) * t) := by ring
        _ ≤ 2 / mL ^ 2 * Real.exp (-(mL ^ 2 / 2) * t) := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    refine ((he.const_mul (2 * (4 * Real.pi * δ₁)⁻¹)).add (hte.const_mul (32 * Real.pi * (4 * Real.pi * δ₁)⁻¹))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hpos ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg _ _)) (heatKernel1D_nonneg _ _))]
    have hbd1 : ∀ u : ℝ, (∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / (4 * t))) ≤ 1 + Real.sqrt (16 * Real.pi * t) := fun u => by
      have h := heatSum1D_le ht0 le_rfl u; simp only [Nat.cast_one, one_mul] at h
      have he1 : Real.exp (-(torusDist1D u) ^ 2 / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      linarith
    have hprod := mul_le_mul (hbd1 (x.1 - y.1)) (hbd1 (x.2 - y.2)) (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
    have hsq_r : (1 + Real.sqrt (16 * Real.pi * t)) ^ 2 ≤ 2 + 32 * Real.pi * t := by
      have hr : Real.sqrt (16 * Real.pi * t) ^ 2 = 16 * Real.pi * t := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (1 - Real.sqrt (16 * Real.pi * t))]
    have hinv : (4 * Real.pi * t)⁻¹ ≤ (4 * Real.pi * δ₁)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos, Set.mem_Ioi.mp ht])
    have hrew : Real.exp (-(mL ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2) =
        (4 * Real.pi * t)⁻¹ * ((∑' n : ℤ, Real.exp (-((n : ℝ) - (x.1 - y.1)) ^ 2 / (4 * t))) *
          (∑' n : ℤ, Real.exp (-((n : ℝ) - (x.2 - y.2)) ^ 2 / (4 * t)))) * Real.exp (-(mL ^ 2) * t) := by
      have hsc := heatIntegrand_scale_pt (L := 1) le_rfl mL x y ht0
      simp only [Nat.cast_one, one_pow, inv_one, one_mul] at hsc; rw [hsc]; ring
    rw [hrew]; rw [← sq] at hprod; dsimp only [Pi.add_apply]
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul hinv (hprod.trans hsq_r)
      (mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) (tsum_nonneg fun _ => (Real.exp_pos _).le)) (by positivity))
      (Real.exp_pos (-(mL ^ 2) * t)).le
    linarith
  · exact (integrableOn_heatIntegrand_Ioi_zero hmL hd).mono_set (fun _ ht => lt_of_le_of_lt hδ₁ ht)

/-- **Volume-uniform short-distance bound:** for all `L ≥ 1`, `m > 0`, and `x, y` with `physTorusDist L x y > 0`,
`unitGreenHeat (L * m) 0 x y ≤ shortDistConst m * (physTorusDist L x y)^{-1/6} + wrapConst m`. -/
theorem unitGreenHeat_short_dist_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    (x y : ℝ × ℝ) (hd : 0 < physTorusDist L x y) :
    unitGreenHeat ((L : ℝ) * m) 0 x y ≤
      shortDistConst m * (physTorusDist L x y) ^ (-(1 : ℝ) / 6) + wrapConst m := by
  rw [unitGreenHeat_scale hL m le_rfl x y, mul_zero]
  have h1 := integral_Ioi_rpow_exp_le (p := -(11 : ℝ) / 12) (by norm_num) (by norm_num) hm
  have h2 := integral_Ioi_rpow_exp_le (p := -(1 : ℝ) / 2) (by norm_num) (by norm_num) hm
  have h3 : IntegrableOn (fun s : ℝ => Real.exp (-(m ^ 2) * s)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0
  set c₁ : ℝ := (4 * Real.pi)⁻¹ * (4 : ℝ) ^ ((1 : ℝ) / 12) * (physTorusDist L x y) ^ (-(1 : ℝ) / 6)
  set c₂ : ℝ := 2 / Real.sqrt Real.pi
  have hdom12 : IntegrableOn (fun s : ℝ => c₁ * (s ^ (-(11 : ℝ) / 12) * Real.exp (-(m ^ 2) * s)) +
      c₂ * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s))) (Set.Ioi 0) volume :=
    (h1.1.const_mul c₁).add (h2.1.const_mul c₂)
  have hdom : IntegrableOn (fun s : ℝ => (c₁ * (s ^ (-(11 : ℝ) / 12) * Real.exp (-(m ^ 2) * s)) +
      c₂ * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s))) + 4 * Real.exp (-(m ^ 2) * s)) (Set.Ioi 0) volume :=
    hdom12.add (h3.const_mul 4)
  have hmono := setIntegral_mono_on (integrableOn_scaled_heatIntegrand hL hm hd) hdom measurableSet_Ioi
    fun s hs => heatIntegrand_short_dom hL m hd hs
  have hdom_eq : (∫ s in Set.Ioi (0 : ℝ), (c₁ * (s ^ (-(11 : ℝ) / 12) * Real.exp (-(m ^ 2) * s)) +
      c₂ * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s))) + 4 * Real.exp (-(m ^ 2) * s)) =
      c₁ * (∫ s in Set.Ioi (0 : ℝ), s ^ (-(11 : ℝ) / 12) * Real.exp (-(m ^ 2) * s)) +
      c₂ * (∫ s in Set.Ioi (0 : ℝ), s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s)) +
      4 * (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * s)) := by
    rw [integral_add hdom12 (h3.const_mul 4), integral_add (h1.1.const_mul c₁) (h2.1.const_mul c₂),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hdom_eq, integral_Ioi_exp_neg_mul (sq_pos_of_pos hm) 0] at hmono
  have h1' : ∫ s in Set.Ioi (0 : ℝ), s ^ (-(11 : ℝ) / 12) * Real.exp (-(m ^ 2) * s) ≤ 12 + (m ^ 2)⁻¹ := by
    simpa [show (-(11 : ℝ) / 12 + 1)⁻¹ = 12 by norm_num] using h1.2
  have h2' : ∫ s in Set.Ioi (0 : ℝ), s ^ (-(1 : ℝ) / 2) * Real.exp (-(m ^ 2) * s) ≤ 2 + (m ^ 2)⁻¹ := by
    simpa [show (-(1 : ℝ) / 2 + 1)⁻¹ = 2 by norm_num] using h2.2
  simp only [mul_zero, Real.exp_zero, one_mul] at hmono
  have hA := mul_le_mul_of_nonneg_left h1' (show 0 ≤ c₁ by positivity)
  have hB := mul_le_mul_of_nonneg_left h2' (show 0 ≤ c₂ by positivity)
  have hc1 : c₁ * (12 + (m ^ 2)⁻¹) = shortDistConst m * (physTorusDist L x y) ^ (-(1 : ℝ) / 6) := by
    dsimp [c₁, shortDistConst]; ring
  have hc2 : c₂ * (2 + (m ^ 2)⁻¹) + 4 * (m ^ 2)⁻¹ = wrapConst m := rfl
  linarith

/-! ### 3. Volume-Uniform Off-Cell Exponential and `(1 + d)^{-3}` Decay -/

/-- Explicit `L`-independent off-cell exponential-decay constant at mass `m > 0`. -/
def farExpConst (m : ℝ) : ℝ := (32 / Real.pi) * (1 + 32 * Real.pi) + (1 / (2 * Real.pi) + 16) * (2 / m ^ 2)
/-- Explicit `L`-independent off-cell polynomial-decay constant for `(1 + d)^{-3}` at mass `m > 0`. -/
def farPolyConst (m : ℝ) : ℝ := farExpConst m * (8 * (1 + 384 / m ^ 3))

theorem farExpConst_pos {m : ℝ} (hm : 0 < m) : 0 < farExpConst m := by unfold farExpConst; positivity
theorem farPolyConst_pos {m : ℝ} (hm : 0 < m) : 0 < farPolyConst m := by
  unfold farPolyConst; exact mul_pos (farExpConst_pos hm) (by positivity)

/-- **Volume-uniform off-cell exponential decay:** for all `L ≥ 1`, `m > 0`, and `x, y` with
`d := physTorusDist L x y ≥ 1 / 2`, `unitGreenHeat (L * m) 0 x y ≤ farExpConst m * exp(-m * d / 4)`. -/
theorem unitGreenHeat_off_cell_exp_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    (x y : ℝ × ℝ) (hd : 1 / 2 ≤ physTorusDist L x y) :
    unitGreenHeat ((L : ℝ) * m) 0 x y ≤ farExpConst m * Real.exp (-m * physTorusDist L x y / 4) := by
  set d := physTorusDist L x y
  have hd_pos : 0 < d := by linarith
  rw [unitGreenHeat_scale hL m le_rfl x y, mul_zero]
  let g : ℝ → ℝ := fun s => if s ≤ 1 then (32 / Real.pi) * (1 + 32 * Real.pi) else (1 / (2 * Real.pi) + 16) * Real.exp (-(m ^ 2 / 2) * s)
  have hg01 : IntegrableOn g (Set.Ioc 0 1) volume :=
    (integrableOn_const (C := (32 / Real.pi) * (1 + 32 * Real.pi)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun s hs => by simp [g, hs.2]) measurableSet_Ioc
  have hg1 : IntegrableOn g (Set.Ioi 1) volume := by
    have h1 : IntegrableOn (fun s => (1 / (2 * Real.pi) + 16) * Real.exp (-(m ^ 2 / 2) * s)) (Set.Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (show -(m ^ 2 / 2) < 0 by nlinarith [sq_pos_of_pos hm]) 1).const_mul _
    exact h1.congr_fun (fun s hs => by have hs1 : 1 < s := hs; simp [g, not_le.mpr hs1]) measurableSet_Ioi
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by rw [← hunion]; exact hg01.union hg1
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
          (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
          (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) ≤
        Real.exp (-m * d / 4) * g s := fun s hs => by
    have hs0 : 0 < s := hs
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hsplit : ∀ u : ℝ, (∑' n : ℤ, Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s))) ≤
        Real.exp (-((L : ℝ) * torusDist1D u) ^ 2 / (8 * s)) * (1 + Real.sqrt (32 * Real.pi * s)) := fun u => by
      have hsum8 : Summable (fun n : ℤ => Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * (2 * s)))) :=
        (summable_exp_neg_sub_sq (t := (2 * s) / (L : ℝ) ^ 2) (by positivity) u).congr fun n => by
          congr 1; field_simp [hs0.ne', hLpos.ne']
      have hsum4 : Summable (fun n : ℤ => Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s))) :=
        (summable_exp_neg_sub_sq (t := s / (L : ℝ) ^ 2) (by positivity) u).congr fun n => by
          congr 1; field_simp [hs0.ne', hLpos.ne']
      calc (∑' n : ℤ, Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s)))
          ≤ ∑' n : ℤ, Real.exp (-((L : ℝ) * torusDist1D u) ^ 2 / (8 * s)) *
              Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * (2 * s))) := by
            refine hsum4.tsum_le_tsum (fun n => ?_) (hsum8.mul_left _)
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have htd : torusDist1D u ≤ |(n : ℝ) - u| := by rw [abs_sub_comm]; exact torusDist1D_le_abs_sub u n
            have hsq : ((L : ℝ) * torusDist1D u) ^ 2 ≤ ((L : ℝ) * ((n : ℝ) - u)) ^ 2 := by
              rw [mul_pow, mul_pow, ← sq_abs ((n : ℝ) - u)]
              exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [torusDist1D_nonneg u, abs_nonneg ((n : ℝ) - u)]) htd) (sq_nonneg _)
            have hdiv : -((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s) =
                -((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (8 * s) + -((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * (2 * s)) := by ring
            rw [hdiv]; gcongr
        _ = Real.exp (-((L : ℝ) * torusDist1D u) ^ 2 / (8 * s)) *
              ∑' n : ℤ, Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * (2 * s))) := tsum_mul_left
        _ ≤ Real.exp (-((L : ℝ) * torusDist1D u) ^ 2 / (8 * s)) * (1 + Real.sqrt (32 * Real.pi * s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have h2s := heatSum1D_le (show 0 < 2 * s by positivity) hL u
            have he1 : Real.exp (-((L : ℝ) * torusDist1D u) ^ 2 / (4 * (2 * s))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
            have hrw : 16 * Real.pi * (2 * s) = 32 * Real.pi * s := by ring
            rw [hrw] at h2s; linarith
    have hprod := mul_le_mul (hsplit (x.1 - y.1)) (hsplit (x.2 - y.2)) (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
    have hcomb : Real.exp (-((L : ℝ) * torusDist1D (x.1 - y.1)) ^ 2 / (8 * s)) * (1 + Real.sqrt (32 * Real.pi * s)) *
        (Real.exp (-((L : ℝ) * torusDist1D (x.2 - y.2)) ^ 2 / (8 * s)) * (1 + Real.sqrt (32 * Real.pi * s))) =
        Real.exp (-d ^ 2 / (8 * s)) * (1 + Real.sqrt (32 * Real.pi * s)) ^ 2 := by
      have he : Real.exp (-((L : ℝ) * torusDist1D (x.1 - y.1)) ^ 2 / (8 * s)) *
          Real.exp (-((L : ℝ) * torusDist1D (x.2 - y.2)) ^ 2 / (8 * s)) = Real.exp (-d ^ 2 / (8 * s)) := by
        rw [← Real.exp_add, show d ^ 2 = ((L : ℝ) * torusDist1D (x.1 - y.1)) ^ 2 + ((L : ℝ) * torusDist1D (x.2 - y.2)) ^ 2 from
          physTorusDist_sq L x y]; congr 1; ring
      linear_combination (1 + Real.sqrt (32 * Real.pi * s)) ^ 2 * he
    rw [hcomb] at hprod
    have hamgm : Real.exp (-(m ^ 2) * s) * Real.exp (-d ^ 2 / (8 * s)) ≤
        Real.exp (-m * d / 4) * Real.exp (-(m ^ 2 / 2) * s) * Real.exp (-1 / (64 * s)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : m * d / 4 ≤ m ^ 2 / 4 * s + d ^ 2 / (16 * s) := by
        refine sub_nonneg.mp ?_
        rw [show m ^ 2 / 4 * s + d ^ 2 / (16 * s) - m * d / 4 = (2 * m * s - d) ^ 2 / (16 * s) by
          field_simp [hs0.ne']; ring]; positivity
      have h2 : 1 / (64 * s) ≤ d ^ 2 / (16 * s) := by
        rw [show (1 : ℝ) / (64 * s) = (1 / 4) / (16 * s) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have h3 : (0 : ℝ) ≤ m ^ 2 / 4 * s := by positivity
      have h4 : -(m ^ 2) * s + -d ^ 2 / (8 * s) =
          -(m ^ 2 / 2) * s - (m ^ 2 / 4 * s + d ^ 2 / (16 * s)) - d ^ 2 / (16 * s) - m ^ 2 / 4 * s := by ring
      have h5 : -m * d / 4 + -(m ^ 2 / 2) * s + -1 / (64 * s) =
          -(m ^ 2 / 2) * s - m * d / 4 - 1 / (64 * s) := by ring
      linarith
    have hsq_r : (1 + Real.sqrt (32 * Real.pi * s)) ^ 2 ≤ 2 * (1 + 32 * Real.pi * s) := by
      have hr : Real.sqrt (32 * Real.pi * s) ^ 2 = 32 * Real.pi * s := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (1 - Real.sqrt (32 * Real.pi * s))]
    have hcore : Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
        (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
        (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s))) ≤
        Real.exp (-m * d / 4) * ((4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2 / 2) * s) * Real.exp (-1 / (64 * s)) * (2 * (1 + 32 * Real.pi * s))) := by
      calc Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
              (∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
              (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))
          = Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ *
              ((∑' n₁ : ℤ, Real.exp (-((L : ℝ) * ((n₁ : ℝ) - (x.1 - y.1))) ^ 2 / (4 * s))) *
               (∑' n₂ : ℤ, Real.exp (-((L : ℝ) * ((n₂ : ℝ) - (x.2 - y.2))) ^ 2 / (4 * s)))) := by ring
        _ ≤ Real.exp (-(m ^ 2) * s) * (4 * Real.pi * s)⁻¹ * (Real.exp (-d ^ 2 / (8 * s)) * (1 + Real.sqrt (32 * Real.pi * s)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (Real.exp (-(m ^ 2) * s) * Real.exp (-d ^ 2 / (8 * s))) * ((4 * Real.pi * s)⁻¹ * (1 + Real.sqrt (32 * Real.pi * s)) ^ 2) := by ring
        _ ≤ (Real.exp (-m * d / 4) * Real.exp (-(m ^ 2 / 2) * s) * Real.exp (-1 / (64 * s))) * ((4 * Real.pi * s)⁻¹ * (2 * (1 + 32 * Real.pi * s))) :=
            mul_le_mul hamgm (mul_le_mul_of_nonneg_left hsq_r (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    dsimp [g]; split_ifs with hs1
    · have hexp_s : (4 * Real.pi * s)⁻¹ * Real.exp (-1 / (64 * s)) ≤ 16 / Real.pi := by
        have hlin : (1 / (64 * s)) ≤ Real.exp (1 / (64 * s)) := by linarith [Real.add_one_le_exp (1 / (64 * s))]
        have hinv : Real.exp (-1 / (64 * s)) ≤ 64 * s := by
          rw [show -1 / (64 * s) = -(1 / (64 * s)) by ring, Real.exp_neg]
          exact (inv_anti₀ (by positivity) hlin).trans_eq (by field_simp [hs0.ne'])
        exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero, hs0.ne']; norm_num)
      have hm1 : Real.exp (-(m ^ 2 / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m, hs0])
      have hpoly : 2 * (1 + 32 * Real.pi * s) ≤ 2 * (1 + 32 * Real.pi) := by nlinarith [Real.pi_pos]
      calc (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2 / 2) * s) * Real.exp (-1 / (64 * s)) * (2 * (1 + 32 * Real.pi * s))
          = ((4 * Real.pi * s)⁻¹ * Real.exp (-1 / (64 * s))) * Real.exp (-(m ^ 2 / 2) * s) * (2 * (1 + 32 * Real.pi * s)) := by ring
        _ ≤ (16 / Real.pi) * 1 * (2 * (1 + 32 * Real.pi)) :=
            mul_le_mul (mul_le_mul hexp_s hm1 (Real.exp_pos _).le (by positivity)) hpoly (by positivity) (by positivity)
        _ = (32 / Real.pi) * (1 + 32 * Real.pi) := by ring
    · have hs1' : 1 < s := lt_of_not_ge hs1
      have he1 : Real.exp (-1 / (64 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have hrat : (4 * Real.pi * s)⁻¹ * (2 * (1 + 32 * Real.pi * s)) ≤ 1 / (2 * Real.pi) + 16 := by
        rw [show (4 * Real.pi * s)⁻¹ * (2 * (1 + 32 * Real.pi * s)) = (2 * Real.pi)⁻¹ * s⁻¹ + 16 by field_simp [Real.pi_ne_zero, hs0.ne']; ring,
          one_div]
        have hs_inv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1'.le
        nlinarith [show (0 : ℝ) ≤ (2 * Real.pi)⁻¹ by positivity]
      calc (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2 / 2) * s) * Real.exp (-1 / (64 * s)) * (2 * (1 + 32 * Real.pi * s))
          = ((4 * Real.pi * s)⁻¹ * (2 * (1 + 32 * Real.pi * s))) * Real.exp (-1 / (64 * s)) * Real.exp (-(m ^ 2 / 2) * s) := by ring
        _ ≤ (1 / (2 * Real.pi) + 16) * 1 * Real.exp (-(m ^ 2 / 2) * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hrat he1 (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
        _ = (1 / (2 * Real.pi) + 16) * Real.exp (-(m ^ 2 / 2) * s) := by ring
  have hmono := setIntegral_mono_on (integrableOn_scaled_heatIntegrand hL hm hd_pos) (hg_int.const_mul _) measurableSet_Ioi hpt
  rw [integral_const_mul, ← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg01 hg1] at hmono
  have hi01_eq : ∫ s in Set.Ioc (0 : ℝ) 1, g s = (32 / Real.pi) * (1 + 32 * Real.pi) := by
    have hcongr : ∫ s in Set.Ioc (0 : ℝ) 1, g s = ∫ _s in Set.Ioc (0 : ℝ) 1, ((32 / Real.pi) * (1 + 32 * Real.pi)) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [g, hs.2]
    rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  have hi1_le : ∫ s in Set.Ioi (1 : ℝ), g s ≤ (1 / (2 * Real.pi) + 16) * (2 / m ^ 2) := by
    have hcongr : ∫ s in Set.Ioi (1 : ℝ), g s = ∫ s in Set.Ioi (1 : ℝ), (1 / (2 * Real.pi) + 16) * Real.exp (-(m ^ 2 / 2) * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs => by have hs1 : 1 < s := hs; simp [g, not_le.mpr hs1]
    rw [hcongr, integral_const_mul, integral_Ioi_exp_neg_mul (show 0 < m ^ 2 / 2 by positivity) 1]
    have he1 : Real.exp (-(m ^ 2 / 2) * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])
    rw [show (m ^ 2 / 2)⁻¹ = 2 / m ^ 2 by field_simp [hm.ne']]
    exact mul_le_mul_of_nonneg_left (by nlinarith [show (0 : ℝ) ≤ 2 / m ^ 2 by positivity]) (by positivity)
  rw [hi01_eq, hunion] at hmono
  refine hmono.trans ?_
  unfold farExpConst
  nlinarith [Real.exp_pos (-m * d / 4)]

/-- **Volume-uniform off-cell `(1 + d)^{-3}` decay:** for `L ≥ 1`, `m > 0`, and `d ≥ 1 / 2`,
`unitGreenHeat (L * m) 0 x y ≤ farPolyConst m / (1 + physTorusDist L x y) ^ 3`. -/
theorem unitGreenHeat_off_cell_poly_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    (x y : ℝ × ℝ) (hd : 1 / 2 ≤ physTorusDist L x y) :
    unitGreenHeat ((L : ℝ) * m) 0 x y ≤ farPolyConst m / (1 + physTorusDist L x y) ^ 3 := by
  set d := physTorusDist L x y
  have hd0 : 0 ≤ d := by linarith
  have hexp_ge : (1 + d) ^ 3 ≤ 8 * (1 + 384 / m ^ 3) * Real.exp (m * d / 4) := by
    have hpow := Real.pow_div_factorial_le_exp (m * d / 4) (by positivity) 3
    have h3 : d ^ 3 ≤ (384 / m ^ 3) * Real.exp (m * d / 4) := by
      have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hf] at hpow
      have h1 : (m * d / 4) ^ 3 ≤ 6 * Real.exp (m * d / 4) := by linarith
      calc d ^ 3 = (64 / m ^ 3) * (m * d / 4) ^ 3 := by field_simp [hm.ne']; ring
        _ ≤ (64 / m ^ 3) * (6 * Real.exp (m * d / 4)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (384 / m ^ 3) * Real.exp (m * d / 4) := by ring
    have h1d : (1 + d) ^ 3 ≤ 4 * (1 + d ^ 3) := by nlinarith [sq_nonneg (1 - d)]
    have he1 : (1 : ℝ) ≤ Real.exp (m * d / 4) := Real.one_le_exp (by positivity)
    nlinarith [Real.exp_pos (m * d / 4)]
  calc unitGreenHeat ((L : ℝ) * m) 0 x y
      ≤ farExpConst m * Real.exp (-m * d / 4) := unitGreenHeat_off_cell_exp_le hL hm x y hd
    _ ≤ farPolyConst m / (1 + d) ^ 3 := by
        rw [le_div_iff₀ (by positivity), show -m * d / 4 = -(m * d / 4) by ring, Real.exp_neg]
        unfold farPolyConst
        calc farExpConst m * (Real.exp (m * d / 4))⁻¹ * (1 + d) ^ 3
            ≤ farExpConst m * (Real.exp (m * d / 4))⁻¹ * (8 * (1 + 384 / m ^ 3) * Real.exp (m * d / 4)) :=
              mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg (farExpConst_pos hm).le (inv_nonneg.mpr (Real.exp_pos _).le))
          _ = farExpConst m * (8 * (1 + 384 / m ^ 3)) * ((Real.exp (m * d / 4))⁻¹ * Real.exp (m * d / 4)) := by ring
          _ = farExpConst m * (8 * (1 + 384 / m ^ 3)) := by rw [inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]

end

end EverythingIsALie.Bridge.Phi42D
