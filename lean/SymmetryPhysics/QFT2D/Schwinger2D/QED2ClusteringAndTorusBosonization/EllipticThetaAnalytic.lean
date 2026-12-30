/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.JacobiThetaRect
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Analytic Properties of Rectangular-Torus `ϑ₁(z | iρ)` & Twisted Elliptic Liouville Theorem

Establishes the complex-analytic foundations for the rectangular-torus Jacobi theta function
`jacobiTheta1Rect ρ` (`ϑ₁(z | iρ)`, `ρ > 0`):

1. **Oddness, Holomorphicity & Exact Derivative at Zero (`jacobiTheta1Rect_neg`,
   `differentiable_jacobiTheta1Rect`, `hasDerivAt_jacobiTheta1Rect_zero`,
   `deriv_jacobiTheta1Rect_zero`):** proves `ϑ₁(· | iρ)` is entire, odd, and satisfies
   `ϑ₁'(0 | iρ) = 2π η(iρ)³ ≠ 0`.
2. **Twisted Elliptic Liouville Theorem (`entire_eq_zero_of_quasiperiodic`,
   `quasiperiodic_eq_zero_of_zero_residues`):** proves that any entire function (or meromorphic
   function with vanishing simple-pole residues at lattice translates of a finite set `S`)
   satisfying `f(z + 1) = f(z)` and `f(z + iρ) = e^{-2π i u} f(z)` for `u ∉ ℤ + iρ ℤ` vanishes
   identically.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real BigOperators Topology
open Filter Metric Set Function
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Lattice Non-Membership, Oddness, Holomorphicity & Derivative at Zero -/

/-- Complex lattice non-membership predicate `z ∉ ℤ + iρ ℤ` on the torus `ℂ / (ℤ + iρ ℤ)`. -/
def NotInComplexLattice (ρ : ℝ) (z : ℂ) : Prop :=
  ∀ n m : ℤ, z ≠ (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ)

lemma jacobiTheta1Rect_ne_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    jacobiTheta1Rect ρ z ≠ 0 ↔ NotInComplexLattice ρ z := by
  rw [ne_eq, jacobiTheta1Rect_eq_zero_iff hρ]; push Not; rfl

lemma notInComplexLattice_neg {ρ : ℝ} {z : ℂ} (hz : NotInComplexLattice ρ z) :
    NotInComplexLattice ρ (-z) := fun n m h =>
  hz (-n) (-m) (by push_cast; linear_combination -h)

lemma notInComplexLattice_add_int {ρ : ℝ} {z : ℂ} (hz : NotInComplexLattice ρ z) (a b : ℤ) :
    NotInComplexLattice ρ (z + (a : ℂ) + Complex.I * (ρ : ℂ) * (b : ℂ)) := fun n m h =>
  hz (n - a) (m - b) (by push_cast; linear_combination h)

/-- Oddness of `jacobiTheta1Rect ρ`: `ϑ₁(-z | iρ) = -ϑ₁(z | iρ)`. -/
theorem jacobiTheta1Rect_neg {ρ : ℝ} (z : ℂ) :
    jacobiTheta1Rect ρ (-z) = -jacobiTheta1Rect ρ z := by
  unfold jacobiTheta1Rect
  rw [mul_neg, Complex.sin_neg, mul_neg, neg_mul]
  congr 2
  refine tprod_congr fun m => ?_
  have h1 : 2 * Real.pi * Complex.I * (-z) = -(2 * Real.pi * Complex.I * z) := by ring
  rw [h1, neg_neg]; ring

/-- `jacobiTheta1Rect ρ` is entire on `ℂ` for every `ρ > 0`. -/
theorem differentiable_jacobiTheta1Rect {ρ : ℝ} (hρ : 0 < ρ) :
    Differentiable ℂ (jacobiTheta1Rect ρ) := by
  have hrew : jacobiTheta1Rect ρ = fun z : ℂ =>
      ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2)) *
        jacobiTheta₂ (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2) (Complex.I * (ρ : ℂ)) := funext fun z => by
    have h := jacobiTheta1Rect_shift_half_eq_jacobiTheta₂ hρ (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2)
    rwa [show z - 1 / 2 - Complex.I * (ρ : ℂ) / 2 + 1 / 2 + Complex.I * (ρ : ℂ) / 2 = z by ring] at h
  rw [hrew]
  intro z
  have hs : DifferentiableAt ℂ (fun w : ℂ => w - 1 / 2 - Complex.I * (ρ : ℂ) / 2) z := by fun_prop
  have ht : DifferentiableAt ℂ (fun u : ℂ => jacobiTheta₂ u (Complex.I * (ρ : ℂ)))
      (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2) :=
    differentiableAt_jacobiTheta₂_fst _ (by simp [hρ])
  have he : DifferentiableAt ℂ (fun w : ℂ =>
      ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (w - 1 / 2 - Complex.I * (ρ : ℂ) / 2))) z := by
    fun_prop
  exact he.mul (DifferentiableAt.comp (f := fun w : ℂ => w - 1 / 2 - Complex.I * (ρ : ℂ) / 2)
    (g := fun u : ℂ => jacobiTheta₂ u (Complex.I * (ρ : ℂ))) z ht hs)

private lemma norm_prod_one_add_le_exp {n : ℕ} (a : ℕ → ℂ) :
    ‖∏ m ∈ Finset.range n, (1 + a m)‖ ≤ Real.exp (∑ m ∈ Finset.range n, ‖a m‖) := by
  rw [norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun m _ =>
    (norm_add_le 1 (a m)).trans (by rw [norm_one, add_comm]; exact Real.add_one_le_exp ‖a m‖)

private lemma norm_prod_sub_one_le_exp_sub_one {n : ℕ} (a : ℕ → ℂ) :
    ‖(∏ m ∈ Finset.range n, (1 + a m)) - 1‖ ≤ Real.exp (∑ m ∈ Finset.range n, ‖a m‖) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    set P := ∏ m ∈ Finset.range k, (1 + a m)
    set S := ∑ m ∈ Finset.range k, ‖a m‖
    have h1 : P * (1 + a k) - 1 = (P - 1) + P * a k := by ring
    have hP : ‖P‖ ≤ Real.exp S := norm_prod_one_add_le_exp a
    have ha : ‖a k‖ ≤ Real.exp ‖a k‖ - 1 := by linarith [Real.add_one_le_exp ‖a k‖]
    calc ‖P * (1 + a k) - 1‖ = ‖(P - 1) + P * a k‖ := by rw [h1]
      _ ≤ ‖P - 1‖ + ‖P‖ * ‖a k‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (Real.exp S - 1) + Real.exp S * (Real.exp ‖a k‖ - 1) :=
          add_le_add ih (mul_le_mul hP ha (norm_nonneg _) (Real.exp_pos _).le)
      _ = Real.exp S * Real.exp ‖a k‖ - 1 := by ring

private lemma continuousOn_tprod_one_add_geom {s : Set ℂ} {f : ℂ → ℂ} {r M : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hf : ContinuousOn f s)
    (hbdd : ∀ z ∈ s, ‖f z‖ ≤ M) :
    ContinuousOn (fun z => ∏' m : ℕ, (1 + f z * ((r : ℂ) ^ (m + 1)))) s := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmp : ∀ z ∈ s, Multipliable (fun m : ℕ => 1 + f z * ((r : ℂ) ^ (m + 1))) := fun z _ => by
    refine multipliable_one_add_of_summable ?_
    refine ((summable_geometric_of_lt_one hr0.le hr1).mul_left (‖f z‖ * r)).congr fun m => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_succ']; ring
  have hunif : TendstoUniformlyOn (fun N z => ∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1))))
      (fun z => ∏' m : ℕ, (1 + f z * ((r : ℂ) ^ (m + 1)))) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ =>
        Real.exp (M * r / (1 - r)) * (Real.exp (M * r ^ (N + 1) / (1 - r)) - 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => M * r ^ (N + 1) / (1 - r)) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp
          (tendsto_add_atTop_nat 1)).const_mul M).div_const (1 - r)
      simpa using ((Real.continuous_exp.continuousAt.tendsto.comp h0).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
        (Real.exp (M * r / (1 - r)))
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN z hz
    rw [dist_eq_norm]
    have htail : ∀ K ≥ N, ‖(∏ m ∈ Finset.range K, (1 + f z * ((r : ℂ) ^ (m + 1)))) -
        (∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1))))‖ ≤
        Real.exp (M * r / (1 - r)) * (Real.exp (M * r ^ (N + 1) / (1 - r)) - 1) := fun K hK => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
      rw [Finset.prod_range_add, show (∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1)))) *
          (∏ m ∈ Finset.range d, (1 + f z * ((r : ℂ) ^ (N + m + 1)))) -
          (∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1)))) =
          (∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1)))) *
          ((∏ m ∈ Finset.range d, (1 + f z * ((r : ℂ) ^ (N + m + 1)))) - 1) by ring, norm_mul]
      have hle1 : ∑ m ∈ Finset.range N, ‖f z * ((r : ℂ) ^ (m + 1))‖ ≤ M * r / (1 - r) := by
        calc ∑ m ∈ Finset.range N, ‖f z * ((r : ℂ) ^ (m + 1))‖
            ≤ ∑ m ∈ Finset.range N, M * r * r ^ m := Finset.sum_le_sum fun m _ => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_succ', ← mul_assoc]
              have hfz := hbdd z hz
              have hrp : 0 ≤ r ^ m := pow_nonneg hr0.le m
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfz hr0.le) hrp
          _ = M * r * ∑ m ∈ Finset.range N, r ^ m := (Finset.mul_sum ..).symm
          _ ≤ M * r * (1 - r)⁻¹ := by
              have hM0 : 0 ≤ M * r := mul_nonneg ((norm_nonneg (f z)).trans (hbdd z hz)) hr0.le
              exact mul_le_mul_of_nonneg_left
                (((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0.le _)).trans_eq
                  (tsum_geometric_of_lt_one hr0.le hr1)) hM0
          _ = M * r / (1 - r) := by rw [div_eq_mul_inv]
      have hle2 : ∑ m ∈ Finset.range d, ‖f z * ((r : ℂ) ^ (N + m + 1))‖ ≤ M * r ^ (N + 1) / (1 - r) := by
        calc ∑ m ∈ Finset.range d, ‖f z * ((r : ℂ) ^ (N + m + 1))‖
            ≤ ∑ m ∈ Finset.range d, M * r ^ (N + 1) * r ^ m := Finset.sum_le_sum fun m _ => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
                show N + m + 1 = (N + 1) + m by omega, pow_add, ← mul_assoc]
              have hfz := hbdd z hz
              have hrp1 : 0 ≤ r ^ (N + 1) := pow_nonneg hr0.le (N + 1)
              have hrp2 : 0 ≤ r ^ m := pow_nonneg hr0.le m
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfz hrp1) hrp2
          _ = M * r ^ (N + 1) * ∑ m ∈ Finset.range d, r ^ m := (Finset.mul_sum ..).symm
          _ ≤ M * r ^ (N + 1) * (1 - r)⁻¹ := by
              have hM0 : 0 ≤ M * r ^ (N + 1) := mul_nonneg ((norm_nonneg (f z)).trans (hbdd z hz)) (pow_nonneg hr0.le _)
              exact mul_le_mul_of_nonneg_left
                (((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0.le _)).trans_eq
                  (tsum_geometric_of_lt_one hr0.le hr1)) hM0
          _ = M * r ^ (N + 1) / (1 - r) := by rw [div_eq_mul_inv]
      have hb1 : ‖∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1)))‖ ≤ Real.exp (M * r / (1 - r)) :=
        (norm_prod_one_add_le_exp _).trans (Real.exp_le_exp.mpr hle1)
      have hb2 : ‖(∏ m ∈ Finset.range d, (1 + f z * ((r : ℂ) ^ (N + m + 1)))) - 1‖ ≤
          Real.exp (M * r ^ (N + 1) / (1 - r)) - 1 :=
        (norm_prod_sub_one_le_exp_sub_one _).trans (sub_le_sub_right (Real.exp_le_exp.mpr hle2) 1)
      exact mul_le_mul hb1 hb2 (norm_nonneg _) (Real.exp_pos _).le
    have hlimK : Tendsto (fun K : ℕ =>
        ‖(∏ m ∈ Finset.range K, (1 + f z * ((r : ℂ) ^ (m + 1)))) -
          (∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1))))‖) atTop
        (𝓝 ‖(∏' m : ℕ, (1 + f z * ((r : ℂ) ^ (m + 1)))) -
          (∏ m ∈ Finset.range N, (1 + f z * ((r : ℂ) ^ (m + 1))))‖) :=
      (((hmp z hz).hasProd.tendsto_prod_nat).sub tendsto_const_nhds).norm
    exact (le_of_tendsto hlimK (eventually_atTop.mpr ⟨N, htail⟩)).trans_lt hN
  exact hunif.continuousOn (Eventually.of_forall fun N =>
    continuousOn_finsetProd _ fun m _ => continuousOn_const.add (hf.mul continuousOn_const)).frequently

/-- **Exact Derivative of `ϑ₁(z | iρ)` at `z = 0`:**
`ϑ₁'(0 | iρ) = 2π η(iρ)³` for every `ρ > 0`. -/
theorem hasDerivAt_jacobiTheta1Rect_zero {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (jacobiTheta1Rect ρ) (2 * (Real.pi : ℂ) * (dedekindEtaRect ρ : ℂ) ^ 3) 0 := by
  set r : ℝ := Real.exp (-2 * Real.pi * ρ)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set P1 : ℂ := ∏' m : ℕ, ((1 : ℂ) - ((r : ℂ) ^ (m + 1)))
  set P2 : ℂ → ℂ := fun z => ∏' m : ℕ, (1 + (-Complex.exp (2 * Real.pi * Complex.I * z)) * ((r : ℂ) ^ (m + 1)))
  set P3 : ℂ → ℂ := fun z => ∏' m : ℕ, (1 + (-Complex.exp (-(2 * Real.pi * Complex.I * z))) * ((r : ℂ) ^ (m + 1)))
  have hP_eq : ∀ z : ℂ, jacobiTheta1Rect ρ z =
      ((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) * (P1 * P2 z * P3 z) := by
    intro z
    have hrpow : ∀ m : ℕ, ((r : ℂ) ^ (m + 1)) = Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) := fun m => by
      dsimp [r]; rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hmp1 : Multipliable (fun m : ℕ => (1 : ℂ) - ((r : ℂ) ^ (m + 1))) := by
      refine multipliable_one_add_of_summable (f := fun m => -((r : ℂ) ^ (m + 1))) ?_
      refine ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).congr fun m => ?_
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_succ']
    have hmp2 : Multipliable (fun m : ℕ => 1 + (-Complex.exp (2 * Real.pi * Complex.I * z)) * ((r : ℂ) ^ (m + 1))) := by
      refine multipliable_one_add_of_summable ?_
      refine ((summable_geometric_of_lt_one hr0.le hr1).mul_left
        (‖-Complex.exp (2 * Real.pi * Complex.I * z)‖ * r)).congr fun m => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_succ']; ring
    have hmp3 : Multipliable (fun m : ℕ => 1 + (-Complex.exp (-(2 * Real.pi * Complex.I * z))) * ((r : ℂ) ^ (m + 1))) := by
      refine multipliable_one_add_of_summable ?_
      refine ((summable_geometric_of_lt_one hr0.le hr1).mul_left
        (‖-Complex.exp (-(2 * Real.pi * Complex.I * z))‖ * r)).congr fun m => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_succ']; ring
    unfold jacobiTheta1Rect; congr 1
    rw [show P1 * P2 z * P3 z = ∏' m : ℕ, (((1 : ℂ) - ((r : ℂ) ^ (m + 1))) *
        (1 + (-Complex.exp (2 * Real.pi * Complex.I * z)) * ((r : ℂ) ^ (m + 1))) *
        (1 + (-Complex.exp (-(2 * Real.pi * Complex.I * z))) * ((r : ℂ) ^ (m + 1)))) from by
      rw [(hmp1.mul hmp2).tprod_mul hmp3, hmp1.tprod_mul hmp2]]
    refine tprod_congr fun m => ?_
    rw [hrpow m]
    have e2 : 1 + -Complex.exp (2 * Real.pi * Complex.I * z) * Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) =
        1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) := by
      rw [neg_mul, ← sub_eq_add_neg, ← Complex.exp_add]; congr 2; ring
    have e3 : 1 + -Complex.exp (-(2 * Real.pi * Complex.I * z)) * Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) =
        1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) := by
      rw [neg_mul, ← sub_eq_add_neg, ← Complex.exp_add]; congr 2; ring
    rw [e2, e3]
  have hP2_cont : ContinuousAt P2 0 := by
    have hco := continuousOn_tprod_one_add_geom hr0 hr1 (M := Real.exp (2 * Real.pi))
      (s := closedBall (0 : ℂ) 1) (f := fun z => -Complex.exp (2 * Real.pi * Complex.I * z))
      (by fun_prop) fun z hz => by
        rw [mem_closedBall, dist_zero_right] at hz
        rw [norm_neg, Complex.norm_exp]
        have him : (2 * Real.pi * Complex.I * z).re = -2 * Real.pi * z.im := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        rw [him]; exact Real.exp_le_exp.mpr (by
          have : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
          nlinarith [Real.pi_pos, neg_abs_le z.im])
    exact hco.continuousAt (closedBall_mem_nhds 0 zero_lt_one)
  have hP3_cont : ContinuousAt P3 0 := by
    have hco := continuousOn_tprod_one_add_geom hr0 hr1 (M := Real.exp (2 * Real.pi))
      (s := closedBall (0 : ℂ) 1) (f := fun z => -Complex.exp (-(2 * Real.pi * Complex.I * z)))
      (by fun_prop) fun z hz => by
        rw [mem_closedBall, dist_zero_right] at hz
        rw [norm_neg, Complex.norm_exp]
        have him : (-(2 * Real.pi * Complex.I * z)).re = 2 * Real.pi * z.im := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        rw [him]; exact Real.exp_le_exp.mpr (by
          have : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
          nlinarith [Real.pi_pos, le_abs_self z.im])
    exact hco.continuousAt (closedBall_mem_nhds 0 zero_lt_one)
  have hP0 : ((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * (Real.pi : ℂ) * (P1 * P2 0 * P3 0) =
      2 * (Real.pi : ℂ) * (dedekindEtaRect ρ : ℂ) ^ 3 := by
    have h20 : P2 0 = P1 := tprod_congr fun m => by simp [sub_eq_add_neg]
    have h30 : P3 0 = P1 := tprod_congr fun m => by simp [sub_eq_add_neg]
    have hmpR : Multipliable (fun m : ℕ => 1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) := by
      refine multipliable_one_add_of_summable (f := fun m => -Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) ?_
      refine ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).congr fun m => ?_
      rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp [r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hP1_coe : P1 = ((∏' m : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
      have hmap := (hmpR.hasProd.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal).tprod_eq.symm
      change ((∏' m : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) =
        ∏' m : ℕ, ((1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) at hmap
      rw [hmap]; refine tprod_congr fun m => ?_
      dsimp [r]; rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 3; push_cast; ring
    rw [h20, h30, hP1_coe, dedekindEtaRect]
    simp only [Complex.ofReal_mul]
    have hexp3 : ((Real.exp (-Real.pi * ρ / 12) : ℝ) : ℂ) ^ 3 = ((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul,
        show ((3 : ℕ) : ℝ) * (-Real.pi * ρ / 12) = -Real.pi * ρ / 4 by push_cast; ring]
    rw [mul_pow, hexp3]; simp only [Complex.ofReal_ofNat]; ring
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsin_slope : Tendsto (fun z : ℂ => z⁻¹ * Complex.sin ((Real.pi : ℂ) * z)) (𝓝[≠] 0) (𝓝 (Real.pi : ℂ)) := by
    have hd : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z)) (Real.pi : ℂ) 0 := by
      have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
      have hsin0 : HasDerivAt Complex.sin 1 ((Real.pi : ℂ) * (0 : ℂ)) := by
        simpa using Complex.hasDerivAt_sin (0 : ℂ)
      simpa [Function.comp_def] using
        HasDerivAt.comp (h := fun z : ℂ => (Real.pi : ℂ) * z) (h₂ := Complex.sin) (0 : ℂ) hsin0 hlin
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hlim : Tendsto (fun z : ℂ => ((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) *
      (z⁻¹ * Complex.sin ((Real.pi : ℂ) * z)) * (P1 * P2 z * P3 z)) (𝓝[≠] 0)
      (𝓝 (((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * (Real.pi : ℂ) * (P1 * P2 0 * P3 0))) :=
    (tendsto_const_nhds.mul hsin_slope).mul
      ((tendsto_const_nhds.mul (hP2_cont.tendsto.mono_left nhdsWithin_le_nhds)).mul
        (hP3_cont.tendsto.mono_left nhdsWithin_le_nhds))
  rw [hP0] at hlim
  refine hlim.congr fun z => ?_
  have h0 : jacobiTheta1Rect ρ 0 = 0 := (jacobiTheta1Rect_eq_zero_iff hρ 0).mpr ⟨0, 0, by simp⟩
  rw [zero_add, h0, sub_zero, smul_eq_mul, hP_eq z]; ring

theorem deriv_jacobiTheta1Rect_zero {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (jacobiTheta1Rect ρ) 0 = 2 * (Real.pi : ℂ) * (dedekindEtaRect ρ : ℂ) ^ 3 :=
  (hasDerivAt_jacobiTheta1Rect_zero hρ).deriv

theorem deriv_jacobiTheta1Rect_zero_ne_zero {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (jacobiTheta1Rect ρ) 0 ≠ 0 := by
  rw [deriv_jacobiTheta1Rect_zero hρ]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (dedekindEtaRect_pos hρ).ne'))

theorem tendsto_sub_div_jacobiTheta1Rect {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    Tendsto (fun z : ℂ => (z - w) / jacobiTheta1Rect ρ (z - w)) (𝓝[≠] w)
      (𝓝 ((deriv (jacobiTheta1Rect ρ) 0)⁻¹)) := by
  have hd : HasDerivAt (fun z : ℂ => jacobiTheta1Rect ρ (z - w)) (deriv (jacobiTheta1Rect ρ) 0) w := by
    have hsub : HasDerivAt (fun z : ℂ => z - w) 1 w := (hasDerivAt_id w).sub_const w
    have h0 : HasDerivAt (jacobiTheta1Rect ρ) (deriv (jacobiTheta1Rect ρ) 0) (w - w) := by
      rw [sub_self, deriv_jacobiTheta1Rect_zero hρ]; exact hasDerivAt_jacobiTheta1Rect_zero hρ
    simpa [Function.comp_def] using
      HasDerivAt.comp (h := fun z : ℂ => z - w) (h₂ := jacobiTheta1Rect ρ) w h0 hsub
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  have h0 : jacobiTheta1Rect ρ 0 = 0 := (jacobiTheta1Rect_eq_zero_iff hρ 0).mpr ⟨0, 0, by simp⟩
  have hsl' : Tendsto (fun z : ℂ => jacobiTheta1Rect ρ (z - w) / (z - w)) (𝓝[≠] w)
      (𝓝 (deriv (jacobiTheta1Rect ρ) 0)) :=
    hsl.congr fun z => by simp [slope, vsub_eq_sub, h0, div_eq_inv_mul]
  exact (hsl'.inv₀ (deriv_jacobiTheta1Rect_zero_ne_zero hρ)).congr fun z => by rw [inv_div]

/-! ### 2. Twisted Elliptic Liouville Theorem & Removable-Singularity Vanishing -/

/-- **Twisted Elliptic Liouville Theorem:** an entire function `f : ℂ → ℂ` satisfying
`f(z + 1) = f(z)` and `f(z + iρ) = e^{-2π i u} f(z)` with `u ∉ ℤ + iρ ℤ` vanishes identically. -/
theorem entire_eq_zero_of_quasiperiodic {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ}
    (hu : NotInComplexLattice ρ u) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp1 : ∀ z : ℂ, f (z + 1) = f z)
    (hp2 : ∀ z : ℂ, f (z + Complex.I * (ρ : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * u) * f z) :
    ∀ z : ℂ, f z = 0 := by
  set α₁ : ℝ := u.im / ρ
  set α₂ : ℝ := u.re
  have hu_eq : u = (α₂ : ℂ) + Complex.I * (ρ : ℂ) * (α₁ : ℂ) := by
    apply Complex.ext
    · simp [α₂]
    · simp [α₁, mul_div_cancel₀ _ hρ.ne']
  set g : ℂ → ℂ := fun z => Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) * z) * f z
  have hg_diff : Differentiable ℂ g := (by fun_prop : Differentiable ℂ fun z : ℂ => _).mul hf
  have hg1 : ∀ z : ℂ, g (z + 1) = Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ)) * g z := fun z => by
    dsimp [g]; rw [hp1, mul_add, mul_one, Complex.exp_add]; ring
  have hg2 : ∀ z : ℂ, g (z + Complex.I * (ρ : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (α₂ : ℂ)) * g z := fun z => by
    dsimp [g]; rw [hp2, mul_add, Complex.exp_add]
    calc Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) * z) *
          Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) * (Complex.I * (ρ : ℂ))) *
          (Complex.exp (-2 * Real.pi * Complex.I * u) * f z)
        = (Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) * (Complex.I * (ρ : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * u)) *
          (Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) * z) * f z) := by ring
      _ = Complex.exp (-2 * Real.pi * Complex.I * (α₂ : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) * z) * f z) := by
          rw [← Complex.exp_add, hu_eq]; congr 2; ring
  have hnorm1 : ∀ z : ℂ, ‖g (z + 1)‖ = ‖g z‖ := fun z => by
    rw [hg1, norm_mul, show 2 * Real.pi * Complex.I * (α₁ : ℂ) = ((2 * Real.pi * α₁ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnorm2 : ∀ z : ℂ, ‖g (z + Complex.I * (ρ : ℂ))‖ = ‖g z‖ := fun z => by
    rw [hg2, norm_mul, show -2 * Real.pi * Complex.I * (α₂ : ℂ) = ((-2 * Real.pi * α₂ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnorm_int1 : ∀ (n : ℤ) (z : ℂ), ‖g (z + (n : ℂ))‖ = ‖g z‖ := fun n => by
    induction n using Int.induction_on with
    | zero => intro z; simp
    | succ k ih => intro z; push_cast at ih ⊢; rw [← add_assoc, hnorm1, ih]
    | pred k ih =>
      intro z; push_cast at ih ⊢
      have := hnorm1 (z + (-(k : ℂ) - 1))
      rw [show z + (-(k : ℂ) - 1) + 1 = z + -(k : ℂ) by ring] at this; rw [← this, ih]
  have hnorm_int2 : ∀ (m : ℤ) (z : ℂ), ‖g (z + Complex.I * (ρ : ℂ) * (m : ℂ))‖ = ‖g z‖ := fun m => by
    induction m using Int.induction_on with
    | zero => intro z; simp
    | succ k ih =>
      intro z; push_cast at ih ⊢
      rw [show z + Complex.I * (ρ : ℂ) * ((k : ℂ) + 1) = (z + Complex.I * (ρ : ℂ) * (k : ℂ)) + Complex.I * (ρ : ℂ) by ring, hnorm2, ih]
    | pred k ih =>
      intro z; push_cast at ih ⊢
      have := hnorm2 (z + Complex.I * (ρ : ℂ) * (-(k : ℂ) - 1))
      rw [show z + Complex.I * (ρ : ℂ) * (-(k : ℂ) - 1) + Complex.I * (ρ : ℂ) = z + Complex.I * (ρ : ℂ) * -(k : ℂ) by ring] at this
      rw [← this, ih]
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) '' (Icc 0 1 ×ˢ Icc 0 ρ)
  have hK_cpt : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := (hK_cpt.image hg_diff.continuous).isBounded.subset_closedBall 0
  have hbdd : Bornology.IsBounded (range g) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    set n : ℤ := Int.floor z.re
    set m : ℤ := Int.floor (z.im / ρ)
    set z₀ : ℂ := z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ)
    have hz_eq : z = z₀ + (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ) := by dsimp [z₀]; ring
    have hz₀_mem : z₀ ∈ K := by
      refine ⟨(z₀.re, z₀.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by apply Complex.ext <;> simp⟩
      · rw [show z₀.re = z.re - (n : ℝ) by simp [z₀]]; linarith [Int.floor_le z.re]
      · rw [show z₀.re = z.re - (n : ℝ) by simp [z₀]]; linarith [Int.lt_floor_add_one z.re]
      · rw [show z₀.im = z.im - ρ * (m : ℝ) by simp [z₀]]
        have := (le_div_iff₀ hρ).mp (Int.floor_le (z.im / ρ)); linarith
      · rw [show z₀.im = z.im - ρ * (m : ℝ) by simp [z₀]]
        have := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (z.im / ρ)); linarith
    have hnorm_eq : ‖g z‖ = ‖g z₀‖ := by rw [hz_eq, hnorm_int2, hnorm_int1]
    have hmem : g z₀ ∈ closedBall (0 : ℂ) M := hM ⟨z₀, hz₀_mem, rfl⟩
    simpa [mem_closedBall, dist_zero_right, hnorm_eq] using hmem
  have hconst : ∀ z : ℂ, g z = g 0 := fun z => hg_diff.apply_eq_apply_of_bounded hbdd z 0
  have hg0 : g 0 = 0 := by
    by_contra hne
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ)) = 1 := by
      have := hg1 0; rw [zero_add, hconst 1] at this
      exact mul_right_cancel₀ hne (by rw [one_mul]; exact this.symm)
    have h2 : Complex.exp (-2 * Real.pi * Complex.I * (α₂ : ℂ)) = 1 := by
      have := hg2 0; rw [zero_add, hconst (Complex.I * (ρ : ℂ))] at this
      exact mul_right_cancel₀ hne (by rw [one_mul]; exact this.symm)
    rw [Complex.exp_eq_one_iff] at h1 h2
    obtain ⟨m, hm⟩ := h1; obtain ⟨n, hn⟩ := h2
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hα₁ : (α₁ : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
    have hα₂ : (α₂ : ℂ) = (-n : ℂ) := mul_left_cancel₀ h2piI (by linear_combination -hn)
    exact hu (-n) m (by rw [hu_eq, hα₁, hα₂, Int.cast_neg])
  intro z
  exact (mul_eq_zero.mp ((hconst z).trans hg0)).resolve_left (Complex.exp_ne_zero _)

private lemma exists_ball_disjoint_lattice_translate {ρ : ℝ} (hρ : 0 < ρ) (c b : ℂ) :
    ∃ r > 0, ∀ z ∈ ball c r, z ≠ c → NotInComplexLattice ρ (z - b) := by
  let S_n : Finset ℤ := Finset.Icc (Int.floor ((c - b).re - 1)) (Int.ceil ((c - b).re + 1))
  let S_m : Finset ℤ := Finset.Icc (Int.floor (((c - b).im - 1) / ρ)) (Int.ceil (((c - b).im + 1) / ρ))
  let pts : Finset ℂ := (S_n ×ˢ S_m).image (fun p => b + (p.1 : ℂ) + Complex.I * (ρ : ℂ) * (p.2 : ℂ))
  let pts' : Finset ℂ := pts.erase c
  have hex : ∃ r > 0, r ≤ 1 ∧ ∀ w ∈ pts', r ≤ ‖w - c‖ := by
    by_cases hne : pts'.Nonempty
    · refine ⟨min 1 (pts'.inf' hne fun w => ‖w - c‖), lt_min zero_lt_one ?_, min_le_left _ _, fun w hw =>
        (min_le_right _ _).trans (Finset.inf'_le _ hw)⟩
      rw [Finset.lt_inf'_iff]; intro w hw
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, le_rfl, fun w hw => by simp [hne] at hw⟩
  obtain ⟨r, hr0, hr1, hrw⟩ := hex
  refine ⟨r, hr0, fun z hz hzc n m hlat => ?_⟩
  have hdist : ‖z - c‖ < r := by rwa [mem_ball, dist_eq_norm] at hz
  have hzeq : z = b + (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ) := by linear_combination hlat
  have hre_bd : |(n : ℝ) - (c - b).re| < 1 := by
    have hre : ((z - c).re) = (n : ℝ) - (c - b).re := by rw [hzeq]; simp; ring
    rw [← hre]; exact (Complex.abs_re_le_norm (z - c)).trans_lt (hdist.trans_le hr1)
  have him_bd : |ρ * (m : ℝ) - (c - b).im| < 1 := by
    have him : ((z - c).im) = ρ * (m : ℝ) - (c - b).im := by rw [hzeq]; simp; ring
    rw [← him]; exact (Complex.abs_im_le_norm (z - c)).trans_lt (hdist.trans_le hr1)
  have hn_mem : n ∈ S_n := by
    rw [Finset.mem_Icc]; rw [abs_lt] at hre_bd
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  have hm_mem : m ∈ S_m := by
    rw [Finset.mem_Icc]; rw [abs_lt] at him_bd
    have h1 : ((c - b).im - 1) / ρ ≤ (m : ℝ) := (div_le_iff₀ hρ).mpr (by linarith)
    have h2 : (m : ℝ) ≤ ((c - b).im + 1) / ρ := (le_div_iff₀ hρ).mpr (by linarith)
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  have hz_mem : z ∈ pts' := Finset.mem_erase.mpr
    ⟨hzc, Finset.mem_image.mpr ⟨(n, m), Finset.mem_product.mpr ⟨hn_mem, hm_mem⟩, hzeq.symm⟩⟩
  linarith [hrw z hz_mem]

/-- **Removable-Singularity Elliptic Vanishing:** if `h : ℂ → ℂ` is holomorphic off the lattice
translates of a finite set `S`, satisfies `h(z + 1) = h(z)` and `h(z + iρ) = e^{-2π i u} h(z)`
off those poles (`u ∉ ℤ + iρ ℤ`), and has zero simple-pole residue `(z - a) h(z) → 0` at every
`a ∈ S`, then `h` vanishes identically off the poles. -/
theorem quasiperiodic_eq_zero_of_zero_residues {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ}
    (hu : NotInComplexLattice ρ u) (S : Finset ℂ) {h : ℂ → ℂ}
    (hdiff : ∀ z : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (z - a)) → DifferentiableAt ℂ h z)
    (hp1 : ∀ z : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (z - a)) → h (z + 1) = h z)
    (hp2 : ∀ z : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (z - a)) →
      h (z + Complex.I * (ρ : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * u) * h z)
    (hres : ∀ a ∈ S, Tendsto (fun z : ℂ => (z - a) * h z) (𝓝[≠] a) (𝓝 0)) :
    ∀ z : ℂ, (∀ a ∈ S, NotInComplexLattice ρ (z - a)) → h z = 0 := by
  let Good : Set ℂ := {z : ℂ | ∀ a ∈ S, NotInComplexLattice ρ (z - a)}
  have hGood_add : ∀ z ∈ Good, ∀ n m : ℤ, z + (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ) ∈ Good := by
    intro z hz n m a ha
    have h1 := notInComplexLattice_add_int (hz a ha) n m
    rwa [show z - a + (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ) =
      z + (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ) - a by ring] at h1
  have hqp_int1 : ∀ (n : ℤ) (z : ℂ), z ∈ Good → h (z + (n : ℂ)) = h z := fun n => by
    induction n using Int.induction_on with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz; push_cast at ih ⊢
      have hzk : z + (k : ℂ) ∈ Good := by simpa using hGood_add z hz k 0
      rw [← add_assoc, hp1 _ hzk, ih z hz]
    | pred k ih =>
      intro z hz; push_cast at ih ⊢
      have hzk : z + (-(k : ℂ) - 1) ∈ Good := by
        simpa [sub_eq_add_neg] using hGood_add z hz (-k - 1) 0
      have := hp1 _ hzk
      rw [show z + (-(k : ℂ) - 1) + 1 = z + -(k : ℂ) by ring] at this
      rw [← this, ih z hz]
  have hqp_int2 : ∀ (m : ℤ) (z : ℂ), z ∈ Good →
      h (z + Complex.I * (ρ : ℂ) * (m : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * u * (m : ℂ)) * h z := fun m => by
    induction m using Int.induction_on with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz; push_cast at ih ⊢
      have hzk : z + Complex.I * (ρ : ℂ) * (k : ℂ) ∈ Good := by simpa using hGood_add z hz 0 k
      rw [show z + Complex.I * (ρ : ℂ) * ((k : ℂ) + 1) = (z + Complex.I * (ρ : ℂ) * (k : ℂ)) + Complex.I * (ρ : ℂ) by ring,
        hp2 _ hzk, ih z hz, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
    | pred k ih =>
      intro z hz; push_cast at ih ⊢
      have hzk : z + Complex.I * (ρ : ℂ) * (-(k : ℂ) - 1) ∈ Good := by
        simpa using hGood_add z hz 0 (-k - 1)
      have hstep := hp2 _ hzk
      rw [show z + Complex.I * (ρ : ℂ) * (-(k : ℂ) - 1) + Complex.I * (ρ : ℂ) =
        z + Complex.I * (ρ : ℂ) * -(k : ℂ) by ring] at hstep
      have hinv := congrArg (Complex.exp (2 * Real.pi * Complex.I * u) * ·) hstep
      rw [← mul_assoc, ← Complex.exp_add, show 2 * Real.pi * Complex.I * u + -2 * Real.pi * Complex.I * u = 0 by ring,
        Complex.exp_zero, one_mul] at hinv
      rw [← hinv, ih z hz, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hball_good : ∀ c : ℂ, ∃ r > 0, ∀ z ∈ ball c r, z ≠ c → z ∈ Good := fun c => by
    classical
    have hex : ∀ b ∈ S, ∃ r > 0, ∀ z ∈ ball c r, z ≠ c → NotInComplexLattice ρ (z - b) :=
      fun b _ => exists_ball_disjoint_lattice_translate hρ c b
    choose rf hrf0 hrf using hex
    by_cases hne : S.Nonempty
    · refine ⟨S.attach.inf' (Finset.attach_nonempty_iff.mpr hne) (fun b => rf b.1 b.2), ?_, fun z hz hzc b hb => ?_⟩
      · exact gt_iff_lt.mpr ((Finset.lt_inf'_iff _).mpr fun b _ => hrf0 b.1 b.2)
      · exact hrf b hb z (ball_subset_ball (Finset.inf'_le (fun x : {x // x ∈ S} => rf x.1 x.2)
          (Finset.mem_attach S ⟨b, hb⟩)) hz) hzc
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun _ _ _ b hb => by simp [hne] at hb⟩
  set hExt : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) h
  have hhExt_good : ∀ z ∈ Good, hExt z = h z := fun z hz =>
    ((hdiff z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hhExt_diff : Differentiable ℂ hExt := fun c => by
    obtain ⟨r, hr0, hrg⟩ := hball_good c
    have hd_on : DifferentiableOn ℂ h (ball c r \ {c}) := fun z hz =>
      (hdiff z (hrg z hz.1 hz.2)).differentiableWithinAt
    have ho : (fun z => h z - h c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ := by
      have hsub_c : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝 0) := by
        have hcont : Continuous (fun z : ℂ => z - c) := continuous_id.sub continuous_const
        simpa [sub_self] using (hcont.continuousAt (x := c)).tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
      have hres_c : Tendsto (fun z : ℂ => (z - c) * h z) (𝓝[≠] c) (𝓝 0) := by
        by_cases hc : c ∈ Good
        · simpa [zero_mul] using hsub_c.mul ((hdiff c hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        · simp only [Good, Set.mem_ofPred_eq, not_forall] at hc
          obtain ⟨a, ha, hnot⟩ := hc
          simp only [NotInComplexLattice, not_forall, not_ne_iff] at hnot
          obtain ⟨n, m, hca⟩ := hnot
          have hsh : Tendsto (fun z : ℂ => z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ)) (𝓝[≠] c) (𝓝[≠] a) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun z hzc => ?_⟩
            · have hlim : Tendsto (fun z : ℂ => z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ)) (𝓝 c) (𝓝 a) := by
                have hc_eq : c - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ) = a := by linear_combination hca
                rw [← hc_eq]; exact ((continuous_id.sub continuous_const).sub continuous_const).continuousAt
              exact hlim.mono_left nhdsWithin_le_nhds
            · intro heq
              have heq' : z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ) = a := Set.mem_singleton_iff.mp heq
              exact Set.mem_compl_singleton_iff.mp hzc (by linear_combination heq' - hca)
          have hmul := ((hres a ha).comp hsh).const_mul (Complex.exp (-2 * Real.pi * Complex.I * u * (m : ℂ)))
          rw [mul_zero] at hmul
          refine hmul.congr' (eventually_nhdsWithin_iff.mpr ?_)
          filter_upwards [ball_mem_nhds c hr0] with z hz hzc
          have hzg : z ∈ Good := hrg z hz hzc
          have hzg' : z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ) ∈ Good := by
            simpa [sub_eq_add_neg, add_assoc] using hGood_add z hzg (-n) (-m)
          have hshift := hqp_int2 m (z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ)) hzg'
          have hshift1 := hqp_int1 n (z - (n : ℂ)) (by simpa [sub_eq_add_neg] using hGood_add z hzg (-n) 0)
          rw [show z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ) = z - (n : ℂ) by ring] at hshift
          rw [show z - (n : ℂ) + (n : ℂ) = z by ring] at hshift1
          have hzc_eq : z - (n : ℂ) - Complex.I * (ρ : ℂ) * (m : ℂ) - a = z - c := by linear_combination hca
          dsimp only [Function.comp_apply]
          rw [hzc_eq, hshift1, hshift]; ring
      have h0 : Tendsto (fun z : ℂ => (h z - h c) / (z - c)⁻¹) (𝓝[≠] c) (𝓝 0) := by
        have hsub0 : Tendsto (fun z : ℂ => (z - c) * h c) (𝓝[≠] c) (𝓝 0) := by
          simpa [zero_mul] using hsub_c.mul_const (h c)
        have h1 : Tendsto (fun z : ℂ => (z - c) * h z - (z - c) * h c) (𝓝[≠] c) (𝓝 (0 - 0)) := hres_c.sub hsub0
        rw [sub_zero] at h1
        exact h1.congr fun z => by rw [div_inv_eq_mul]; ring
      exact (Asymptotics.isLittleO_iff_tendsto'
        (eventually_nhdsWithin_of_forall fun z hzc hinv =>
          absurd hinv (inv_ne_zero (sub_ne_zero.mpr hzc)))).mpr h0
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds c hr0) hd_on ho
    have heq_on : EqOn hExt (Function.update h c (limUnder (𝓝[≠] c) h)) (ball c r) := fun z hz => by
      by_cases hzc : z = c
      · subst hzc; simp [hExt]
      · simp [Function.update_of_ne hzc, hhExt_good z (hrg z hz hzc)]
    exact (hupd.congr heq_on).differentiableAt (ball_mem_nhds c hr0)
  have hhExt_shift : ∀ (d lam : ℂ), (∀ w ∈ Good, h (w + d) = lam * h w) →
      ∀ z : ℂ, hExt (z + d) = lam * hExt z := fun d lam hlaw z => by
    obtain ⟨r, hr0, hrg⟩ := hball_good z
    obtain ⟨rd, hrd0, hrdg⟩ := hball_good (z + d)
    have hlim : ∀ c r0 (hr : ∀ w ∈ ball c r0, w ≠ c → w ∈ Good), 0 < r0 →
        Tendsto h (𝓝[≠] c) (𝓝 (hExt c)) := fun c r0 hr hr0' =>
      ((hhExt_diff c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_iff.mpr (by filter_upwards [ball_mem_nhds c hr0'] with w hw hwc; exact hhExt_good w (hr w hw hwc)))
    have hmap : Tendsto (fun w : ℂ => w + d) (𝓝[≠] z) (𝓝[≠] (z + d)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun w hne heq => hne (add_right_cancel heq)⟩
    have hev : (fun w => h (w + d)) =ᶠ[𝓝[≠] z] (fun w => lam * h w) :=
      eventually_nhdsWithin_iff.mpr (by filter_upwards [ball_mem_nhds z hr0] with w hw hwc; exact hlaw w (hrg w hw hwc))
    exact tendsto_nhds_unique (((hlim (z + d) rd hrdg hrd0).comp hmap).congr' hev)
      ((hlim z r hrg hr0).const_mul lam)
  intro z hz
  rw [← hhExt_good z hz]
  exact entire_eq_zero_of_quasiperiodic hρ hu hhExt_diff
    (fun w => by simpa using hhExt_shift 1 1 (fun t ht => by rw [one_mul]; exact hp1 t ht) w)
    (hhExt_shift (Complex.I * (ρ : ℂ)) (Complex.exp (-2 * Real.pi * Complex.I * u)) hp2) z

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
