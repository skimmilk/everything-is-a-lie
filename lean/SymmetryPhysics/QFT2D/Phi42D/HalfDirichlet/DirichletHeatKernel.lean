/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletBase
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernel

/-!
# Continuum Dirichlet Heat Kernel, Green Kernel, and Half-Dirichlet Wick Shift

Constructs the 1D Dirichlet heat kernel on `(0, 1)`, the 2D continuum Dirichlet Green kernel
`dirGreenKernel` on rotated/translated open squares `dirSquare θ a L`, and the continuum
Half-Dirichlet Wick shift `dirWickShift` (`δC_Ω(x) = C_{ℝ²}(x, x) - C_Ω(x, x) ≥ 0`):

1. **1D Dirichlet heat kernel (`dirHeatKernel1D`):** defined via the method of images
   `(1/2) (heatKernel1D (t/4) ((u - v)/2) - heatKernel1D (t/4) ((u + v)/2))`, proving the exact
   Poisson-summation sine eigenfunction expansion `dirHeatKernel1D_eq_tsum_sin`, diagonal
   nonnegativity `0 ≤ dirHeatKernel1D t u u`, time-reflection symmetry, and the exact
   free-minus-Dirichlet diagonal upper bound `dirHeatKernel1D_diag_bounds`.
2. **Continuum Dirichlet Green kernel (`dirGreenKernelUnit`, `dirGreenKernel`):** exact `ISO(2)`
   covariance `dirGreenKernel_euclidAct`.
3. **Continuum Half-Dirichlet Wick shift (`dirWickShiftUnit`, `dirWickShift`):** exact `ISO(2)`
   covariance, time-reflection symmetry, nonnegativity on `(0, 1)²`, and explicit `L²([0, 1]²)`
   integrability `dirWickShiftUnit_integrableOn_sq`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. 1D Dirichlet Heat Kernel and Method-of-Images Bounds -/

/-- 1D Dirichlet heat kernel on `(0, 1)` via method of images:
`K_t^D(u, v) = (1/2) (heatKernel1D (t/4) ((u - v)/2) - heatKernel1D (t/4) ((u + v)/2))`. -/
def dirHeatKernel1D (t u v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (heatKernel1D (t / 4) ((u - v) / 2) - heatKernel1D (t / 4) ((u + v) / 2))

private lemma tsum_int_eq_nat_add_negSucc {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    ⟨fun s => match s with | Sum.inl n => (n : ℤ) | Sum.inr n => Int.negSucc n,
     fun z => match z with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n,
     fun s => by cases s <;> rfl,
     fun z => by cases z <;> rfl⟩
  rw [← e.tsum_eq f]
  have hf' : Summable (f ∘ e) := hf.comp_injective e.injective
  exact (hf'.comp_injective Sum.inl_injective).tsum_sum (hf'.comp_injective Sum.inr_injective)

/-- Exact Poisson-summation sine eigenfunction expansion of `dirHeatKernel1D`. -/
theorem dirHeatKernel1D_eq_tsum_sin {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    dirHeatKernel1D t u v = ∑' n : ℕ, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v := by
  have ht4 : 0 < t / 4 := by positivity
  unfold dirHeatKernel1D
  rw [← heatKernel1D_eq_tsum_cos ht4 ((u - v) / 2), ← heatKernel1D_eq_tsum_cos ht4 ((u + v) / 2)]
  have hs1 : Summable (fun n : ℤ => Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * (t / 4)) * Real.cos (2 * Real.pi * (n : ℝ) * ((u - v) / 2))) :=
    (summable_exp_neg_mode_sq ht4).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hs2 : Summable (fun n : ℤ => Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * (t / 4)) * Real.cos (2 * Real.pi * (n : ℝ) * ((u + v) / 2))) :=
    (summable_exp_neg_mode_sq ht4).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [← hs1.tsum_sub hs2, ← tsum_mul_left]
  have hterm : ∀ n : ℤ, (1 / 2 : ℝ) * (Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * (t / 4)) * Real.cos (2 * Real.pi * (n : ℝ) * ((u - v) / 2)) -
      Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * (t / 4)) * Real.cos (2 * Real.pi * (n : ℝ) * ((u + v) / 2))) =
      Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * Real.sin (Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * (n : ℝ) * v) := fun n => by
    have he : -(2 * Real.pi * (n : ℝ)) ^ 2 * (t / 4) = -(Real.pi ^ 2 * (n : ℝ) ^ 2) * t := by ring
    have h1 : 2 * Real.pi * (n : ℝ) * ((u - v) / 2) = Real.pi * (n : ℝ) * u - Real.pi * (n : ℝ) * v := by ring
    have h2 : 2 * Real.pi * (n : ℝ) * ((u + v) / 2) = Real.pi * (n : ℝ) * u + Real.pi * (n : ℝ) * v := by ring
    rw [he, h1, h2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hterm]
  have hs_sin : Summable (fun n : ℤ => Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) *
      Real.sin (Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * (n : ℝ) * v)) :=
    ((hs1.sub hs2).mul_left (1 / 2)).congr hterm
  rw [tsum_int_eq_nat_add_negSucc hs_sin]
  have hnat_s : Summable (fun n : ℕ => Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) *
      Real.sin (Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * (n : ℝ) * v)) :=
    hs_sin.comp_injective Int.ofNat_injective
  have hneg_eq : ∑' n : ℕ, Real.exp (-(Real.pi ^ 2 * (Int.negSucc n : ℝ) ^ 2) * t) *
      Real.sin (Real.pi * (Int.negSucc n : ℝ) * u) * Real.sin (Real.pi * (Int.negSucc n : ℝ) * v) =
      ∑' n : ℕ, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) *
      Real.sin (Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * (n : ℝ) * v) := by
    rw [hnat_s.tsum_eq_zero_add]; simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, zero_add]
    refine tsum_congr fun n => ?_
    have hns : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hns, neg_sq, show Real.pi * -((n + 1 : ℕ) : ℝ) * u = -(Real.pi * ((n + 1 : ℕ) : ℝ) * u) by ring,
      show Real.pi * -((n + 1 : ℕ) : ℝ) * v = -(Real.pi * ((n + 1 : ℕ) : ℝ) * v) by ring, Real.sin_neg, Real.sin_neg]; ring
  rw [hneg_eq]; simp only [Int.cast_natCast]; rw [← two_mul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold sin1D; split_ifs with h0
  · subst h0; simp
  · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) *
      Real.sin (Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * (n : ℝ) * v)) * h2

theorem dirHeatKernel1D_diag_nonneg {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 ≤ dirHeatKernel1D t u u := by
  rw [dirHeatKernel1D_eq_tsum_sin ht]; exact tsum_nonneg fun n => by
    rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

theorem dirHeatKernel1D_diag_reflect (t u : ℝ) : dirHeatKernel1D t (1 - u) (1 - u) = dirHeatKernel1D t u u := by
  unfold dirHeatKernel1D
  have h1 : (1 - u - (1 - u)) / 2 = (u - u) / 2 := by ring
  have h2 : (1 - u + (1 - u)) / 2 = (-u) + (1 : ℤ) := by push_cast; ring
  rw [h1, h2, heatKernel1D_periodic, heatKernel1D_symm, show (u + u) / 2 = u by ring]

private lemma dirHeatKernel1D_diag_eq (t u : ℝ) :
    dirHeatKernel1D t u u = (Real.sqrt (4 * Real.pi * t))⁻¹ *
      ((∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2) / t)) - ∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / t)) := by
  unfold dirHeatKernel1D heatKernel1D
  have hsq : Real.sqrt (4 * Real.pi * (t / 4)) = Real.sqrt (4 * Real.pi * t) / 2 := by
    rw [show 4 * Real.pi * (t / 4) = (4 * Real.pi * t) / 4 by ring, Real.sqrt_div' _ (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq, show (u - u) / 2 = 0 by ring, show (u + u) / 2 = u by ring, show 4 * (t / 4) = t by ring]
  simp only [sub_zero]; field_simp

/-- Exact 1D free-minus-Dirichlet diagonal heat-kernel bounds for `0 < t` and `u ∈ (0, 1)`. -/
theorem dirHeatKernel1D_diag_bounds {t : ℝ} (ht : 0 < t) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dirHeatKernel1D t u u ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ ∧
    (Real.sqrt (4 * Real.pi * t))⁻¹ - dirHeatKernel1D t u u ≤
      (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.exp (-(u ^ 2) / t) + Real.exp (-((1 - u) ^ 2) / t) +
        2 * ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t)) := by
  have hsum0 : Summable (fun n : ℤ => Real.exp (-((n : ℝ) ^ 2) / t)) := by
    simpa [show 4 * (t / 4) = t by ring] using summable_exp_neg_sub_sq (t := t / 4) (by positivity) 0
  have hsumu : Summable (fun n : ℤ => Real.exp (-((n : ℝ) - u) ^ 2 / t)) := by
    simpa [show 4 * (t / 4) = t by ring] using summable_exp_neg_sub_sq (t := t / 4) (by positivity) u
  have hpos_sqrt : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsub_eq : (Real.sqrt (4 * Real.pi * t))⁻¹ - dirHeatKernel1D t u u =
      (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ((∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / t)) - ((∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2) / t)) - 1)) := by
    rw [dirHeatKernel1D_diag_eq]; ring
  have hnat0 : Summable (fun n : ℕ => Real.exp (-((n : ℝ) ^ 2) / t)) :=
    (hsum0.comp_injective Int.ofNat_injective).congr fun n => by simp
  have hsum_k : Summable (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t)) :=
    (hnat0.comp_injective Nat.succ_injective).congr fun _ => rfl
  have hnz_eq : (∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2) / t)) - 1 =
      2 * ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) := by
    rw [tsum_int_eq_nat_add_negSucc hsum0]; simp only [Int.cast_natCast]
    rw [hnat0.tsum_eq_zero_add]
    have h0 : Real.exp (-(((0 : ℕ) : ℝ) ^ 2) / t) = 1 := by simp
    have hneg : ∑' k : ℕ, Real.exp (-((Int.negSucc k : ℝ) ^ 2) / t) =
        ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) :=
      tsum_congr fun k => by
        have hns : (Int.negSucc k : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hns, neg_sq]
    rw [h0, hneg]; ring
  have hnat_u : Summable (fun n : ℕ => Real.exp (-((n : ℝ) - u) ^ 2 / t)) :=
    (hsumu.comp_injective Int.ofNat_injective).congr fun n => by simp
  have hnat_u1 : Summable (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) - u) ^ 2 / t)) :=
    (hnat_u.comp_injective Nat.succ_injective).congr fun _ => rfl
  have hnat_u2 : Summable (fun n : ℕ => Real.exp (-(((n + 2 : ℕ) : ℝ) - u) ^ 2 / t)) :=
    (hnat_u1.comp_injective Nat.succ_injective).congr fun _ => rfl
  have hneg_u : Summable (fun n : ℕ => Real.exp (-((Int.negSucc n : ℝ) - u) ^ 2 / t)) :=
    hsumu.comp_injective fun _ _ h => Int.negSucc.inj h
  have hsumu_split : ∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / t) =
      Real.exp (-(u ^ 2) / t) + (∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) - u) ^ 2 / t)) +
        ∑' k : ℕ, Real.exp (-((Int.negSucc k : ℝ) - u) ^ 2 / t) := by
    rw [tsum_int_eq_nat_add_negSucc hsumu]; simp only [Int.cast_natCast]
    rw [hnat_u.tsum_eq_zero_add, Nat.cast_zero, zero_sub, neg_sq]
  have hge_pos : ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) ≤
      ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) - u) ^ 2 / t) :=
    hsum_k.tsum_le_tsum (fun k =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by
        push_cast; nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) k])) ht.le)) hnat_u1
  have hge_neg : ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) ≤
      Real.exp (-(u ^ 2) / t) + ∑' k : ℕ, Real.exp (-((Int.negSucc k : ℝ) - u) ^ 2 / t) := by
    have hs1 : Summable (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) + u) ^ 2 / t)) :=
      hneg_u.congr fun k => by
        have hns : (Int.negSucc k : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hns]; congr 2; ring
    have hs0 : Summable (fun k : ℕ => Real.exp (-(((k : ℝ) + u) ^ 2) / t)) :=
      (summable_nat_add_iff 1).mp (hs1.congr fun k => by push_cast; rfl)
    have hshift : ∑' k : ℕ, Real.exp (-(((k : ℝ) + u) ^ 2) / t) =
        Real.exp (-(u ^ 2) / t) + ∑' k : ℕ, Real.exp (-((Int.negSucc k : ℝ) - u) ^ 2 / t) := by
      rw [hs0.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_add]
      congr 1; refine tsum_congr fun k => ?_
      have hns : (Int.negSucc k : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hns]; congr 2; push_cast; ring
    rw [← hshift]
    exact hsum_k.tsum_le_tsum (fun k =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by
        push_cast; nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) k])) ht.le)) hs0
  have hge0 : ((∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2) / t)) - 1) ≤ ∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / t) := by
    rw [hnz_eq, hsumu_split]; linarith [hge_pos, hge_neg]
  have htail1 : ∑' k : ℕ, Real.exp (-(((k + 2 : ℕ) : ℝ) - u) ^ 2 / t) ≤
      ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) :=
    hnat_u2.tsum_le_tsum (fun k =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by
        push_cast; nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) k])) ht.le)) hsum_k
  have htail2 : ∑' k : ℕ, Real.exp (-((Int.negSucc k : ℝ) - u) ^ 2 / t) ≤
      ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) :=
    hneg_u.tsum_le_tsum (fun k => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by
      have hns : (Int.negSucc k : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hns]; nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) k])) ht.le)) hsum_k
  have hupper : (∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / t)) ≤
      Real.exp (-(u ^ 2) / t) + Real.exp (-((1 - u) ^ 2) / t) + 2 * ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) := by
    rw [hsumu_split, hnat_u1.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one]
    linarith [htail1, htail2]
  have hsub_nn : 0 ≤ (∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2) / t)) - 1 := by
    rw [hnz_eq]; exact mul_nonneg zero_le_two (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hdiff_nn : 0 ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ - dirHeatKernel1D t u u := by
    rw [hsub_eq]; exact mul_nonneg hpos_sqrt.le (sub_nonneg.mpr hge0)
  refine ⟨sub_nonneg.mp hdiff_nn, ?_⟩
  rw [hsub_eq]; exact mul_le_mul_of_nonneg_left (by linarith [hupper, hsub_nn]) hpos_sqrt.le

/-! ### 2. Continuum Dirichlet Green Kernel and Half-Dirichlet Wick Shift -/

/-- Continuum Dirichlet Green kernel on `(0, 1)²` at rescaled mass `m`. -/
def dirGreenKernelUnit (m : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2

/-- Continuum Dirichlet Green kernel on any rotated/translated square `dirSquare θ a L`. -/
def dirGreenKernel (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x y : ℝ × ℝ) : ℝ :=
  if x ∈ dirSquare θ a L ∧ y ∈ dirSquare θ a L then
    dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L x) (dirSquareToUnit θ a L y)
  else 0

theorem dirGreenKernel_euclidAct (m θ₁ θ₂ : ℝ) (a₁ a₂ : ℝ × ℝ) (L : ℝ) (x y : ℝ × ℝ) :
    dirGreenKernel m (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L (euclidIsom θ₁ a₁ x) (euclidIsom θ₁ a₁ y) =
      dirGreenKernel m θ₂ a₂ L x y := by
  unfold dirGreenKernel
  have hmem : ∀ z, euclidIsom θ₁ a₁ z ∈ dirSquare (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L ↔ z ∈ dirSquare θ₂ a₂ L := fun z => by
    rw [← euclidIsom_image_dirSquare]
    exact ⟨fun ⟨w, hw, hwx⟩ => (euclidIsomHomeomorph θ₁ a₁).injective hwx ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  simp only [hmem, dirSquareToUnit_euclidIsom]

/-- Continuum Half-Dirichlet Wick shift `δC_{(0,1)²}(x) = C_{ℝ²}(x, x) - C_{(0,1)²}(x, x)` on `(0, 1)²`. -/
def dirWickShiftUnit (m : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) *
    ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t x.1 x.1 * dirHeatKernel1D t x.2 x.2)

/-- Continuum Half-Dirichlet Wick shift `δC_Ω(x) = C_{ℝ²}(x, x) - C_Ω(x, x)` on `dirSquare θ a L`. -/
def dirWickShift (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  if x ∈ dirSquare θ a L then dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x) else 0

theorem dirWickShift_euclidAct (m θ₁ θ₂ : ℝ) (a₁ a₂ : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ) :
    dirWickShift m (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L (euclidIsom θ₁ a₁ x) =
      dirWickShift m θ₂ a₂ L x := by
  unfold dirWickShift
  have hmem : euclidIsom θ₁ a₁ x ∈ dirSquare (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L ↔ x ∈ dirSquare θ₂ a₂ L := by
    rw [← euclidIsom_image_dirSquare]
    exact ⟨fun ⟨w, hw, hwx⟩ => (euclidIsomHomeomorph θ₁ a₁).injective hwx ▸ hw, fun hx => ⟨x, hx, rfl⟩⟩
  simp only [hmem, dirSquareToUnit_euclidIsom]

theorem dirWickShiftUnit_timeReflect (m : ℝ) (x : ℝ × ℝ) :
    dirWickShiftUnit m (timeReflect x) = dirWickShiftUnit m x := by
  unfold dirWickShiftUnit timeReflect; simp only [dirHeatKernel1D_diag_reflect]

private lemma exp_neg_le_rpow_neg {s : ℝ} (hs : 0 < s) : Real.exp (-s) ≤ s ^ (-(1 / 16 : ℝ)) := by
  rw [Real.exp_neg, Real.rpow_neg hs.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hs _) ?_
  rcases le_total s 1 with h1 | h1
  · exact (Real.rpow_le_one hs.le h1 (by norm_num)).trans (by linarith [Real.add_one_le_exp s])
  · exact (Real.rpow_le_self_of_one_le h1 (by norm_num)).trans (by linarith [Real.add_one_le_exp s])

private lemma dirWickShift_integrand_bounds {m : ℝ} {x : ℝ × ℝ} (hx : x ∈ unitOpenSquare) {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.exp (-(m ^ 2) * t) * ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t x.1 x.1 * dirHeatKernel1D t x.2 x.2) ∧
    Real.exp (-(m ^ 2) * t) * ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t x.1 x.1 * dirHeatKernel1D t x.2 x.2) ≤
      Real.exp (-(m ^ 2) * t) * ((4 * Real.pi)⁻¹ * t ^ (-(15 / 16 : ℝ)) *
        (x.1 ^ (-(1 / 8 : ℝ)) + (1 - x.1) ^ (-(1 / 8 : ℝ)) + x.2 ^ (-(1 / 8 : ℝ)) + (1 - x.2) ^ (-(1 / 8 : ℝ))) +
        (Real.pi)⁻¹ * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h1 := dirHeatKernel1D_diag_bounds ht hx.1
  have h2 := dirHeatKernel1D_diag_bounds ht hx.2
  have hn1 := dirHeatKernel1D_diag_nonneg ht x.1
  have hn2 := dirHeatKernel1D_diag_nonneg ht x.2
  have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hsqrt_nn : 0 ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hdiff_nn : 0 ≤ (4 * Real.pi * t)⁻¹ - dirHeatKernel1D t x.1 x.1 * dirHeatKernel1D t x.2 x.2 := by
    rw [← hsq]; nlinarith [mul_le_mul h1.1 h2.1 hn2 hsqrt_nn]
  refine ⟨mul_nonneg (Real.exp_pos _).le hdiff_nn, mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le⟩
  have hsplit : (4 * Real.pi * t)⁻¹ - dirHeatKernel1D t x.1 x.1 * dirHeatKernel1D t x.2 x.2 ≤
      (4 * Real.pi * t)⁻¹ * (Real.exp (-(x.1 ^ 2) / t) + Real.exp (-((1 - x.1) ^ 2) / t) +
        Real.exp (-(x.2 ^ 2) / t) + Real.exp (-((1 - x.2) ^ 2) / t) +
        4 * ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t)) := by
    have hid : (4 * Real.pi * t)⁻¹ - dirHeatKernel1D t x.1 x.1 * dirHeatKernel1D t x.2 x.2 =
        (Real.sqrt (4 * Real.pi * t))⁻¹ * ((Real.sqrt (4 * Real.pi * t))⁻¹ - dirHeatKernel1D t x.1 x.1) +
        dirHeatKernel1D t x.1 x.1 * ((Real.sqrt (4 * Real.pi * t))⁻¹ - dirHeatKernel1D t x.2 x.2) := by rw [← hsq]; ring
    rw [hid]
    have ha := mul_le_mul_of_nonneg_left h1.2 hsqrt_nn
    have hb := (mul_le_mul_of_nonneg_right h1.1 (sub_nonneg.mpr h2.1)).trans (mul_le_mul_of_nonneg_left h2.2 hsqrt_nn)
    rw [← mul_assoc, hsq] at ha hb; linarith
  have hbd_u : ∀ a : ℝ, 0 < a → (4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2) / t) ≤
      (4 * Real.pi)⁻¹ * t ^ (-(15 / 16 : ℝ)) * a ^ (-(1 / 8 : ℝ)) := fun a ha => by
    have hex := exp_neg_le_rpow_neg (show 0 < a ^ 2 / t by positivity)
    rw [show -(a ^ 2) / t = -(a ^ 2 / t) by ring]
    have hrw : (a ^ 2 / t) ^ (-(1 / 16 : ℝ)) = a ^ (-(1 / 8 : ℝ)) * t ^ (1 / 16 : ℝ) := by
      rw [Real.div_rpow (sq_nonneg a) ht.le, Real.rpow_neg ht.le, div_inv_eq_mul,
        show (a ^ 2) ^ (-(1 / 16 : ℝ)) = a ^ (-(1 / 8 : ℝ)) by
          rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; norm_num]
    have htpow : t⁻¹ * t ^ (1 / 16 : ℝ) = t ^ (-(15 / 16 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
    calc (4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 / t))
        ≤ (4 * Real.pi * t)⁻¹ * (a ^ 2 / t) ^ (-(1 / 16 : ℝ)) := mul_le_mul_of_nonneg_left hex (by positivity)
      _ = (4 * Real.pi)⁻¹ * (t⁻¹ * t ^ (1 / 16 : ℝ)) * a ^ (-(1 / 8 : ℝ)) := by rw [hrw, mul_inv]; ring
      _ = _ := by rw [htpow]
  have hterm_k : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) ≤ t * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun k => by
    have hs : 0 < (((k + 1 : ℕ) : ℝ) ^ 2) / t := by positivity
    rw [show -(((k + 1 : ℕ) : ℝ) ^ 2) / t = -((((k + 1 : ℕ) : ℝ) ^ 2) / t) by ring, Real.exp_neg]
    exact (inv_anti₀ hs (by linarith [Real.add_one_le_exp ((((k + 1 : ℕ) : ℝ) ^ 2) / t)])).trans_eq
      (by rw [inv_div, div_eq_mul_inv])
  have hsum_k : ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) ≤ t * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hs1 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    have hs0 : Summable (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t)) :=
      (hs1.mul_left t).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm_k
    rw [← tsum_mul_left]; exact hs0.tsum_le_tsum hterm_k (hs1.mul_left t)
  have htail : (4 * Real.pi * t)⁻¹ * (4 * ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t)) ≤
      (Real.pi)⁻¹ * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    calc (4 * Real.pi * t)⁻¹ * (4 * ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t))
        ≤ (4 * Real.pi * t)⁻¹ * (4 * (t * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_k (by norm_num)) (by positivity)
      _ = (Real.pi)⁻¹ * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [ht.ne', Real.pi_ne_zero]
  have hb1 := hbd_u x.1 hx.1.1; have hb2 := hbd_u (1 - x.1) (by linarith [hx.1.2])
  have hb3 := hbd_u x.2 hx.2.1; have hb4 := hbd_u (1 - x.2) (by linarith [hx.2.2])
  linarith

theorem dirWickShiftUnit_nonneg (m : ℝ) {x : ℝ × ℝ} (hx : x ∈ unitOpenSquare) :
    0 ≤ dirWickShiftUnit m x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => (dirWickShift_integrand_bounds hx ht).1

/-- Explicit `L²` integrability and measurability of `dirWickShiftUnit m` on `unitSquare`. -/
theorem dirWickShiftUnit_integrableOn_sq {m : ℝ} (hm : 0 < m) :
    Measurable (dirWickShiftUnit m) ∧
      IntegrableOn (dirWickShiftUnit m) unitSquare volume ∧
      IntegrableOn (fun x => (dirWickShiftUnit m x) ^ 2) unitSquare volume := by
  have hm_hk : ∀ f : ℝ × ℝ → ℝ, Measurable f →
      Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel1D (p.2 / 4) (f p.1)) := fun f hf => by
    unfold heatKernel1D
    exact (Real.continuous_sqrt.measurable.comp (by fun_prop)).inv.mul
      (Measurable.tsum fun n => Real.continuous_exp.measurable.comp
        ((((measurable_const.sub (hf.comp measurable_fst)).pow_const 2).neg).div (measurable_const.mul (measurable_snd.div_const 4))))
  have hm_dh : ∀ proj : ℝ × ℝ → ℝ, Measurable proj →
      Measurable (fun p : (ℝ × ℝ) × ℝ => dirHeatKernel1D p.2 (proj p.1) (proj p.1)) := fun proj hp => by
    have hrew : (fun p : (ℝ × ℝ) × ℝ => dirHeatKernel1D p.2 (proj p.1) (proj p.1)) =
        fun p => (1 / 2 : ℝ) * (heatKernel1D (p.2 / 4) 0 - heatKernel1D (p.2 / 4) (proj p.1)) :=
      funext fun p => by unfold dirHeatKernel1D; simp [show (proj p.1 + proj p.1) / 2 = proj p.1 by ring]
    rw [hrew]; exact measurable_const.mul ((hm_hk (fun _ => 0) measurable_const).sub (hm_hk proj hp))
  have hmeas_int : Measurable (fun p : (ℝ × ℝ) × ℝ => Real.exp (-(m ^ 2) * p.2) *
      ((4 * Real.pi * p.2)⁻¹ - dirHeatKernel1D p.2 p.1.1 p.1.1 * dirHeatKernel1D p.2 p.1.2 p.1.2)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      (((measurable_const.mul measurable_snd).inv).sub ((hm_dh Prod.fst measurable_fst).mul (hm_dh Prod.snd measurable_snd)))
  have hmeas : Measurable (dirWickShiftUnit m) := hmeas_int.stronglyMeasurable.integral_prod_right'.measurable
  have hint_t1 : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * t ^ (-(15 / 16 : ℝ))) (Set.Ioi 0) volume := by
    have h01 : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * t ^ (-(15 / 16 : ℝ))) (Set.Ioc 0 1) volume := by
      have hr : IntegrableOn (fun t : ℝ => t ^ (-(15 / 16 : ℝ))) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(15 / 16))).1
      exact hr.mono' ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
          exact mul_le_of_le_one_left (Real.rpow_pos_of_pos ht.1 _).le (Real.exp_le_one_iff.mpr (by nlinarith [ht.1, sq_nonneg m])))
    have h1inf : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * t ^ (-(15 / 16 : ℝ))) (Set.Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 1).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          (measurable_id.pow_const _)).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos (by linarith [ht.out]) _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos ht.out.le (by norm_num)))
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h => (le_or_gt t 1).imp (fun h1 => ⟨h, h1⟩) id, fun h => h.elim (fun h1 => h1.1) (fun h1 => by linarith)⟩]
    exact h01.union h1inf
  have hint_t2 : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 0
  let C1 : ℝ := (4 * Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * t ^ (-(15 / 16 : ℝ))
  let C2 : ℝ := (Real.pi)⁻¹ * (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t)
  have hpt_bd : ∀ x ∈ unitOpenSquare, dirWickShiftUnit m x ≤
      C1 * (x.1 ^ (-(1 / 8 : ℝ)) + (1 - x.1) ^ (-(1 / 8 : ℝ)) + x.2 ^ (-(1 / 8 : ℝ)) + (1 - x.2) ^ (-(1 / 8 : ℝ))) + C2 := fun x hx => by
    let B : ℝ := x.1 ^ (-(1 / 8 : ℝ)) + (1 - x.1) ^ (-(1 / 8 : ℝ)) + x.2 ^ (-(1 / 8 : ℝ)) + (1 - x.2) ^ (-(1 / 8 : ℝ))
    let S : ℝ := (Real.pi)⁻¹ * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * ((4 * Real.pi)⁻¹ * t ^ (-(15 / 16 : ℝ)) * B + S)) (Set.Ioi 0) volume :=
      ((hint_t1.const_mul ((4 * Real.pi)⁻¹ * B)).add (hint_t2.const_mul S)).congr (Eventually.of_forall fun t => by simp; ring)
    have hint_x : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t x.1 x.1 * dirHeatKernel1D t x.2 x.2)) (Set.Ioi 0) volume :=
      hdom.mono' (hmeas_int.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
          have hb := dirWickShift_integrand_bounds (m := m) hx ht
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    calc dirWickShiftUnit m x
        ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * ((4 * Real.pi)⁻¹ * t ^ (-(15 / 16 : ℝ)) * B + S) :=
          setIntegral_mono_on hint_x hdom measurableSet_Ioi fun t ht => (dirWickShift_integrand_bounds hx ht).2
      _ = C1 * B + C2 := by
          rw [show (fun t : ℝ => Real.exp (-(m ^ 2) * t) * ((4 * Real.pi)⁻¹ * t ^ (-(15 / 16 : ℝ)) * B + S)) =
              fun t => ((4 * Real.pi)⁻¹ * B) * (Real.exp (-(m ^ 2) * t) * t ^ (-(15 / 16 : ℝ))) + S * Real.exp (-(m ^ 2) * t) from funext fun _ => by ring,
            integral_add (hint_t1.const_mul _) (hint_t2.const_mul _), integral_const_mul, integral_const_mul]
          dsimp only [C1, C2, S]; ring
  have h1d_rpow : IntegrableOn (fun s : ℝ => s ^ (-(1 / 4 : ℝ))) (Set.Icc 0 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 4))).1
  have h1d_rev : IntegrableOn (fun s : ℝ => (1 - s) ^ (-(1 / 4 : ℝ))) (Set.Icc 0 1) volume := by
    have hmp : MeasurePreserving (fun s : ℝ => 1 - s) (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have h1 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      rwa [show (fun s : ℝ => 1 - s) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 by
        ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith] at h1
    exact (integrable_map_measure (by rw [hmp.map_eq]; exact h1d_rpow.1) hmp.measurable.aemeasurable).mp
      (by rw [hmp.map_eq]; exact h1d_rpow)
  have h2d_comp : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Icc 0 1) volume →
      IntegrableOn (fun x : ℝ × ℝ => f x.1) unitSquare volume ∧ IntegrableOn (fun x : ℝ × ℝ => f x.2) unitSquare volume := fun f hf => by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    simp only [IntegrableOn, unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ⟨(Integrable.mul_prod hf h1).congr (Eventually.of_forall fun _ => mul_one _),
      (Integrable.mul_prod h1 hf).congr (Eventually.of_forall fun _ => one_mul _)⟩
  have hae_open : ∀ᵐ x ∂(volume.restrict unitSquare), x ∈ unitOpenSquare := by
    have hnull : volume (unitSquare \ unitOpenSquare) = 0 := by
      have hsub : unitSquare \ unitOpenSquare ⊆
          ({(0 : ℝ)} ×ˢ Set.Icc 0 1) ∪ ({(1 : ℝ)} ×ˢ Set.Icc 0 1) ∪ (Set.Icc 0 1 ×ˢ {(0 : ℝ)}) ∪ (Set.Icc 0 1 ×ˢ {(1 : ℝ)}) := by
        intro x hx; simp only [Set.mem_sdiff, unitSquare, unitOpenSquare, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo] at hx
        simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc]
        by_cases h1 : x.1 = 0; · exact Or.inl (Or.inl (Or.inl ⟨h1, hx.1.2⟩))
        · by_cases h2 : x.1 = 1; · exact Or.inl (Or.inl (Or.inr ⟨h2, hx.1.2⟩))
          · by_cases h3 : x.2 = 0; · exact Or.inl (Or.inr ⟨hx.1.1, h3⟩)
            · by_cases h4 : x.2 = 1; · exact Or.inr ⟨hx.1.1, h4⟩
              · exfalso; exact hx.2 ⟨⟨lt_of_le_of_ne hx.1.1.1 (Ne.symm h1), lt_of_le_of_ne hx.1.1.2 h2⟩,
                  ⟨lt_of_le_of_ne hx.1.2.1 (Ne.symm h3), lt_of_le_of_ne hx.1.2.2 h4⟩⟩
      refine measure_mono_null hsub ?_
      have hz1 : ∀ c : ℝ, volume ({c} ×ˢ Set.Icc (0 : ℝ) 1) = 0 := fun c => by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hz2 : ∀ c : ℝ, volume (Set.Icc (0 : ℝ) 1 ×ˢ {c}) = 0 := fun c => by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact measure_union_null (measure_union_null (measure_union_null (hz1 0) (hz1 1)) (hz2 0)) (hz2 1)
    rw [ae_restrict_iff' measurableSet_unitSquare, ae_iff]
    exact measure_mono_null (fun x hx => by simp at hx ⊢; exact hx) hnull
  have hsq_dom : IntegrableOn (fun x : ℝ × ℝ => 5 * C1 ^ 2 *
      (x.1 ^ (-(1 / 4 : ℝ)) + (1 - x.1) ^ (-(1 / 4 : ℝ)) + x.2 ^ (-(1 / 4 : ℝ)) + (1 - x.2) ^ (-(1 / 4 : ℝ))) + 5 * C2 ^ 2)
      unitSquare volume :=
    ((((((h2d_comp _ h1d_rpow).1.add (h2d_comp _ h1d_rev).1).add (h2d_comp _ h1d_rpow).2).add (h2d_comp _ h1d_rev).2).const_mul (5 * C1 ^ 2)).add
      (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)))
  have hsq_int : IntegrableOn (fun x => (dirWickShiftUnit m x) ^ 2) unitSquare volume := by
    refine hsq_dom.mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_open] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn := dirWickShiftUnit_nonneg m hx
    have hbd := hpt_bd x hx
    have hcs : ∀ a b c d e : ℝ, (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := fun a b c d e => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]
    have hrp2 : ∀ s : ℝ, 0 < s → (s ^ (-(1 / 8 : ℝ))) ^ 2 = s ^ (-(1 / 4 : ℝ)) := fun s hs => by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le]; norm_num
    have hle := pow_le_pow_left₀ hnn hbd 2
    have h5 := hcs (C1 * x.1 ^ (-(1 / 8 : ℝ))) (C1 * (1 - x.1) ^ (-(1 / 8 : ℝ)))
      (C1 * x.2 ^ (-(1 / 8 : ℝ))) (C1 * (1 - x.2) ^ (-(1 / 8 : ℝ))) C2
    rw [show C1 * (x.1 ^ (-(1 / 8 : ℝ)) + (1 - x.1) ^ (-(1 / 8 : ℝ)) + x.2 ^ (-(1 / 8 : ℝ)) + (1 - x.2) ^ (-(1 / 8 : ℝ))) + C2 =
      C1 * x.1 ^ (-(1 / 8 : ℝ)) + C1 * (1 - x.1) ^ (-(1 / 8 : ℝ)) + C1 * x.2 ^ (-(1 / 8 : ℝ)) + C1 * (1 - x.2) ^ (-(1 / 8 : ℝ)) + C2 by ring] at hle
    have hsimp : 5 * ((C1 * x.1 ^ (-(1 / 8 : ℝ))) ^ 2 + (C1 * (1 - x.1) ^ (-(1 / 8 : ℝ))) ^ 2 +
        (C1 * x.2 ^ (-(1 / 8 : ℝ))) ^ 2 + (C1 * (1 - x.2) ^ (-(1 / 8 : ℝ))) ^ 2 + C2 ^ 2) =
        5 * C1 ^ 2 * (x.1 ^ (-(1 / 4 : ℝ)) + (1 - x.1) ^ (-(1 / 4 : ℝ)) + x.2 ^ (-(1 / 4 : ℝ)) + (1 - x.2) ^ (-(1 / 4 : ℝ))) + 5 * C2 ^ 2 := by
      have ha1 : (C1 * x.1 ^ (-(1 / 8 : ℝ))) ^ 2 = C1 ^ 2 * x.1 ^ (-(1 / 4 : ℝ)) := by rw [mul_pow, hrp2 x.1 hx.1.1]
      have ha2 : (C1 * (1 - x.1) ^ (-(1 / 8 : ℝ))) ^ 2 = C1 ^ 2 * (1 - x.1) ^ (-(1 / 4 : ℝ)) := by rw [mul_pow, hrp2 (1 - x.1) (by linarith [hx.1.2])]
      have ha3 : (C1 * x.2 ^ (-(1 / 8 : ℝ))) ^ 2 = C1 ^ 2 * x.2 ^ (-(1 / 4 : ℝ)) := by rw [mul_pow, hrp2 x.2 hx.2.1]
      have ha4 : (C1 * (1 - x.2) ^ (-(1 / 8 : ℝ))) ^ 2 = C1 ^ 2 * (1 - x.2) ^ (-(1 / 4 : ℝ)) := by rw [mul_pow, hrp2 (1 - x.2) (by linarith [hx.2.2])]
      rw [ha1, ha2, ha3, ha4]; ring
    linarith
  have h1_int : IntegrableOn (dirWickShiftUnit m) unitSquare volume := by
    refine (hsq_int.add (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|dirWickShiftUnit m x| - 1), sq_abs (dirWickShiftUnit m x)])
  exact ⟨hmeas, h1_int, hsq_int⟩

end

end SymmetryPhysics.QFT2D.Phi42D
