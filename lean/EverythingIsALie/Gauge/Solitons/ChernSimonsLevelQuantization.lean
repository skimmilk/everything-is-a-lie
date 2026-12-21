/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.Solitons.ChernSimonsGaugeVariation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 3D `SU(2)` Chern–Simons Level Quantization (`k ∈ ℤ`) and Exact Winding `W[g_n] = n`

First-principles analytic proof of 3D `SU(2)` Chern–Simons level quantization on Euclidean
three-space `Fin 3 → ℝ`:

1. 3D spherical / radial Lebesgue integration on `Fin 3 → ℝ`:
   `∫ x : Fin 3 → ℝ, f (eucNorm x) = 4 π ∫_{r > 0} r² f(r) dr`, with integrability equivalence.
2. Globally smooth degree-`n` `SU(2)` hedgehog maps `hedgehogMap (n : ℤ) : (Fin 3 → ℝ) → Mat2C`,
   defined globally as integer powers `g_1(x)^n` of the rational stereographic map `hedgehogUnit`,
   together with the De Moivre trigonometric representation on `x ≠ 0`.
3. Exact Fréchet partial derivatives and exact pointwise Maurer–Cartan winding density
   `wzDensity (hedgehogMap n) x = (1 / (2 π²)) (sin²(2 n arctan r) / r²) (2 n / (1 + r²))`
   for `x ≠ 0` (and `(4 / π²) / (1 + r²)³` everywhere for `n = 1`).
4. Exact 3D Lebesgue integrability and exact winding number `W[g_n] = ∫ wzDensity (g_n) = n`
   for every integer `n : ℤ`.
5. Exact bridge from the Chern–Simons 3-form gauge variation to `csActionShift k g = 2 π k W[g]`
   and exact level quantization `(∀ n : ℤ, exp(i * csActionShift k (g_n)) = 1) ↔ ∃ m : ℤ, k = m`,
   plus concrete sanity checks and half-integer anomaly.
-/

noncomputable section

namespace EverythingIsALie.Gauge.ChernSimonsLevelQuantization

open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology
open Matrix MeasureTheory Real Set Filter
open EverythingIsALie.Gauge.ChernSimonsWindingBase
open EverythingIsALie.Gauge.ChernSimonsGaugeVariation

/-! ## Section 1: 3D Radial Integration on `Fin 3 → ℝ` -/

lemma eucNorm_eq_norm_toLp (x : Fin 3 → ℝ) : eucNorm x = ‖WithLp.toLp 2 x‖ := by
  simp only [eucNorm, r2, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

lemma volume_unitBall_euclideanSpace_fin3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      (4 / 3 : ℝ) * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball (Fin 3) 0 1]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hG : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * √Real.pi := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hsq : √Real.pi ^ 3 = Real.pi * √Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  have hval : √Real.pi ^ 3 / Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [show (((3 : ℕ) : ℝ) / 2 + 1) = (5 / 2 : ℝ) by norm_num, hG, hsq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hval, ENNReal.toReal_ofReal (by positivity)]

/-- Integrability of a radial function on `Fin 3 → ℝ` is equivalent to integrability of
`r ↦ r² f(r)` on `(0, ∞)`. -/
theorem integrable_radial_fin3 (f : ℝ → ℝ) :
    Integrable (fun x : Fin 3 → ℝ => f (eucNorm x)) ↔
      IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioi 0) := by
  have heq : (fun x : Fin 3 → ℝ => f (eucNorm x)) =
      (fun y : EuclideanSpace ℝ (Fin 3) => f ‖y‖) ∘ (WithLp.toLp 2) := by
    funext x; simp [eucNorm_eq_norm_toLp]
  rw [heq, (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))]
  simp

/-- Exact 3D spherical-coordinate radial integral on `Fin 3 → ℝ`:
`∫_{ℝ³} f(‖x‖₂) dx = 4 π ∫_{0}^{∞} r² f(r) dr`. -/
theorem integral_radial_fin3 (f : ℝ → ℝ) :
    ∫ x : Fin 3 → ℝ, f (eucNorm x) = (4 * Real.pi) * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have hcomp : ∫ x : Fin 3 → ℝ, f (eucNorm x) = ∫ y : EuclideanSpace ℝ (Fin 3), f ‖y‖ := by
    simpa [eucNorm_eq_norm_toLp] using (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun y : EuclideanSpace ℝ (Fin 3) => f ‖y‖)
  rw [hcomp, integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))]
  simp only [finrank_euclideanSpace_fin, volume_unitBall_euclideanSpace_fin3, nsmul_eq_mul,
    smul_eq_mul]
  norm_num; ring

/-! ## Section 2: Globally Smooth Degree-`n` `SU(2)` Hedgehog Maps `g_n` -/

/-- Rational stereographic degree-1 `SU(2)` map `g_1(x)`:
`((1 - r²)/(1 + r²)) I + (2 / (1 + r²)) i (x · σ)`, globally smooth with no singularity at `0`. -/
def hedgehogUnit (x : Fin 3 → ℝ) : Mat2C :=
  su2OfQuat ![(1 - r2 x) / (1 + r2 x), 2 * x 0 / (1 + r2 x),
              2 * x 1 / (1 + r2 x), 2 * x 2 / (1 + r2 x)]

lemma one_add_r2_pos (x : Fin 3 → ℝ) : 0 < 1 + r2 x := by linarith [r2_nonneg x]

lemma isSU2_hedgehogUnit (x : Fin 3 → ℝ) : IsSU2 (hedgehogUnit x) := by
  apply isSU2_su2OfQuat
  have hD : 1 + r2 x ≠ 0 := (one_add_r2_pos x).ne'
  simp only [quatNormSq, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hr2 : r2 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp [r2, Fin.sum_univ_three]
  rw [hr2] at hD ⊢; field_simp [hD]; ring

/-- Integer matrix power on unitary matrices using `U ^ m` for `n ≥ 0` and `(Uᴴ) ^ (m + 1)` for `n < 0`. -/
def matZPow (U : Mat2C) : ℤ → Mat2C
  | Int.ofNat m => U ^ m
  | Int.negSucc m => (Uᴴ) ^ (m + 1)

/-- Globally smooth degree-`n` `SU(2)` hedgehog map `g_n(x) = g_1(x)^n` on `Fin 3 → ℝ`. -/
def hedgehogMap (n : ℤ) (x : Fin 3 → ℝ) : Mat2C :=
  matZPow (hedgehogUnit x) n

lemma isSU2_pow {U : Mat2C} (hU : IsSU2 U) : ∀ m : ℕ, IsSU2 (U ^ m)
  | 0 => by simpa using isSU2_one
  | m + 1 => by rw [pow_succ]; exact isSU2_mul (isSU2_pow hU m) hU

theorem isSU2_hedgehogMap (n : ℤ) (x : Fin 3 → ℝ) : IsSU2 (hedgehogMap n x) := by
  cases n with
  | ofNat m => exact isSU2_pow (isSU2_hedgehogUnit x) m
  | negSucc m => exact isSU2_pow (isSU2_conjTranspose (isSU2_hedgehogUnit x)) (m + 1)

lemma hedgehogMap_unitary (n : ℤ) (x : Fin 3 → ℝ) : (hedgehogMap n x)ᴴ * hedgehogMap n x = 1 :=
  (isSU2_hedgehogMap n x).1

lemma hedgehogMap_zero (x : Fin 3 → ℝ) : hedgehogMap 0 x = 1 := rfl

lemma hedgehogMap_one (x : Fin 3 → ℝ) : hedgehogMap 1 x = hedgehogUnit x := by
  simp [hedgehogMap, matZPow]

lemma contDiff_su2OfQuat_fun {q : Fin 4 → (Fin 3 → ℝ) → ℝ}
    (hq : ∀ μ : Fin 4, ContDiff ℝ 2 (q μ)) :
    ContDiff ℝ 2 (fun x => su2OfQuat (fun μ => q μ x)) := by
  have heq : (fun x => su2OfQuat (fun μ => q μ x)) =
      fun x => (q 0 x) • (1 : Mat2C) + (q 1 x) • (Complex.I • pauli1) +
        (q 2 x) • (Complex.I • pauli2) + (q 3 x) • (Complex.I • pauli3) := by
    funext x; ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [su2OfQuat, pauli1, pauli2, pauli3, Complex.real_smul]
  rw [heq]
  exact ((((hq 0).smul contDiff_const).add ((hq 1).smul contDiff_const)).add
    ((hq 2).smul contDiff_const)).add ((hq 3).smul contDiff_const)

lemma contDiff_r2 : ContDiff ℝ 2 r2 :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

lemma contDiff_hedgehogUnit : ContDiff ℝ 2 hedgehogUnit := by
  have hden : ContDiff ℝ 2 (fun x : Fin 3 → ℝ => 1 + r2 x) := contDiff_const.add contDiff_r2
  have hne : ∀ x : Fin 3 → ℝ, 1 + r2 x ≠ 0 := fun x => (one_add_r2_pos x).ne'
  refine contDiff_su2OfQuat_fun fun μ => ?_
  fin_cases μ
  · exact (contDiff_const.sub contDiff_r2).div hden hne
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).div hden hne
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).div hden hne
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 2)).div hden hne

private lemma contDiff_mat_pow {f : (Fin 3 → ℝ) → Mat2C} (hf : ContDiff ℝ 2 f) :
    ∀ m : ℕ, ContDiff ℝ 2 (fun x => f x ^ m)
  | 0 => by simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : Fin 3 → ℝ => (1 : Mat2C)))
  | m + 1 => by
      have hmul : (fun x => f x ^ (m + 1)) =
          (fun p : Mat2C × Mat2C => matMulBL p.1 p.2) ∘ fun x => (f x ^ m, f x) := by
        funext x; simp [pow_succ, matMulBL_apply]
      rw [hmul]
      exact (matMulBL.isBoundedBilinearMap.contDiff.of_le le_top).comp
        ((contDiff_mat_pow hf m).prodMk hf)

/-- Every degree-`n` hedgehog map `hedgehogMap n` is globally `C²` on all of `ℝ³`. -/
theorem contDiff_hedgehogMap (n : ℤ) : ContDiff ℝ 2 (hedgehogMap n) := by
  cases n with
  | ofNat m => exact contDiff_mat_pow contDiff_hedgehogUnit m
  | negSucc m => exact contDiff_mat_pow (matAdjCLM.contDiff.comp contDiff_hedgehogUnit) (m + 1)

private lemma su2_deMoivre {u : Mat2C} (hu : u * u = -(1 : Mat2C)) (α : ℝ) :
    ∀ m : ℕ, (Real.cos α • (1 : Mat2C) + Real.sin α • u) ^ m =
      Real.cos (m * α) • (1 : Mat2C) + Real.sin (m * α) • u
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, su2_deMoivre hu α m]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hu, smul_neg, smul_add, smul_smul]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add, Real.sin_add,
        sub_smul, add_smul]
      module

private lemma sin_two_arctan_div {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    Real.sin (2 * Real.arctan (eucNorm x)) / eucNorm x = 2 / (1 + r2 x) := by
  have hr : 0 < eucNorm x := eucNorm_pos_of_ne_zero hx
  have hD : 0 < 1 + r2 x := one_add_r2_pos x
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : √(1 + (eucNorm x) ^ 2) * √(1 + (eucNorm x) ^ 2) = 1 + r2 x := by
    rw [Real.mul_self_sqrt (by positivity), eucNorm_sq]
  have hsqrt_ne : √(1 + (eucNorm x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hr.ne', hsqrt_ne, hD.ne']; nlinarith [hsq]

private lemma hedgehogUnit_eq_trig {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    hedgehogUnit x =
      Real.cos (2 * Real.arctan (eucNorm x)) • (1 : Mat2C) +
        (Real.sin (2 * Real.arctan (eucNorm x)) / eucNorm x) • su2Lie x := by
  have hD : 0 < 1 + r2 x := one_add_r2_pos x
  have hcos : Real.cos (2 * Real.arctan (eucNorm x)) = (1 - r2 x) / (1 + r2 x) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (eucNorm x) ^ 2), eucNorm_sq]
    field_simp [hD.ne']; ring
  rw [hcos, sin_two_arctan_div hx]
  ext a b; rw [hedgehogUnit, su2OfQuat_apply, su2Lie_apply]
  fin_cases a <;> fin_cases b <;> (simp [Complex.real_smul]; ring)

/-- Exact trigonometric representation of `hedgehogMap n` on `ℝ³ \ {0}` for every `n : ℤ`. -/
theorem hedgehogMap_eq_trig (n : ℤ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    hedgehogMap n x =
      Real.cos (2 * (n : ℝ) * Real.arctan (eucNorm x)) • (1 : Mat2C) +
        (Real.sin (2 * (n : ℝ) * Real.arctan (eucNorm x)) / eucNorm x) • su2Lie x := by
  have hr : 0 < eucNorm x := eucNorm_pos_of_ne_zero hx
  let u : Mat2C := (1 / eucNorm x) • su2Lie x
  have hu2 : u * u = -(1 : Mat2C) := by
    simp only [u, Matrix.smul_mul, Matrix.mul_smul, smul_smul, su2Lie_mul_self, smul_neg]
    have hr2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = (eucNorm x) ^ 2 := by
      rw [eucNorm_sq]; simp [r2, Fin.sum_univ_three]
    rw [hr2]; ext a b
    fin_cases a <;> fin_cases b <;> simp [Complex.real_smul] <;> field_simp [hr.ne']
  have h1 : hedgehogUnit x =
      Real.cos (2 * Real.arctan (eucNorm x)) • (1 : Mat2C) +
        Real.sin (2 * Real.arctan (eucNorm x)) • u := by
    rw [hedgehogUnit_eq_trig hx]; simp [u, smul_smul, div_eq_mul_inv]
  have hu_adj : uᴴ = -u := by simp [u, su2Lie_conjTranspose]
  cases n with
  | ofNat m =>
      have harg : (m : ℝ) * (2 * Real.arctan (eucNorm x)) =
          2 * (Int.ofNat m : ℝ) * Real.arctan (eucNorm x) := by
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
      rw [hedgehogMap, matZPow, h1, su2_deMoivre hu2, harg]
      simp [u, smul_smul, div_eq_mul_inv]
  | negSucc m =>
      have h1adj : (hedgehogUnit x)ᴴ =
          Real.cos (-(2 * Real.arctan (eucNorm x))) • (1 : Mat2C) +
            Real.sin (-(2 * Real.arctan (eucNorm x))) • u := by
        rw [h1, Matrix.conjTranspose_add, Real.cos_neg, Real.sin_neg, neg_smul]
        have hs2 : (Real.sin (2 * Real.arctan (eucNorm x)) • u)ᴴ =
            -(Real.sin (2 * Real.arctan (eucNorm x)) • u) := by
          have := matAdjCLM.map_smul (Real.sin (2 * Real.arctan (eucNorm x))) u
          change (Real.sin (2 * Real.arctan (eucNorm x)) • u)ᴴ =
            Real.sin (2 * Real.arctan (eucNorm x)) • uᴴ at this
          rw [this, hu_adj, smul_neg]
        simp [hs2]
      have harg : ((m + 1 : ℕ) : ℝ) * (-(2 * Real.arctan (eucNorm x))) =
          2 * (Int.negSucc m : ℝ) * Real.arctan (eucNorm x) := by push_cast; ring
      rw [hedgehogMap, matZPow, h1adj, su2_deMoivre hu2, harg]
      simp [u, smul_smul, div_eq_mul_inv]

/-! ## Section 3: Exact Pointwise Maurer–Cartan Winding Density of `g_n` -/

/-- Radial profile of the winding density of `hedgehogMap n` for `r > 0`:
`(1 / (2 π²)) (sin²(2 n arctan r) / r²) (2 n / (1 + r²))`. -/
def radialDensity (n : ℤ) (r : ℝ) : ℝ :=
  (1 / (2 * Real.pi ^ 2)) * (Real.sin (2 * (n : ℝ) * Real.arctan r)) ^ 2 / r ^ 2 *
    (2 * (n : ℝ) / (1 + r ^ 2))

/-- Exact pointwise Maurer–Cartan winding density of `hedgehogMap n` on `ℝ³ \ {0}`. -/
theorem wzDensity_hedgehogMap (n : ℤ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    wzDensity (hedgehogMap n) x = radialDensity n (eucNorm x) := by
  have hr : 0 < eucNorm x := eucNorm_pos_of_ne_zero hx
  have hrne : eucNorm x ≠ 0 := hr.ne'
  let r := eucNorm x
  let α := 2 * (n : ℝ) * Real.arctan r
  let c := Real.cos α
  let s := Real.sin α
  let fp := 2 * (n : ℝ) / (1 + r ^ 2)
  have hEv : hedgehogMap n =ᶠ[𝓝 x] fun y =>
      Real.cos (2 * (n : ℝ) * Real.arctan (eucNorm y)) • (1 : Mat2C) +
        (Real.sin (2 * (n : ℝ) * Real.arctan (eucNorm y)) / eucNorm y) • su2Lie y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact hedgehogMap_eq_trig n hy
  have hθ1 : HasDerivAt (fun t : ℝ => 2 * (n : ℝ) * Real.arctan t) fp r :=
    ((Real.hasDerivAt_arctan r).const_mul (2 * (n : ℝ))).congr_deriv (by simp [fp]; ring)
  have ha1 : HasDerivAt (fun t : ℝ => Real.cos (2 * (n : ℝ) * Real.arctan t)) (-s * fp) r := by
    change HasDerivAt (Real.cos ∘ fun t : ℝ => 2 * (n : ℝ) * Real.arctan t) _ r
    exact ((Real.hasDerivAt_cos α).comp r hθ1).congr_deriv (by simp [s, α])
  have hb1 : HasDerivAt (fun t : ℝ => Real.sin (2 * (n : ℝ) * Real.arctan t) / t)
      (c * fp / r - s / r ^ 2) r := by
    have hsin1 : HasDerivAt (fun t : ℝ => Real.sin (2 * (n : ℝ) * Real.arctan t)) (c * fp) r := by
      change HasDerivAt (Real.sin ∘ fun t : ℝ => 2 * (n : ℝ) * Real.arctan t) _ r
      exact ((Real.hasDerivAt_sin α).comp r hθ1).congr_deriv (by simp [c, α])
    exact (hsin1.div (hasDerivAt_id r) hrne).congr_deriv
      (by dsimp only [id, s, α]; field_simp [hrne])
  have ha := ha1.comp_hasFDerivAt x (hasFDerivAt_eucNorm hx)
  have hb := hb1.comp_hasFDerivAt x (hasFDerivAt_eucNorm hx)
  have hdg : ∀ k : Fin 3,
      partialDeriv (hedgehogMap n) k x =
        (-s * fp * (x k / r)) • (1 : Mat2C) +
          ((c * fp / r - s / r ^ 2) * (x k / r)) • su2Lie x +
          (s / r) • su2Lie (Pi.single k 1) := by
    intro k
    have hfd := ((ha.smul (hasFDerivAt_const (1 : Mat2C) x)).add
      (hb.smul su2LieCLM.hasFDerivAt)).congr_of_eventuallyEq hEv
    rw [partialDeriv_of_hasFDerivAt hfd k]
    have hpe : ((1 / (2 * r)) • ∑ l : Fin 3, (2 * x l) • proj3 l) (Pi.single k 1) = x k / r := by
      rw [← (hasFDerivAt_eucNorm hx).fderiv]; exact partialDeriv_eucNorm hx k
    change (c • (0 : Mat2C) + (-s * fp * ((1 / (2 * r)) • ∑ l : Fin 3, (2 * x l) • proj3 l)
        (Pi.single k 1)) • (1 : Mat2C)) +
      ((s / r) • su2Lie (Pi.single k 1) +
        ((c * fp / r - s / r ^ 2) * ((1 / (2 * r)) • ∑ l : Fin 3, (2 * x l) • proj3 l)
          (Pi.single k 1)) • su2Lie x) = _
    rw [hpe, smul_zero, zero_add]; abel
  let p := (fp - c * s / r) / r ^ 2
  let q := c * s / r
  let t := s ^ 2 / r ^ 2
  let v : Fin 3 → Fin 3 → ℝ := fun k a =>
    p * x k * x a + q * (if k = a then 1 else 0) + t * cross3 x (Pi.single k 1) a
  have hr2x : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
    rw [show r = eucNorm x from rfl, eucNorm_sq]; simp [r2, Fin.sum_univ_three]
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hmc : ∀ k : Fin 3, mcForm (hedgehogMap n) k x = su2Lie (v k) := by
    intro k
    have hgx : (hedgehogMap n x)ᴴ = c • (1 : Mat2C) - (s / r) • su2Lie x := by
      rw [hedgehogMap_eq_trig n hx, Matrix.conjTranspose_add]
      simp [su2Lie_conjTranspose, sub_eq_add_neg, c, s, r, α]
    rw [mcForm, hgx, hdg k]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, su2Lie_mul_self, su2Lie_mul_su2Lie, smul_neg, smul_sub,
      smul_smul]
    have hdot : x 0 * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) 0 +
        x 1 * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) 1 +
        x 2 * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) 2 = x k := by fin_cases k <;> simp
    rw [hdot, hr2x]
    have hcoeff1 : c * (-s * fp * (x k / r)) +
        (s / r) * ((c * fp / r - s / r ^ 2) * (x k / r) * r ^ 2) +
        (s / r) * ((s / r) * x k) = 0 := by field_simp [hrne]; ring
    have hcoeffX : c * ((c * fp / r - s / r ^ 2) * (x k / r)) +
        (s / r) * (s * fp * (x k / r)) = p * x k := by
      simp only [p]
      calc c * ((c * fp / r - s / r ^ 2) * (x k / r)) + (s / r) * (s * fp * (x k / r))
          = ((c ^ 2 + s ^ 2) * (fp * r) - c * s) * x k / r ^ 3 := by field_simp [hrne]; ring
        _ = (fp * r - c * s) * x k / r ^ 3 := by rw [hcs, one_mul]
        _ = ((fp * r - c * s) / r) / r ^ 2 * x k := by
              rw [div_div, show r * r ^ 2 = r ^ 3 by ring]; ring
        _ = (fp - c * s / r) / r ^ 2 * x k := by
              rw [sub_div, mul_div_cancel_right₀ _ hrne]
    have hlin : su2Lie (v k) = (p * x k) • su2Lie x + q • su2Lie (Pi.single k 1) +
        t • su2Lie (cross3 x (Pi.single k 1)) := by
      have hv : v k = (p * x k) • x + q • (Pi.single k 1) + t • cross3 x (Pi.single k 1) := by
        funext a; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm]
      change su2LieCLM (v k) = _
      rw [hv, map_add, map_add, map_smul, map_smul, map_smul]; rfl
    have hcast : ((r ^ 2 : ℝ) : ℂ) • (1 : Mat2C) = (r ^ 2) • (1 : Mat2C) := by
      ext a b; simp [Complex.real_smul]
    rw [hcast, hlin, ← zero_add ((p * x k) • su2Lie x + _), ← zero_smul ℝ (1 : Mat2C),
      ← hcoeff1, ← hcoeffX]
    simp only [q, t, smul_smul]; module
  have htr : wzTraceSum (hedgehogMap n) x = ((12 * det3 (v 0) (v 1) (v 2) : ℝ) : ℂ) := by
    unfold wzTraceSum; simp_rw [hmc]; exact sum_eps3_trace_su2Lie_triple v
  have hdet : det3 (v 0) (v 1) (v 2) = fp * s ^ 2 / r ^ 2 := by
    rw [det3_hedgehog_poly x p q t, hr2x]
    have h1 : q + p * r ^ 2 = fp := by
      simp only [p, q]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hrne)]; ring
    have h2 : q ^ 2 + t ^ 2 * r ^ 2 = s ^ 2 / r ^ 2 := by
      simp only [q, t]
      calc (c * s / r) ^ 2 + (s ^ 2 / r ^ 2) ^ 2 * r ^ 2
          = (s ^ 2 / r ^ 2) * (c ^ 2 + s ^ 2) := by field_simp [hrne]
        _ = s ^ 2 / r ^ 2 := by rw [hcs, mul_one]
    rw [h1, h2]; ring
  rw [wzDensity, htr, Complex.ofReal_re, hdet, radialDensity]
  simp only [r, s, fp, α]
  field_simp [Real.pi_ne_zero, hrne, (by positivity : (0 : ℝ) < 1 + (eucNorm x) ^ 2).ne']
  ring

/-- Special closed form for the degree-1 map `hedgehogUnit` everywhere on `ℝ³` (including `0`):
`wzDensity hedgehogUnit x = (4 / π²) / (1 + r²(x))³`. -/
theorem wzDensity_hedgehogUnit (x : Fin 3 → ℝ) :
    wzDensity hedgehogUnit x = (4 / Real.pi ^ 2) / (1 + r2 x) ^ 3 := by
  have hne : ∀ y : Fin 3 → ℝ, y ≠ 0 →
      wzDensity hedgehogUnit y = (4 / Real.pi ^ 2) / (1 + r2 y) ^ 3 := by
    intro y hy
    have h1 := wzDensity_hedgehogMap 1 hy
    rw [show hedgehogMap 1 = hedgehogUnit from funext hedgehogMap_one] at h1
    rw [h1, radialDensity, Int.cast_one, mul_one, mul_div_assoc, ← div_pow,
      sin_two_arctan_div hy, div_pow, eucNorm_sq]
    field_simp [Real.pi_ne_zero, (one_add_r2_pos y).ne']; ring
  by_cases hx : x = 0
  · subst hx
    have hmc_cont : ∀ k : Fin 3, Continuous (mcForm hedgehogUnit k) := fun k => by
      have hfd : Continuous (fderiv ℝ hedgehogUnit) :=
        (contDiff_hedgehogUnit.fderiv_right (m := 1) (by norm_num)).continuous
      have hpk : Continuous (partialDeriv hedgehogUnit k) :=
        (ContinuousLinearMap.apply ℝ Mat2C (Pi.single k 1)).continuous.comp hfd
      exact (matMulBL.isBoundedBilinearMap.continuous).comp
        ((matAdjCLM.continuous.comp contDiff_hedgehogUnit.continuous).prodMk hpk)
    have htr_cont : Continuous (wzTraceSum hedgehogUnit) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => continuous_const.mul
          (matTraceCLM.continuous.comp ((matMulBL.isBoundedBilinearMap.continuous).comp
            (((matMulBL.isBoundedBilinearMap.continuous).comp
              ((hmc_cont i).prodMk (hmc_cont j))).prodMk (hmc_cont k))))
    have hf_cont : Continuous (wzDensity hedgehogUnit) :=
      continuous_const.mul (Complex.continuous_re.comp htr_cont)
    have hg_cont : Continuous (fun y : Fin 3 → ℝ => (4 / Real.pi ^ 2) / (1 + r2 y) ^ 3) :=
      continuous_const.div ((continuous_const.add contDiff_r2.continuous).pow 3)
        (fun y => pow_ne_zero 3 (one_add_r2_pos y).ne')
    let γ : ℝ → Fin 3 → ℝ := fun t _ => t
    have hγ : Tendsto γ (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Fin 3 → ℝ)) := by
      have hc : Continuous γ := continuous_pi fun _ => continuous_id
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hEq : (fun t => wzDensity hedgehogUnit (γ t)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t => (4 / Real.pi ^ 2) / (1 + r2 (γ t)) ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      exact hne (γ t) (fun h => ht (congrFun h 0))
    exact tendsto_nhds_unique ((hf_cont.tendsto 0).comp hγ)
      (((hg_cont.tendsto 0).comp hγ).congr' hEq.symm)
  · exact hne x hx

/-! ## Section 4: Exact 3D Lebesgue Integrability and Winding Number `W[g_n] = n` -/

/-- Total 3D Maurer–Cartan winding number `W[g] = ∫_{ℝ³} wzDensity g x dx`. -/
def windingNumber (g : (Fin 3 → ℝ) → Mat2C) : ℝ :=
  ∫ x : Fin 3 → ℝ, wzDensity g x

private lemma wzDensity_hedgehogMap_ae (n : ℤ) :
    wzDensity (hedgehogMap n) =ᵐ[volume] fun x : Fin 3 → ℝ => radialDensity n (eucNorm x) := by
  have hae : ∀ᵐ x : Fin 3 → ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with x hx; exact wzDensity_hedgehogMap n hx

private lemma r2_mul_radialDensity_eq (n : ℤ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * radialDensity n r =
      ((n : ℝ) / Real.pi ^ 2) * (Real.sin (2 * (n : ℝ) * Real.arctan r)) ^ 2 * (1 + r ^ 2)⁻¹ := by
  unfold radialDensity
  field_simp [Real.pi_ne_zero, hr, (by positivity : (0 : ℝ) < 1 + r ^ 2).ne']

private lemma integrableOn_r2_radialDensity (n : ℤ) :
    IntegrableOn (fun r : ℝ => r ^ 2 * radialDensity n r) (Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ => (|(n : ℝ)| / Real.pi ^ 2) * (1 + r ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.const_mul (|(n : ℝ)| / Real.pi ^ 2)
  have hcont : Continuous (fun r : ℝ =>
      ((n : ℝ) / Real.pi ^ 2) * (Real.sin (2 * (n : ℝ) * Real.arctan r)) ^ 2 * (1 + r ^ 2)⁻¹) := by
    have hne : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r => (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
    fun_prop (disch := assumption)
  have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ 2 * radialDensity n r)
      (volume.restrict (Ioi 0)) :=
    hcont.aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact (r2_mul_radialDensity_eq n hr.ne').symm)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hD : 0 < 1 + r ^ 2 := by positivity
  rw [r2_mul_radialDensity_eq n hr.ne', Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
    abs_of_nonneg (sq_nonneg Real.pi),
    abs_of_nonneg (sq_nonneg (Real.sin (2 * (n : ℝ) * Real.arctan r))),
    abs_of_pos (inv_pos.mpr hD)]
  have hsin_le : (Real.sin (2 * (n : ℝ) * Real.arctan r)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * (n : ℝ) * Real.arctan r),
      sq_nonneg (Real.cos (2 * (n : ℝ) * Real.arctan r))]
  calc |(n : ℝ)| / Real.pi ^ 2 * (Real.sin (2 * (n : ℝ) * Real.arctan r)) ^ 2 * (1 + r ^ 2)⁻¹
      ≤ |(n : ℝ)| / Real.pi ^ 2 * 1 * (1 + r ^ 2)⁻¹ := by gcongr
    _ = |(n : ℝ)| / Real.pi ^ 2 * (1 + r ^ 2)⁻¹ := by ring

/-- The Maurer–Cartan winding density of `hedgehogMap n` is Lebesgue integrable on `ℝ³`
for every integer `n : ℤ`. -/
theorem integrable_wzDensity_hedgehogMap (n : ℤ) :
    Integrable (wzDensity (hedgehogMap n)) :=
  ((integrable_radial_fin3 (radialDensity n)).mpr (integrableOn_r2_radialDensity n)).congr
    (wzDensity_hedgehogMap_ae n).symm

/-- Exact 3D Lebesgue integral `W[g_n] = ∫_{ℝ³} wzDensity (hedgehogMap n) x dx = n`
for every integer `n : ℤ`. -/
theorem windingNumber_hedgehogMap (n : ℤ) :
    windingNumber (hedgehogMap n) = (n : ℝ) := by
  rw [windingNumber, integral_congr_ae (wzDensity_hedgehogMap_ae n), integral_radial_fin3]
  let F : ℝ → ℝ := fun r =>
    (1 / (4 * Real.pi ^ 2)) *
      (2 * (n : ℝ) * Real.arctan r - (1 / 2 : ℝ) * Real.sin (4 * (n : ℝ) * Real.arctan r))
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (r ^ 2 * radialDensity n r) r := by
    intro r (hr : 0 < r)
    have h1 := (Real.hasDerivAt_arctan r).const_mul (2 * (n : ℝ))
    have h2 := (Real.hasDerivAt_arctan r).const_mul (4 * (n : ℝ))
    have h3 := ((Real.hasDerivAt_sin (4 * (n : ℝ) * Real.arctan r)).comp r h2).const_mul (1 / 2 : ℝ)
    refine ((h1.sub h3).const_mul (1 / (4 * Real.pi ^ 2))).congr_deriv ?_
    rw [r2_mul_radialDensity_eq n hr.ne']
    have hcos : Real.cos (4 * (n : ℝ) * Real.arctan r) =
        1 - 2 * (Real.sin (2 * (n : ℝ) * Real.arctan r)) ^ 2 := by
      rw [show 4 * (n : ℝ) * Real.arctan r = 2 * (2 * (n : ℝ) * Real.arctan r) by ring,
        Real.cos_two_mul']
      nlinarith [Real.sin_sq_add_cos_sq (2 * (n : ℝ) * Real.arctan r)]
    rw [hcos]; field_simp [Real.pi_ne_zero, (by positivity : (0 : ℝ) < 1 + r ^ 2).ne']; ring
  have hcont0 : ContinuousWithinAt F (Ici 0) 0 :=
    (by unfold F; fun_prop : Continuous F).continuousAt.continuousWithinAt
  have hlim : Tendsto F atTop (𝓝 ((n : ℝ) / (4 * Real.pi))) := by
    have hat := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have ht1 := hat.const_mul (2 * (n : ℝ))
    have ht2 := (Real.continuous_sin.tendsto _ |>.comp (hat.const_mul (4 * (n : ℝ)))).const_mul (1 / 2 : ℝ)
    have hFlim := (ht1.sub ht2).const_mul (1 / (4 * Real.pi ^ 2))
    have hval : (1 / (4 * Real.pi ^ 2)) *
        (2 * (n : ℝ) * (Real.pi / 2) - (1 / 2 : ℝ) * Real.sin (4 * (n : ℝ) * (Real.pi / 2))) =
        (n : ℝ) / (4 * Real.pi) := by
      have hsin0 : Real.sin (4 * (n : ℝ) * (Real.pi / 2)) = 0 := by
        rw [show 4 * (n : ℝ) * (Real.pi / 2) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi (2 * n)
      rw [hsin0]; field_simp [Real.pi_ne_zero]; ring
    rwa [hval] at hFlim
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    (integrableOn_r2_radialDensity n) hlim
  have hF0 : F 0 = 0 := by simp [F]
  rw [hint, hF0, sub_zero]; field_simp [Real.pi_ne_zero]

/-! ## Section 5: Chern–Simons Action Shift, Level Quantization `k ∈ ℤ`, and Sanity Checks -/

/-- 3D `SU(2)` Chern–Simons action shift `ΔS_k[g] = 2 π k W[g]` at level `k : ℝ`. -/
def csActionShift (k : ℝ) (g : (Fin 3 → ℝ) → Mat2C) : ℝ :=
  2 * Real.pi * k * windingNumber g

/-- Exact bridge between the integrated pure-gauge Chern–Simons 3-form density and `csActionShift`:
`(k / (4 π)) ∫_{ℝ³} -(Re CS(gᴴ dg)) dx = csActionShift k g` for every `C²` `SU(2)`-valued `g`. -/
theorem csActionShift_eq_integral_csDensity (k : ℝ) {g : (Fin 3 → ℝ) → Mat2C}
    (hg_unit : ∀ y, (g y)ᴴ * g y = 1) (hg_c2 : ContDiff ℝ 2 g) :
    (k / (4 * Real.pi)) * ∫ x : Fin 3 → ℝ, -(csDensity (gaugeTransform g 0) x).re =
      csActionShift k g := by
  have hpt : ∀ x : Fin 3 → ℝ,
      -(csDensity (gaugeTransform g 0) x).re = 8 * Real.pi ^ 2 * wzDensity g x := fun x =>
    neg_re_csDensity_pureGauge hg_unit (hg_c2.differentiable (by norm_num) x)
      (differentiableAt_partialDeriv_of_contDiffAt (hg_c2.contDiffAt))
      (partialDeriv_comm_of_contDiffAt (hg_c2.contDiffAt))
  simp_rw [hpt, integral_const_mul, csActionShift, windingNumber]
  field_simp [Real.pi_ne_zero]; ring

/-- Action shift of the degree-`n` hedgehog gauge transformation: `ΔS_k[g_n] = 2 π k n`. -/
theorem csActionShift_hedgehogMap (k : ℝ) (n : ℤ) :
    csActionShift k (hedgehogMap n) = 2 * Real.pi * k * (n : ℝ) := by
  rw [csActionShift, windingNumber_hedgehogMap]

/-- **Exact 3D `SU(2)` Chern–Simons Level Quantization Theorem**:
the path-integral weight `exp(i ΔS_k[g_n])` is invariant under all large gauge transformations
`g_n` (`n : ℤ`) if and only if the Chern–Simons level `k` is an integer (`k ∈ ℤ`). -/
theorem chernSimons_level_quantization_iff (k : ℝ) :
    (∀ n : ℤ, Complex.exp (Complex.I * (csActionShift k (hedgehogMap n) : ℂ)) = 1) ↔
      ∃ m : ℤ, k = (m : ℝ) := by
  constructor
  · intro hall
    have h1 := hall 1
    rw [csActionShift_hedgehogMap, Int.cast_one, mul_one, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, one_mul, add_zero, mul_zero, sub_zero] at him
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
  · rintro ⟨m, rfl⟩ n
    rw [csActionShift_hedgehogMap,
      show Complex.I * ((2 * Real.pi * (m : ℝ) * (n : ℝ) : ℝ) : ℂ) =
        ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (m * n)

/-! ### Concrete Sanity Checks and Master Summary -/

theorem windingNumber_hedgehogMap_zero : windingNumber (hedgehogMap 0) = 0 := by
  simpa using windingNumber_hedgehogMap 0

theorem windingNumber_hedgehogMap_one : windingNumber (hedgehogMap 1) = 1 := by
  simpa using windingNumber_hedgehogMap 1

theorem windingNumber_hedgehogMap_neg_one : windingNumber (hedgehogMap (-1)) = -1 := by
  simpa using windingNumber_hedgehogMap (-1)

theorem windingNumber_hedgehogMap_two : windingNumber (hedgehogMap 2) = 2 := by
  simpa using windingNumber_hedgehogMap 2

/-- Half-integer level `k = 1/2` violates large gauge invariance: `exp(i ΔS_{1/2}[g_1]) = -1 ≠ 1`. -/
theorem half_integer_level_anomaly :
    Complex.exp (Complex.I * (csActionShift (1 / 2) (hedgehogMap 1) : ℂ)) = -1 ∧
    Complex.exp (Complex.I * (csActionShift (1 / 2) (hedgehogMap 1) : ℂ)) ≠ 1 := by
  have hval : Complex.exp (Complex.I * (csActionShift (1 / 2) (hedgehogMap 1) : ℂ)) = -1 := by
    rw [csActionShift_hedgehogMap,
      show Complex.I * ((2 * Real.pi * (1 / 2 : ℝ) * ((1 : ℤ) : ℝ) : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Every integer level `k = m ∈ ℤ` is invariant under every large gauge transformation `g_n`. -/
theorem integer_level_gauge_invariant (m n : ℤ) :
    Complex.exp (Complex.I * (csActionShift (m : ℝ) (hedgehogMap n) : ℂ)) = 1 :=
  (chernSimons_level_quantization_iff (m : ℝ)).mpr ⟨m, rfl⟩ n

/-- Master theorem for 3D `SU(2)` Chern–Simons level quantization:
smooth `SU(2)` hedgehog maps of arbitrary integer winding `W[g_n] = n`, integrability,
exact Chern–Simons action shift bridge, exact quantization `k ∈ ℤ`, and half-integer anomaly. -/
theorem chern_simons_level_quantization_master :
    (∀ n : ℤ, ∀ x : Fin 3 → ℝ, IsSU2 (hedgehogMap n x)) ∧
    (∀ n : ℤ, ContDiff ℝ 2 (hedgehogMap n)) ∧
    (∀ n : ℤ, Integrable (wzDensity (hedgehogMap n))) ∧
    (∀ n : ℤ, windingNumber (hedgehogMap n) = (n : ℝ)) ∧
    (∀ k : ℝ, ∀ n : ℤ,
      (k / (4 * Real.pi)) * ∫ x : Fin 3 → ℝ, -(csDensity (gaugeTransform (hedgehogMap n) 0) x).re =
        csActionShift k (hedgehogMap n)) ∧
    (∀ k : ℝ,
      (∀ n : ℤ, Complex.exp (Complex.I * (csActionShift k (hedgehogMap n) : ℂ)) = 1) ↔
        ∃ m : ℤ, k = (m : ℝ)) ∧
    (Complex.exp (Complex.I * (csActionShift (1 / 2) (hedgehogMap 1) : ℂ)) = -1) :=
  ⟨isSU2_hedgehogMap, contDiff_hedgehogMap, integrable_wzDensity_hedgehogMap,
    windingNumber_hedgehogMap,
    fun k n => csActionShift_eq_integral_csDensity k (hedgehogMap_unitary n) (contDiff_hedgehogMap n),
    chernSimons_level_quantization_iff, half_integer_level_anomaly.1⟩

end EverythingIsALie.Gauge.ChernSimonsLevelQuantization
