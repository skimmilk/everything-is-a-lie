/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import SymmetryPhysics.Gauge.Solitons.ChernSimonsLevelQuantization

/-!
# Compactly-Supported Smooth (`C³`) Degree-`k` `SU(2)` Hedgehog Maps

This helper module constructs the polynomial-cutoff stereographic `SU(2)` hedgehog maps
`compactHedgehog (k : ℤ) : (Fin 3 → ℝ) → Mat2C`:

1. **`contDiff_pow_succ_mul_cutoff`:** General `C^n` gluing lemma showing that for any `n : ℕ`,
   `s ↦ if s < 1 then (1 - s)^{n + 1} h(s) else 0` is globally `C^n` on `ℝ` whenever `h` is
   `C^n` on `(-∞, 2)`.
2. **`compactHedgehogUnit` & `compactHedgehog k`:** Globally `C³`, `SU(2)`-valued maps on `ℝ³`
   equal to `1 ∈ SU(2)` identically outside the open ball `‖y‖ < 1/3`, with no coordinate
   singularity at `0` or at `‖y‖ = 1/3` (so their Maurer–Cartan 1-forms `(∂_i g) gᴴ` are `C²`).
3. **Exact Trigonometric Representation (`compactHedgehog_eq_trig`):** Inside `0 < ‖y‖ < 1/3`,
   `compactHedgehog k y = (-1)^k • (cos(k α(r)) I + (sin(k α(r))/r) su2Lie y)` where
   `α(r) = arccos(2 (1 - 9 r²)⁸ - 1)` smoothly maps `[0, 1/3]` onto `[0, π]`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology
open Matrix Real Set Filter
open SymmetryPhysics.Gauge.ChernSimonsWindingBase
open SymmetryPhysics.Gauge.ChernSimonsLevelQuantization

noncomputable section

/-! ### 1. General `C^n` Cutoff Lemma and Smooth Radial Profile -/

private lemma hasDerivAt_piecewise_lt_one {g g' : ℝ → ℝ}
    (hg : ∀ s ≤ 1, HasDerivAt g (g' s) s) (hg1 : g 1 = 0) (hg'1 : g' 1 = 0) (s : ℝ) :
    HasDerivAt (fun t => if t < 1 then g t else 0) (if s < 1 then g' s else 0) s := by
  by_cases hlt : s < 1
  · rw [if_pos hlt]
    refine (hg s hlt.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1)
    simp [ht]
  · rw [if_neg hlt]
    rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | heq
    · refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 < t)
      simp [not_lt.mpr ht.le]
    · subst heq
      have hL : HasDerivWithinAt (fun t => if t < 1 then g t else 0) 0 (Iic 1) 1 := by
        have h1 : HasDerivWithinAt g 0 (Iic 1) 1 := by
          simpa [hg'1] using (hg 1 le_rfl).hasDerivWithinAt
        refine h1.congr (fun t (ht : t ≤ 1) => ?_) (by simp [hg1])
        by_cases h : t < 1
        · simp [h]
        · have : t = 1 := le_antisymm ht (not_lt.mp h); subst this; simp [hg1]
      have hR : HasDerivWithinAt (fun t => if t < 1 then g t else 0) 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr
          (fun t (ht : 1 ≤ t) => by simp [not_lt.mpr ht]) (by simp)
      have hU := hL.union hR
      rw [Iic_union_Ici] at hU
      exact hU.hasDerivAt Filter.univ_mem

/-- General `C^n` gluing lemma: if `h` is `C^n` on `(-∞, 2)`, then
`s ↦ if s < 1 then (1 - s)^{n + 1} h(s) else 0` is globally `C^n` on all of `ℝ`. -/
theorem contDiff_pow_succ_mul_cutoff : ∀ (n : ℕ) {h : ℝ → ℝ},
    ContDiffOn ℝ n h (Iio 2) →
    ContDiff ℝ n (fun s : ℝ => if s < 1 then (1 - s) ^ (n + 1) * h s else 0)
  | 0, h, hh => by
      rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]; intro s
      have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ 1 * h t) (Iic 1) :=
        ((continuousOn_const.sub continuousOn_id).pow 1).mul
          (hh.continuousOn.mono fun t (ht : t ≤ 1) => show t < 2 by linarith)
      by_cases hlt : s < 1
      · exact (hcont.continuousAt (Iic_mem_nhds hlt)).congr
          (by filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1); simp [ht])
      · rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | rfl
        · exact (continuousAt_const (y := (0 : ℝ))).congr
            (by filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 < t); simp [not_lt.mpr ht.le])
        · have hL : ContinuousWithinAt (fun t => if t < 1 then (1 - t) ^ 1 * h t else 0) (Iic 1) 1 := by
            refine (hcont 1 (le_refl (1 : ℝ))).congr (fun t (ht : t ≤ 1) => ?_) (by simp)
            by_cases h' : t < 1
            · simp [h']
            · have : t = 1 := le_antisymm ht (not_lt.mp h'); subst this; simp
          have hR : ContinuousWithinAt (fun t => if t < 1 then (1 - t) ^ 1 * h t else 0) (Ici 1) 1 :=
            (continuousWithinAt_const (b := (0 : ℝ))).congr
              (fun t (ht : 1 ≤ t) => by simp [not_lt.mpr ht]) (by simp)
          have hU := hL.union hR
          rw [Iic_union_Ici, continuousWithinAt_univ] at hU
          exact hU
  | n + 1, h, hh => by
      have hh_at : ∀ s ≤ 1, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h s := fun s hs =>
        hh.contDiffAt (Iio_mem_nhds (by linarith))
      have hh_d1 : ∀ s ≤ 1, HasDerivAt h (deriv h s) s := fun s hs =>
        ((hh_at s hs).differentiableAt (by simp)).hasDerivAt
      let h1 : ℝ → ℝ := fun s => -((n + 2 : ℕ) : ℝ) * h s + (1 - s) * deriv h s
      have hg_d : ∀ s ≤ 1, HasDerivAt (fun t => (1 - t) ^ (n + 2) * h t)
          ((1 - s) ^ (n + 1) * h1 s) s := fun s hs => by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have hpow : HasDerivAt (fun t : ℝ => (1 - t) ^ (n + 2))
            (-((n + 2 : ℕ) : ℝ) * (1 - s) ^ (n + 1)) s := by
          have hp := hsub.pow (n + 2)
          exact hp.congr_deriv (by rw [show n + 2 - 1 = n + 1 by omega]; push_cast; ring)
        refine (hpow.mul (hh_d1 s hs)).congr_deriv ?_
        dsimp [h1]; rw [pow_succ]; ring
      have hderiv_all : ∀ s : ℝ, HasDerivAt
          (fun t => if t < 1 then (1 - t) ^ (n + 2) * h t else 0)
          (if s < 1 then (1 - s) ^ (n + 1) * h1 s else 0) s :=
        hasDerivAt_piecewise_lt_one hg_d (by simp) (by simp)
      have hderiv_eq : deriv (fun t => if t < 1 then (1 - t) ^ (n + 2) * h t else 0) =
          fun s => if s < 1 then (1 - s) ^ (n + 1) * h1 s else 0 :=
        funext fun s => (hderiv_all s).deriv
      have hh1_cd : ContDiffOn ℝ n h1 (Iio 2) := by
        have hd_cd : ContDiffOn ℝ n (deriv h) (Iio 2) :=
          ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio).mp hh).2.2
        have h0_cd : ContDiffOn ℝ n h (Iio 2) := hh.of_le (by norm_cast; omega)
        exact (contDiffOn_const.mul h0_cd).add
          ((contDiffOn_const.sub contDiffOn_id).mul hd_cd)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv, hderiv_eq]
      exact ⟨fun s => (hderiv_all s).differentiableAt, fun htop => absurd htop (by simp),
        contDiff_pow_succ_mul_cutoff n hh1_cd⟩

/-- Strictly positive polynomial factor `P(s) = (2 - s)(1 + (1 - s)²)(1 + (1 - s)⁴)` satisfying
`1 - (1 - s)⁸ = s · P(s)` and `P(s) > 0` for all `s < 2`. -/
def hedgehogPolyP (s : ℝ) : ℝ :=
  (2 - s) * (1 + (1 - s) ^ 2) * (1 + (1 - s) ^ 4)

lemma one_sub_pow_eight_eq (s : ℝ) : 1 - (1 - s) ^ 8 = s * hedgehogPolyP s := by
  unfold hedgehogPolyP; ring

lemma hedgehogPolyP_pos {s : ℝ} (hs : s < 2) : 0 < hedgehogPolyP s := by
  unfold hedgehogPolyP
  have h1 : 0 < 2 - s := by linarith
  have h2 : 0 < 1 + (1 - s) ^ 2 := by positivity
  have h3 : 0 < 1 + (1 - s) ^ 4 := by positivity
  exact mul_pos (mul_pos h1 h2) h3

/-- Smooth `C³` radial weight `w(s) = (1 - s)⁸` for `s < 1` and `0` for `s ≥ 1`. -/
def radialWeightW (s : ℝ) : ℝ :=
  if s < 1 then (1 - s) ^ 8 else 0

/-- Smooth `C³` radial amplitude `f(s) = 6 (1 - s)⁴ √(P(s))` for `s < 1` and `0` for `s ≥ 1`. -/
def radialAmpF (s : ℝ) : ℝ :=
  if s < 1 then 6 * (1 - s) ^ 4 * Real.sqrt (hedgehogPolyP s) else 0

lemma contDiff_radialWeightW : ContDiff ℝ 3 radialWeightW := by
  have heq : radialWeightW = fun s => if s < 1 then (1 - s) ^ (3 + 1) * (1 - s) ^ 4 else 0 := by
    funext s; unfold radialWeightW; split_ifs <;> ring
  rw [heq]
  exact contDiff_pow_succ_mul_cutoff 3 ((contDiff_const.sub contDiff_id).pow 4).contDiffOn

lemma contDiff_radialAmpF : ContDiff ℝ 3 radialAmpF := by
  have heq : radialAmpF = fun s =>
      if s < 1 then (1 - s) ^ (3 + 1) * (6 * Real.sqrt (hedgehogPolyP s)) else 0 := by
    funext s; unfold radialAmpF; split_ifs <;> ring
  rw [heq]
  refine contDiff_pow_succ_mul_cutoff 3 (contDiffOn_const.mul ?_)
  have hP : ContDiffOn ℝ 3 hedgehogPolyP (Iio 2) := by
    unfold hedgehogPolyP
    exact (((contDiff_const.sub contDiff_id).mul
      (contDiff_const.add ((contDiff_const.sub contDiff_id).pow 2))).mul
        (contDiff_const.add ((contDiff_const.sub contDiff_id).pow 4))).contDiffOn
  exact hP.sqrt fun s hs => (hedgehogPolyP_pos hs).ne'

/-! ### 2. Compactly-Supported Degree-`k` `SU(2)` Hedgehog Maps `compactHedgehog k` -/

/-- Compactly-supported degree-1 `SU(2)` map equal to `1 ∈ SU(2)` for `‖y‖ ≥ 1/3` and globally
`C³` on `ℝ³`. -/
def compactHedgehogUnit (y : Fin 3 → ℝ) : Mat2C :=
  let s := 9 * r2 y
  su2OfQuat ![1 - 2 * radialWeightW s, -(radialAmpF s * y 0),
              -(radialAmpF s * y 1), -(radialAmpF s * y 2)]

/-- Compactly-supported degree-`k` `SU(2)` hedgehog map `g_k(y) = (compactHedgehogUnit y)^k`,
equal to `1 ∈ SU(2)` identically outside the open ball `‖y‖ < 1/3`. -/
def compactHedgehog (k : ℤ) (y : Fin 3 → ℝ) : Mat2C :=
  matZPow (compactHedgehogUnit y) k

theorem isSU2_compactHedgehogUnit (y : Fin 3 → ℝ) : IsSU2 (compactHedgehogUnit y) := by
  apply isSU2_su2OfQuat
  simp only [quatNormSq, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, neg_sq, mul_pow]
  have hr2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = r2 y := by simp [r2, Fin.sum_univ_three]
  set s := 9 * r2 y
  by_cases hs : s < 1
  · have hP : 0 ≤ hedgehogPolyP s := (hedgehogPolyP_pos (by linarith)).le
    have hsum : radialAmpF s ^ 2 * y 0 ^ 2 + radialAmpF s ^ 2 * y 1 ^ 2 +
        radialAmpF s ^ 2 * y 2 ^ 2 = radialAmpF s ^ 2 * r2 y := by rw [← hr2]; ring
    rw [show (1 - 2 * radialWeightW s) ^ 2 + radialAmpF s ^ 2 * y 0 ^ 2 +
        radialAmpF s ^ 2 * y 1 ^ 2 + radialAmpF s ^ 2 * y 2 ^ 2 =
        (1 - 2 * radialWeightW s) ^ 2 + radialAmpF s ^ 2 * r2 y by linear_combination hsum]
    simp only [radialWeightW, radialAmpF, if_pos hs]
    rw [mul_pow, mul_pow, Real.sq_sqrt hP]
    have h8 := one_sub_pow_eight_eq s
    have hsdef : s = 9 * r2 y := rfl
    nlinarith [h8, hsdef]
  · simp [radialWeightW, radialAmpF, if_neg hs]

theorem isSU2_compactHedgehog (k : ℤ) (y : Fin 3 → ℝ) : IsSU2 (compactHedgehog k y) := by
  cases k with
  | ofNat m => exact isSU2_pow (isSU2_compactHedgehogUnit y) m
  | negSucc m => exact isSU2_pow (isSU2_conjTranspose (isSU2_compactHedgehogUnit y)) (m + 1)

lemma compactHedgehogUnit_eq_one {y : Fin 3 → ℝ} (hy : 1 ≤ 9 * r2 y) :
    compactHedgehogUnit y = 1 := by
  have hnot : ¬ (9 * r2 y < 1) := not_lt.mpr hy
  ext a b
  rw [compactHedgehogUnit, su2OfQuat_apply]
  fin_cases a <;> fin_cases b <;> simp [radialWeightW, radialAmpF, hnot]

lemma compactHedgehog_eq_one (k : ℤ) {y : Fin 3 → ℝ} (hy : 1 ≤ 9 * r2 y) :
    compactHedgehog k y = 1 := by
  rw [compactHedgehog, compactHedgehogUnit_eq_one hy]
  cases k with
  | ofNat m => simp [matZPow]
  | negSucc m => simp [matZPow]

private lemma contDiff_three_su2OfQuat_fun {q : Fin 4 → (Fin 3 → ℝ) → ℝ}
    (hq : ∀ μ : Fin 4, ContDiff ℝ 3 (q μ)) :
    ContDiff ℝ 3 (fun x => su2OfQuat (fun μ => q μ x)) := by
  have heq : (fun x => su2OfQuat (fun μ => q μ x)) =
      fun x => (q 0 x) • (1 : Mat2C) + (q 1 x) • (Complex.I • pauli1) +
        (q 2 x) • (Complex.I • pauli2) + (q 3 x) • (Complex.I • pauli3) := by
    funext x; ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [su2OfQuat, pauli1, pauli2, pauli3, Complex.real_smul]
  rw [heq]
  exact ((((hq 0).smul contDiff_const).add ((hq 1).smul contDiff_const)).add
    ((hq 2).smul contDiff_const)).add ((hq 3).smul contDiff_const)

lemma contDiff_compactHedgehogUnit : ContDiff ℝ 3 compactHedgehogUnit := by
  have hr2_3 : ContDiff ℝ 3 r2 := ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
  have hs : ContDiff ℝ 3 (fun y : Fin 3 → ℝ => 9 * r2 y) := contDiff_const.mul hr2_3
  have hw : ContDiff ℝ 3 (fun y : Fin 3 → ℝ => radialWeightW (9 * r2 y)) :=
    contDiff_radialWeightW.comp hs
  have hf : ContDiff ℝ 3 (fun y : Fin 3 → ℝ => radialAmpF (9 * r2 y)) :=
    contDiff_radialAmpF.comp hs
  let q : Fin 4 → (Fin 3 → ℝ) → ℝ := fun μ y =>
    match μ with
    | 0 => 1 - 2 * radialWeightW (9 * r2 y)
    | 1 => -(radialAmpF (9 * r2 y) * y 0)
    | 2 => -(radialAmpF (9 * r2 y) * y 1)
    | 3 => -(radialAmpF (9 * r2 y) * y 2)
  have heq : compactHedgehogUnit = fun y => su2OfQuat (fun μ => q μ y) := by
    funext y; unfold compactHedgehogUnit; congr 1
  rw [heq]
  refine contDiff_three_su2OfQuat_fun fun μ => ?_
  fin_cases μ
  · exact contDiff_const.sub (contDiff_const.mul hw)
  · exact (hf.mul (contDiff_apply ℝ ℝ 0)).neg
  · exact (hf.mul (contDiff_apply ℝ ℝ 1)).neg
  · exact (hf.mul (contDiff_apply ℝ ℝ 2)).neg

private lemma contDiff_mat_pow3 {f : (Fin 3 → ℝ) → Mat2C} (hf : ContDiff ℝ 3 f) :
    ∀ m : ℕ, ContDiff ℝ 3 (fun x => f x ^ m)
  | 0 => by simpa using (contDiff_const : ContDiff ℝ 3 (fun _ : Fin 3 → ℝ => (1 : Mat2C)))
  | m + 1 => by
      have hmul : (fun x => f x ^ (m + 1)) =
          (fun p : Mat2C × Mat2C => matMulBL p.1 p.2) ∘ fun x => (f x ^ m, f x) := by
        funext x; simp [pow_succ, matMulBL_apply]
      rw [hmul]
      exact (matMulBL.isBoundedBilinearMap.contDiff.of_le le_top).comp
        ((contDiff_mat_pow3 hf m).prodMk hf)

theorem contDiff_compactHedgehog (k : ℤ) : ContDiff ℝ 3 (compactHedgehog k) := by
  cases k with
  | ofNat m => exact contDiff_mat_pow3 contDiff_compactHedgehogUnit m
  | negSucc m =>
      exact contDiff_mat_pow3 (matAdjCLM.contDiff.comp contDiff_compactHedgehogUnit) (m + 1)

/-! ### 3. Radial Angle and Exact Trigonometric Form on `0 < ‖y‖ < 1/3` -/

/-- Radial profile angle `α(r) = arccos(2 (1 - 9 r²)⁸ - 1)` mapping `[0, 1/3]` smoothly and
monotonically onto `[0, π]`. -/
def compactAngle (r : ℝ) : ℝ :=
  Real.arccos (2 * (1 - 9 * r ^ 2) ^ 8 - 1)

/-- Radial angle derivative `α'(r) = 48 (1 - 9 r²)³ / √(P(9 r²))` on `(0, 1/3)`. -/
def compactAngleDeriv (r : ℝ) : ℝ :=
  48 * (1 - 9 * r ^ 2) ^ 3 / Real.sqrt (hedgehogPolyP (9 * r ^ 2))

lemma compactAngle_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3) :
    Real.cos (compactAngle r) = 2 * (1 - 9 * r ^ 2) ^ 8 - 1 := by
  have hs0 : 0 ≤ 9 * r ^ 2 := by positivity
  have hs1 : 9 * r ^ 2 ≤ 1 := by nlinarith
  have hu0 : 0 ≤ 1 - 9 * r ^ 2 := by linarith
  have hu1 : 1 - 9 * r ^ 2 ≤ 1 := by linarith
  have hp0 : 0 ≤ (1 - 9 * r ^ 2) ^ 8 := pow_nonneg hu0 8
  have hp1 : (1 - 9 * r ^ 2) ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  exact Real.cos_arccos (by linarith) (by linarith)

lemma compactAngle_sin {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3) :
    Real.sin (compactAngle r) = 6 * r * (1 - 9 * r ^ 2) ^ 4 * Real.sqrt (hedgehogPolyP (9 * r ^ 2)) := by
  have hs1 : 9 * r ^ 2 ≤ 1 := by nlinarith
  have hu0 : 0 ≤ 1 - 9 * r ^ 2 := by linarith
  have hP0 : 0 ≤ hedgehogPolyP (9 * r ^ 2) := (hedgehogPolyP_pos (by linarith)).le
  rw [compactAngle, Real.sin_arccos]
  have hsq : 1 - (2 * (1 - 9 * r ^ 2) ^ 8 - 1) ^ 2 =
      (6 * r * (1 - 9 * r ^ 2) ^ 4 * Real.sqrt (hedgehogPolyP (9 * r ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hP0]
    have hfact : 1 - (2 * (1 - 9 * r ^ 2) ^ 8 - 1) ^ 2 =
        4 * (1 - 9 * r ^ 2) ^ 8 * (1 - (1 - 9 * r ^ 2) ^ 8) := by ring
    rw [hfact, one_sub_pow_eight_eq]; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

lemma hasDerivAt_compactAngle {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    HasDerivAt compactAngle (compactAngleDeriv r) r := by
  have hs0 : 0 < 9 * r ^ 2 := by positivity
  have hs1 : 9 * r ^ 2 < 1 := by nlinarith
  have hu0 : 0 < 1 - 9 * r ^ 2 := by linarith
  have hu1 : 1 - 9 * r ^ 2 < 1 := by linarith
  have hp0 : 0 < (1 - 9 * r ^ 2) ^ 8 := pow_pos hu0 8
  have hp1 : (1 - 9 * r ^ 2) ^ 8 < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
  have hP0 : 0 < hedgehogPolyP (9 * r ^ 2) := hedgehogPolyP_pos (by linarith)
  have hinner : HasDerivAt (fun t : ℝ => 2 * (1 - 9 * t ^ 2) ^ 8 - 1)
      (-288 * r * (1 - 9 * r ^ 2) ^ 7) r := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - 9 * t ^ 2) (-18 * r) r := by
      have := (hasDerivAt_const r (1 : ℝ)).fun_sub (((hasDerivAt_id r).pow 2).const_mul (9 : ℝ))
      exact this.congr_deriv (by dsimp; ring)
    have h2 := ((h1.pow 8).const_mul (2 : ℝ)).fun_sub (hasDerivAt_const r (1 : ℝ))
    exact h2.congr_deriv (by ring)
  have harc := (Real.hasDerivAt_arccos (by linarith) (by linarith)).comp r hinner
  refine harc.congr_deriv ?_
  have hsqrt : Real.sqrt (1 - (2 * (1 - 9 * r ^ 2) ^ 8 - 1) ^ 2) =
      6 * r * (1 - 9 * r ^ 2) ^ 4 * Real.sqrt (hedgehogPolyP (9 * r ^ 2)) := by
    rw [← Real.sin_arccos]; exact compactAngle_sin hr0.le hr1.le
  rw [hsqrt, compactAngleDeriv]
  have hne1 : (6 * r * (1 - 9 * r ^ 2) ^ 4 * Real.sqrt (hedgehogPolyP (9 * r ^ 2))) ≠ 0 := by
    positivity
  have hne2 : Real.sqrt (hedgehogPolyP (9 * r ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
  field_simp [hne1, hne2]; ring

private lemma su2_deMoivre_compact {u : Mat2C} (hu : u * u = -(1 : Mat2C)) (α : ℝ) :
    ∀ m : ℕ, (Real.cos α • (1 : Mat2C) + Real.sin α • u) ^ m =
      Real.cos (m * α) • (1 : Mat2C) + Real.sin (m * α) • u
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, su2_deMoivre_compact hu α m]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hu, smul_neg, smul_add, smul_smul]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add, Real.sin_add,
        sub_smul, add_smul]
      module

lemma compactHedgehog_eq_trig (k : ℤ) {y : Fin 3 → ℝ} (hy0 : y ≠ 0)
    (hy1 : eucNorm y < 1 / 3) :
    compactHedgehog k y =
      ((-1 : ℝ) ^ k) • (Real.cos ((k : ℝ) * compactAngle (eucNorm y)) • (1 : Mat2C) +
        (Real.sin ((k : ℝ) * compactAngle (eucNorm y)) / eucNorm y) • su2Lie y) := by
  have hr : 0 < eucNorm y := eucNorm_pos_of_ne_zero hy0
  have hs1 : 9 * r2 y < 1 := by rw [← eucNorm_sq]; nlinarith
  let u : Mat2C := (1 / eucNorm y) • su2Lie y
  have hu2 : u * u = -(1 : Mat2C) := by
    simp only [u, Matrix.smul_mul, Matrix.mul_smul, smul_smul, su2Lie_mul_self, smul_neg]
    have hr2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = (eucNorm y) ^ 2 := by
      rw [eucNorm_sq]; simp [r2, Fin.sum_univ_three]
    rw [hr2]; ext a b
    fin_cases a <;> fin_cases b <;> simp [Complex.real_smul] <;> field_simp [hr.ne']
  have h1 : compactHedgehogUnit y =
      -(Real.cos (compactAngle (eucNorm y)) • (1 : Mat2C) +
        Real.sin (compactAngle (eucNorm y)) • u) := by
    rw [compactAngle_cos hr.le hy1.le, compactAngle_sin hr.le hy1.le, eucNorm_sq]
    ext a b
    rw [compactHedgehogUnit, su2OfQuat_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply]
    simp only [u, radialWeightW, radialAmpF, if_pos hs1, su2Lie_apply]
    fin_cases a <;> fin_cases b <;>
      (simp [Complex.real_smul]; field_simp [hr.ne']; ring)
  have hneg_pow : ∀ (M : Mat2C) (m : ℕ), (-M) ^ m = ((-1 : ℝ) ^ m) • M ^ m := by
    intro M m; induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_neg, smul_neg, ← neg_smul,
          ← pow_succ]
        congr 1; ring
  have hu_adj : uᴴ = -u := by simp [u, su2Lie_conjTranspose]
  cases k with
  | ofNat m =>
      rw [compactHedgehog, matZPow, h1, hneg_pow, su2_deMoivre_compact hu2]
      simp [u, smul_smul, div_eq_mul_inv, zpow_natCast]
  | negSucc m =>
      have h1adj : (compactHedgehogUnit y)ᴴ =
          -(Real.cos (-compactAngle (eucNorm y)) • (1 : Mat2C) +
            Real.sin (-compactAngle (eucNorm y)) • u) := by
        rw [h1, Matrix.conjTranspose_neg, Matrix.conjTranspose_add, Real.cos_neg, Real.sin_neg,
          neg_smul]
        have hs2 : (Real.sin (compactAngle (eucNorm y)) • u)ᴴ =
            -(Real.sin (compactAngle (eucNorm y)) • u) := by
          have := matAdjCLM.map_smul (Real.sin (compactAngle (eucNorm y))) u
          change (Real.sin (compactAngle (eucNorm y)) • u)ᴴ =
            Real.sin (compactAngle (eucNorm y)) • uᴴ at this
          rw [this, hu_adj, smul_neg]
        simp [hs2]
      have harg : ((m + 1 : ℕ) : ℝ) * (-compactAngle (eucNorm y)) =
          (Int.negSucc m : ℝ) * compactAngle (eucNorm y) := by push_cast; ring
      have hsign : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (Int.negSucc m) := by
        rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one]
      rw [compactHedgehog, matZPow, h1adj, hneg_pow, su2_deMoivre_compact hu2, harg, hsign]
      simp [u, smul_smul, div_eq_mul_inv]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
