/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Complex Gaussian Bounds, Schur Complements, and Partial Fourier Transforms

This module provides the quadratic-form bounds, lattice summability, complex Schur-complement
positive-definiteness, and 1D partial Fourier-transform identities used to prove multidimensional
complex Gaussian Poisson summation (`GaussianPoissonSummation.lean`).
-/

namespace EverythingIsALie.Topology.VanDerBlij

open Matrix Complex Real MeasureTheory Filter _root_.Topology
open scoped Matrix BigOperators Real

noncomputable section

/-- Complex quadratic form `∑ i, ∑ j, A i j * x i * x j` evaluated on a real vector `x`. -/
def quadC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * (x i : ℂ) * (x j : ℂ)

/-- Complex linear form `∑ i, b i * x i` evaluated on a real vector `x`. -/
def linC {n : ℕ} (b : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ i : Fin n, b i * (x i : ℂ)

/-- Complex Gaussian `exp (-π * xᵀ A x + 2π * bᵀ x)` on `ℝⁿ`. -/
def gaussFn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (-π * quadC A x + 2 * π * linC b x)

/-- Entrywise real part of a complex matrix. -/
def realPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  A.map Complex.re

lemma quadC_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) :
    (quadC A x).re = x ⬝ᵥ (realPart A *ᵥ x) := by
  simp only [quadC, realPart, dotProduct, Matrix.mulVec, map_apply, Finset.mul_sum,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma norm_gaussFn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (x : Fin n → ℝ) :
    ‖gaussFn A b x‖ =
      Real.exp (-π * (x ⬝ᵥ (realPart A *ᵥ x)) + 2 * π * ∑ i : Fin n, (b i).re * x i) := by
  rw [gaussFn, Complex.norm_exp]; congr 1
  have h1 : (-((π : ℂ)) * quadC A x).re = -π * (quadC A x).re := by
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]
  have h2 : (2 * (π : ℂ) * linC b x).re = 2 * π * (linC b x).re := by
    have : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [Complex.add_re, h1, h2, quadC_re]
  simp only [linC, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

lemma posDef_lower_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * ∑ i : Fin n, (x i) ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
  cases n with
  | zero => exact ⟨1, zero_lt_one, fun x => by simp [dotProduct]⟩
  | succ m =>
    let hH := hM.isHermitian
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => hH.eigenvalues i)
    have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hM.eigenvalues_pos i
    refine ⟨c, hc, fun x => ?_⟩
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hH.eigenvectorUnitary
    let y : Fin (m + 1) → ℝ := Uᵀ *ᵥ x
    have hUU : U * Uᵀ = 1 := by
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hnorm : ∑ i : Fin (m + 1), (y i) ^ 2 = ∑ i : Fin (m + 1), (x i) ^ 2 := by
      have hdot : y ⬝ᵥ y = x ⬝ᵥ x := by
        dsimp only [y]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
          Matrix.one_mulVec]
      simpa [dotProduct, sq] using hdot
    have hspec : M = U * diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    have hMx : M *ᵥ x = U *ᵥ (diagonal hH.eigenvalues *ᵥ y) := by
      calc M *ᵥ x = (U * diagonal hH.eigenvalues * Uᵀ) *ᵥ x := congrArg (· *ᵥ x) hspec
        _ = U *ᵥ (diagonal hH.eigenvalues *ᵥ y) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hquad : x ⬝ᵥ (M *ᵥ x) = ∑ i : Fin (m + 1), hH.eigenvalues i * (y i) ^ 2 := by
      rw [hMx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hquad, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

lemma exp_neg_posDef_le_prod {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (L : Fin n → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : Fin n → ℝ,
      Real.exp (-π * (x ⬝ᵥ (M *ᵥ x)) + ∑ i : Fin n, L i * x i) ≤
        C * ∏ i : Fin n, Real.exp (-c * (x i) ^ 2) := by
  obtain ⟨c₀, hc₀, hlb⟩ := posDef_lower_bound hM
  let c : ℝ := π * c₀ / 2
  have hc : 0 < c := by positivity
  refine ⟨c, Real.exp (∑ i : Fin n, (L i) ^ 2 / (4 * c)), hc, (Real.exp_pos _).le, fun x => ?_⟩
  rw [← Real.exp_sum, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have h1 : -π * (x ⬝ᵥ (M *ᵥ x)) ≤ -π * (c₀ * ∑ i : Fin n, (x i) ^ 2) := by
    have := mul_le_mul_of_nonneg_left (hlb x) pi_pos.le; linarith
  have h2 : ∑ i : Fin n, (-π * c₀ * (x i) ^ 2 + L i * x i) ≤
      (∑ i : Fin n, (L i) ^ 2 / (4 * c)) + ∑ i : Fin n, (-c * (x i) ^ 2) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ c * (x i - L i / (2 * c)) ^ 2 := by positivity
    have hiden : (L i) ^ 2 / (4 * c) + -c * (x i) ^ 2 - (-π * c₀ * (x i) ^ 2 + L i * x i) =
        c * (x i - L i / (2 * c)) ^ 2 := by dsimp only [c]; field_simp; ring
    linarith
  calc -π * (x ⬝ᵥ (M *ᵥ x)) + ∑ i : Fin n, L i * x i
      ≤ -π * (c₀ * ∑ i : Fin n, (x i) ^ 2) + ∑ i : Fin n, L i * x i := by linarith
    _ = ∑ i : Fin n, (-π * c₀ * (x i) ^ 2 + L i * x i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ (∑ i : Fin n, (L i) ^ 2 / (4 * c)) + ∑ i : Fin n, (-c * (x i) ^ 2) := h2

lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hre : 0 < (c : ℂ).re := by simpa using hc
  have h1 : Summable (fun k : ℤ => Complex.exp (-(c : ℂ) * ((k : ℝ) : ℂ) ^ 2)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((isLittleO_exp_neg_mul_sq_cocompact hre (-2)).isBigO).comp_tendsto Int.tendsto_coe_cofinite)
  refine h1.norm.congr fun k => ?_
  rw [Complex.norm_exp]; congr 1
  have hcast : (-(c : ℂ) * ((k : ℝ) : ℂ) ^ 2) = ((-c * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Non-dependent equivalence `ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ)` via `Fin.cons`. -/
def consEquivℤ (n : ℕ) : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by ext <;> rfl
  right_inv f := by ext i; refine Fin.cases rfl (fun _ => rfl) i

lemma summable_prod_fin_int_nonneg :
    ∀ {r : ℕ} (g : Fin r → ℤ → ℝ), (∀ i k, 0 ≤ g i k) → (∀ i, Summable (g i)) →
      Summable (fun y : Fin r → ℤ => ∏ i : Fin r, g i (y i))
  | 0, _, _, _ => summable_of_hasFiniteSupport (Set.toFinite _)
  | d + 1, g, hg, hsg => by
    refine (consEquivℤ d).summable_iff.mp ?_
    have ht := summable_prod_fin_int_nonneg (fun i => g i.succ) (fun i => hg i.succ) (fun i => hsg i.succ)
    let Sd : ℝ := ∑' y : Fin d → ℤ, ∏ i : Fin d, g i.succ (y i)
    have h2 : Summable (fun x : ℤ => ∑' y : Fin d → ℤ, g 0 x * ∏ i : Fin d, g i.succ (y i)) := by
      simp_rw [tsum_mul_left]; exact Summable.mul_right Sd (hsg 0)
    have hprod : Summable (fun p : ℤ × (Fin d → ℤ) => g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i)) :=
      (summable_prod_of_nonneg fun p : ℤ × (Fin d → ℤ) => mul_nonneg (hg 0 p.1)
        (Finset.prod_nonneg fun i _ => hg i.succ (p.2 i))).mpr
        ⟨fun x => Summable.mul_left (g 0 x) ht, h2⟩
    refine hprod.congr fun p => ?_
    dsimp only [Function.comp_apply, consEquivℤ, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]; rfl

lemma tsum_prod_fin_int :
    ∀ {n : ℕ} (f : Fin n → ℤ → ℂ), (∀ i, Summable fun k => ‖f i k‖) →
      (∑' k : Fin n → ℤ, ∏ i : Fin n, f i (k i)) = ∏ i : Fin n, ∑' k : ℤ, f i k
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    let e := consEquivℤ m
    have hnorm_prod : Summable (fun p : ℤ × (Fin m → ℤ) =>
        ‖f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)‖) := by
      have hsAll : Summable (fun k : Fin (m + 1) → ℤ => ∏ i : Fin (m + 1), ‖f i (k i)‖) :=
        summable_prod_fin_int_nonneg (fun i k => ‖f i k‖) (fun _ _ => norm_nonneg _) hf
      have hpr := (e.summable_iff (f := fun k : Fin (m + 1) → ℤ => ∏ i : Fin (m + 1), ‖f i (k i)‖)).mpr hsAll
      refine hpr.congr fun p => ?_
      dsimp only [Function.comp_apply, e, consEquivℤ, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succ, norm_mul, norm_prod]; rfl
    have hprod_s : Summable (fun p : ℤ × (Fin m → ℤ) => f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)) :=
      Summable.of_norm hnorm_prod
    let F : (Fin (m + 1) → ℤ) → ℂ := fun k => ∏ i : Fin (m + 1), f i (k i)
    have hFe : ∀ p : ℤ × (Fin m → ℤ), F (e p) = f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := fun p => by
      dsimp only [F, e, consEquivℤ, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]; rfl
    have hsF : Summable (fun p : ℤ × (Fin m → ℤ) => F (e p)) := hprod_s.congr fun p => (hFe p).symm
    calc (∑' k : Fin (m + 1) → ℤ, F k) = ∑' p : ℤ × (Fin m → ℤ), F (e p) := (e.tsum_eq F).symm
      _ = ∑' x : ℤ, ∑' y : Fin m → ℤ, F (e (x, y)) :=
          hsF.tsum_prod' (fun x => hsF.comp_injective (Prod.mk_right_injective x))
      _ = ∑' x : ℤ, ∑' y : Fin m → ℤ, f 0 x * ∏ i : Fin m, f i.succ (y i) :=
          tsum_congr fun x => tsum_congr fun y => hFe (x, y)
      _ = (∑' x : ℤ, f 0 x) * ∑' y : Fin m → ℤ, ∏ i : Fin m, f i.succ (y i) := by
          simp_rw [tsum_mul_left, tsum_mul_right]
      _ = (∑' x : ℤ, f 0 x) * ∏ i : Fin m, ∑' k : ℤ, f i.succ k := by
          rw [tsum_prod_fin_int (fun i => f i.succ) (fun i => hf i.succ)]
      _ = ∏ i : Fin (m + 1), ∑' k : ℤ, f i k := (Fin.prod_univ_succ fun i => ∑' k : ℤ, f i k).symm

lemma summable_prod_exp_neg_sq {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable (fun k : Fin n → ℤ => ∏ i : Fin n, Real.exp (-c * (k i : ℝ) ^ 2)) :=
  summable_prod_fin_int_nonneg (fun _ k => Real.exp (-c * (k : ℝ) ^ 2))
    (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_mul_int_sq hc)

lemma summable_gaussFn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : (realPart A).PosDef) (b : Fin n → ℂ) :
    Summable (fun k : Fin n → ℤ => gaussFn A b (fun i => (k i : ℝ))) := by
  obtain ⟨c, C, hc, _, hbd⟩ := exp_neg_posDef_le_prod hA (fun i => 2 * π * (b i).re)
  refine Summable.of_norm_bounded ((summable_prod_exp_neg_sq hc).mul_left C) fun k => ?_
  rw [norm_gaussFn]
  have hlin : 2 * π * ∑ i : Fin n, (b i).re * (k i : ℝ) =
      ∑ i : Fin n, (2 * π * (b i).re) * (k i : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]; exact hbd (fun i => (k i : ℝ))

lemma continuous_gaussFn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    Continuous (gaussFn A b) := by
  unfold gaussFn quadC linC; fun_prop

lemma integrable_fourier_gaussFn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : (realPart A).PosDef) (b : Fin n → ℂ) (m : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ =>
      Complex.exp (-2 * π * I * ∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) * gaussFn A b x) := by
  obtain ⟨c, C, hc, _, hbd⟩ := exp_neg_posDef_le_prod hA (fun i => 2 * π * (b i).re)
  have hint_prod : Integrable (fun x : Fin n → ℝ => C * ∏ i : Fin n, Real.exp (-c * (x i) ^ 2)) :=
    (Integrable.fintype_prod (f := fun (_ : Fin n) (u : ℝ) => Real.exp (-c * u ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hc)).const_mul C
  have hcont : Continuous (fun x : Fin n → ℝ =>
      Complex.exp (-2 * π * I * ∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) * gaussFn A b x) :=
    Continuous.mul (by fun_prop) (continuous_gaussFn A b)
  refine hint_prod.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre0 : (-2 * π * I * ∑ i : Fin n, (m i : ℂ) * (x i : ℂ)).re = 0 := by
    have hsum : (∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) = ((∑ i : Fin n, m i * x i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum]; simp [mul_assoc]
  rw [hre0, Real.exp_zero, one_mul, norm_gaussFn]
  have hlin : 2 * π * ∑ i : Fin n, (b i).re * x i = ∑ i : Fin n, (2 * π * (b i).re) * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]; exact hbd x

lemma re_sq_div_eq (a : ℂ) (ha : 0 < a.re) (u β₁ : ℝ) :
    (((u : ℂ) - I * (β₁ : ℂ)) ^ 2 / a).re =
      (a.re * u - a.im * β₁) ^ 2 / (a.re * (a.re ^ 2 + a.im ^ 2)) - β₁ ^ 2 / a.re := by
  have hden : 0 < a.re ^ 2 + a.im ^ 2 := by positivity
  have hnorm : Complex.normSq a = a.re ^ 2 + a.im ^ 2 := by simp [Complex.normSq_apply, sq]
  rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, hnorm]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, one_mul, sub_zero, zero_sub]
  field_simp [ha.ne', hden.ne']; ring

def splitPivot {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) : ℂ :=
  A k k

def splitVec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    Fin n → ℂ := fun i => A k (k.succAbove i)

def splitSub {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => A (k.succAbove i) (k.succAbove j)

def schurMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => splitSub A k i j - (splitPivot A k)⁻¹ * splitVec A k i * splitVec A k j

def jointMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun p q =>
    Fin.cases (Fin.cases (splitPivot A k)⁻¹ (fun j => -I * (splitPivot A k)⁻¹ * splitVec A k j) q)
      (fun i => Fin.cases (-I * (splitPivot A k)⁻¹ * splitVec A k i) (fun j => schurMat A k i j) q) p

lemma splitPivot_re_pos {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hPos : (realPart A).PosDef) (k : Fin (n + 1)) : 0 < (splitPivot A k).re := by
  have hne : (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) ≠ 0 := fun h => by
    have := congrFun h k; simp at this
  simpa [realPart, splitPivot, dotProduct, Matrix.mulVec, Pi.single_apply] using
    Matrix.PosDef.dotProduct_mulVec_pos hPos hne

lemma schurMat_isSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hSymm : A.IsSymm) (k : Fin (n + 1)) : (schurMat A k).IsSymm := by
  ext i j; simp only [schurMat, splitSub, splitVec, transpose_apply]
  rw [hSymm.apply (k.succAbove j) (k.succAbove i)]; ring

lemma jointMat_isSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hSymm : A.IsSymm) (k : Fin (n + 1)) : (jointMat A k).IsSymm := by
  ext p q; refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun j => ?_) q
  · rfl
  · simp [jointMat]
  · simp [jointMat]
  · simpa [jointMat] using congrFun (congrFun (schurMat_isSymm hSymm k) i) j

lemma quadC_insertNth {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hSymm : A.IsSymm) (k : Fin (n + 1)) (x₀ : ℝ) (y : Fin n → ℝ) :
    quadC A (Fin.insertNth (α := fun _ => ℝ) k x₀ y) =
      splitPivot A k * (x₀ : ℂ) ^ 2 +
        2 * (x₀ : ℂ) * (∑ i : Fin n, splitVec A k i * (y i : ℂ)) + quadC (splitSub A k) y := by
  unfold quadC; rw [Fin.sum_univ_succAbove _ k]; simp_rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.sum_add_distrib]
  have hv : ∀ i : Fin n, A (k.succAbove i) k = splitVec A k i :=
    fun i => hSymm.apply k (k.succAbove i)
  have h1 : ∑ j : Fin n, A k (k.succAbove j) * (x₀ : ℂ) * (y j : ℂ) =
      (x₀ : ℂ) * ∑ j : Fin n, splitVec A k j * (y j : ℂ) := by
    simp only [splitVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : Fin n, A (k.succAbove i) k * (y i : ℂ) * (x₀ : ℂ) =
      (x₀ : ℂ) * ∑ i : Fin n, splitVec A k i * (y i : ℂ) := by
    simp only [hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  change splitPivot A k * (x₀ : ℂ) * (x₀ : ℂ) +
      (x₀ : ℂ) * (∑ j : Fin n, splitVec A k j * (y j : ℂ)) +
      ((x₀ : ℂ) * (∑ i : Fin n, splitVec A k i * (y i : ℂ)) +
        ∑ i : Fin n, ∑ j : Fin n, splitSub A k i j * (y i : ℂ) * (y j : ℂ)) = _
  ring

lemma jointMat_quadC {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (k : Fin (n + 1)) (m₀ : ℝ) (y : Fin n → ℝ) :
    quadC (jointMat A k) (Fin.cons m₀ y) =
      quadC (splitSub A k) y +
        ((m₀ : ℂ) - I * ∑ i : Fin n, splitVec A k i * (y i : ℂ)) ^ 2 / splitPivot A k := by
  let a := splitPivot A k; let S := ∑ i : Fin n, splitVec A k i * (y i : ℂ)
  have hS_sq : S ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
      splitVec A k i * splitVec A k j * (y i : ℂ) * (y j : ℂ) := by
    simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold quadC; rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, jointMat, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, schurMat]
  have h1 : ∑ j : Fin n, -I * a⁻¹ * splitVec A k j * (m₀ : ℂ) * (y j : ℂ) =
      -I * a⁻¹ * (m₀ : ℂ) * S := by
    simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2a : ∑ i : Fin n, -I * a⁻¹ * splitVec A k i * (y i : ℂ) * (m₀ : ℂ) =
      -I * a⁻¹ * (m₀ : ℂ) * S := by
    simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2b : ∑ i : Fin n, ∑ j : Fin n,
      (splitSub A k i j - a⁻¹ * splitVec A k i * splitVec A k j) * (y i : ℂ) * (y j : ℂ) =
      quadC (splitSub A k) y - a⁻¹ * S ^ 2 := by
    simp only [sub_mul, Finset.sum_sub_distrib, quadC, hS_sq, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_add_distrib, h1, h2a, h2b]
  change a⁻¹ * (m₀ : ℂ) * (m₀ : ℂ) + -I * a⁻¹ * (m₀ : ℂ) * S +
      (-I * a⁻¹ * (m₀ : ℂ) * S + (quadC (splitSub A k) y - a⁻¹ * S ^ 2)) =
    quadC (splitSub A k) y + ((m₀ : ℂ) - I * S) ^ 2 / a
  rw [div_eq_mul_inv]; ring_nf; simp only [Complex.I_sq]; ring

lemma realPart_jointMat_posDef {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hSymm : A.IsSymm) (hPos : (realPart A).PosDef) (k : Fin (n + 1)) :
    (realPart (jointMat A k)).PosDef := by
  have hH : (realPart (jointMat A k)).IsHermitian := by
    ext p q; simp only [realPart, conjTranspose_apply, map_apply, star_trivial]
    exact congrArg Complex.re (congrFun (congrFun (jointMat_isSymm hSymm k) p) q)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun z hz => ?_⟩
  simp only [star_trivial]
  let m₀ : ℝ := z 0; let y : Fin n → ℝ := fun i => z i.succ
  have hz_eq : z = Fin.cons m₀ y := by ext p; refine Fin.cases rfl (fun _ => rfl) p
  have ha : 0 < (splitPivot A k).re := splitPivot_re_pos hPos k
  have hden : 0 < (splitPivot A k).re ^ 2 + (splitPivot A k).im ^ 2 := by positivity
  let a := splitPivot A k; let S : ℂ := ∑ i : Fin n, splitVec A k i * (y i : ℂ)
  let t₀ : ℝ := -S.re / a.re
  let xIns : Fin (n + 1) → ℝ := Fin.insertNth (α := fun _ => ℝ) k t₀ y
  have hquad_re : z ⬝ᵥ (realPart (jointMat A k) *ᵥ z) =
      (quadC (splitSub A k) y).re - S.re ^ 2 / a.re +
        (a.re * (m₀ + S.im) - a.im * S.re) ^ 2 / (a.re * (a.re ^ 2 + a.im ^ 2)) := by
    rw [hz_eq, ← quadC_re, jointMat_quadC A k m₀ y, Complex.add_re]
    have hrewrite : ((m₀ : ℂ) - I * S) = (((m₀ + S.im : ℝ) : ℂ) - I * (S.re : ℂ)) := by
      apply Complex.ext <;> simp
    rw [hrewrite, re_sq_div_eq a ha (m₀ + S.im) S.re]; ring
  have hschur_real : (quadC (splitSub A k) y).re - S.re ^ 2 / a.re =
      xIns ⬝ᵥ (realPart A *ᵥ xIns) := by
    rw [← quadC_re, quadC_insertNth hSymm k t₀ y]
    have hre1 : (a * (t₀ : ℂ) ^ 2).re = a.re * t₀ ^ 2 := by
      rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul]; ring
    have hre2 : (2 * (t₀ : ℂ) * S).re = 2 * t₀ * S.re := by
      have : 2 * (t₀ : ℂ) = ((2 * t₀ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [Complex.add_re, Complex.add_re, hre1, hre2]
    dsimp only [t₀]; field_simp [ha.ne']; ring
  rw [hquad_re, hschur_real]
  by_cases hy : y = 0
  · have hm₀ : m₀ ≠ 0 := fun hm => hz (by rw [hz_eq, hm, hy]; ext p; exact Fin.cases rfl (fun _ => rfl) p)
    have hS0 : S = 0 := by simp [S, hy]
    have hx0 : xIns = 0 := by
      ext p; refine Fin.succAboveCases k (by simp [xIns, t₀, hS0]) (fun i => by simp [xIns, hy]) p
    rw [hx0, Matrix.mulVec_zero, dotProduct_zero, zero_add, hS0]
    simp only [Complex.zero_re, Complex.zero_im, add_zero, mul_zero, sub_zero]; positivity
  · have hx_ne : xIns ≠ 0 := fun hx0 => hy (by ext i; simpa [xIns] using congrFun hx0 (k.succAbove i))
    have h1 : 0 < xIns ⬝ᵥ (realPart A *ᵥ xIns) := by
      simpa [star_trivial] using Matrix.PosDef.dotProduct_mulVec_pos hPos hx_ne
    have h2 : 0 ≤ (a.re * (m₀ + S.im) - a.im * S.re) ^ 2 / (a.re * (a.re ^ 2 + a.im ^ 2)) := by
      positivity
    linarith

lemma realPart_schurMat_posDef {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hSymm : A.IsSymm) (hPos : (realPart A).PosDef) (k : Fin (n + 1)) :
    (realPart (schurMat A k)).PosDef := by
  have hJ := realPart_jointMat_posDef hSymm hPos k
  have hH : (realPart (schurMat A k)).IsHermitian := by
    ext i j; simp only [realPart, conjTranspose_apply, map_apply, star_trivial]
    exact congrArg Complex.re (congrFun (congrFun (schurMat_isSymm hSymm k) i) j)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun y hy => ?_⟩
  simp only [star_trivial]
  have hz : (Fin.cons (0 : ℝ) y : Fin (n + 1) → ℝ) ≠ 0 := fun h0 =>
    hy (by ext i; simpa using congrFun h0 i.succ)
  have hlt : 0 < Fin.cons (0 : ℝ) y ⬝ᵥ (realPart (jointMat A k) *ᵥ Fin.cons 0 y) := by
    simpa [star_trivial] using Matrix.PosDef.dotProduct_mulVec_pos hJ hz
  have heq : Fin.cons (0 : ℝ) y ⬝ᵥ (realPart (jointMat A k) *ᵥ Fin.cons 0 y) =
      y ⬝ᵥ (realPart (schurMat A k) *ᵥ y) := by
    rw [← quadC_re, ← quadC_re]; congr 1
    unfold quadC; rw [Fin.sum_univ_succ]; simp [Fin.sum_univ_succ, jointMat]
  linarith

lemma gaussFn_split {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hSymm : A.IsSymm) (b : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (x₀ : ℝ) (y : Fin n → ℝ) :
    gaussFn A b (Fin.insertNth (α := fun _ => ℝ) k x₀ y) =
      gaussFn (splitSub A k) (fun i => b (k.succAbove i)) y *
        Complex.exp (-π * splitPivot A k * (x₀ : ℂ) ^ 2 +
          2 * π * (b k - ∑ i : Fin n, splitVec A k i * (y i : ℂ)) * (x₀ : ℂ)) := by
  rw [gaussFn, gaussFn, ← Complex.exp_add]; congr 1
  have hl : linC b (Fin.insertNth (α := fun _ => ℝ) k x₀ y) =
      b k * (x₀ : ℂ) + linC (fun i => b (k.succAbove i)) y := by
    unfold linC; rw [Fin.sum_univ_succAbove _ k]; simp
  rw [quadC_insertNth hSymm k x₀ y, hl]; ring

lemma fourier_gaussFn_fubini {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hPos : (realPart A).PosDef) (b : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (m : Fin (n + 1) → ℝ) :
    (∫ x : Fin (n + 1) → ℝ,
        Complex.exp (-2 * π * I * ∑ i : Fin (n + 1), (m i : ℂ) * (x i : ℂ)) * gaussFn A b x) =
      ∫ y : Fin n → ℝ,
        Complex.exp (-2 * π * I * ∑ i : Fin n, (m (k.succAbove i) : ℂ) * (y i : ℂ)) *
          (∫ x₀ : ℝ, Complex.exp (-2 * π * I * (m k : ℂ) * (x₀ : ℂ)) *
            gaussFn A b (Fin.insertNth (α := fun _ => ℝ) k x₀ y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      Complex.exp (-2 * π * I * ∑ i : Fin (n + 1), (m i : ℂ) * ((e.symm p) i : ℂ)) *
        gaussFn A b (e.symm p)) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_fourier_gaussFn hPos b m)
  rw [← hmp.integral_comp', MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ hint_prod]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← MeasureTheory.integral_const_mul]; congr 1 with x₀
  have hsymm_eq : e.symm (x₀, y) = Fin.insertNth (α := fun _ => ℝ) k x₀ y := rfl
  rw [hsymm_eq, ← mul_assoc, ← Complex.exp_add]; congr 2
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring

lemma partial_fourier_gaussFn {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hSymm : A.IsSymm) (hPos : (realPart A).PosDef) (b : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (m₀ : ℝ) (y : Fin n → ℝ) :
    (∫ x₀ : ℝ, Complex.exp (-2 * π * I * (m₀ : ℂ) * (x₀ : ℂ)) *
        gaussFn A b (Fin.insertNth (α := fun _ => ℝ) k x₀ y)) =
      (1 / (splitPivot A k) ^ (1 / 2 : ℂ) * Complex.exp (π * (b k) ^ 2 / splitPivot A k)) *
        gaussFn (jointMat A k)
          (Fin.cons (-I * b k / splitPivot A k)
            (fun i => b (k.succAbove i) - b k / splitPivot A k * splitVec A k i))
          (Fin.cons m₀ y) := by
  have ha : 0 < (splitPivot A k).re := splitPivot_re_pos hPos k
  have ha_ne : splitPivot A k ≠ 0 := by
    intro h; rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  let S : ℂ := ∑ i : Fin n, splitVec A k i * (y i : ℂ)
  have h1d : (∫ x₀ : ℝ, Complex.exp (-2 * π * I * (m₀ : ℂ) * (x₀ : ℂ)) *
      Complex.exp (-π * splitPivot A k * (x₀ : ℂ) ^ 2 + 2 * π * (b k - S) * (x₀ : ℂ))) =
      1 / (splitPivot A k) ^ (1 / 2 : ℂ) *
        Complex.exp (-π / splitPivot A k * ((m₀ : ℂ) + I * (b k - S)) ^ 2) := by
    simpa [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_assoc, mul_left_comm,
      mul_comm] using congrFun (fourier_gaussian_pi' ha (b k - S)) m₀
  have hpull : (∫ x₀ : ℝ, Complex.exp (-2 * π * I * (m₀ : ℂ) * (x₀ : ℂ)) *
      gaussFn A b (Fin.insertNth (α := fun _ => ℝ) k x₀ y)) =
      gaussFn (splitSub A k) (fun i => b (k.succAbove i)) y *
        (1 / (splitPivot A k) ^ (1 / 2 : ℂ) *
          Complex.exp (-π / splitPivot A k * ((m₀ : ℂ) + I * (b k - S)) ^ 2)) := by
    simp_rw [gaussFn_split hSymm b k]; rw [← h1d, ← MeasureTheory.integral_const_mul]
    congr 1 with x₀; ring
  rw [hpull, gaussFn, gaussFn, mul_left_comm, ← Complex.exp_add, mul_assoc (1 / _),
    ← Complex.exp_add]
  congr 2; rw [jointMat_quadC A k m₀ y]
  have hlin : linC (Fin.cons (-I * b k / splitPivot A k)
      (fun i => b (k.succAbove i) - b k / splitPivot A k * splitVec A k i)) (Fin.cons m₀ y) =
      -I * b k / splitPivot A k * (m₀ : ℂ) +
        linC (fun i => b (k.succAbove i)) y - b k / splitPivot A k * S := by
    unfold linC; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sub_mul, Finset.sum_sub_distrib, S]
    have hmul : ∑ i : Fin n, b k / splitPivot A k * splitVec A k i * (y i : ℂ) =
        b k / splitPivot A k * ∑ i : Fin n, splitVec A k i * (y i : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]; ring
  rw [hlin]; field_simp [ha_ne]; ring_nf; simp only [Complex.I_sq]; ring

end

end EverythingIsALie.Topology.VanDerBlij
