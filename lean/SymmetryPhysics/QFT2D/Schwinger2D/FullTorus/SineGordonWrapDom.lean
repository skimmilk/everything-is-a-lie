/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonFrullani

/-!
# Positive-Definite Torus Wrapping Domination on `quarterSquare = [-1/8, 1/8]²`

Decomposes the 1D periodic heat kernel via `cosh / sinh` wrapping series and proves uniform
positive-definite domination of the 2D torus heat kernel by the Euclidean heat kernel plus a
bounded positive-definite wrapping kernel on `quarterSquare = [-1/8, 1/8]²`:

1. **Exact 1D `cosh / sinh` Decomposition (`heatKernel1D_sub_eq_gauss_add_wrap`):**
   `heatKernel1D t (u - v) = gauss1D t (u - v) + wrapPos1D t u v - wrapNeg1D t u v`.
2. **Uniform Constant Bound (`abs_wrap_1D_le`, `abs_wrapDom2D_le`):** on
   `(t, x, y) ∈ (0, 1] × quarterSquare × quarterSquare`, `|wrapDom2D t x y|` is bounded by an
   explicit finite constant `(4 / π) (4 wrapConst + 8 wrapConst²)`.
3. **2D Positive-Definite Domination (`isPDOn_wrapDom2D`,
   `isPDOn_gauss_add_wrap_sub_heatKernel2D`):** proves both `wrapDom2D t` and
   `gauss2D t (x - y) + wrapDom2D t x y - heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)`
   are positive semidefinite on all of `ℝ²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- 1D positive `cosh` wrapping kernel. -/
def wrapPos1D (t u v : ℝ) : ℝ :=
  2 * (Real.sqrt (4 * Real.pi * t))⁻¹ *
    ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
      Real.cosh (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * Real.cosh (((k + 1 : ℕ) : ℝ) * v / (2 * t))

/-- 1D negative `sinh` wrapping kernel. -/
def wrapNeg1D (t u v : ℝ) : ℝ :=
  2 * (Real.sqrt (4 * Real.pi * t))⁻¹ *
    ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
      Real.sinh (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * Real.sinh (((k + 1 : ℕ) : ℝ) * v / (2 * t))

/-- 2D positive-definite wrapping domination density on `(0, 1]`. -/
def wrapDom2D (t : ℝ) (x y : ℝ × ℝ) : ℝ :=
  gauss1D t (x.1 - y.1) * wrapPos1D t x.2 y.2 +
  wrapPos1D t x.1 y.1 * gauss1D t (x.2 - y.2) +
  wrapPos1D t x.1 y.1 * wrapPos1D t x.2 y.2 +
  wrapNeg1D t x.1 y.1 * wrapNeg1D t x.2 y.2

private lemma abs_cosh_le_exp_abs (x : ℝ) : |Real.cosh x| ≤ Real.exp |x| := by
  rw [abs_of_pos (Real.cosh_pos x), Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

private lemma abs_sinh_le_exp_abs (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| := by
  rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : |Real.exp x - Real.exp (-x)| ≤ Real.exp x + Real.exp (-x) := by
    rw [abs_le]; constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]
  linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

private lemma summable_wrap_base {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
      Real.exp (-(u - v) ^ 2 / (4 * t)) *
      Real.exp (|((k + 1 : ℕ) : ℝ) * u / (2 * t)|) *
      Real.exp (|((k + 1 : ℕ) : ℝ) * v / (2 * t)|)) := by
  have hnat : Summable (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) - (|u| + |v|)) ^ 2 / (4 * t))) :=
    ((summable_exp_neg_sub_sq ht (|u| + |v|)).comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective
  refine (hnat.mul_left (Real.exp (((|u| + |v|) ^ 2 - (u - v) ^ 2) / (4 * t)))).congr fun k => ?_
  have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg hk, abs_of_pos (by positivity : 0 < 2 * t),
    abs_div, abs_mul, abs_of_nonneg hk, abs_of_pos (by positivity : 0 < 2 * t),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; field_simp [ht.ne']; ring

private lemma abs_wrap_term_le {t : ℝ} {φ : ℝ → ℝ} (hφ : ∀ x, |φ x| ≤ Real.exp |x|) (u v : ℝ) (k : ℕ) :
    |Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
      φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))| ≤
    Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
      Real.exp (|((k + 1 : ℕ) : ℝ) * u / (2 * t)|) * Real.exp (|((k + 1 : ℕ) : ℝ) * v / (2 * t)|) := by
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  · exact hφ _
  · exact hφ _

private lemma summable_wrapPos1D_terms {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
      Real.exp (-(u - v) ^ 2 / (4 * t)) *
      Real.cosh (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * Real.cosh (((k + 1 : ℕ) : ℝ) * v / (2 * t))) :=
  Summable.of_norm_bounded (summable_wrap_base ht u v) fun k => by
    simpa [Real.norm_eq_abs] using abs_wrap_term_le abs_cosh_le_exp_abs u v k

private lemma summable_wrapNeg1D_terms {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
      Real.exp (-(u - v) ^ 2 / (4 * t)) *
      Real.sinh (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * Real.sinh (((k + 1 : ℕ) : ℝ) * v / (2 * t))) :=
  Summable.of_norm_bounded (summable_wrap_base ht u v) fun k => by
    simpa [Real.norm_eq_abs] using abs_wrap_term_le abs_sinh_le_exp_abs u v k

/-- Exact 1D `cosh / sinh` decomposition of the periodic heat kernel:
`heatKernel1D t (u - v) = gauss1D t (u - v) + wrapPos1D t u v - wrapNeg1D t u v`. -/
theorem heatKernel1D_sub_eq_gauss_add_wrap {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    heatKernel1D t (u - v) = gauss1D t (u - v) + wrapPos1D t u v - wrapNeg1D t u v := by
  let f : ℤ → ℝ := fun n => Real.exp (-((n : ℝ) - (u - v)) ^ 2 / (4 * t))
  have hf : Summable f := summable_exp_neg_sub_sq ht (u - v)
  have hf_nat : Summable (fun n : ℕ => f n) := hf.comp_injective Int.ofNat_injective
  have hf_negSucc : Summable (fun k : ℕ => f (Int.negSucc k)) := hf.comp_injective (fun a b h => by omega)
  have hf_neg : Summable (fun k : ℕ => f (-(k + 1 : ℕ))) := hf.comp_injective (fun a b h => by omega)
  have hsplit_int : ∑' n : ℤ, f n = f 0 + ∑' k : ℕ, (f (k + 1 : ℕ) + f (-(k + 1 : ℕ))) := by
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim Int.ofNat Int.negSucc
        invFun := fun n => match n with | Int.ofNat k => Sum.inl k | Int.negSucc k => Sum.inr k
        left_inv := fun s => by cases s <;> rfl
        right_inv := fun n => by cases n <;> rfl }
    rw [← e.tsum_eq f, Summable.tsum_sum (f := fun s => f (e s)) hf_nat hf_negSucc]
    have h0 : ∑' n : ℕ, f n = f 0 + ∑' k : ℕ, f (k + 1 : ℕ) := by simpa using hf_nat.tsum_eq_zero_add
    have hneg : ∑' k : ℕ, f (Int.negSucc k) = ∑' k : ℕ, f (-(k + 1 : ℕ)) :=
      tsum_congr fun k => by congr 1
    have hf_pos : Summable (fun k : ℕ => f (k + 1 : ℕ)) := hf_nat.comp_injective Nat.succ_injective
    dsimp [e]
    rw [h0, hneg, add_assoc, ← hf_pos.tsum_add hf_neg]
    exact congrArg (f 0 + ·) (tsum_congr fun k => by push_cast; rfl)
  have hpair : ∀ k : ℕ, f (k + 1 : ℕ) + f (-(k + 1 : ℕ)) =
      2 * (Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
        Real.cosh (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * Real.cosh (((k + 1 : ℕ) : ℝ) * v / (2 * t)) -
      Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
        Real.sinh (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * Real.sinh (((k + 1 : ℕ) : ℝ) * v / (2 * t))) := fun k => by
    let m : ℝ := ((k + 1 : ℕ) : ℝ)
    have h1 : -((m - (u - v)) ^ 2) / (4 * t) = (-m ^ 2 / (4 * t) + -(u - v) ^ 2 / (4 * t)) + m * (u - v) / (2 * t) := by
      field_simp [ht.ne']; ring
    have h2 : -((-m - (u - v)) ^ 2) / (4 * t) = (-m ^ 2 / (4 * t) + -(u - v) ^ 2 / (4 * t)) + -(m * (u - v) / (2 * t)) := by
      field_simp [ht.ne']; ring
    have hc : Real.cosh (m * (u - v) / (2 * t)) =
        Real.cosh (m * u / (2 * t)) * Real.cosh (m * v / (2 * t)) -
        Real.sinh (m * u / (2 * t)) * Real.sinh (m * v / (2 * t)) := by
      rw [show m * (u - v) / (2 * t) = m * u / (2 * t) - m * v / (2 * t) by ring, Real.cosh_sub]
    dsimp only [f]
    have hcast1 : (((k + 1 : ℕ) : ℤ) : ℝ) = m := by simp [m]
    have hcast2 : ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -m := by simp [m]
    rw [hcast1, hcast2, h1, h2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      ← mul_add, show Real.exp (m * (u - v) / (2 * t)) + Real.exp (-(m * (u - v) / (2 * t))) =
        2 * Real.cosh (m * (u - v) / (2 * t)) by rw [Real.cosh_eq]; ring, hc]
    ring
  unfold heatKernel1D gauss1D wrapPos1D wrapNeg1D
  change (Real.sqrt (4 * Real.pi * t))⁻¹ * ∑' n : ℤ, f n = _
  rw [hsplit_int]
  simp_rw [hpair]
  rw [tsum_mul_left, (summable_wrapPos1D_terms ht u v).tsum_sub (summable_wrapNeg1D_terms ht u v)]
  have hf0 : f 0 = Real.exp (-(u - v) ^ 2 / (4 * t)) := by
    dsimp [f]; simp only [Int.cast_zero, zero_sub, neg_sq]
  rw [hf0]; ring

/-- Uniform wrapping constant `C_w = ∑'_{k : ℕ} exp(-(k + 1)² / 16)`. -/
def wrapConst : ℝ := ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 16)

theorem summable_wrapConst : Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 16)) := by
  have h := ((summable_exp_neg_sub_sq (t := 4) (by norm_num) 0).comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective
  refine h.congr fun k => ?_; simp only [Function.comp_apply, sub_zero]; congr 1; norm_num

theorem wrapConst_nonneg : 0 ≤ wrapConst := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem abs_wrap_1D_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {u v : ℝ}
    (hu : u ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8)) (hv : v ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8)) :
    |wrapPos1D t u v| ≤ 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst ∧
    |wrapNeg1D t u v| ≤ 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst := by
  have habs_u : |u| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have habs_v : |v| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
  have hterm : ∀ k : ℕ,
      Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
        Real.exp (|((k + 1 : ℕ) : ℝ) * u / (2 * t)|) * Real.exp (|((k + 1 : ℕ) : ℝ) * v / (2 * t)|) ≤
      Real.exp (-1 / (16 * t)) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 16) := fun k => by
    let m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hm_le_sq : m ≤ m ^ 2 := by nlinarith
    have h1 : |m * u / (2 * t)| ≤ m / (16 * t) := by
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < m), abs_of_pos (by positivity : 0 < 2 * t)]
      calc m * |u| / (2 * t) ≤ m * (1 / 8) / (2 * t) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_u (by linarith : 0 ≤ m)) (by positivity)
        _ = m / (16 * t) := by ring
    have h2 : |m * v / (2 * t)| ≤ m / (16 * t) := by
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < m), abs_of_pos (by positivity : 0 < 2 * t)]
      calc m * |v| / (2 * t) ≤ m * (1 / 8) / (2 * t) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_v (by linarith : 0 ≤ m)) (by positivity)
        _ = m / (16 * t) := by ring
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    change -m ^ 2 / (4 * t) + -(u - v) ^ 2 / (4 * t) + |m * u / (2 * t)| + |m * v / (2 * t)| ≤
      -1 / (16 * t) + -m ^ 2 / 16
    have hsq_le : -(u - v) ^ 2 / (4 * t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u - v)]) (by positivity)
    have ht_inv : m ^ 2 / 16 ≤ m ^ 2 / (16 * t) :=
      div_le_div_of_nonneg_left (sq_nonneg m) (by positivity) (by linarith)
    have h1_inv : 1 / (16 * t) ≤ m ^ 2 / (16 * t) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hm_div : m / (16 * t) + m / (16 * t) ≤ m ^ 2 / (8 * t) := by
      rw [show m / (16 * t) + m / (16 * t) = m / (8 * t) by ring]
      exact div_le_div_of_nonneg_right hm_le_sq (by positivity)
    have hneg_eq : -m ^ 2 / (4 * t) + m ^ 2 / (8 * t) = -(m ^ 2 / (16 * t) + m ^ 2 / (16 * t)) := by ring
    have hneg_r : -1 / (16 * t) + -m ^ 2 / 16 = -(1 / (16 * t) + m ^ 2 / 16) := by ring
    linarith
  have hbound : ∀ (φ : ℝ → ℝ), (∀ x, |φ x| ≤ Real.exp |x|) →
      Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
        φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))) →
      |2 * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
          φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))| ≤
        2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst := by
    intro φ hφ hsum
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hts : |∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
        φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))| ≤
        Real.exp (-1 / (16 * t)) * wrapConst := by
      calc |∑' k : ℕ, _| ≤ ∑' k : ℕ, |Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
              φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
        _ ≤ ∑' k : ℕ, Real.exp (-1 / (16 * t)) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 16) :=
            hsum.norm.tsum_le_tsum (fun k => (abs_wrap_term_le hφ u v k).trans (hterm k))
              (summable_wrapConst.mul_left _)
        _ = Real.exp (-1 / (16 * t)) * wrapConst := tsum_mul_left
    calc 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * |∑' k : ℕ, _|
        ≤ 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.exp (-1 / (16 * t)) * wrapConst) :=
          mul_le_mul_of_nonneg_left hts (by positivity)
      _ = _ := by ring
  exact ⟨hbound Real.cosh abs_cosh_le_exp_abs (summable_wrapPos1D_terms ht u v),
    hbound Real.sinh abs_sinh_le_exp_abs (summable_wrapNeg1D_terms ht u v)⟩

/-- Uniform constant bound on `|wrapDom2D t x y|` over `(0, 1] × quarterSquare × quarterSquare`. -/
theorem abs_wrapDom2D_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {x y : ℝ × ℝ}
    (hx : x ∈ quarterSquare) (hy : y ∈ quarterSquare) :
    |wrapDom2D t x y| ≤ (4 / Real.pi) * (4 * wrapConst + 8 * wrapConst ^ 2) := by
  obtain ⟨hp1, hn1⟩ := abs_wrap_1D_le ht ht1 hx.1 hy.1
  obtain ⟨hp2, hn2⟩ := abs_wrap_1D_le ht ht1 hx.2 hy.2
  have hg : ∀ u, |gauss1D t u| ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := fun u => by
    rw [abs_of_nonneg (gauss1D_nonneg _ _)]; unfold gauss1D
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) (by positivity)))
  have hte : (4 * Real.pi * t)⁻¹ * Real.exp (-1 / (16 * t)) ≤ 4 / Real.pi := by
    have hexp : Real.exp (-1 / (16 * t)) ≤ 16 * t := by
      rw [show -(1 : ℝ) / (16 * t) = -((16 * t)⁻¹) by ring, Real.exp_neg]
      have hle : (16 * t)⁻¹ ≤ Real.exp (16 * t)⁻¹ := by linarith [Real.add_one_le_exp (16 * t)⁻¹]
      simpa using inv_anti₀ (by positivity : (0 : ℝ) < (16 * t)⁻¹) hle
    calc (4 * Real.pi * t)⁻¹ * Real.exp (-1 / (16 * t))
        ≤ (4 * Real.pi * t)⁻¹ * (16 * t) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 4 / Real.pi := by field_simp [ht.ne', Real.pi_ne_zero]; ring
  have he1 : Real.exp (-1 / (16 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hb_gw : ∀ {a b : ℝ}, |a| ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ →
      |b| ≤ 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst →
      |a * b| ≤ 2 * (4 / Real.pi) * wrapConst := fun {a b} ha hb => by
    rw [abs_mul]
    calc |a| * |b| ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ * (2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst) :=
          mul_le_mul ha hb (abs_nonneg _) (by have := wrapConst_nonneg; positivity)
      _ = 2 * ((4 * Real.pi * t)⁻¹ * Real.exp (-1 / (16 * t))) * wrapConst := by
          linear_combination 2 * Real.exp (-1 / (16 * t)) * wrapConst * hsq
      _ ≤ 2 * (4 / Real.pi) * wrapConst :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte zero_le_two) wrapConst_nonneg
  have hb_ww : ∀ {a b : ℝ},
      |a| ≤ 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst →
      |b| ≤ 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst →
      |a * b| ≤ 4 * (4 / Real.pi) * wrapConst ^ 2 := fun {a b} ha hb => by
    rw [abs_mul]
    calc |a| * |b|
        ≤ (2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst) *
          (2 * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-1 / (16 * t)) * wrapConst) :=
          mul_le_mul ha hb (abs_nonneg _) (by have := wrapConst_nonneg; positivity)
      _ = 4 * ((4 * Real.pi * t)⁻¹ * Real.exp (-1 / (16 * t))) * Real.exp (-1 / (16 * t)) * wrapConst ^ 2 := by
          linear_combination 4 * Real.exp (-1 / (16 * t)) ^ 2 * wrapConst ^ 2 * hsq
      _ ≤ 4 * (4 / Real.pi) * 1 * wrapConst ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hte (by norm_num)) he1
            (Real.exp_pos _).le (mul_nonneg (by norm_num) (div_nonneg (by norm_num) Real.pi_pos.le))) (sq_nonneg _)
      _ = 4 * (4 / Real.pi) * wrapConst ^ 2 := by ring
  have hb1 := hb_gw (hg (x.1 - y.1)) hp2
  have hb2 : |wrapPos1D t x.1 y.1 * gauss1D t (x.2 - y.2)| ≤ 2 * (4 / Real.pi) * wrapConst := by
    rw [mul_comm]; exact hb_gw (hg (x.2 - y.2)) hp1
  have hb3 := hb_ww hp1 hp2
  have hb4 := hb_ww hn1 hn2
  unfold wrapDom2D
  have htri : |gauss1D t (x.1 - y.1) * wrapPos1D t x.2 y.2 + wrapPos1D t x.1 y.1 * gauss1D t (x.2 - y.2) +
      wrapPos1D t x.1 y.1 * wrapPos1D t x.2 y.2 + wrapNeg1D t x.1 y.1 * wrapNeg1D t x.2 y.2| ≤
      |gauss1D t (x.1 - y.1) * wrapPos1D t x.2 y.2| + |wrapPos1D t x.1 y.1 * gauss1D t (x.2 - y.2)| +
      |wrapPos1D t x.1 y.1 * wrapPos1D t x.2 y.2| + |wrapNeg1D t x.1 y.1 * wrapNeg1D t x.2 y.2| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  linarith

private lemma isPDOn_sep_wrap_product {t : ℝ} (ht : 0 < t)
    (φ₁ φ₂ : ℝ → ℝ) (hφ₁ : ∀ x, |φ₁ x| ≤ Real.exp |x|) (hφ₂ : ∀ x, |φ₂ x| ≤ Real.exp |x|) :
    let W : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun φ u v =>
      2 * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
          φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))
    IsPDOn (fun x y => W φ₁ x.1 y.1 * W φ₂ x.2 y.2) Set.univ := by
  intro W
  have hsum_abs : ∀ (φ : ℝ → ℝ), (∀ x, |φ x| ≤ Real.exp |x|) → ∀ u v : ℝ,
      Summable (fun k : ℕ => |Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
        φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))|) := fun φ hφ u v =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_wrap_term_le hφ u v k) (summable_wrap_base ht u v)
  let term : (ℕ × ℕ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p x y =>
    (4 * (4 * Real.pi * t)⁻¹ * Real.exp (-((p.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
      Real.exp (-((p.2 + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) *
    ((φ₁ (((p.1 + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ₁ (((p.1 + 1 : ℕ) : ℝ) * y.1 / (2 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
     (φ₂ (((p.2 + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ₂ (((p.2 + 1 : ℕ) : ℝ) * y.2 / (2 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t))))
  have hsum_p : ∀ x y : ℝ × ℝ, Summable (fun p : ℕ × ℕ => term p x y) := fun x y => by
    have hprod := ((hsum_abs φ₁ hφ₁ x.1 y.1).mul_of_nonneg (hsum_abs φ₂ hφ₂ x.2 y.2)
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_left (4 * (4 * Real.pi * t)⁻¹)
    refine Summable.of_norm_bounded hprod fun p => ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, show (4 * (4 * Real.pi * t)⁻¹ * Real.exp (-((p.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) *
      ((φ₁ (((p.1 + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ₁ (((p.1 + 1 : ℕ) : ℝ) * y.1 / (2 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
       (φ₂ (((p.2 + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ₂ (((p.2 + 1 : ℕ) : ℝ) * y.2 / (2 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)))) =
      (4 * (4 * Real.pi * t)⁻¹) *
        ((Real.exp (-((p.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)) *
            φ₁ (((p.1 + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ₁ (((p.1 + 1 : ℕ) : ℝ) * y.1 / (2 * t))) *
         (Real.exp (-((p.2 + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)) *
            φ₂ (((p.2 + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ₂ (((p.2 + 1 : ℕ) : ℝ) * y.2 / (2 * t)))) by ring,
      abs_mul, abs_of_nonneg (by positivity), abs_mul]
  have hpd := IsPDOn.tsum (fun p : ℕ × ℕ => (isPDOn_sep_gauss ht
    (fun u => φ₁ (((p.1 + 1 : ℕ) : ℝ) * u / (2 * t)))
    (fun v => φ₂ (((p.2 + 1 : ℕ) : ℝ) * v / (2 * t)))).smul (by positivity))
    (fun x _ y _ => hsum_p x y)
  refine hpd.congr fun x _ y _ => ?_
  rw [(hsum_p x y).tsum_prod' fun k₁ => (hsum_p x y).prod_factor k₁]
  have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  dsimp only [term, W]
  simp_rw [show ∀ k₁ k₂,
    (4 * (4 * Real.pi * t)⁻¹ * Real.exp (-((k₁ + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-((k₂ + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) *
    ((φ₁ (((k₁ + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ₁ (((k₁ + 1 : ℕ) : ℝ) * y.1 / (2 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
     (φ₂ (((k₂ + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ₂ (((k₂ + 1 : ℕ) : ℝ) * y.2 / (2 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)))) =
    (4 * (4 * Real.pi * t)⁻¹) *
      ((Real.exp (-((k₁ + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)) *
          φ₁ (((k₁ + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ₁ (((k₁ + 1 : ℕ) : ℝ) * y.1 / (2 * t))) *
       (Real.exp (-((k₂ + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)) *
          φ₂ (((k₂ + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ₂ (((k₂ + 1 : ℕ) : ℝ) * y.2 / (2 * t)))) by intros; ring,
    tsum_mul_left, tsum_mul_right]
  linear_combination 4 * (∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)) *
      φ₁ (((k + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ₁ (((k + 1 : ℕ) : ℝ) * y.1 / (2 * t))) *
    (∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)) *
      φ₂ (((k + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ₂ (((k + 1 : ℕ) : ℝ) * y.2 / (2 * t))) * hsq.symm

private lemma isPDOn_gauss_mul_wrap {t : ℝ} (ht : 0 < t)
    (φ : ℝ → ℝ) (hφ : ∀ x, |φ x| ≤ Real.exp |x|) :
    let W : ℝ → ℝ → ℝ := fun u v =>
      2 * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(u - v) ^ 2 / (4 * t)) *
          φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))
    IsPDOn (fun x y => gauss1D t (x.1 - y.1) * W x.2 y.2) Set.univ ∧
    IsPDOn (fun x y => W x.1 y.1 * gauss1D t (x.2 - y.2)) Set.univ := by
  intro W
  have hsum : ∀ u v : ℝ, Summable (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
      Real.exp (-(u - v) ^ 2 / (4 * t)) * φ (((k + 1 : ℕ) : ℝ) * u / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * v / (2 * t))) :=
    fun u v => Summable.of_norm_bounded (summable_wrap_base ht u v) fun k => by
      simpa [Real.norm_eq_abs] using abs_wrap_term_le hφ u v k
  have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  constructor
  · have hpd := IsPDOn.tsum (fun k : ℕ => (isPDOn_sep_gauss ht (fun _ => 1)
        (fun v => φ (((k + 1 : ℕ) : ℝ) * v / (2 * t)))).smul
        (show 0 ≤ 2 * (4 * Real.pi * t)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) by positivity))
      (fun x _ y _ => ((hsum x.2 y.2).mul_left (2 * (4 * Real.pi * t)⁻¹ * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)))).congr fun k => by ring)
    refine hpd.congr fun x _ y _ => ?_
    dsimp only [W, gauss1D]
    rw [show (fun k : ℕ => 2 * (4 * Real.pi * t)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
        ((1 * 1 * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
         (φ (((k + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * y.2 / (2 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t))))) =
        fun k => (2 * (4 * Real.pi * t)⁻¹ * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
          (Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)) *
            φ (((k + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * y.2 / (2 * t))) from funext fun _ => by ring,
      tsum_mul_left]
    linear_combination 2 * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)) *
      (∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)) *
        φ (((k + 1 : ℕ) : ℝ) * x.2 / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * y.2 / (2 * t))) * hsq.symm
  · have hpd := IsPDOn.tsum (fun k : ℕ => (isPDOn_sep_gauss ht
        (fun u => φ (((k + 1 : ℕ) : ℝ) * u / (2 * t))) (fun _ => 1)).smul
        (show 0 ≤ 2 * (4 * Real.pi * t)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) by positivity))
      (fun x _ y _ => ((hsum x.1 y.1).mul_left (2 * (4 * Real.pi * t)⁻¹ * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)))).congr fun k => by ring)
    refine hpd.congr fun x _ y _ => ?_
    dsimp only [W, gauss1D]
    rw [show (fun k : ℕ => 2 * (4 * Real.pi * t)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
        ((φ (((k + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * y.1 / (2 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
         (1 * 1 * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t))))) =
        fun k => (2 * (4 * Real.pi * t)⁻¹ * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t))) *
          (Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)) *
            φ (((k + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * y.1 / (2 * t))) from funext fun _ => by ring,
      tsum_mul_left]
    linear_combination 2 * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)) *
      (∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)) *
        φ (((k + 1 : ℕ) : ℝ) * x.1 / (2 * t)) * φ (((k + 1 : ℕ) : ℝ) * y.1 / (2 * t))) * hsq.symm

theorem isPDOn_wrapDom2D {t : ℝ} (ht : 0 < t) : IsPDOn (wrapDom2D t) Set.univ := by
  have h1 := (isPDOn_gauss_mul_wrap ht Real.cosh abs_cosh_le_exp_abs).1
  have h2 := (isPDOn_gauss_mul_wrap ht Real.cosh abs_cosh_le_exp_abs).2
  have h3 := isPDOn_sep_wrap_product ht Real.cosh Real.cosh abs_cosh_le_exp_abs abs_cosh_le_exp_abs
  have h4 := isPDOn_sep_wrap_product ht Real.sinh Real.sinh abs_sinh_le_exp_abs abs_sinh_le_exp_abs
  exact ((h1.add h2).add h3).add h4

theorem isPDOn_gauss_add_wrap_sub_heatKernel2D {t : ℝ} (ht : 0 < t) :
    IsPDOn (fun x y => gauss2D t (x - y) + wrapDom2D t x y -
      heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)) Set.univ := by
  have h1 : IsPDOn (fun x y => gauss1D t (x.1 - y.1) * wrapNeg1D t x.2 y.2) Set.univ :=
    (isPDOn_gauss_mul_wrap ht Real.sinh abs_sinh_le_exp_abs).1
  have h2 : IsPDOn (fun x y => wrapNeg1D t x.1 y.1 * gauss1D t (x.2 - y.2)) Set.univ :=
    (isPDOn_gauss_mul_wrap ht Real.sinh abs_sinh_le_exp_abs).2
  have h3 : IsPDOn (fun x y => wrapPos1D t x.1 y.1 * wrapNeg1D t x.2 y.2) Set.univ :=
    isPDOn_sep_wrap_product ht Real.cosh Real.sinh abs_cosh_le_exp_abs abs_sinh_le_exp_abs
  have h4 : IsPDOn (fun x y => wrapNeg1D t x.1 y.1 * wrapPos1D t x.2 y.2) Set.univ :=
    isPDOn_sep_wrap_product ht Real.sinh Real.cosh abs_sinh_le_exp_abs abs_cosh_le_exp_abs
  refine (((h1.add h2).add h3).add h4).congr fun x _ y _ => ?_
  rw [heatKernel1D_sub_eq_gauss_add_wrap ht x.1 y.1, heatKernel1D_sub_eq_gauss_add_wrap ht x.2 y.2]
  unfold wrapDom2D gauss2D
  simp only [Prod.fst_sub, Prod.snd_sub]; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
