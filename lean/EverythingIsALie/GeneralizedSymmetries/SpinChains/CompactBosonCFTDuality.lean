/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.CompactBosonZNGauging

/-!
# 2D Compact Boson CFT: `SU(2)_1` WZW Enhancement at `R = 1` and Dirac-Fermion Bosonization at `R = √2`

Building on `CompactBosonNarainBase` and `CompactBosonZNGauging`, this module proves the two
distinguished rational-radius identifications of the 2D `c = 1` compact boson CFT and packages
the master summary theorem:

1. **`SU(2)_1` WZW Symmetry Enhancement and Uniqueness at `R = 1`:**
   Chiral spin-1 currents `(h_L, h_R) = (1, 0)` exist if and only if `R = 1`
   (`su2_currents_iff_radius_one`), where the exact charged currents are `(n, w) = ±(1, 1)` (left)
   and `(n, w) = ±(1, -1)` (right), and the torus partition function splits into the two `SU(2)_1`
   characters: `Θ_1(τ) = |θ₃(2τ)|² + |θ₂(2τ)|²` (`narainTheta_at_one_eq_su2_level1`).
2. **2D Free Dirac-Fermion / Doubled-Ising Bosonization at `R = √2`:**
   For every `τ ∈ ℍ`, `Θ_{√2}(τ) = (1 / 2) (|θ₃(τ)|² + |θ₄(τ)|² + |θ₂(τ)|²)`
   (`narainTheta_at_sqrt2_dirac_fermion`), matching the GSO-summed non-chiral Dirac fermion
   (and doubled Ising) torus partition function across all spin structures.
3. **Master Summary Theorem (`compact_boson_cft_duality_master`).**
-/

namespace EverythingIsALie.GeneralizedSymmetries.CompactBoson

open Complex Real EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality EverythingIsALie.Topology.VanDerBlij
open scoped BigOperators Real

noncomputable section

/-! ### `SU(2)_1` WZW Symmetry Enhancement and Uniqueness at `R = 1` -/

/-- **Uniqueness of `SU(2)_1` Current Enhancement at `R = 1`:**
For `R > 0`, chiral spin-1 currents with `(h_L, h_R) = (1, 0)` exist in the compact boson spectrum
if and only if `R = 1`. -/
theorem su2_currents_iff_radius_one {R : ℝ} (hRpos : 0 < R) :
    (∃ n w : ℤ, hL R n w = 1 ∧ hR R n w = 0) ↔ R = 1 := by
  constructor
  · rintro ⟨n, w, h1, h0⟩
    have hspin : (n : ℝ) * (w : ℝ) = 1 := by
      have hs := hL_sub_hR hRpos.ne' n w
      linarith
    have hnw : n * w = 1 := by exact_mod_cast hspin
    have hzero : (n : ℝ) / R - (w : ℝ) * R = 0 := by
      unfold hR at h0
      have hsq0 : ((n : ℝ) / R - (w : ℝ) * R) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    have hRsq : R ^ 2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hinv : R⁻¹ = R := by simp [div_eq_mul_inv] at hzero; linarith
        calc R ^ 2 = R * R := sq R
          _ = R * R⁻¹ := by rw [hinv]
          _ = 1 := mul_inv_cancel₀ hRpos.ne'
      · have hinv : R⁻¹ = R := by simp [div_eq_mul_inv] at hzero; linarith
        calc R ^ 2 = R * R := sq R
          _ = R * R⁻¹ := by rw [hinv]
          _ = 1 := mul_inv_cancel₀ hRpos.ne'
    exact (sq_eq_one_iff.mp hRsq).resolve_right (by linarith)
  · rintro rfl
    exact ⟨1, 1, by norm_num [hL], by norm_num [hR]⟩

/-- At the self-dual radius `R = 1`, the exact charged left-moving `SU(2)_L` spin-1 currents
`(h_L, h_R) = (1, 0)` are `(n, w) = (1, 1)` and `(n, w) = (-1, -1)`. -/
theorem su2_left_currents_at_one (n w : ℤ) :
    (hL 1 n w = 1 ∧ hR 1 n w = 0) ↔ (n = 1 ∧ w = 1) ∨ (n = -1 ∧ w = -1) := by
  constructor
  · rintro ⟨h1, h0⟩
    have hspin : (n : ℝ) * (w : ℝ) = 1 := by
      have hs := hL_sub_hR one_ne_zero n w; linarith
    exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by exact_mod_cast hspin)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [hL, hR]

/-- At the self-dual radius `R = 1`, the exact charged right-moving `SU(2)_R` spin-1 currents
`(h_L, h_R) = (0, 1)` are `(n, w) = (1, -1)` and `(n, w) = (-1, 1)`. -/
theorem su2_right_currents_at_one (n w : ℤ) :
    (hL 1 n w = 0 ∧ hR 1 n w = 1) ↔ (n = 1 ∧ w = -1) ∨ (n = -1 ∧ w = 1) := by
  constructor
  · rintro ⟨h0, h1⟩
    have hspin : (n : ℝ) * (w : ℝ) = -1 := by
      have hs := hL_sub_hR one_ne_zero n w; linarith
    have hnw : n * (-w) = 1 := by
      have : n * w = -1 := by exact_mod_cast hspin
      linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnw with ⟨hn, hw⟩ | ⟨hn, hw⟩
    · left; exact ⟨hn, by omega⟩
    · right; exact ⟨hn, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [hL, hR]

/-- Even `SU(2)_1` lattice theta function `θ₃(2τ) = ∑_{k ∈ ℤ} exp(2π i τ k²)`. -/
def thetaEven (τ : UHP) : ℂ :=
  ∑' k : ℤ, Complex.exp (2 * π * I * τ.1 * (((k : ℝ) ^ 2 : ℝ) : ℂ))

/-- Odd `SU(2)_1` lattice theta function `θ₂(2τ) = ∑_{k ∈ ℤ} exp(2π i τ (k + 1/2)²)`. -/
def thetaOdd (τ : UHP) : ℂ :=
  ∑' k : ℤ, Complex.exp (2 * π * I * τ.1 * ((((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ))

/-- Parity decomposition bijection `Bool × (ℤ × ℤ) ≃ ℤ × ℤ` separating pairs `(n, w)` with
even `n + w` (`false, (a, b) ↦ (a + b, a - b)`) from odd `n + w`
(`true, (a, b) ↦ (a + b + 1, a - b)`). -/
private def paritySplitEquiv : Bool × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun p := match p.1 with
    | false => (p.2.1 + p.2.2, p.2.1 - p.2.2)
    | true => (p.2.1 + p.2.2 + 1, p.2.1 - p.2.2)
  invFun nw := (decide ((nw.1 + nw.2) % 2 ≠ 0), ((nw.1 + nw.2) / 2, (nw.1 - nw.2) / 2))
  left_inv p := by
    rcases p with ⟨b, a, c⟩
    cases b <;> dsimp only <;>
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try simp) <;> omega
  right_inv nw := by
    rcases nw with ⟨n, w⟩
    dsimp only
    by_cases h : (n + w) % 2 = 0
    · simp only [ne_eq, h, not_true_eq_false, decide_false]
      exact Prod.ext (by omega) (by omega)
    · simp only [ne_eq, h, not_false_eq_true, decide_true]
      exact Prod.ext (by omega) (by omega)

@[simp] private lemma paritySplitEquiv_false (ab : ℤ × ℤ) :
    paritySplitEquiv (false, ab) = (ab.1 + ab.2, ab.1 - ab.2) := rfl

@[simp] private lemma paritySplitEquiv_true (ab : ℤ × ℤ) :
    paritySplitEquiv (true, ab) = (ab.1 + ab.2 + 1, ab.1 - ab.2) := rfl

/-- Product-of-conjugates identity: for any absolutely summable `f : ℤ → ℂ`,
`∑_{(a, b) ∈ ℤ²} f(a) conj(f(b)) = ‖∑_{a ∈ ℤ} f(a)‖²`. -/
private lemma tsum_prod_mul_conj {f : ℤ → ℂ} (hf : Summable (fun a => ‖f a‖)) :
    (∑' ab : ℤ × ℤ, f ab.1 * starRingEnd ℂ (f ab.2)) = ((‖∑' a : ℤ, f a‖ ^ 2 : ℝ) : ℂ) := by
  have hfc : Summable (fun b : ℤ => ‖starRingEnd ℂ (f b)‖) := by
    simpa [Complex.norm_conj] using hf
  have hprod : Summable (fun ab : ℤ × ℤ => f ab.1 * starRingEnd ℂ (f ab.2)) :=
    Summable.of_norm_bounded (hf.mul_of_nonneg hfc (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      fun ab => by rw [norm_mul]
  have hmul : (∑' ab : ℤ × ℤ, f ab.1 * starRingEnd ℂ (f ab.2)) =
      (∑' a : ℤ, f a) * (∑' b : ℤ, starRingEnd ℂ (f b)) :=
    (hf.of_norm.tsum_mul_tsum hfc.of_norm hprod).symm
  rw [hmul, ← Complex.conj_tsum, Complex.mul_conj', Complex.ofReal_pow]

/-- Shifted holomorphic 1D theta summability: `k ↦ ‖exp(c π i τ (k + s)²)‖` is summable for `c > 0`. -/
private lemma summable_norm_theta1D {c : ℝ} (hc : 0 < c) (τ : UHP) (s : ℝ) :
    Summable (fun k : ℤ => ‖Complex.exp ((c : ℂ) * π * I * τ.1 * ((((k : ℝ) + s) ^ 2 : ℝ) : ℂ))‖) := by
  have hpos : 0 < c * π * τ.1.im := mul_pos (mul_pos hc pi_pos) τ.2
  refine (summable_exp_neg_mul_add_sq hpos s).congr fun k => ?_
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma conj_exp_theta1D (c : ℝ) (τ : UHP) (x : ℝ) :
    starRingEnd ℂ (Complex.exp ((c : ℂ) * π * I * τ.1 * ((x ^ 2 : ℝ) : ℂ))) =
      Complex.exp (-((c : ℂ) * π * I * starRingEnd ℂ τ.1 * ((x ^ 2 : ℝ) : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **Exact `SU(2)_1` Character Decomposition at `R = 1` (`Θ_1(τ) = |θ₃(2τ)|² + |θ₂(2τ)|²`):** -/
theorem narainTheta_at_one_eq_su2_level1 (τ : UHP) :
    narainTheta 1 τ = ((‖thetaEven τ‖ ^ 2 : ℝ) : ℂ) + ((‖thetaOdd τ‖ ^ 2 : ℝ) : ℂ) := by
  rw [narainTheta_eq_hL_hR one_ne_zero, ← paritySplitEquiv.tsum_eq]
  have hsumm : Summable (fun p : Bool × (ℤ × ℤ) =>
      Complex.exp (2 * π * I * τ.1 * (hL 1 (paritySplitEquiv p).1 (paritySplitEquiv p).2 : ℂ) -
        2 * π * I * starRingEnd ℂ τ.1 * (hR 1 (paritySplitEquiv p).1 (paritySplitEquiv p).2 : ℂ))) := by
    have hbase : Summable (fun nw : ℤ × ℤ =>
        Complex.exp (2 * π * I * τ.1 * (hL 1 nw.1 nw.2 : ℂ) -
          2 * π * I * starRingEnd ℂ τ.1 * (hR 1 nw.1 nw.2 : ℂ))) := by
      have hs := summable_narain_shifted zero_lt_one τ 0 0 (fun _ => 0)
      refine hs.congr fun nw => ?_
      simp only [add_zero, Complex.ofReal_zero, mul_zero]
      rw [neg_pi_quadC_narain_conformal one_ne_zero]
      congr 1; unfold hL hR; push_cast; ring
    exact paritySplitEquiv.summable_iff.mpr hbase
  rw [(hsumm.tsum_prod' (fun b => hsumm.comp_injective (Prod.mk_right_injective b))).trans
    (tsum_fintype _), Fintype.sum_bool, add_comm]
  congr 1
  · have hstep : (∑' ab : ℤ × ℤ,
        Complex.exp (2 * π * I * τ.1 * (hL 1 (paritySplitEquiv (false, ab)).1
            (paritySplitEquiv (false, ab)).2 : ℂ) -
          2 * π * I * starRingEnd ℂ τ.1 * (hR 1 (paritySplitEquiv (false, ab)).1
            (paritySplitEquiv (false, ab)).2 : ℂ))) =
        ∑' ab : ℤ × ℤ,
          Complex.exp (2 * π * I * τ.1 * (((ab.1 : ℝ) ^ 2 : ℝ) : ℂ)) *
            starRingEnd ℂ (Complex.exp (2 * π * I * τ.1 * (((ab.2 : ℝ) ^ 2 : ℝ) : ℂ))) := by
      refine tsum_congr fun ab => ?_
      have hc := conj_exp_theta1D 2 τ (ab.2 : ℝ)
      simp only [Complex.ofReal_ofNat] at hc
      rw [hc, ← Complex.exp_add]
      congr 1
      simp only [paritySplitEquiv_false, hL, hR, div_one, mul_one]
      push_cast; ring
    rw [hstep]
    have hf := summable_norm_theta1D two_pos τ 0
    simp only [Complex.ofReal_ofNat, add_zero] at hf
    exact tsum_prod_mul_conj hf
  · have hstep : (∑' ab : ℤ × ℤ,
        Complex.exp (2 * π * I * τ.1 * (hL 1 (paritySplitEquiv (true, ab)).1
            (paritySplitEquiv (true, ab)).2 : ℂ) -
          2 * π * I * starRingEnd ℂ τ.1 * (hR 1 (paritySplitEquiv (true, ab)).1
            (paritySplitEquiv (true, ab)).2 : ℂ))) =
        ∑' ab : ℤ × ℤ,
          Complex.exp (2 * π * I * τ.1 * ((((ab.1 : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)) *
            starRingEnd ℂ (Complex.exp (2 * π * I * τ.1 * ((((ab.2 : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ))) := by
      refine tsum_congr fun ab => ?_
      have hc := conj_exp_theta1D 2 τ ((ab.2 : ℝ) + 1 / 2)
      simp only [Complex.ofReal_ofNat] at hc
      rw [hc, ← Complex.exp_add]
      congr 1
      simp only [paritySplitEquiv_true, hL, hR, div_one, mul_one]
      push_cast; ring
    rw [hstep]
    have hf := summable_norm_theta1D two_pos τ (1 / 2)
    simp only [Complex.ofReal_ofNat] at hf
    exact tsum_prod_mul_conj hf

/-- Full `SU(2)_1` WZW character decomposition at `R = 1`:
`Z_CB(1, τ) = |χ₀(τ)|² + |χ₁(τ)|²` with `χ₀ = θ₃(2τ) / η(τ)` and `χ₁ = θ₂(2τ) / η(τ)`. -/
theorem compactBosonZ_at_one_eq_su2_level1 (τ : UHP) :
    compactBosonZ 1 τ =
      ((‖thetaEven τ / ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ) +
        ((‖thetaOdd τ / ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ) := by
  unfold compactBosonZ
  rw [narainTheta_at_one_eq_su2_level1, add_div]
  simp only [norm_div, div_pow, Complex.ofReal_div]

/-! ### 2D Free Dirac-Fermion / Doubled-Ising Bosonization at `R = √2` -/

/-- Standard Jacobi theta function `θ₃(τ) = ∑_{n ∈ ℤ} exp(π i τ n²)`. -/
def theta3 (τ : UHP) : ℂ :=
  ∑' n : ℤ, Complex.exp (π * I * τ.1 * (((n : ℝ) ^ 2 : ℝ) : ℂ))

/-- Standard Jacobi theta function `θ₄(τ) = ∑_{n ∈ ℤ} (-1)^n exp(π i τ n²)`. -/
def theta4 (τ : UHP) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (π * I * τ.1 * (((n : ℝ) ^ 2 : ℝ) : ℂ))

/-- Standard Jacobi theta function `θ₂(τ) = ∑_{n ∈ ℤ} exp(π i τ (n + 1/2)²)`. -/
def theta2 (τ : UHP) : ℂ :=
  ∑' n : ℤ, Complex.exp (π * I * τ.1 * ((((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ))

private lemma neg_one_zpow_even (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [_root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow]

private lemma neg_one_zpow_odd (k : ℤ) : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_even, zpow_one, one_mul]

/-- Even-parity pair projection identity: for any absolutely summable `f : ℤ → ℂ`,
`∑_{(k, w) ∈ ℤ²} f(k + w) conj(f(k - w)) = (1/2) (‖∑ f(a)‖² + ‖∑ (-1)^a f(a)‖²)`. -/
private lemma tsum_even_parity_pair {f : ℤ → ℂ} (hf : Summable (fun a => ‖f a‖)) :
    (∑' kw : ℤ × ℤ, f (kw.1 + kw.2) * starRingEnd ℂ (f (kw.1 - kw.2))) =
      (1 / 2 : ℂ) * (((‖∑' a : ℤ, f a‖ ^ 2 : ℝ) : ℂ) +
        ((‖∑' a : ℤ, (-1 : ℂ) ^ a * f a‖ ^ 2 : ℝ) : ℂ)) := by
  have hf_alt : Summable (fun a : ℤ => ‖(-1 : ℂ) ^ a * f a‖) := by
    refine hf.congr fun a => ?_
    rw [norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul]
  rw [← tsum_prod_mul_conj hf, ← tsum_prod_mul_conj hf_alt]
  have hs1 : Summable (fun ab : ℤ × ℤ => f ab.1 * starRingEnd ℂ (f ab.2)) :=
    (hf.mul_of_nonneg (by simpa [Complex.norm_conj] using hf)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded fun ab => by
        rw [norm_mul, Complex.norm_conj]
  have hs2 : Summable (fun ab : ℤ × ℤ =>
      ((-1 : ℂ) ^ ab.1 * f ab.1) * starRingEnd ℂ ((-1 : ℂ) ^ ab.2 * f ab.2)) := by
    refine Summable.of_norm_bounded hs1.norm fun ab => ?_
    simp [norm_zpow]
  rw [← hs1.tsum_add hs2, ← tsum_mul_left]
  conv_rhs => rw [← paritySplitEquiv.tsum_eq]
  have hcomb : Summable (fun p : Bool × (ℤ × ℤ) =>
      (1 / 2 : ℂ) *
        (f (paritySplitEquiv p).1 * starRingEnd ℂ (f (paritySplitEquiv p).2) +
          (-1 : ℂ) ^ (paritySplitEquiv p).1 * f (paritySplitEquiv p).1 *
            starRingEnd ℂ ((-1 : ℂ) ^ (paritySplitEquiv p).2 * f (paritySplitEquiv p).2))) :=
    paritySplitEquiv.summable_iff.mpr ((hs1.add hs2).mul_left _)
  rw [(hcomb.tsum_prod' (fun b => hcomb.comp_injective (Prod.mk_right_injective b))).trans
    (tsum_fintype _), Fintype.sum_bool]
  have htrue : (∑' kw : ℤ × ℤ,
      (1 / 2 : ℂ) *
        (f (paritySplitEquiv (true, kw)).1 * starRingEnd ℂ (f (paritySplitEquiv (true, kw)).2) +
          (-1 : ℂ) ^ (paritySplitEquiv (true, kw)).1 * f (paritySplitEquiv (true, kw)).1 *
            starRingEnd ℂ ((-1 : ℂ) ^ (paritySplitEquiv (true, kw)).2 *
              f (paritySplitEquiv (true, kw)).2))) = 0 := by
    have hzero : ∀ kw : ℤ × ℤ,
        (1 / 2 : ℂ) *
          (f (paritySplitEquiv (true, kw)).1 * starRingEnd ℂ (f (paritySplitEquiv (true, kw)).2) +
            (-1 : ℂ) ^ (paritySplitEquiv (true, kw)).1 * f (paritySplitEquiv (true, kw)).1 *
              starRingEnd ℂ ((-1 : ℂ) ^ (paritySplitEquiv (true, kw)).2 *
                f (paritySplitEquiv (true, kw)).2)) = 0 := fun kw => by
      simp only [paritySplitEquiv_true, map_mul, map_zpow₀, map_neg, map_one]
      have hsign : (-1 : ℂ) ^ (kw.1 + kw.2 + 1) * (-1 : ℂ) ^ (kw.1 - kw.2) = -1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show (kw.1 + kw.2 + 1) + (kw.1 - kw.2) = 2 * kw.1 + 1 by ring]
        exact neg_one_zpow_odd kw.1
      calc (1 / 2 : ℂ) * (f (kw.1 + kw.2 + 1) * starRingEnd ℂ (f (kw.1 - kw.2)) +
              (-1 : ℂ) ^ (kw.1 + kw.2 + 1) * f (kw.1 + kw.2 + 1) *
                ((-1 : ℂ) ^ (kw.1 - kw.2) * starRingEnd ℂ (f (kw.1 - kw.2))))
          = (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ (kw.1 + kw.2 + 1) * (-1 : ℂ) ^ (kw.1 - kw.2)) *
              (f (kw.1 + kw.2 + 1) * starRingEnd ℂ (f (kw.1 - kw.2))) := by ring
        _ = 0 := by rw [hsign]; ring
    simp_rw [hzero]
    simp
  rw [htrue, zero_add]
  refine (tsum_congr fun kw => ?_).symm
  simp only [paritySplitEquiv_false, map_mul, map_zpow₀, map_neg, map_one]
  have hsign : (-1 : ℂ) ^ (kw.1 + kw.2) * (-1 : ℂ) ^ (kw.1 - kw.2) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show (kw.1 + kw.2) + (kw.1 - kw.2) = 2 * kw.1 by ring]
    exact neg_one_zpow_even kw.1
  calc (1 / 2 : ℂ) * (f (kw.1 + kw.2) * starRingEnd ℂ (f (kw.1 - kw.2)) +
          (-1 : ℂ) ^ (kw.1 + kw.2) * f (kw.1 + kw.2) *
            ((-1 : ℂ) ^ (kw.1 - kw.2) * starRingEnd ℂ (f (kw.1 - kw.2))))
      = (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ (kw.1 + kw.2) * (-1 : ℂ) ^ (kw.1 - kw.2)) *
          (f (kw.1 + kw.2) * starRingEnd ℂ (f (kw.1 - kw.2))) := by ring
    _ = f (kw.1 + kw.2) * starRingEnd ℂ (f (kw.1 - kw.2)) := by rw [hsign]; ring

/-- The alternating half-integer theta sum `∑_{a ∈ ℤ} (-1)^a exp(π i τ (a + 1/2)²)` vanishes
identically by the involution `a ↦ -1 - a`. -/
private lemma tsum_alt_theta2_eq_zero (τ : UHP) :
    (∑' a : ℤ, (-1 : ℂ) ^ a * Complex.exp (π * I * τ.1 * ((((a : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ))) = 0 := by
  let S := ∑' a : ℤ, (-1 : ℂ) ^ a * Complex.exp (π * I * τ.1 * ((((a : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ))
  let inv : ℤ ≃ ℤ :=
    { toFun := fun a => -1 - a
      invFun := fun a => -1 - a
      left_inv := fun a => by dsimp only; omega
      right_inv := fun a => by dsimp only; omega }
  have hneg : S = -S := by
    change (∑' a : ℤ, _) = -(∑' a : ℤ, _)
    rw [← tsum_neg, ← inv.tsum_eq]
    refine tsum_congr fun a => ?_
    have hsq : ((((-1 - a : ℤ) : ℝ) + 1 / 2) ^ 2 : ℝ) = ((a : ℝ) + 1 / 2) ^ 2 := by
      push_cast; ring
    have hsign : (-1 : ℂ) ^ (-1 - a) = -((-1 : ℂ) ^ a) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_neg_one, zpow_neg,
        show (-1 : ℂ)⁻¹ = -1 by norm_num]
      have hself : ((-1 : ℂ) ^ a)⁻¹ = (-1 : ℂ) ^ a := by
        apply inv_eq_of_mul_eq_one_right
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul]
        exact neg_one_zpow_even a
      rw [hself]; ring
    simp only [inv, Equiv.coe_fn_mk, hsq, hsign, neg_mul]
  have h2S : (2 : ℂ) * S = 0 := by
    calc (2 : ℂ) * S = S + S := by ring
      _ = -S + S := by nth_rw 1 [hneg]
      _ = 0 := neg_add_cancel S
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

/-- Splitting `ℤ × ℤ` by parity of the first coordinate (`n = 2 k` vs `n = 2 k + 1`). -/
private def firstParityEquiv : Bool × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun p := match p.1 with
    | false => (2 * p.2.1, p.2.2)
    | true => (2 * p.2.1 + 1, p.2.2)
  invFun nw := (decide (nw.1 % 2 ≠ 0), (nw.1 / 2, nw.2))
  left_inv p := by
    rcases p with ⟨b, k, w⟩
    cases b <;> dsimp only <;> exact Prod.ext (by simp) (Prod.ext (by dsimp; omega) rfl)
  right_inv nw := by
    rcases nw with ⟨n, w⟩
    dsimp only
    by_cases h : n % 2 = 0
    · simp only [ne_eq, h, not_true_eq_false, decide_false]; exact Prod.ext (by omega) rfl
    · simp only [ne_eq, h, not_false_eq_true, decide_true]; exact Prod.ext (by omega) rfl

@[simp] private lemma firstParityEquiv_false (kw : ℤ × ℤ) :
    firstParityEquiv (false, kw) = (2 * kw.1, kw.2) := rfl

@[simp] private lemma firstParityEquiv_true (kw : ℤ × ℤ) :
    firstParityEquiv (true, kw) = (2 * kw.1 + 1, kw.2) := rfl

/-- **Exact 2D Free Dirac-Fermion / Doubled-Ising Bosonization at `R = √2`:**
For every modular parameter `τ ∈ ℍ`,
`Θ_{√2}(τ) = (1 / 2) (|θ₃(τ)|² + |θ₄(τ)|² + |θ₂(τ)|²)`. -/
theorem narainTheta_at_sqrt2_dirac_fermion (τ : UHP) :
    narainTheta (Real.sqrt 2) τ =
      (1 / 2 : ℂ) * (((‖theta3 τ‖ ^ 2 : ℝ) : ℂ) + ((‖theta4 τ‖ ^ 2 : ℝ) : ℂ) +
        ((‖theta2 τ‖ ^ 2 : ℝ) : ℂ)) := by
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2ne : Real.sqrt 2 ≠ 0 := hs2pos.ne'
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [narainTheta_eq_hL_hR hs2ne, ← firstParityEquiv.tsum_eq]
  have hsumm : Summable (fun p : Bool × (ℤ × ℤ) =>
      Complex.exp (2 * π * I * τ.1 *
          (hL (Real.sqrt 2) (firstParityEquiv p).1 (firstParityEquiv p).2 : ℂ) -
        2 * π * I * starRingEnd ℂ τ.1 *
          (hR (Real.sqrt 2) (firstParityEquiv p).1 (firstParityEquiv p).2 : ℂ))) := by
    have hbase : Summable (fun nw : ℤ × ℤ =>
        Complex.exp (2 * π * I * τ.1 * (hL (Real.sqrt 2) nw.1 nw.2 : ℂ) -
          2 * π * I * starRingEnd ℂ τ.1 * (hR (Real.sqrt 2) nw.1 nw.2 : ℂ))) := by
      have hs := summable_narain_shifted hs2pos τ 0 0 (fun _ => 0)
      refine hs.congr fun nw => ?_
      simp only [add_zero, Complex.ofReal_zero, mul_zero]
      rw [neg_pi_quadC_narain_conformal hs2ne]
      congr 1; unfold hL hR; push_cast; ring
    exact firstParityEquiv.summable_iff.mpr hbase
  rw [(hsumm.tsum_prod' (fun b => hsumm.comp_injective (Prod.mk_right_injective b))).trans
    (tsum_fintype _), Fintype.sum_bool, add_comm]
  have hEven : (∑' kw : ℤ × ℤ,
      Complex.exp (2 * π * I * τ.1 *
          (hL (Real.sqrt 2) (firstParityEquiv (false, kw)).1 (firstParityEquiv (false, kw)).2 : ℂ) -
        2 * π * I * starRingEnd ℂ τ.1 *
          (hR (Real.sqrt 2) (firstParityEquiv (false, kw)).1 (firstParityEquiv (false, kw)).2 : ℂ))) =
      (1 / 2 : ℂ) * (((‖theta3 τ‖ ^ 2 : ℝ) : ℂ) + ((‖theta4 τ‖ ^ 2 : ℝ) : ℂ)) := by
    trans (∑' kw : ℤ × ℤ,
        Complex.exp (π * I * τ.1 * ((((kw.1 + kw.2 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)) *
          starRingEnd ℂ (Complex.exp (π * I * τ.1 * ((((kw.1 - kw.2 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ))))
    · refine tsum_congr fun kw => ?_
      have hc := conj_exp_theta1D 1 τ ((kw.1 - kw.2 : ℤ) : ℝ)
      simp only [Complex.ofReal_one, one_mul] at hc
      rw [hc, ← Complex.exp_add]
      congr 1
      have hL_eq : hL (Real.sqrt 2) (2 * kw.1) kw.2 = (((kw.1 + kw.2 : ℤ) : ℝ) ^ 2) / 2 := by
        unfold hL; push_cast; field_simp [hs2ne]; rw [hs2sq]; ring
      have hR_eq : hR (Real.sqrt 2) (2 * kw.1) kw.2 = (((kw.1 - kw.2 : ℤ) : ℝ) ^ 2) / 2 := by
        unfold hR; push_cast; field_simp [hs2ne]; rw [hs2sq]; ring
      simp only [firstParityEquiv_false, hL_eq, hR_eq]
      push_cast; ring
    · have hf := summable_norm_theta1D one_pos τ 0
      simp only [Complex.ofReal_one, one_mul, add_zero] at hf
      exact tsum_even_parity_pair hf
  have hOdd : (∑' kw : ℤ × ℤ,
      Complex.exp (2 * π * I * τ.1 *
          (hL (Real.sqrt 2) (firstParityEquiv (true, kw)).1 (firstParityEquiv (true, kw)).2 : ℂ) -
        2 * π * I * starRingEnd ℂ τ.1 *
          (hR (Real.sqrt 2) (firstParityEquiv (true, kw)).1 (firstParityEquiv (true, kw)).2 : ℂ))) =
      (1 / 2 : ℂ) * ((‖theta2 τ‖ ^ 2 : ℝ) : ℂ) := by
    trans (∑' kw : ℤ × ℤ,
        Complex.exp (π * I * τ.1 * (((((kw.1 + kw.2 : ℤ) : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)) *
          starRingEnd ℂ (Complex.exp (π * I * τ.1 *
            (((((kw.1 - kw.2 : ℤ) : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ))))
    · refine tsum_congr fun kw => ?_
      have hc := conj_exp_theta1D 1 τ (((kw.1 - kw.2 : ℤ) : ℝ) + 1 / 2)
      simp only [Complex.ofReal_one, one_mul] at hc
      rw [hc, ← Complex.exp_add]
      congr 1
      have hL_eq : hL (Real.sqrt 2) (2 * kw.1 + 1) kw.2 =
          ((((kw.1 + kw.2 : ℤ) : ℝ) + 1 / 2) ^ 2) / 2 := by
        unfold hL; push_cast; field_simp [hs2ne]; rw [hs2sq]; ring
      have hR_eq : hR (Real.sqrt 2) (2 * kw.1 + 1) kw.2 =
          ((((kw.1 - kw.2 : ℤ) : ℝ) + 1 / 2) ^ 2) / 2 := by
        unfold hR; push_cast; field_simp [hs2ne]; rw [hs2sq]; ring
      simp only [firstParityEquiv_true, hL_eq, hR_eq]
      push_cast; ring
    · have hf := summable_norm_theta1D one_pos τ (1 / 2)
      simp only [Complex.ofReal_one, one_mul] at hf
      rw [tsum_even_parity_pair hf, tsum_alt_theta2_eq_zero]
      simp [theta2]
  rw [hEven, hOdd]
  ring

/-- Full Dirac-fermion / doubled-Ising bosonization of `Z_CB(√2, τ)`:
`Z_CB(√2, τ) = (1 / 2) (|θ₃(τ) / η(τ)|² + |θ₄(τ) / η(τ)|² + |θ₂(τ) / η(τ)|²)`. -/
theorem compactBosonZ_at_sqrt2_dirac_fermion (τ : UHP) :
    compactBosonZ (Real.sqrt 2) τ =
      (1 / 2 : ℂ) * (((‖theta3 τ / ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ) +
        ((‖theta4 τ / ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ) +
        ((‖theta2 τ / ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ)) := by
  unfold compactBosonZ
  rw [narainTheta_at_sqrt2_dirac_fermion, mul_div_assoc, add_div, add_div]
  simp only [norm_div, div_pow, Complex.ofReal_div]

/-! ### Master Summary Theorem -/

/-- **Master Summary Theorem for the 2D `c = 1` Compact Boson CFT:**
Packages the Narain Hodge metric, exact T-duality, full `SL(2, ℤ)` modular invariance,
`ℤ_N` momentum gauging (`R ↦ R / N`), non-invertible self-duality at `R = √N`, `SU(2)_1` WZW
enhancement and character decomposition at `R = 1`, Dirac-fermion bosonization at `R = √2`,
and non-vanishing at `τ = i`. -/
theorem compact_boson_cft_duality_master :
    (∀ {R : ℝ}, 0 < R → IsHodgeMetric s2xs2Form (narainMetric R)) ∧
    (∀ {R : ℝ}, 0 < R → ∀ τ : UHP, compactBosonZ (1 / R) τ = compactBosonZ R τ) ∧
    (∀ {R : ℝ}, 0 < R → ∀ (γ : SL2Z) (τ : UHP),
      compactBosonZ R (sl2Act γ τ) = compactBosonZ R τ) ∧
    (∀ {R : ℝ}, 0 < R → ∀ (τ : UHP) (N : ℕ) [NeZero N] (a b : ZMod N),
      compactBosonZTwisted R (sl2Act sl2S τ) N (-b) a = compactBosonZTwisted R τ N a b) ∧
    (∀ {R : ℝ}, 0 < R → ∀ (τ : UHP) (N : ℕ) [NeZero N],
      (1 / (N : ℂ)) * ∑ a : ZMod N, ∑ b : ZMod N, compactBosonZTwisted R τ N a b =
        compactBosonZ (R / (N : ℝ)) τ) ∧
    (∀ (τ : UHP) (N : ℕ) [NeZero N],
      (1 / (N : ℂ)) * ∑ a : ZMod N, ∑ b : ZMod N, compactBosonZTwisted (Real.sqrt N) τ N a b =
        compactBosonZ (Real.sqrt N) τ) ∧
    (∀ {R : ℝ}, 0 < R → ((∃ n w : ℤ, hL R n w = 1 ∧ hR R n w = 0) ↔ R = 1)) ∧
    (∀ n w : ℤ,
      ((hL 1 n w = 1 ∧ hR 1 n w = 0) ↔ (n = 1 ∧ w = 1) ∨ (n = -1 ∧ w = -1)) ∧
      ((hL 1 n w = 0 ∧ hR 1 n w = 1) ↔ (n = 1 ∧ w = -1) ∨ (n = -1 ∧ w = 1))) ∧
    (∀ τ : UHP,
      narainTheta 1 τ = ((‖thetaEven τ‖ ^ 2 : ℝ) : ℂ) + ((‖thetaOdd τ‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ τ : UHP,
      narainTheta (Real.sqrt 2) τ =
        (1 / 2 : ℂ) * (((‖theta3 τ‖ ^ 2 : ℝ) : ℂ) + ((‖theta4 τ‖ ^ 2 : ℝ) : ℂ) +
          ((‖theta2 τ‖ ^ 2 : ℝ) : ℂ))) ∧
    (∀ {R : ℝ}, 0 < R → compactBosonZ R uhpI ≠ 0) :=
  ⟨fun hR => isHodgeMetric_narainMetric hR,
   fun hR τ => compactBosonZ_t_duality hR τ,
   fun hR γ τ => compactBosonZ_sl2_invariant hR γ τ,
   fun hR τ N _ a b => compactBosonZTwisted_S_duality hR τ N a b,
   fun hR τ N _ => compactBosonZ_gauging_zN hR τ N,
   fun τ N _ => compactBosonZ_self_dual_sqrt_N τ N,
   fun hR => su2_currents_iff_radius_one hR,
   fun n w => ⟨su2_left_currents_at_one n w, su2_right_currents_at_one n w⟩,
   narainTheta_at_one_eq_su2_level1,
   narainTheta_at_sqrt2_dirac_fermion,
   fun hR => compactBosonZ_uhpI_ne_zero hR⟩

end

end EverythingIsALie.GeneralizedSymmetries.CompactBoson
