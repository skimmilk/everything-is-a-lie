/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.Cobordism.HirzebruchMultiplicativeSequences
import SymmetryPhysics.Topology.Cobordism.ConcreteManifoldsChernWeil4D
import SymmetryPhysics.Topology.DiracEta.VanDerBlijSpinCIndex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Local Index-Density Vanishing for Flat Bundles and `(4k + 2)` / Odd Bulk Dimensions

Unconditional Chern–Weil and Hirzebruch formal-power-series proofs explaining precisely when the
bulk local index density `Â(R) ∧ ch(F)` in the Atiyah–Patodi–Singer index theorem vanishes:

1. **Flat-bundle Chern character vanishing (`F = 0`):**
   - For any matrix curvature `F : Matrix ι ι A` over a commutative `ℚ`-algebra `A` (modeling the
     even-degree differential-form algebra `Ω^{2*}(W)`), `chernCharMat F = ∑_{k ≥ 0} (1/k!) tr(F^k) T^k`
     has degree-0 term `rk(E) = card ι`.
   - When `F = 0`, every positive-degree component `ch_k(0) = 0` (`k ≥ 1`), so `ch(0) - rk(E) = 0`
     and the twisted-minus-untwisted local index density `Â(R) ∧ (ch(0) - rk(E))` vanishes
     identically in every degree.
2. **All-degree parity of `Â(R)` (`4k + 2` bulk dimensions):**
   - Proves by strong induction for **all** `k : ℕ` that `coeff (2k + 1) Q_Ahat = 0` and hence
     `coeff (2k + 1) (mulSeq Q_Ahat xs) = 0` for arbitrary Pontryagin roots `xs`.
   - Therefore, the `(4k + 2)`-form component of `Â(R)` (and of `Â(R) ∧ ch(0)` for any flat bundle,
     e.g. `6D` `Spin-ℤ_m` manifolds bounding `5D` lens spaces like `ℝℙ⁵`) vanishes identically.
   - In every odd bulk dimension `2m + 1` (e.g. `3D` bounding `ℝℙ²`, `5D` bounding `ℝℙ⁴`), every
     even-degree characteristic form vanishes identically.
3. **Sharp `4D` non-vanishing contrast (`ℂℙ²` and `K3`):**
   - In bulk dimension `4` (`4k` with `k = 1`), `Â₁ = -p₁ / 24` does **not** vanish:
     on Fubini–Study `ℂℙ²(c)` (`c > 0`), `∫ Â₁ = -1/8 ∉ ℤ`; on `K3`, `∫ Â₁ = 2 ≠ 0`.
   - For a non-flat line bundle (`F = !![c]`, `c ≠ 0`), `ch(F) - rk(E) ≠ 0`.
-/

namespace SymmetryPhysics.Topology.DiracEta.APSBordismEta

open PowerSeries Matrix
open SymmetryPhysics.Topology.Hirzebruch
open SymmetryPhysics.Topology.Curvature4D
open SymmetryPhysics.Topology.VanDerBlij
open scoped BigOperators

noncomputable section

/-! ## Part 1: Matrix Chern Character and Flat-Bundle Vanishing -/

section MatrixChernWeil

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Formal Chern character power series `ch(F) = ∑_{k ≥ 0} (1 / k!) tr(F^k) T^k` of a bundle
curvature matrix `F : Matrix ι ι A` (where `T` tracks form-degree `2`). -/
def chernCharMat {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι A) : PowerSeries A :=
  PowerSeries.mk fun k => (1 / (Nat.factorial k : ℚ)) • Matrix.trace (F ^ k)

/-- Reduced Chern character `ch(F) - rk(E)` measuring the departure from a trivial/flat bundle. -/
def reducedChernCharMat {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι A) :
    PowerSeries A :=
  chernCharMat F - PowerSeries.C (Fintype.card ι : A)

@[simp]
theorem coeff_chernCharMat {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι A) (k : ℕ) :
    coeff k (chernCharMat F) = (1 / (Nat.factorial k : ℚ)) • Matrix.trace (F ^ k) := by
  simp [chernCharMat]

@[simp]
theorem coeff_zero_chernCharMat {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι A) :
    coeff 0 (chernCharMat F) = (Fintype.card ι : A) := by
  simp [chernCharMat, Matrix.trace_one]

/-- **Flat-Bundle Positive-Degree Vanishing:**
For any flat connection (`F = 0`), every positive-degree Chern character component `ch_k(0)` (`k ≥ 1`)
vanishes identically. -/
theorem flat_bundle_chernChar_pos_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) :
    coeff k (chernCharMat (0 : Matrix ι ι A)) = 0 := by
  rw [coeff_chernCharMat, zero_pow (by omega : k ≠ 0), Matrix.trace_zero, smul_zero]

/-- For a flat connection (`F = 0`), `ch(0) = rk(E)` is concentrated strictly in degree `0`. -/
theorem flat_bundle_chernChar_eq_rank {ι : Type*} [Fintype ι] [DecidableEq ι] :
    chernCharMat (0 : Matrix ι ι A) = PowerSeries.C (Fintype.card ι : A) := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    rw [flat_bundle_chernChar_pos_zero (Nat.succ_le_succ (Nat.zero_le m)), PowerSeries.coeff_C,
      if_neg (Nat.succ_ne_zero m)]

/-- For a flat connection (`F = 0`), the reduced Chern character `ch(0) - rk(E)` vanishes identically. -/
theorem flat_bundle_reducedChernChar_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    reducedChernCharMat (0 : Matrix ι ι A) = 0 := by
  rw [reducedChernCharMat, flat_bundle_chernChar_eq_rank, sub_self]

omit [Algebra ℚ A] in
/-- Block-diagonal power lemma for direct sums of vector bundles with connections. -/
private lemma fromBlocks_zero_pow {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (F₁ : Matrix ι₁ ι₁ A) (F₂ : Matrix ι₂ ι₂ A) (k : ℕ) :
    (Matrix.fromBlocks F₁ 0 0 F₂) ^ k = Matrix.fromBlocks (F₁ ^ k) 0 0 (F₂ ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp [pow_succ]

/-- Direct-sum additivity of the Chern character: `ch(F₁ ⊕ F₂) = ch(F₁) + ch(F₂)`. -/
theorem chernCharMat_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (F₁ : Matrix ι₁ ι₁ A) (F₂ : Matrix ι₂ ι₂ A) :
    chernCharMat (Matrix.fromBlocks F₁ 0 0 F₂) = chernCharMat F₁ + chernCharMat F₂ := by
  ext k
  have htr : (Matrix.fromBlocks (F₁ ^ k) (0 : Matrix ι₁ ι₂ A) (0 : Matrix ι₂ ι₁ A) (F₂ ^ k)).trace =
      (F₁ ^ k).trace + (F₂ ^ k).trace := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  simp only [map_add, coeff_chernCharMat, fromBlocks_zero_pow, htr, smul_add]

/-- Total twisted Dirac local index density `Â(R) ∧ ch(F)` in `PowerSeries A`. -/
def twistedDiracDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List A) (F : Matrix ι ι A) : PowerSeries A :=
  mulSeq Q_Ahat xs * chernCharMat F

/-- Twisted-minus-untwisted local index density `Â(R) ∧ (ch(F) - rk(E))`. -/
def twistedMinusUntwistedDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List A) (F : Matrix ι ι A) : PowerSeries A :=
  mulSeq Q_Ahat xs * reducedChernCharMat F

/-- **Flat-Bundle Twisted-Minus-Untwisted Local-Anomaly Vanishing:**
For any Riemannian curvature roots `xs` and any flat bundle (`F = 0`), the difference
`Â(R) ∧ (ch(F) - rk(E))` vanishes identically in every degree, and
`Â(R) ∧ ch(0) = rk(E) · Â(R)`. -/
theorem flat_bundle_twisted_minus_untwisted_density_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List A) :
    twistedMinusUntwistedDensity xs (0 : Matrix ι ι A) = 0 ∧
    ∀ m : ℕ, coeff m (twistedDiracDensity xs (0 : Matrix ι ι A)) =
      (Fintype.card ι : A) * coeff m (mulSeq Q_Ahat xs) := by
  refine ⟨by rw [twistedMinusUntwistedDensity, flat_bundle_reducedChernChar_zero, mul_zero], fun m => ?_⟩
  rw [twistedDiracDensity, flat_bundle_chernChar_eq_rank, mul_comm, PowerSeries.coeff_C_mul]

/-- Non-flatness counterexample: for a rank-1 bundle over `ℚ` with curvature `F = !![c]` (`c ≠ 0`),
both `ch₁(F) = c ≠ 0` and `ch₂(F) = c² / 2 ≠ 0`, so `ch(F) - rk(E) ≠ 0`. -/
theorem nonflat_line_bundle_reducedChernChar_ne_zero {c : ℚ} (hc : c ≠ 0) :
    let F : Matrix (Fin 1) (Fin 1) ℚ := !![c]
    coeff 1 (reducedChernCharMat F) = c ∧
    coeff 2 (reducedChernCharMat F) = c ^ 2 / 2 ∧
    reducedChernCharMat F ≠ 0 := by
  intro F
  have h1 : coeff 1 (reducedChernCharMat F) = c := by
    simp [reducedChernCharMat, F, Matrix.trace, Matrix.diag, Nat.factorial]
  have h2 : coeff 2 (reducedChernCharMat F) = c ^ 2 / 2 := by
    have hF2 : F ^ 2 = !![c ^ 2] := by
      rw [sq]; ext i j; fin_cases i; fin_cases j; simp [F, Matrix.mul_apply, sq]
    simp [reducedChernCharMat, hF2, Matrix.trace, Matrix.diag, Nat.factorial]
    ring
  refine ⟨h1, h2, fun h0 => hc ?_⟩
  have := congrArg (coeff 1) h0
  rw [h1, map_zero] at this
  exact this

end MatrixChernWeil

/-! ## Part 2: All-Degree Parity of `Â(R)` and Vanishing in `4k + 2` and Odd Bulk Dimensions -/

/-- **All-Degree Evenness of `Q_Ahat`:**
Every odd-index Taylor coefficient of `Q_Ahat(x) = (x / 2) / sinh(x / 2)` vanishes identically. -/
theorem Q_Ahat_odd_coeff_eq_zero : ∀ n : ℕ, Odd n → coeff n Q_Ahat = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hodd
    have hmul : coeff n (Q_Ahat * sinhcSeries (1 / 2)) = 0 := by
      rw [Q_Ahat_mul_sinhcHalf, PowerSeries.coeff_one, if_neg (by rcases hodd with ⟨k, rfl⟩; omega)]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
    rw [Finset.sum_range_succ] at hmul
    have hrest : ∑ k ∈ Finset.range n, coeff k Q_Ahat * coeff (n - k) (sinhcSeries (1 / 2)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rcases Nat.even_or_odd k with hk_ev | hk_od
      · have hnk_od : Odd (n - k) := by
          rcases hodd with ⟨a, rfl⟩; rcases hk_ev with ⟨b, rfl⟩
          exact ⟨a - b, by omega⟩
        rw [coeff_sinhcSeries, if_neg (Nat.not_even_iff_odd.mpr hnk_od), mul_zero]
      · rw [ih k hkn hk_od, zero_mul]
    rw [hrest, zero_add, Nat.sub_self, coeff_sinhcSeries] at hmul
    simpa [Nat.factorial] using hmul

/-- The product of two even formal power series has zero odd coefficients. -/
private lemma coeff_mul_odd_eq_zero {A : Type*} [CommRing A] {P Q : PowerSeries A}
    (hP : ∀ n, Odd n → coeff n P = 0) (hQ : ∀ n, Odd n → coeff n Q = 0)
    {n : ℕ} (hn : Odd n) : coeff n (P * Q) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · have hnk_od : Odd (n - k) := by
      rcases hn with ⟨a, rfl⟩; rcases hk_ev with ⟨b, rfl⟩
      exact ⟨a - b, by omega⟩
    rw [hQ (n - k) hnk_od, mul_zero]
  · rw [hP k hk_od, zero_mul]

/-- **All-Degree Evenness of `Â(R)`:**
For any commutative `ℚ`-algebra `A` and any finite list of Pontryagin curvature roots `xs`,
every odd coefficient `coeff (2k + 1) (mulSeq Q_Ahat xs)` vanishes identically. -/
theorem mulSeq_Q_Ahat_odd_coeff_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (xs : List A) : ∀ n : ℕ, Odd n → coeff n (mulSeq Q_Ahat xs) = 0 := by
  induction xs with
  | nil =>
    intro n hn
    rw [mulSeq_nil, PowerSeries.coeff_one, if_neg (by rcases hn with ⟨k, rfl⟩; omega)]
  | cons a tl ih =>
    intro n hn
    rw [mulSeq_cons]
    refine coeff_mul_odd_eq_zero (fun m hm => ?_) ih hn
    rw [coeff_scaleSeries, Q_Ahat_odd_coeff_eq_zero m hm, zero_smul]

/-- Extracts the differential-form component of real degree `d` from an even-degree characteristic
power series `P` (in which `T^m` has differential-form degree `2m`). -/
def formDegreeComponent {A : Type*} [CommRing A] (d : ℕ) (P : PowerSeries A) : A :=
  if Even d then coeff (d / 2) P else 0

/-- **Vanishing of `Â(R)` in Every `(4k + 2)` Bulk Dimension:**
Because `Â(R)` is concentrated strictly in differential-form degrees `0 (mod 4)`, its
`(4k + 2)`-form component vanishes identically for every `k : ℕ` (in particular in dimension `6`,
bounding `5`-manifolds such as `ℝℙ⁵` and `L₅(m; w)`). -/
theorem aHat_vanishes_in_dim_4k_add_2 {A : Type*} [CommRing A] [Algebra ℚ A]
    (xs : List A) (k : ℕ) :
    formDegreeComponent (4 * k + 2) (mulSeq Q_Ahat xs) = 0 := by
  unfold formDegreeComponent
  have hev : Even (4 * k + 2) := ⟨2 * k + 1, by omega⟩
  have hdiv : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  rw [if_pos hev, hdiv]
  exact mulSeq_Q_Ahat_odd_coeff_eq_zero xs (2 * k + 1) ⟨k, rfl⟩

/-- **Flat-Bundle Twisted `Â`-Density Vanishing in Every `(4k + 2)` Bulk Dimension:**
For any flat bundle (`F = 0`, e.g. a `ℤ_m` or `Spin-ℤ₄` bundle), the `(4k + 2)`-form component of
`Â(R) ∧ ch(0)` vanishes identically for every `k : ℕ` (including `6D` bounding `5D` lens spaces). -/
theorem flat_twisted_aHat_vanishes_in_dim_4k_add_2 {A : Type*} [CommRing A] [Algebra ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (xs : List A) (k : ℕ) :
    formDegreeComponent (4 * k + 2) (twistedDiracDensity xs (0 : Matrix ι ι A)) = 0 := by
  unfold formDegreeComponent
  have hev : Even (4 * k + 2) := ⟨2 * k + 1, by omega⟩
  have hdiv : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  rw [if_pos hev, hdiv, (flat_bundle_twisted_minus_untwisted_density_zero (ι := ι) xs).2,
    mulSeq_Q_Ahat_odd_coeff_eq_zero xs (2 * k + 1) ⟨k, rfl⟩, mul_zero]

/-- **Odd-Dimensional Vanishing of Even-Degree Characteristic Forms:**
Every characteristic form `P` built from curvature 2-forms has zero `(2m + 1)`-form component
(e.g. `3D` bulk bounding `2D` `ℝℙ²` for `Pin⁻`, and `5D` bulk bounding `4D` `ℝℙ⁴` for `Pin⁺`). -/
theorem even_char_form_vanishes_in_odd_dim {A : Type*} [CommRing A]
    (P : PowerSeries A) (m : ℕ) :
    formDegreeComponent (2 * m + 1) P = 0 := by
  unfold formDegreeComponent
  rw [if_neg (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]

/-- Explicit dimension-6 (`ℝℙ⁵`), dimension-5 (`ℝℙ⁴`), and dimension-3 (`ℝℙ²`) vanishing corollaries. -/
theorem local_index_density_vanishes_dim_6_5_3 {A : Type*} [CommRing A] [Algebra ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (xs : List A) (F : Matrix ι ι A) :
    formDegreeComponent 6 (mulSeq Q_Ahat xs) = 0 ∧
    formDegreeComponent 6 (twistedDiracDensity xs (0 : Matrix ι ι A)) = 0 ∧
    formDegreeComponent 5 (twistedDiracDensity xs F) = 0 ∧
    formDegreeComponent 3 (twistedDiracDensity xs F) = 0 :=
  ⟨aHat_vanishes_in_dim_4k_add_2 xs 1,
   flat_twisted_aHat_vanishes_in_dim_4k_add_2 xs 1,
   even_char_form_vanishes_in_odd_dim _ 2,
   even_char_form_vanishes_in_odd_dim _ 1⟩

/-! ## Part 3: Sharp `4D` Non-Vanishing Contrast (`ℂℙ²` and `K3`) -/

/-- In bulk dimension `4`, `Â(R)` does NOT vanish in general: its 4-form component is
`Â₁(p₁) = -(1/24) p₁`. -/
theorem aHat_dim_4_eq_AHatPoly1 {A : Type*} [CommRing A] [Algebra ℚ A] (xs : List A) :
    formDegreeComponent 4 (mulSeq Q_Ahat xs) = AHatPoly1 (pontryaginClass 1 xs) := by
  unfold formDegreeComponent
  rw [if_pos (by decide : Even 4)]
  exact (mulSeq_Q_Ahat_coeffs xs).2.2.1

/-- **Concrete `4D` Non-Vanishing / Non-Integrality Contrast (`ℂℙ²` and `K3`):**
1. On Fubini–Study `ℂℙ²(c)` (`c > 0`), the local `Â₁` integral equals `-(p₁ · Vol)/24 = -1/8`,
   which is both **nonzero** and **non-integer** (`-1/8 ∉ ℤ`).
2. On `K3`, the signature is `σ(K3) = -16`, `p₁(K3) = 3 σ(K3) = -48`, and `Â₁(-48) = 2 ≠ 0`
   (matching `VanDerBlij.k3Form_aHat`). -/
theorem four_dim_aHat_nonzero_contrast (c : ℝ) (hc : 0 < c) :
    -(pontryagin1Density4D (riemannCP2 c) * volCP2 c) / 24 = -(1 / 8 : ℝ) ∧
    (¬ ∃ k : ℤ, -(pontryagin1Density4D (riemannCP2 c) * volCP2 c) / 24 = (k : ℝ)) ∧
    (AHatPoly1 (3 * (latticeSignature k3Form : ℚ)) = (2 : ℚ) ∧
      AHatPoly1 (3 * (latticeSignature k3Form : ℚ)) ≠ 0) := by
  have hcp2 : -(pontryagin1Density4D (riemannCP2 c) * volCP2 c) / 24 = -(1 / 8 : ℝ) := by
    rw [(chern_weil_CP2 c hc).2.2.2.2.2.2.1]; norm_num
  have hnotint : ¬ ∃ k : ℤ, -(pontryagin1Density4D (riemannCP2 c) * volCP2 c) / 24 = (k : ℝ) := by
    rw [hcp2]
    rintro ⟨k, hk⟩
    have h8 : (-1 : ℤ) = 8 * k := by
      exact_mod_cast (show (-1 : ℝ) = ((8 * k : ℤ) : ℝ) by push_cast; linarith)
    omega
  have hk3 : AHatPoly1 (3 * (latticeSignature k3Form : ℚ)) = (2 : ℚ) := by
    rw [k3Form_signature]; unfold AHatPoly1; norm_num
  exact ⟨hcp2, hnotint, hk3, by rw [hk3]; norm_num⟩

end

end SymmetryPhysics.Topology.DiracEta.APSBordismEta
