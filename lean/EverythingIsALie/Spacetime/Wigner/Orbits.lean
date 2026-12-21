/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Wigner's Classification of Lorentz Orbits and Little Groups via `SL(2, ℂ)`

1. **Spinor–Hermitian Correspondence:** `ℝ`-linear bijection `pauliMat`/`fromPauliMat` between
   `Momentum := Fin 4 → ℝ` and `2 × 2` Hermitian matrices (`det = minkNormSq`, `tr = 2 p₀`).
2. **`SL(2, ℂ)` Spinor Action:** `MulAction SL2C Momentum` preserving `minkNormSq` and the
   future/past causal cones, with double-cover kernel `{±1}`.
3. **Exhaustive Orbit Classification:** Constructive `SL(2, ℂ)` transitivity for all six Wigner
   orbit classes and exact orbit equivalence `sl2Act_same_orbit_iff`.
4. **Exact Little Groups:** Massive → `SU(2)` (spin); massless → double cover of `ISO(2) = U(1) ⋉ ℂ`
   (helicity); tachyonic → `SU(1, 1)`; zero → `SL(2, ℂ)`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open Complex Matrix
open scoped Matrix
noncomputable section

/-! ### Section 1: Minkowski 4-Momentum & Spinor-Hermitian Correspondence -/

/-- Minkowski 4-momentum `p = (p₀, p₁, p₂, p₃) ∈ ℝ⁴` with signature `(+,-,-,-)`. -/
abbrev Momentum := Fin 4 → ℝ
/-- Minkowski inner product `p · q = p₀ q₀ - p₁ q₁ - p₂ q₂ - p₃ q₃`. -/
def minkDot (p q : Momentum) : ℝ := p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3
/-- Squared Minkowski norm (invariant mass squared) `p² = p₀² - p₁² - p₂² - p₃²`. -/
def minkNormSq (p : Momentum) : ℝ := minkDot p p
lemma minkNormSq_eq (p : Momentum) : minkNormSq p = p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 := by
  unfold minkNormSq minkDot; ring
lemma minkNormSq_neg (p : Momentum) : minkNormSq (-p) = minkNormSq p := by
  simp only [minkNormSq_eq, Pi.neg_apply]; ring

/-- Weyl/Pauli Hermitian `2 × 2` matrix `p_μ σ^μ` associated to a 4-momentum `p`. -/
def pauliMat (p : Momentum) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((p 0 + p 3 : ℝ) : ℂ), (p 1 : ℂ) - (p 2 : ℂ) * I;
     (p 1 : ℂ) + (p 2 : ℂ) * I, ((p 0 - p 3 : ℝ) : ℂ)]

/-- Explicit inverse recovering a 4-momentum from a `2 × 2` Hermitian matrix. -/
def fromPauliMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Momentum :=
  ![(M 0 0 + M 1 1).re / 2, (M 0 1).re, -(M 0 1).im, (M 0 0 - M 1 1).re / 2]

theorem pauliMat_isHermitian (p : Momentum) : (pauliMat p)ᴴ = pauliMat p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, conjTranspose_apply, Complex.ext_iff]
theorem pauliMat_det (p : Momentum) : (pauliMat p).det = (minkNormSq p : ℂ) := by
  rw [pauliMat, Matrix.det_fin_two, minkNormSq_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast; linear_combination (p 2 : ℂ) ^ 2 * Complex.I_sq
theorem pauliMat_trace (p : Momentum) : (pauliMat p).trace = (2 * p 0 : ℂ) := by
  simp [pauliMat, Matrix.trace_fin_two]; ring
theorem fromPauliMat_pauliMat (p : Momentum) : fromPauliMat (pauliMat p) = p := by
  ext i; fin_cases i <;> simp [fromPauliMat, pauliMat]
theorem pauliMat_fromPauliMat {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Mᴴ = M) :
    pauliMat (fromPauliMat M) = M := by
  have hdiag (k : Fin 2) : (M k k).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hM k) k); simp [conjTranspose_apply] at h; linarith
  have h10 : M 1 0 = star (M 0 1) := by simpa [conjTranspose_apply] using (congr_fun (congr_fun hM 1) 0).symm
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [pauliMat, fromPauliMat, hdiag 0, hdiag 1, h10]) <;> ring
theorem pauliMat_add (p q : Momentum) : pauliMat (p + q) = pauliMat p + pauliMat q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat] <;> ring
theorem pauliMat_smul (c : ℝ) (p : Momentum) : pauliMat (c • p) = (c : ℂ) • pauliMat p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat] <;> ring
theorem pauliMat_neg (p : Momentum) : pauliMat (-p) = -pauliMat p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat] <;> ring
theorem pauliMat_zero : pauliMat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
theorem pauliMat_injective : Function.Injective pauliMat := fun p q h => by
  rw [← fromPauliMat_pauliMat p, ← fromPauliMat_pauliMat q, h]
/-- Exact bijection between Minkowski 4-momenta and `2 × 2` complex Hermitian matrices. -/
theorem pauliMat_bijective_hermitian :
    Function.Bijective (fun p : Momentum =>
      (⟨pauliMat p, pauliMat_isHermitian p⟩ : { M : Matrix (Fin 2) (Fin 2) ℂ // Mᴴ = M })) :=
  ⟨fun _ _ h => pauliMat_injective (congr_arg Subtype.val h),
   fun ⟨M, hM⟩ => ⟨fromPauliMat M, Subtype.ext (pauliMat_fromPauliMat hM)⟩⟩

private lemma mul_two (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma conjTranspose_two (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![star a, star c; star b, star d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
private lemma conj_diag_two (a b c d x y : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![x, 0; 0, y] * !![a, b; c, d]ᴴ =
      !![a * x * star a + b * y * star b, a * x * star c + b * y * star d;
         c * x * star a + d * y * star b, c * x * star c + d * y * star d] := by
  rw [conjTranspose_two, mul_two, mul_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma eq_zero_of_mul_star_eq_zero {z : ℂ} (h : z * star z = 0) : z = 0 := by
  have hre := congr_arg Complex.re h; simp at hre
  exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
private lemma eq_zero_of_minkNormSq_nonneg_of_zero {p : Momentum}
    (hm : 0 ≤ minkNormSq p) (hp0 : p 0 = 0) : p = 0 := by
  rw [minkNormSq_eq, hp0] at hm
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have h3 : p 3 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  ext i; fin_cases i <;> simp [hp0, h1, h2, h3]

/-! ### Section 2: `SL(2, ℂ)` Spinor Action on Minkowski Space -/

/-- The spinor Lorentz group `SL(2, ℂ)`, universal double cover of `SO⁺(1, 3)`. -/
abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ
/-- Spinor action `p ↦ A · p` defined by `pauliMat (A · p) = A (pauliMat p) Aᴴ`. -/
def sl2Act (A : SL2C) (p : Momentum) : Momentum := fromPauliMat (A.1 * pauliMat p * A.1ᴴ)

theorem pauliMat_sl2Act (A : SL2C) (p : Momentum) :
    pauliMat (sl2Act A p) = A.1 * pauliMat p * A.1ᴴ :=
  pauliMat_fromPauliMat (by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, pauliMat_isHermitian])
theorem sl2Act_one (p : Momentum) : sl2Act 1 p = p :=
  pauliMat_injective (by simp [pauliMat_sl2Act])
theorem sl2Act_mul (A B : SL2C) (p : Momentum) : sl2Act (A * B) p = sl2Act A (sl2Act B p) :=
  pauliMat_injective (by simp [pauliMat_sl2Act, Matrix.conjTranspose_mul, Matrix.mul_assoc])
instance : MulAction SL2C Momentum where
  smul := sl2Act; one_smul := sl2Act_one; mul_smul := sl2Act_mul
theorem sl2Act_neg (A : SL2C) (p : Momentum) : sl2Act A (-p) = -sl2Act A p :=
  pauliMat_injective (by simp [pauliMat_sl2Act, pauliMat_neg])
theorem sl2Act_zero (A : SL2C) : sl2Act A 0 = 0 :=
  pauliMat_injective (by simp [pauliMat_sl2Act, pauliMat_zero])
theorem sl2Act_preserves_minkNormSq (A : SL2C) (p : Momentum) :
    minkNormSq (sl2Act A p) = minkNormSq p := by
  apply Complex.ofReal_injective
  rw [← pauliMat_det, pauliMat_sl2Act, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, A.2, pauliMat_det]; simp

private lemma pauliQuad_nonneg {p : Momentum} (hm : 0 ≤ minkNormSq p) (hp0 : 0 < p 0) (u v : ℂ) :
    0 ≤ (p 0 + p 3) * Complex.normSq u + (p 0 - p 3) * Complex.normSq v +
      2 * (u * ((p 1 : ℂ) - (p 2 : ℂ) * I) * star v).re := by
  set a : ℝ := p 0 + p 3; set d : ℝ := p 0 - p 3; set b : ℂ := (p 1 : ℂ) - (p 2 : ℂ) * I
  set Q : ℝ := a * Complex.normSq u + d * Complex.normSq v + 2 * (u * b * star v).re
  have hdet : 0 ≤ a * d - Complex.normSq b := by
    rw [show a * d - Complex.normSq b = minkNormSq p by simp [a, d, b, Complex.normSq_apply, minkNormSq_eq]; ring]; exact hm
  have ha_nn : 0 ≤ a := by
    have : p 3 ^ 2 ≤ p 0 ^ 2 := by rw [minkNormSq_eq] at hm; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    nlinarith [sq_nonneg (p 0 + p 3)]
  have hmul : a * Q = Complex.normSq ((a : ℂ) * u + star b * v) +
      (a * d - Complex.normSq b) * Complex.normSq v := by simp [Q, Complex.normSq_apply]; ring
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · have hb : b = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg b])
    simp only [Q, ← ha0, hb, zero_mul, mul_zero, zero_add, add_zero, Complex.zero_re]
    exact mul_nonneg (by linarith) (Complex.normSq_nonneg v)
  · nlinarith [Complex.normSq_nonneg ((a : ℂ) * u + star b * v), mul_nonneg hdet (Complex.normSq_nonneg v)]
private lemma row_quad_re (p : Momentum) (u v : ℂ) :
    ((u * ((p 0 + p 3 : ℝ) : ℂ) + v * ((p 1 : ℂ) + (p 2 : ℂ) * I)) * star u).re +
    ((u * ((p 1 : ℂ) - (p 2 : ℂ) * I) + v * ((p 0 - p 3 : ℝ) : ℂ)) * star v).re =
      (p 0 + p 3) * Complex.normSq u + (p 0 - p 3) * Complex.normSq v +
        2 * (u * ((p 1 : ℂ) - (p 2 : ℂ) * I) * star v).re := by simp [Complex.normSq_apply]; ring
theorem sl2Act_preserves_future_causal (A : SL2C) {p : Momentum}
    (hm : 0 ≤ minkNormSq p) (hp0 : 0 < p 0) : 0 < (sl2Act A p) 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := A.1
  have hq0_nn : 0 ≤ (sl2Act A p) 0 := by
    have h := congr_arg Complex.re (pauliMat_trace (sl2Act A p))
    rw [pauliMat_sl2Act] at h; change ((M * pauliMat p * Mᴴ).trace).re = _ at h
    rw [Matrix.eta_fin_two M, pauliMat, conjTranspose_two, mul_two, mul_two, Matrix.trace_fin_two] at h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.add_re] at h
    rw [row_quad_re, row_quad_re] at h
    have h2 : ((2 * (sl2Act A p) 0 : ℂ)).re = 2 * (sl2Act A p) 0 := by simp
    linarith [pauliQuad_nonneg hm hp0 (M 0 0) (M 0 1), pauliQuad_nonneg hm hp0 (M 1 0) (M 1 1)]
  rcases hq0_nn.eq_or_lt with hq0 | hq0
  · exfalso
    have hp0' : p = 0 := by
      have := congr_arg (sl2Act A⁻¹) (eq_zero_of_minkNormSq_nonneg_of_zero (by rwa [sl2Act_preserves_minkNormSq]) hq0.symm)
      rwa [← sl2Act_mul, inv_mul_cancel, sl2Act_one, sl2Act_zero] at this
    simp [hp0'] at hp0
  · exact hq0

theorem sl2Act_preserves_past_causal (A : SL2C) {p : Momentum}
    (hm : 0 ≤ minkNormSq p) (hp0 : p 0 < 0) : (sl2Act A p) 0 < 0 := by
  have h := sl2Act_preserves_future_causal A (p := -p) (by rwa [minkNormSq_neg]) (by simpa using hp0)
  rw [sl2Act_neg, Pi.neg_apply] at h; linarith

/-- `-1 ∈ SL(2, ℂ)` acts trivially on Minkowski space (spinorial double cover). -/
theorem sl2Act_neg_one (p : Momentum) : sl2Act (-1) p = p :=
  pauliMat_injective (by simp [pauliMat_sl2Act])

/-- The kernel of the spinor Lorentz action `SL(2, ℂ) → SO⁺(1, 3)` is precisely `{1, -1}`. -/
theorem sl2Act_kernel_iff (A : SL2C) : (∀ p : Momentum, sl2Act A p = p) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h; let M : Matrix (Fin 2) (Fin 2) ℂ := A.1
    have hconj (p : Momentum) (P : Matrix (Fin 2) (Fin 2) ℂ) (hp : pauliMat p = P) : M * P * Mᴴ = P := by
      have := congr_arg pauliMat (h p); rwa [pauliMat_sl2Act, hp] at this
    have h0 := hconj ![1, 0, 0, 0] !![(1 : ℂ), 0; 0, 1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat])
    have h3 := hconj ![0, 0, 0, 1] !![(1 : ℂ), 0; 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat])
    have h1 := hconj ![0, 1, 0, 0] !![(0 : ℂ), 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat])
    rw [Matrix.eta_fin_two M, conj_diag_two] at h0 h3
    have h00 : M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = 1 := by simpa using congr_fun (congr_fun h0 0) 0
    have h300 : M 0 0 * star (M 0 0) - M 0 1 * star (M 0 1) = 1 := by simpa [sub_eq_add_neg] using congr_fun (congr_fun h3 0) 0
    have h011 : M 1 0 * star (M 1 0) + M 1 1 * star (M 1 1) = 1 := by simpa using congr_fun (congr_fun h0 1) 1
    have h311 : M 1 0 * star (M 1 0) - M 1 1 * star (M 1 1) = -1 := by simpa [sub_eq_add_neg] using congr_fun (congr_fun h3 1) 1
    have h01 : M 0 1 = 0 := eq_zero_of_mul_star_eq_zero (by linear_combination (h00 - h300) / 2)
    have h10 : M 1 0 = 0 := eq_zero_of_mul_star_eq_zero (by linear_combination (h011 + h311) / 2)
    have hdet : M 0 0 * M 1 1 = 1 := by have hd := A.2; rw [Matrix.det_fin_two] at hd; simpa [M, h01, h10] using hd
    rw [Matrix.eta_fin_two M, h01, h10, conjTranspose_two, mul_two, mul_two] at h1
    have h101 : M 0 0 * star (M 1 1) = 1 := by simpa using congr_fun (congr_fun h1 0) 1
    have hunit1 : M 1 1 * star (M 1 1) = 1 := by simpa [h10] using h011
    have h11 : M 1 1 = M 0 0 := by linear_combination M 0 0 * hunit1 - M 1 1 * h101
    rcases sq_eq_one_iff.mp (show M 0 0 ^ 2 = 1 by rw [sq]; rwa [h11] at hdet) with h1' | hm1'
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [M, h01, h10, h11, h1']
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [M, h01, h10, h11, hm1']
  · rintro (rfl | rfl) p; exacts [sl2Act_one p, sl2Act_neg_one p]

/-! ### Section 3: Exhaustive Classification of All Six Wigner Orbit Types -/

/-- The six causal/spacelike Lorentz orbit classes of Minkowski 4-momentum. -/
inductive WignerOrbitType
  | futureMassive | pastMassive | futureMassless | pastMassless | tachyonic | zero
  deriving DecidableEq, Repr

/-- Standard massive `(m, 0, 0, 0)`, massless `(1, 0, 0, 1)`, tachyonic `(0, 0, 0, μ)` reps, and `SU(1,1)` form. -/
def massiveRep (m : ℝ) : Momentum := ![m, 0, 0, 0]
def masslessRep : Momentum := ![1, 0, 0, 1]
def tachyonicRep (μ : ℝ) : Momentum := ![0, 0, 0, μ]
def etaSU11 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

/-- Assign each 4-momentum to its Wigner Lorentz orbit type. -/
def wignerOrbitType (p : Momentum) : WignerOrbitType :=
  if 0 < minkNormSq p then if 0 < p 0 then .futureMassive else .pastMassive
  else if minkNormSq p < 0 then .tachyonic
  else if 0 < p 0 then .futureMassless else if p 0 < 0 then .pastMassless else .zero

/-- Canonical orbit representative for each 4-momentum. -/
def orbitRep (p : Momentum) : Momentum :=
  match wignerOrbitType p with
  | .futureMassive  => massiveRep (Real.sqrt (minkNormSq p))
  | .pastMassive    => massiveRep (-Real.sqrt (minkNormSq p))
  | .futureMassless => masslessRep
  | .pastMassless   => -masslessRep
  | .tachyonic      => tachyonicRep (Real.sqrt (-minkNormSq p))
  | .zero           => 0

theorem wignerOrbitType_sl2Act (A : SL2C) (p : Momentum) :
    wignerOrbitType (sl2Act A p) = wignerOrbitType p := by
  have hpos (hm : 0 ≤ minkNormSq p) : 0 < (sl2Act A p) 0 ↔ 0 < p 0 :=
    ⟨fun h => by simpa [← sl2Act_mul, sl2Act_one] using sl2Act_preserves_future_causal A⁻¹ (by rwa [sl2Act_preserves_minkNormSq]) h,
     sl2Act_preserves_future_causal A hm⟩
  have hneg (hm : 0 ≤ minkNormSq p) : (sl2Act A p) 0 < 0 ↔ p 0 < 0 :=
    ⟨fun h => by simpa [← sl2Act_mul, sl2Act_one] using sl2Act_preserves_past_causal A⁻¹ (by rwa [sl2Act_preserves_minkNormSq]) h,
     sl2Act_preserves_past_causal A hm⟩
  unfold wignerOrbitType; rw [sl2Act_preserves_minkNormSq]
  by_cases h1 : 0 < minkNormSq p
  · simp only [h1, ↓reduceIte, hpos h1.le]
  · by_cases h2 : minkNormSq p < 0
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte, hpos (not_lt.mp h2), hneg (not_lt.mp h2)]
theorem orbitRep_sl2Act (A : SL2C) (p : Momentum) : orbitRep (sl2Act A p) = orbitRep p := by
  unfold orbitRep; rw [wignerOrbitType_sl2Act, sl2Act_preserves_minkNormSq]

private def swapSL2 : SL2C := ⟨!![(0 : ℂ), 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
private lemma pauli_b_normSq (p : Momentum) :
    ((p 1 : ℂ) - (p 2 : ℂ) * I) * ((p 1 : ℂ) + (p 2 : ℂ) * I) = ((p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) := by
  push_cast; linear_combination -(p 2 : ℂ) ^ 2 * Complex.I_sq
private lemma pauliMat_massiveRep (m : ℝ) : pauliMat (massiveRep m) = (m : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, massiveRep]
private lemma pauliMat_masslessRep : pauliMat masslessRep = !![(2 : ℂ), 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, masslessRep]; norm_num
private lemma pauliMat_tachyonicRep (μ : ℝ) : pauliMat (tachyonicRep μ) = (μ : ℂ) • etaSU11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, tachyonicRep, etaSU11]

/-- Unified lower-triangular Cholesky witness in `SL(2, ℂ)` sending `rep` (with diagonal Pauli
matrix `diag(s, σ s)`) to `p` whenever `s > 0`, `p₀ + p₃ > 0`, and `p² = σ s²`. -/
private lemma lowerTri_sl2Act {p rep : Momentum} {s σ : ℝ} (hs : 0 < s) (ha : 0 < p 0 + p 3)
    (hdet : minkNormSq p = σ * s ^ 2)
    (hrep : pauliMat rep = !![(s : ℂ), 0; 0, (σ : ℂ) * (s : ℂ)]) :
    ∃ A : SL2C, sl2Act A rep = p := by
  set a : ℝ := p 0 + p 3; set α : ℝ := Real.sqrt (a / s)
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos ha hs)).ne'
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hα2 : (α : ℂ) ^ 2 = (a : ℂ) / (s : ℂ) := by exact_mod_cast Real.sq_sqrt (div_pos ha hs).le
  have h11 : ((p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) + (σ : ℂ) * (s : ℂ) ^ 2 = (a : ℂ) * ((p 0 - p 3 : ℝ) : ℂ) := by
    exact_mod_cast (show p 1 ^ 2 + p 2 ^ 2 + σ * s ^ 2 = a * (p 0 - p 3) by rw [← hdet, minkNormSq_eq]; simp only [a]; ring)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(α : ℂ), 0; ((p 1 : ℂ) + (p 2 : ℂ) * I) / ((α : ℂ) * (s : ℂ)), (α : ℂ)⁻¹]
  let A : SL2C := ⟨M, by rw [Matrix.det_fin_two]; simp [M, mul_inv_cancel₀ hα_ne]⟩
  refine ⟨A, pauliMat_injective ?_⟩; rw [pauliMat_sl2Act, hrep]
  show M * !![(s : ℂ), 0; 0, (σ : ℂ) * (s : ℂ)] * Mᴴ = pauliMat p
  rw [conj_diag_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, star_div₀, Complex.conj_I]
  · calc (α : ℂ) * (s : ℂ) * (α : ℂ) = (s : ℂ) * (α : ℂ) ^ 2 := by ring
      _ = (p 0 : ℂ) + (p 3 : ℂ) := by rw [hα2]; field_simp [hs_ne]; simp [a]
  · field_simp [hα_ne, hs_ne]; ring
  · field_simp [hα_ne, hs_ne]
  · calc ((p 1 : ℂ) + (p 2 : ℂ) * I) / ((α : ℂ) * (s : ℂ)) * (s : ℂ) *
          (((p 1 : ℂ) + -((p 2 : ℂ) * I)) / ((α : ℂ) * (s : ℂ))) + (α : ℂ)⁻¹ * ((σ : ℂ) * (s : ℂ)) * (α : ℂ)⁻¹
        = (((p 1 : ℂ) - (p 2 : ℂ) * I) * ((p 1 : ℂ) + (p 2 : ℂ) * I) + (σ : ℂ) * (s : ℂ) ^ 2) /
            ((s : ℂ) * (α : ℂ) ^ 2) := by field_simp [hα_ne, hs_ne]; ring
      _ = (p 0 : ℂ) - (p 3 : ℂ) := by rw [pauli_b_normSq, h11, hα2]; field_simp [hs_ne, ha_ne]; push_cast; ring
/-- Constructive Cholesky witness for every future-massive 4-momentum. -/
theorem sl2Act_futureMassive_transitive {p : Momentum} (hm : 0 < minkNormSq p) (hp0 : 0 < p 0) :
    ∃ A : SL2C, sl2Act A (massiveRep (Real.sqrt (minkNormSq p))) = p :=
  lowerTri_sl2Act (Real.sqrt_pos.mpr hm)
    (by have : p 3 ^ 2 < p 0 ^ 2 := by rw [minkNormSq_eq] at hm; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
        nlinarith [sq_nonneg (p 0 + p 3)])
    (by rw [one_mul, Real.sq_sqrt hm.le])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, massiveRep])
/-- Constructive witness for every past-massive 4-momentum (via negation symmetry). -/
theorem sl2Act_pastMassive_transitive {p : Momentum} (hm : 0 < minkNormSq p) (hp0 : p 0 < 0) :
    ∃ A : SL2C, sl2Act A (massiveRep (-Real.sqrt (minkNormSq p))) = p := by
  obtain ⟨A, hA⟩ := sl2Act_futureMassive_transitive (p := -p) (by rwa [minkNormSq_neg]) (by simpa using hp0)
  have hrep : massiveRep (-Real.sqrt (minkNormSq p)) = -massiveRep (Real.sqrt (minkNormSq (-p))) := by
    ext i; fin_cases i <;> simp [massiveRep, minkNormSq_neg]
  exact ⟨A, by rw [hrep, sl2Act_neg, hA, neg_neg]⟩
/-- Constructive rank-1 witness for every future-massless 4-momentum. -/
theorem sl2Act_futureMassless_transitive {p : Momentum} (hm : minkNormSq p = 0) (hp0 : 0 < p 0) :
    ∃ A : SL2C, sl2Act A masslessRep = p := by
  have hrep : pauliMat masslessRep = !![((2 : ℝ) : ℂ), 0; 0, ((0 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)] := by
    simpa using pauliMat_masslessRep
  have ha_nn : 0 ≤ p 0 + p 3 := by
    have : p 3 ^ 2 ≤ p 0 ^ 2 := by rw [minkNormSq_eq] at hm; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    nlinarith [sq_nonneg (p 0 + p 3)]
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · have hq_ha : 0 < (sl2Act swapSL2 p) 0 + (sl2Act swapSL2 p) 3 := by
      have h00 := congr_arg Complex.re (congr_fun (congr_fun (pauliMat_sl2Act swapSL2 p) 0) 0)
      change (sl2Act swapSL2 p) 0 + (sl2Act swapSL2 p) 3 =
        ((!![(0 : ℂ), 1; -1, 0] * pauliMat p * !![(0 : ℂ), 1; -1, 0]ᴴ) 0 0).re at h00
      rw [pauliMat, conjTranspose_two, mul_two, mul_two] at h00; simp at h00; linarith
    obtain ⟨A, hA⟩ := lowerTri_sl2Act (p := sl2Act swapSL2 p) (s := 2) (σ := 0) (by norm_num) hq_ha
      (by rw [sl2Act_preserves_minkNormSq, hm]; ring) hrep
    exact ⟨swapSL2⁻¹ * A, by rw [sl2Act_mul, hA, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]⟩
  · exact lowerTri_sl2Act (s := 2) (σ := 0) (by norm_num) ha_pos (by simp [hm]) hrep
/-- Constructive witness for every past-massless 4-momentum (via negation symmetry). -/
theorem sl2Act_pastMassless_transitive {p : Momentum} (hm : minkNormSq p = 0) (hp0 : p 0 < 0) :
    ∃ A : SL2C, sl2Act A (-masslessRep) = p := by
  obtain ⟨A, hA⟩ := sl2Act_futureMassless_transitive (p := -p) (by rwa [minkNormSq_neg]) (by simpa using hp0)
  exact ⟨A, by rw [sl2Act_neg, hA, neg_neg]⟩
private lemma sl2Act_tachyonic_pos {p : Momentum} (hm : minkNormSq p < 0) (ha : 0 < p 0 + p 3) :
    ∃ A : SL2C, sl2Act A (tachyonicRep (Real.sqrt (-minkNormSq p))) = p :=
  lowerTri_sl2Act (Real.sqrt_pos.mpr (neg_pos.mpr hm)) ha
    (by rw [neg_one_mul, Real.sq_sqrt (neg_nonneg.mpr hm.le), neg_neg])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, tachyonicRep])
/-- Constructive `SL(2, ℂ)` witness for every tachyonic (spacelike) 4-momentum. -/
theorem sl2Act_tachyonic_transitive {p : Momentum} (hm : minkNormSq p < 0) :
    ∃ A : SL2C, sl2Act A (tachyonicRep (Real.sqrt (-minkNormSq p))) = p := by
  rcases lt_trichotomy (p 0 + p 3) 0 with ha_neg | ha0 | ha_pos
  · obtain ⟨A, hA⟩ := sl2Act_tachyonic_pos (p := -p) (by rwa [minkNormSq_neg]) (by simp; linarith)
    refine ⟨A * swapSL2, ?_⟩; rw [sl2Act_mul, minkNormSq_neg] at *
    have hS : sl2Act swapSL2 (tachyonicRep (Real.sqrt (-minkNormSq p))) =
        -tachyonicRep (Real.sqrt (-minkNormSq p)) := pauliMat_injective (by
      rw [pauliMat_sl2Act, pauliMat_neg]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliMat, tachyonicRep, swapSL2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply])
    rw [hS, sl2Act_neg, hA, neg_neg]
  · set d : ℝ := p 0 - p 3; set c : ℝ := 1 / (d ^ 2 + 1)
    set t : ℂ := (c : ℂ) * ((p 1 : ℂ) - (p 2 : ℂ) * I)
    let B : SL2C := ⟨!![(1 : ℂ), t; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
    have hq_ha : 0 < (sl2Act B p) 0 + (sl2Act B p) 3 := by
      have h00 := congr_arg Complex.re (congr_fun (congr_fun (pauliMat_sl2Act B p) 0) 0)
      change (sl2Act B p) 0 + (sl2Act B p) 3 = ((!![(1 : ℂ), t; 0, 1] * pauliMat p * !![(1 : ℂ), t; 0, 1]ᴴ) 0 0).re at h00
      rw [pauliMat, conjTranspose_two, mul_two, mul_two] at h00
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        ha0, Complex.ofReal_zero, one_mul, zero_add, t] at h00
      have hb_pos : 0 < p 1 ^ 2 + p 2 ^ 2 := by rw [minkNormSq_eq, show p 3 = -p 0 by linarith] at hm; nlinarith
      have hquad : 0 < 2 * (d ^ 2 + 1) + d := by nlinarith [sq_nonneg d, sq_nonneg (2 * d + 1)]
      have hc_pos : 0 < c := by positivity
      have hcalc : (sl2Act B p) 0 + (sl2Act B p) 3 = c ^ 2 * (p 1 ^ 2 + p 2 ^ 2) * (2 * (d ^ 2 + 1) + d) := by
        rw [h00]; simp; simp only [c, d]; field_simp; ring
      rw [hcalc]; positivity
    obtain ⟨A, hA⟩ := sl2Act_tachyonic_pos (p := sl2Act B p) (by rwa [sl2Act_preserves_minkNormSq]) hq_ha
    rw [sl2Act_preserves_minkNormSq] at hA
    exact ⟨B⁻¹ * A, by rw [sl2Act_mul, hA, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]⟩
  · exact sl2Act_tachyonic_pos hm ha_pos

/-- **Exhaustive Wigner Orbit Transitivity:** Every 4-momentum lies in the `SL(2, ℂ)` orbit
of its canonical representative `orbitRep p`. -/
theorem sl2Act_orbit_transitivity (p : Momentum) : ∃ A : SL2C, sl2Act A (orbitRep p) = p := by
  unfold orbitRep wignerOrbitType; split_ifs with h1 h2 h3 h4 h5
  · exact sl2Act_futureMassive_transitive h1 h2
  · exact sl2Act_pastMassive_transitive h1 (by
      rcases lt_trichotomy (p 0) 0 with h | h | h
      · exact h
      · rw [minkNormSq_eq, h] at h1; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      · exact absurd h h2)
  · exact sl2Act_tachyonic_transitive h3
  · exact sl2Act_futureMassless_transitive (le_antisymm (not_lt.mp h1) (not_lt.mp h3)) h4
  · exact sl2Act_pastMassless_transitive (le_antisymm (not_lt.mp h1) (not_lt.mp h3)) h5
  · exact ⟨1, by dsimp only; rw [sl2Act_one]; exact (eq_zero_of_minkNormSq_nonneg_of_zero
      (not_lt.mp h3) (le_antisymm (not_lt.mp h4) (not_lt.mp h5))).symm⟩
/-- Two 4-momenta lie in the same `SL(2, ℂ)` orbit iff they share the same Wigner representative. -/
theorem sl2Act_same_orbit_iff (p q : Momentum) :
    (∃ A : SL2C, sl2Act A p = q) ↔ orbitRep p = orbitRep q :=
  ⟨fun ⟨A, h⟩ => h ▸ (orbitRep_sl2Act A p).symm, fun h => by
    obtain ⟨A, hA⟩ := sl2Act_orbit_transitivity p; obtain ⟨B, hB⟩ := sl2Act_orbit_transitivity q
    exact ⟨B * A⁻¹, by rw [← hA, ← sl2Act_mul, mul_assoc, inv_mul_cancel, mul_one, h, hB]⟩⟩

/-! ### Section 4: Exact Little Groups (Stabilizers of Each Standard Momentum) -/

/-- **Massive Little Group (`SU(2)`):** Stabilizer of `(m, 0, 0, 0)` (`m ≠ 0`) — spin. -/
theorem stabilizer_massive_iff (A : SL2C) {m : ℝ} (hm : m ≠ 0) :
    sl2Act A (massiveRep m) = massiveRep m ↔ A.1 * A.1ᴴ = 1 ∧ A.1.det = 1 := by
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [← pauliMat_injective.eq_iff, pauliMat_sl2Act, pauliMat_massiveRep,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_right_inj hm']
  exact ⟨fun h => ⟨h, A.2⟩, fun h => h.1⟩
/-- **Massless Little Group (`ISO(2) = U(1) ⋉ ℂ`):** Stabilizer of `(1, 0, 0, 1)` — helicity. -/
theorem stabilizer_massless_iff (A : SL2C) :
    sl2Act A masslessRep = masslessRep ↔
      ∃ (θ : ℝ) (z : ℂ), A.1 = !![Complex.exp ((θ : ℂ) * I), z; 0, Complex.exp (-((θ : ℂ) * I))] := by
  constructor
  · intro h; have hM := congr_arg pauliMat h
    rw [pauliMat_sl2Act, pauliMat_masslessRep, Matrix.eta_fin_two A.1, conj_diag_two] at hM
    have h00 : A.1 0 0 * 2 * star (A.1 0 0) = 2 := by simpa using congr_fun (congr_fun hM 0) 0
    have h11 : A.1 1 0 * 2 * star (A.1 1 0) = 0 := by simpa using congr_fun (congr_fun hM 1) 1
    have h10 : A.1 1 0 = 0 := eq_zero_of_mul_star_eq_zero (by linear_combination h11 / 2)
    have hnorm00 : ‖A.1 0 0‖ = 1 := by
      have hre := congr_arg Complex.re h00; simp at hre
      rw [Complex.norm_def, show Complex.normSq (A.1 0 0) = 1 by rw [Complex.normSq_apply]; linarith, Real.sqrt_one]
    set θ : ℝ := Complex.arg (A.1 0 0)
    have ha : A.1 0 0 = Complex.exp ((θ : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I (A.1 0 0); rw [hnorm00, Complex.ofReal_one, one_mul] at this; exact this.symm
    have hd : A.1 1 1 = Complex.exp (-((θ : ℂ) * I)) := by
      have hdet := A.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, ha] at hdet
      have := congr_arg (Complex.exp (-((θ : ℂ) * I)) * ·) hdet
      rwa [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, mul_one] at this
    exact ⟨θ, A.1 0 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd, h10]⟩
  · rintro ⟨θ, z, hA⟩; apply pauliMat_injective
    rw [pauliMat_sl2Act, pauliMat_masslessRep, hA, conj_diag_two]
    have hstar : star (Complex.exp ((θ : ℂ) * I)) = Complex.exp (-((θ : ℂ) * I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [hstar]
    rw [mul_comm _ (2 : ℂ), mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
/-- Parametrization of the massless little group displaying its `ISO(2) = U(1) ⋉ ℂ` product law. -/
def iso2Mat (θ : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp ((θ : ℂ) * I), w * Complex.exp (-((θ : ℂ) * I)); 0, Complex.exp (-((θ : ℂ) * I))]
theorem iso2Mat_mul (θ₁ θ₂ : ℝ) (w₁ w₂ : ℂ) :
    iso2Mat θ₁ w₁ * iso2Mat θ₂ w₂ = iso2Mat (θ₁ + θ₂) (w₁ + Complex.exp ((2 * θ₁ : ℝ) * I) * w₂) := by
  unfold iso2Mat; rw [mul_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [add_mul, mul_assoc w₁, ← Complex.exp_add, mul_left_comm (Complex.exp ((θ₁ : ℂ) * I)), ← Complex.exp_add,
      mul_assoc (Complex.exp (2 * (θ₁ : ℂ) * I)), mul_left_comm (Complex.exp (2 * (θ₁ : ℂ) * I)), ← Complex.exp_add]
    rw [show -((θ₁ : ℂ) * I) + -((θ₂ : ℂ) * I) = -(((θ₁ : ℂ) + (θ₂ : ℂ)) * I) by ring,
      show (θ₁ : ℂ) * I + -((θ₂ : ℂ) * I) = 2 * (θ₁ : ℂ) * I + -(((θ₁ : ℂ) + (θ₂ : ℂ)) * I) by ring]; ring
  · rw [← Complex.exp_add]; congr 1; ring
/-- **Tachyonic Little Group (`SU(1, 1)`):** Stabilizer of `(0, 0, 0, μ)` (`μ ≠ 0`) is `SU(1, 1)`. -/
theorem stabilizer_tachyonic_iff (A : SL2C) {μ : ℝ} (hμ : μ ≠ 0) :
    sl2Act A (tachyonicRep μ) = tachyonicRep μ ↔ A.1 * etaSU11 * A.1ᴴ = etaSU11 := by
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  rw [← pauliMat_injective.eq_iff, pauliMat_sl2Act, pauliMat_tachyonicRep,
    Matrix.mul_smul, Matrix.smul_mul, smul_right_inj hμ']
/-- **Zero-Momentum Little Group (`SL(2, ℂ)`):** Every `A ∈ SL(2, ℂ)` stabilizes `0`. -/
theorem stabilizer_zero (A : SL2C) : sl2Act A 0 = 0 := sl2Act_zero A

end
end EverythingIsALie.Spacetime.Wigner