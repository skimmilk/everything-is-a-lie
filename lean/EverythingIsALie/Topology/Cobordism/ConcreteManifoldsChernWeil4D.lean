/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.HitchinThorpeAndChernWeil4D
import EverythingIsALie.Topology.AdamsBordism.AtiyahSingerAnomalyPolynomials

/-!
# Exact 4D Gauss–Bonnet–Chern and Hirzebruch Signature Evaluations on Concrete 4-Manifolds

First-principles Chern–Weil evaluations of `eulerDensity4D`, `pontryagin1Density4D`, and
`signatureDensity4D` on four benchmark Riemannian 4-manifolds, together with exact bridges to
`VanDerBlij` intersection-form signatures and `Hirzebruch` multiplicative sequences:

1. **Round 4-Sphere `S⁴(a)` (`a > 0`):** `W⁺ = W⁻ = Ric₀ = 0`, `R_sc = 12 / a²`,
   `Vol(S⁴(a)) = (8 / 3) π² a⁴`, `e₄ · Vol = 2 = χ(S⁴)`, `L₁ · Vol = 0 = σ(S⁴)`.
2. **Product `S²(a) × S²(b)` (`a, b > 0`):** `IsEinstein ↔ a = b`, `Vol = 16 π² a² b²`,
   `e₄ · Vol = 4 = χ(S² × S²)` (independent of `a, b`), `L₁ · Vol = 0 = σ(S² × S²) = latticeSignature s2xs2Form`.
3. **Fubini–Study `ℂℙ²(c)` (`c > 0`) and Orientation-Reversed `ℂℙ̄²(c)`:**
   Exact Kähler-Einstein curvature tensor
   `R_{ijkl} = (c / 4) (δ_{ik}δ_{jl} - δ_{il}δ_{jk} + J_{ik}J_{jl} - J_{il}J_{jk} + 2 J_{ij}J_{kl})`,
   Einstein (`Ric₀ = 0`), self-dual (`W⁻ = 0, W⁺ ≠ 0` on `ℂℙ²`; `W⁺ = 0, W⁻ ≠ 0` on `ℂℙ̄²`),
   `Vol(ℂℙ²(c)) = 8 π² / c²`, exact `e₄ · Vol = 3 = χ(ℂℙ²)`, `p₁ · Vol = 3`, `L₁ · Vol = 1 = σ(ℂℙ²)`,
   matching `VanDerBlij.cp2Form`, `Hirzebruch.cpnRoots 2`, and `AHatPoly1 3 = -1/8`, with strict
   Hitchin–Thorpe margin `2(3) - 3(1) = 3 > 0`.
4. **Master Summary Theorem (`curvature_4d_hitchin_thorpe_master`).**
-/

noncomputable section

namespace EverythingIsALie.Topology.Curvature4D
open EverythingIsALie.Gauge.StandardModel
open EverythingIsALie.Gauge.RG

open EverythingIsALie.Gauge.BPSTInstanton4D EverythingIsALie.Topology.VanDerBlij
open EverythingIsALie.Topology.Hirzebruch Matrix Real PowerSeries
open scoped BigOperators Matrix

/-! ## Section 1: Integer Curvature Kernels and Helper Scaling Lemmas -/

/-- Unit constant-curvature integer kernel `δ_{ik} δ_{jl} - δ_{il} δ_{jk}` on `ℝ⁴`. -/
def s4UnitInt (i j k l : Fin 4) : ℤ :=
  (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = k then 1 else 0)

/-- Standard 2-sphere curvature kernel supported on the first `ℝ²` factor (`{0, 1}`). -/
def s2FirstInt (i j k l : Fin 4) : ℤ :=
  if i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2 then s4UnitInt i j k l else 0

/-- Standard 2-sphere curvature kernel supported on the second `ℝ²` factor (`{2, 3}`). -/
def s2SecondInt (i j k l : Fin 4) : ℤ :=
  if 2 ≤ i.val ∧ 2 ≤ j.val ∧ 2 ≤ k.val ∧ 2 ≤ l.val then s4UnitInt i j k l else 0

/-- Fubini–Study Kähler-Einstein integer curvature kernel (`sd = true` for `ℂℙ²` with `J = η²`,
`sd = false` for `ℂℙ̄²` with `J = η̄²`):
`δ_{ik}δ_{jl} - δ_{il}δ_{jk} + J_{ik}J_{jl} - J_{il}J_{jk} + 2 J_{ij}J_{kl}`. -/
def cp2UnitInt (sd : Bool) (i j k l : Fin 4) : ℤ :=
  let J := thooftInt sd 2
  s4UnitInt i j k l + J i k * J j l - J i l * J j k + 2 * J i j * J k l

/-- Helper: lift an integer kernel satisfying the four algebraic curvature axioms scaled by `κ`. -/
private def mkScaledIntRiemann (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ) (κ : ℝ)
    (h12 : ∀ i j k l, K j i k l = -K i j k l)
    (h34 : ∀ i j k l, K i j l k = -K i j k l)
    (hp : ∀ i j k l, K k l i j = K i j k l)
    (hb : ∀ i j k l, K i j k l + K i k l j + K i l j k = 0) : AlgRiemann4D where
  val i j k l := κ * (K i j k l : ℝ)
  skew12 i j k l := by rw [h12, Int.cast_neg]; ring
  skew34 i j k l := by rw [h34, Int.cast_neg]; ring
  pair_symm i j k l := by rw [hp]
  bianchi i j k l := by
    have hR := congrArg (Int.cast (R := ℝ)) (hb i j k l)
    simp only [Int.cast_add, Int.cast_zero] at hR
    calc κ * (K i j k l : ℝ) + κ * (K i k l j : ℝ) + κ * (K i l j k : ℝ)
        = κ * ((K i j k l : ℝ) + (K i k l j : ℝ) + (K i l j k : ℝ)) := by ring
      _ = 0 := by rw [hR, mul_zero]

/-- Elementary `3 × 3` matrix unit `E_{22}` with `1` at `(2, 2)` and `0` elsewhere. -/
private def matE22 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => if a = 2 ∧ b = 2 then 1 else 0

private lemma matE22_trace : Matrix.trace matE22 = 1 := by
  simp [Matrix.trace, Matrix.diag, matE22]

private lemma matNormSq_diag_e22 (α β : ℝ) :
    matNormSq (α • matE22 - β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 2 * β ^ 2 + (α - β) ^ 2 := by
  simp [matNormSq, matE22, Fin.sum_univ_three]; ring

/-! ## Section 2: Round 4-Sphere `S⁴(a)` -/

/-- Exact algebraic curvature tensor of the round 4-sphere `S⁴(a)` of radius `a`:
`R_{ijkl} = (1 / a²) (δ_{ik}δ_{jl} - δ_{il}δ_{jk})`. -/
def riemannS4 (a : ℝ) : AlgRiemann4D :=
  mkScaledIntRiemann s4UnitInt (1 / a ^ 2)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact volume `Vol(S⁴(a)) = (8 / 3) π² a⁴` of the round 4-sphere of radius `a`. -/
def volS4 (a : ℝ) : ℝ := (8 / 3 : ℝ) * Real.pi ^ 2 * a ^ 4

/-- **Round 4-Sphere `S⁴(a)` Theorem:** For every `a > 0`, `S⁴(a)` is Einstein (`Ric₀ = 0`),
conformally flat (`W⁺ = W⁻ = 0`), has scalar curvature `12 / a²`, and satisfies exact
Gauss–Bonnet–Chern `e₄ · Vol = 2 = χ(S⁴)` and Hirzebruch signature `L₁ · Vol = 0 = σ(S⁴)`,
independent of the radius `a`. -/
theorem chern_weil_S4 (a : ℝ) (ha : 0 < a) :
    let R := riemannS4 a
    IsEinstein R ∧
    weylPlus R = 0 ∧ weylMinus R = 0 ∧
    scalarCurv R = 12 / a ^ 2 ∧
    eulerDensity4D R * volS4 a = 2 ∧
    signatureDensity4D R * volS4 a = 0 := by
  intro R
  have hAint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * s4UnitInt i j k l * thooftInt true q k l =
        if p = q then (8 : ℤ) else 0 := by decide
  have hCint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt false p i j * s4UnitInt i j k l * thooftInt false q k l =
        if p = q then (8 : ℤ) else 0 := by decide
  have hBint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * s4UnitInt i j k l * thooftInt false q k l = 0 := by
    decide
  have hproj : ∀ (sd1 sd2 : Bool) (p q : Fin 3),
      (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
        thooftTensor sd1 p i j * R.val i j k l * thooftTensor sd2 q k l =
      (1 / (8 * a ^ 2)) *
        ((∑ i, ∑ j, ∑ k, ∑ l, thooftInt sd1 p i j * s4UnitInt i j k l * thooftInt sd2 q k l : ℤ) : ℝ) := by
    intro sd1 sd2 p q
    simp only [R, riemannS4, mkScaledIntRiemann, thooftTensor, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hA : blockA R = (1 / a ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext p q
    have h := hproj true true p q
    rw [hAint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor true q k l = _
    rw [h]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hC : blockC R = (1 / a ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext p q
    have h := hproj false false p q
    rw [hCint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor false p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hB : blockB R = 0 := by
    ext p q
    have h := hproj true false p q
    rw [hBint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp
  have hE : IsEinstein R := (isEinstein_iff_blockB_eq_zero R).mpr hB
  have hsc : scalarCurv R = 12 / a ^ 2 := by
    have htr := trace_blockA_eq R
    rw [hA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [smul_eq_mul, Nat.cast_ofNat] at htr
    calc scalarCurv R = 4 * (1 / a ^ 2 * 3) := by linarith
      _ = 12 / a ^ 2 := by ring
  have hWp : weylPlus R = 0 := by
    ext p q; simp [weylPlus, hA, scalarBlock, hsc]; ring
  have hWm : weylMinus R = 0 := by
    ext p q; simp [weylMinus, hC, scalarBlock, hsc]; ring
  have hWp0 : weylPlusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hWp
  have hWm0 : weylMinusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hWm
  have hR0 : ricci0NormSq R = 0 := (isEinstein_iff_ricci0NormSq_eq_zero R).mp hE
  have ha0 : a ≠ 0 := ne_of_gt ha
  refine ⟨hE, hWp, hWm, hsc, ?_, ?_⟩
  · rw [eulerDensity4D_eq_decomp, hWp0, hWm0, hR0, hsc, volS4]
    field_simp [Real.pi_ne_zero, ha0]; ring
  · rw [signatureDensity4D_eq_decomp, hWp0, hWm0]; ring

/-! ## Section 3: Product Manifold `S²(a) × S²(b)` -/

/-- Exact algebraic curvature tensor of the Riemannian product `S²(a) × S²(b)`. -/
def riemannS2xS2 (a b : ℝ) : AlgRiemann4D :=
  let h12_1 : ∀ i j k l, s2FirstInt j i k l = -s2FirstInt i j k l := by decide
  let h34_1 : ∀ i j k l, s2FirstInt i j l k = -s2FirstInt i j k l := by decide
  let hp_1 : ∀ i j k l, s2FirstInt k l i j = s2FirstInt i j k l := by decide
  let hb_1 : ∀ i j k l, s2FirstInt i j k l + s2FirstInt i k l j + s2FirstInt i l j k = 0 := by decide
  let h12_2 : ∀ i j k l, s2SecondInt j i k l = -s2SecondInt i j k l := by decide
  let h34_2 : ∀ i j k l, s2SecondInt i j l k = -s2SecondInt i j k l := by decide
  let hp_2 : ∀ i j k l, s2SecondInt k l i j = s2SecondInt i j k l := by decide
  let hb_2 : ∀ i j k l, s2SecondInt i j k l + s2SecondInt i k l j + s2SecondInt i l j k = 0 := by decide
  { val i j k l := (1 / a ^ 2) * (s2FirstInt i j k l : ℝ) + (1 / b ^ 2) * (s2SecondInt i j k l : ℝ)
    skew12 i j k l := by rw [h12_1, h12_2, Int.cast_neg, Int.cast_neg]; ring
    skew34 i j k l := by rw [h34_1, h34_2, Int.cast_neg, Int.cast_neg]; ring
    pair_symm i j k l := by rw [hp_1, hp_2]
    bianchi i j k l := by
      have r1 := congrArg (Int.cast (R := ℝ)) (hb_1 i j k l)
      have r2 := congrArg (Int.cast (R := ℝ)) (hb_2 i j k l)
      simp only [Int.cast_add, Int.cast_zero] at r1 r2
      calc _ = (1 / a ^ 2) * ((s2FirstInt i j k l : ℝ) + s2FirstInt i k l j + s2FirstInt i l j k) +
               (1 / b ^ 2) * ((s2SecondInt i j k l : ℝ) + s2SecondInt i k l j + s2SecondInt i l j k) := by ring
        _ = 0 := by rw [r1, r2]; ring }

/-- Exact volume `Vol(S²(a) × S²(b)) = 16 π² a² b²`. -/
def volS2xS2 (a b : ℝ) : ℝ := 16 * Real.pi ^ 2 * a ^ 2 * b ^ 2

/-- **Product Manifold `S²(a) × S²(b)` Theorem:** For all `a, b > 0`:
1. `S²(a) × S²(b)` is Einstein **if and only if** `a = b`.
2. Scalar curvature `R_sc = 2 (1 / a² + 1 / b²)`.
3. Exact Gauss–Bonnet–Chern `e₄ · Vol = 4 = χ(S² × S²)`, independent of the radii `a, b`.
4. Exact Hirzebruch signature `L₁ · Vol = 0 = σ(S² × S²) = latticeSignature s2xs2Form`. -/
theorem chern_weil_S2xS2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let R := riemannS2xS2 a b
    (IsEinstein R ↔ a = b) ∧
    scalarCurv R = 2 * (1 / a ^ 2 + 1 / b ^ 2) ∧
    eulerDensity4D R * volS2xS2 a b = 4 ∧
    signatureDensity4D R * volS2xS2 a b = 0 ∧
    signatureDensity4D R * volS2xS2 a b = (latticeSignature s2xs2Form : ℝ) := by
  intro R
  have h1A : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * s2FirstInt i j k l * thooftInt true q k l =
        if p = 2 ∧ q = 2 then (4 : ℤ) else 0 := by decide
  have h2A : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * s2SecondInt i j k l * thooftInt true q k l =
        if p = 2 ∧ q = 2 then (4 : ℤ) else 0 := by decide
  have h1C : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt false p i j * s2FirstInt i j k l * thooftInt false q k l =
        if p = 2 ∧ q = 2 then (4 : ℤ) else 0 := by decide
  have h2C : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt false p i j * s2SecondInt i j k l * thooftInt false q k l =
        if p = 2 ∧ q = 2 then (4 : ℤ) else 0 := by decide
  have h1B : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * s2FirstInt i j k l * thooftInt false q k l =
        if p = 2 ∧ q = 2 then (4 : ℤ) else 0 := by decide
  have h2B : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * s2SecondInt i j k l * thooftInt false q k l =
        if p = 2 ∧ q = 2 then (-4 : ℤ) else 0 := by decide
  have hproj : ∀ (sd1 sd2 : Bool) (p q : Fin 3),
      (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
        thooftTensor sd1 p i j * R.val i j k l * thooftTensor sd2 q k l =
      (1 / (8 * a ^ 2)) *
        ((∑ i, ∑ j, ∑ k, ∑ l, thooftInt sd1 p i j * s2FirstInt i j k l * thooftInt sd2 q k l : ℤ) : ℝ) +
      (1 / (8 * b ^ 2)) *
        ((∑ i, ∑ j, ∑ k, ∑ l, thooftInt sd1 p i j * s2SecondInt i j k l * thooftInt sd2 q k l : ℤ) : ℝ) := by
    intro sd1 sd2 p q
    simp only [R, riemannS2xS2, thooftTensor, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  set K1 : ℝ := 1 / a ^ 2
  set K2 : ℝ := 1 / b ^ 2
  have hA : blockA R = ((K1 + K2) / 2) • matE22 := by
    ext p q
    have h := hproj true true p q; rw [h1A p q, h2A p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor true q k l = _
    rw [h]; simp only [Matrix.smul_apply, matE22, Matrix.of_apply, smul_eq_mul, K1, K2]
    split_ifs <;> (simp; try ring)
  have hC : blockC R = ((K1 + K2) / 2) • matE22 := by
    ext p q
    have h := hproj false false p q; rw [h1C p q, h2C p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor false p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp only [Matrix.smul_apply, matE22, Matrix.of_apply, smul_eq_mul, K1, K2]
    split_ifs <;> (simp; try ring)
  have hB : blockB R = ((K1 - K2) / 2) • matE22 := by
    ext p q
    have h := hproj true false p q; rw [h1B p q, h2B p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp only [Matrix.smul_apply, matE22, Matrix.of_apply, smul_eq_mul, K1, K2]
    split_ifs <;> (simp; try ring)
  have hsc : scalarCurv R = 2 * (K1 + K2) := by
    have htr := trace_blockA_eq R
    rw [hA, Matrix.trace_smul, matE22_trace] at htr; simp only [smul_eq_mul, mul_one] at htr; linarith
  have hEin : IsEinstein R ↔ a = b := by
    rw [isEinstein_iff_blockB_eq_zero, hB]
    constructor
    · intro h0
      have h22 : ((K1 - K2) / 2) * (1 : ℝ) = 0 := by
        simpa [matE22] using congrFun (congrFun h0 2) 2
      have hK : a ^ 2 = b ^ 2 := by
        have ha0 : a ≠ 0 := ne_of_gt ha; have hb0 : b ≠ 0 := ne_of_gt hb
        have hsub : 1 / a ^ 2 = 1 / b ^ 2 := by dsimp only [K1, K2] at h22; linarith
        field_simp [ha0, hb0] at hsub; linarith
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
    · rintro rfl; ext p q; simp [K1, K2]
  have hWpNorm : weylPlusNormSq R = (K1 + K2) ^ 2 / 6 := by
    unfold weylPlusNormSq weylPlus scalarBlock
    rw [hA, hsc, matNormSq_diag_e22]; ring
  have hWmNorm : weylMinusNormSq R = (K1 + K2) ^ 2 / 6 := by
    unfold weylMinusNormSq weylMinus scalarBlock
    rw [hC, hsc, matNormSq_diag_e22]; ring
  have hR0Norm : ricci0NormSq R = (K1 - K2) ^ 2 := by
    rw [ricci0NormSq_eq_four_blockBNormSq, blockBNormSq, hB]
    have hBsq : matNormSq (((K1 - K2) / 2) • matE22) = ((K1 - K2) / 2) ^ 2 := by
      simp [matNormSq, matE22, Fin.sum_univ_three]
    rw [hBsq]; ring
  have ha0 : a ≠ 0 := ne_of_gt ha; have hb0 : b ≠ 0 := ne_of_gt hb
  have he4 : eulerDensity4D R * volS2xS2 a b = 4 := by
    rw [eulerDensity4D_eq_decomp, hWpNorm, hWmNorm, hR0Norm, hsc, volS2xS2]
    dsimp only [K1, K2]; field_simp [Real.pi_ne_zero, ha0, hb0]; ring
  have hsig : signatureDensity4D R * volS2xS2 a b = 0 := by
    rw [signatureDensity4D_eq_decomp, hWpNorm, hWmNorm]; ring
  refine ⟨hEin, hsc, he4, hsig, ?_⟩
  rw [hsig, s2xs2Form_signature]; norm_num

/-! ## Section 4: Fubini–Study `ℂℙ²(c)` and Orientation-Reversed `ℂℙ̄²(c)` -/

/-- Exact Kähler-Einstein Fubini–Study algebraic curvature tensor of `ℂℙ²(c)` (holomorphic sectional
curvature `c`, standard Kähler form `J = thooftEta 2` on `ℂ² = ℝ⁴`):
`R_{ijkl} = (c / 4) (δ_{ik}δ_{jl} - δ_{il}δ_{jk} + J_{ik}J_{jl} - J_{il}J_{jk} + 2 J_{ij}J_{kl})`. -/
def riemannCP2 (c : ℝ) : AlgRiemann4D :=
  mkScaledIntRiemann (cp2UnitInt true) (c / 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Orientation-reversed Fubini–Study algebraic curvature tensor of `ℂℙ̄²(c)` (`J = thooftEtaBar 2`). -/
def riemannCP2Bar (c : ℝ) : AlgRiemann4D :=
  mkScaledIntRiemann (cp2UnitInt false) (c / 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact volume `Vol(ℂℙ²(c)) = (π² / 2) (4 / c)² = 8 π² / c²` (at `c = 4`, `Vol = π² / 2`). -/
def volCP2 (c : ℝ) : ℝ := 8 * Real.pi ^ 2 / c ^ 2

/-- **Fubini–Study `ℂℙ²(c)` Theorem:** For every holomorphic sectional curvature `c > 0`:
1. `ℂℙ²(c)` is Kähler-Einstein (`Ric₀ = 0`), scalar curvature `R_sc = 6 c`, self-dual (`W⁻ = 0`)
   with nonzero self-dual Weyl curvature (`|W⁺|² = (3 / 2) c² ≠ 0`, `W⁺ ≠ 0`).
2. Exact 4D Gauss–Bonnet–Chern `e₄ · Vol = 3 = χ(ℂℙ²)`, independent of `c`.
3. Exact Hirzebruch signature `L₁ · Vol = 1 = σ(ℂℙ²)` and Pontryagin integral `p₁ · Vol = 3`.
4. Exact cross-module bridges to `VanDerBlij.cp2Form` (`σ = 1`), `Hirzebruch.cpnRoots 2`
   (`L₁(ℂℙ²) = 1`), and `AHatPoly1 3 = -1 / 8`.
5. Strict Hitchin–Thorpe margin `2 (e₄ · Vol) - 3 |L₁ · Vol| = 3 > 0`. -/
theorem chern_weil_CP2 (c : ℝ) (hc : 0 < c) :
    let R := riemannCP2 c
    IsEinstein R ∧
    scalarCurv R = 6 * c ∧
    weylMinus R = 0 ∧ weylPlus R ≠ 0 ∧ weylPlusNormSq R = (3 / 2 : ℝ) * c ^ 2 ∧
    eulerDensity4D R * volCP2 c = 3 ∧
    pontryagin1Density4D R * volCP2 c = 3 ∧
    signatureDensity4D R * volCP2 c = 1 ∧
    signatureDensity4D R * volCP2 c = (latticeSignature cp2Form : ℝ) ∧
    signatureDensity4D R * volCP2 c = ((coeff 2 (mulSeq Q_L (cpnRoots 2)) : ℚ) : ℝ) ∧
    -(pontryagin1Density4D R * volCP2 c) / 24 = ((AHatPoly1 (3 : ℚ) : ℚ) : ℝ) ∧
    2 * (eulerDensity4D R * volCP2 c) - 3 * |signatureDensity4D R * volCP2 c| = 3 := by
  intro R
  have hAint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * cp2UnitInt true i j k l * thooftInt true q k l =
        if p = 2 ∧ q = 2 then (48 : ℤ) else 0 := by decide
  have hCint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt false p i j * cp2UnitInt true i j k l * thooftInt false q k l =
        if p = q then (16 : ℤ) else 0 := by decide
  have hBint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * cp2UnitInt true i j k l * thooftInt false q k l = 0 := by
    decide
  have hproj : ∀ (sd1 sd2 : Bool) (p q : Fin 3),
      (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
        thooftTensor sd1 p i j * R.val i j k l * thooftTensor sd2 q k l =
      (c / 32) *
        ((∑ i, ∑ j, ∑ k, ∑ l, thooftInt sd1 p i j * cp2UnitInt true i j k l * thooftInt sd2 q k l : ℤ) : ℝ) := by
    intro sd1 sd2 p q
    simp only [R, riemannCP2, mkScaledIntRiemann, thooftTensor, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hA : blockA R = ((3 / 2 : ℝ) * c) • matE22 := by
    ext p q
    have h := hproj true true p q; rw [hAint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor true q k l = _
    rw [h]; simp only [Matrix.smul_apply, matE22, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> (simp; try ring)
  have hC : blockC R = (c / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext p q
    have h := hproj false false p q; rw [hCint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor false p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> (simp; try ring)
  have hB : blockB R = 0 := by
    ext p q
    have h := hproj true false p q; rw [hBint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp
  have hE : IsEinstein R := (isEinstein_iff_blockB_eq_zero R).mpr hB
  have hsc : scalarCurv R = 6 * c := by
    have htr := trace_blockC_eq R
    rw [hC, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [smul_eq_mul, Nat.cast_ofNat] at htr; linarith
  have hWm : weylMinus R = 0 := by
    ext p q; simp [weylMinus, hC, scalarBlock, hsc]; ring
  have hWm0 : weylMinusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hWm
  have hWpNorm : weylPlusNormSq R = (3 / 2 : ℝ) * c ^ 2 := by
    unfold weylPlusNormSq weylPlus scalarBlock
    rw [hA, hsc, matNormSq_diag_e22]; ring
  have hWpNe : weylPlus R ≠ 0 := by
    intro h0; have hsq : weylPlusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr h0
    rw [hWpNorm] at hsq; nlinarith [sq_pos_of_pos hc]
  have hR0 : ricci0NormSq R = 0 := (isEinstein_iff_ricci0NormSq_eq_zero R).mp hE
  have hc0 : c ≠ 0 := ne_of_gt hc
  have he4 : eulerDensity4D R * volCP2 c = 3 := by
    rw [eulerDensity4D_eq_decomp, hWpNorm, hWm0, hR0, hsc, volCP2]
    field_simp [Real.pi_ne_zero, hc0]; ring
  have hp1 : pontryagin1Density4D R * volCP2 c = 3 := by
    rw [pontryagin1Density4D_eq_decomp, hWpNorm, hWm0, volCP2]
    field_simp [Real.pi_ne_zero, hc0]; ring
  have hsig : signatureDensity4D R * volCP2 c = 1 := by
    rw [signatureDensity4D, mul_assoc, hp1]; norm_num
  refine ⟨hE, hsc, hWm, hWpNe, hWpNorm, he4, hp1, hsig, ?_, ?_, ?_, ?_⟩
  · rw [hsig, cp2Form_signature]; norm_num
  · rw [hsig, cpn_hirzebruch_benchmarks.1]; norm_num
  · rw [hp1]; simp [AHatPoly1, smul_eq_mul]; norm_num
  · rw [he4, hsig]; norm_num

/-- **Orientation-Reversed `ℂℙ̄²(c)` Sanity Check:** Reversing orientation flips self-dual to
anti-self-dual (`W⁺ = 0, W⁻ ≠ 0`), preserves `e₄ · Vol = 3`, and negates the signature to
`L₁ · Vol = -1` (`p₁ · Vol = -3`). -/
theorem chern_weil_CP2Bar (c : ℝ) (hc : 0 < c) :
    let R := riemannCP2Bar c
    IsEinstein R ∧
    weylPlus R = 0 ∧ weylMinus R ≠ 0 ∧
    eulerDensity4D R * volCP2 c = 3 ∧
    signatureDensity4D R * volCP2 c = -1 := by
  intro R
  have hAint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * cp2UnitInt false i j k l * thooftInt true q k l =
        if p = q then (16 : ℤ) else 0 := by decide
  have hCint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt false p i j * cp2UnitInt false i j k l * thooftInt false q k l =
        if p = 2 ∧ q = 2 then (48 : ℤ) else 0 := by decide
  have hBint : ∀ p q : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, thooftInt true p i j * cp2UnitInt false i j k l * thooftInt false q k l = 0 := by
    decide
  have hproj : ∀ (sd1 sd2 : Bool) (p q : Fin 3),
      (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
        thooftTensor sd1 p i j * R.val i j k l * thooftTensor sd2 q k l =
      (c / 32) *
        ((∑ i, ∑ j, ∑ k, ∑ l, thooftInt sd1 p i j * cp2UnitInt false i j k l * thooftInt sd2 q k l : ℤ) : ℝ) := by
    intro sd1 sd2 p q
    simp only [R, riemannCP2Bar, mkScaledIntRiemann, thooftTensor, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hA : blockA R = (c / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext p q
    have h := hproj true true p q; rw [hAint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor true q k l = _
    rw [h]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> (simp; try ring)
  have hC : blockC R = ((3 / 2 : ℝ) * c) • matE22 := by
    ext p q
    have h := hproj false false p q; rw [hCint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor false p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp only [Matrix.smul_apply, matE22, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> (simp; try ring)
  have hB : blockB R = 0 := by
    ext p q
    have h := hproj true false p q; rw [hBint p q] at h
    change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      thooftTensor true p i j * R.val i j k l * thooftTensor false q k l = _
    rw [h]; simp
  have hE : IsEinstein R := (isEinstein_iff_blockB_eq_zero R).mpr hB
  have hsc : scalarCurv R = 6 * c := by
    have htr := trace_blockA_eq R
    rw [hA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [smul_eq_mul, Nat.cast_ofNat] at htr; linarith
  have hWp : weylPlus R = 0 := by
    ext p q; simp [weylPlus, hA, scalarBlock, hsc]; ring
  have hWp0 : weylPlusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr hWp
  have hWmNorm : weylMinusNormSq R = (3 / 2 : ℝ) * c ^ 2 := by
    unfold weylMinusNormSq weylMinus scalarBlock
    rw [hC, hsc, matNormSq_diag_e22]; ring
  have hWmNe : weylMinus R ≠ 0 := by
    intro h0; have hsq : weylMinusNormSq R = 0 := (matNormSq_eq_zero_iff _).mpr h0
    rw [hWmNorm] at hsq; nlinarith [sq_pos_of_pos hc]
  have hR0 : ricci0NormSq R = 0 := (isEinstein_iff_ricci0NormSq_eq_zero R).mp hE
  have hc0 : c ≠ 0 := ne_of_gt hc
  refine ⟨hE, hWp, hWmNe, ?_, ?_⟩
  · rw [eulerDensity4D_eq_decomp, hWp0, hWmNorm, hR0, hsc, volCP2]
    field_simp [Real.pi_ne_zero, hc0]; ring
  · rw [signatureDensity4D_eq_decomp, hWp0, hWmNorm, volCP2]
    field_simp [Real.pi_ne_zero, hc0]; ring

/-! ## Section 5: Master Summary Theorem -/

/-- **Master Summary Theorem (`curvature_4d_hitchin_thorpe_master`):**
Packages the complete 4D `SO(4) = SU(2)_+ × SU(2)_-` curvature decomposition, the exact
Gauss–Bonnet–Chern and Hirzebruch density identities, the pointwise and measure-theoretic
Hitchin–Thorpe inequalities with exact rigidity, the non-Einstein counterexample, the
topological obstructions (`K3` saturation and `#_k ℂℙ²` for `k ≥ 5`), and exact evaluations on
`S⁴(a)`, `S²(a) × S²(b)`, `ℂℙ²(c)`, and `ℂℙ̄²(c)`. -/
theorem curvature_4d_hitchin_thorpe_master :
    (∀ R : AlgRiemann4D,
      eulerDensity4D R = (1 / (8 * Real.pi ^ 2)) *
        (weylPlusNormSq R + weylMinusNormSq R - (1 / 2 : ℝ) * ricci0NormSq R +
          (scalarCurv R) ^ 2 / 24) ∧
      signatureDensity4D R = (1 / (12 * Real.pi ^ 2)) *
        (weylPlusNormSq R - weylMinusNormSq R)) ∧
    (∀ R : AlgRiemann4D, IsEinstein R →
      0 ≤ 2 * eulerDensity4D R - 3 * |signatureDensity4D R| ∧
      (2 * eulerDensity4D R = 3 * |signatureDensity4D R| ↔
        scalarCurv R = 0 ∧ (weylPlus R = 0 ∨ weylMinus R = 0))) ∧
    (∃ R : AlgRiemann4D, ¬ IsEinstein R ∧ 2 * eulerDensity4D R < 3 * |signatureDensity4D R|) ∧
    (∀ a : ℝ, 0 < a →
      eulerDensity4D (riemannS4 a) * volS4 a = 2 ∧
      signatureDensity4D (riemannS4 a) * volS4 a = 0) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      (IsEinstein (riemannS2xS2 a b) ↔ a = b) ∧
      eulerDensity4D (riemannS2xS2 a b) * volS2xS2 a b = 4 ∧
      signatureDensity4D (riemannS2xS2 a b) * volS2xS2 a b = 0) ∧
    (∀ c : ℝ, 0 < c →
      IsEinstein (riemannCP2 c) ∧ weylMinus (riemannCP2 c) = 0 ∧
      eulerDensity4D (riemannCP2 c) * volCP2 c = 3 ∧
      signatureDensity4D (riemannCP2 c) * volCP2 c = (latticeSignature cp2Form : ℝ) ∧
      signatureDensity4D (riemannCP2Bar c) * volCP2 c = -1) ∧
    (2 * (24 : ℤ) = 3 * |latticeSignature k3Form| ∧
      ∀ k : ℕ, 5 ≤ k → 2 * ((k : ℤ) + 2) < 3 * |(k : ℤ)|) :=
  ⟨fun R => ⟨eulerDensity4D_eq_decomp R, signatureDensity4D_eq_decomp R⟩,
   fun _ hE => ⟨hitchin_thorpe_pointwise hE, hitchin_thorpe_pointwise_eq_iff hE⟩,
   let ⟨R, h1, _, _, h4⟩ := hitchin_thorpe_nonEinstein_counterexample; ⟨R, h1, h4⟩,
   fun a ha => ⟨(chern_weil_S4 a ha).2.2.2.2.1, (chern_weil_S4 a ha).2.2.2.2.2⟩,
   fun a b ha hb => ⟨(chern_weil_S2xS2 a b ha hb).1,
     (chern_weil_S2xS2 a b ha hb).2.2.1, (chern_weil_S2xS2 a b ha hb).2.2.2.1⟩,
   fun c hc => ⟨(chern_weil_CP2 c hc).1, (chern_weil_CP2 c hc).2.2.1,
     (chern_weil_CP2 c hc).2.2.2.2.2.1, (chern_weil_CP2 c hc).2.2.2.2.2.2.2.2.1,
     (chern_weil_CP2Bar c hc).2.2.2.2⟩,
   ⟨hitchin_thorpe_topological_obstructions.{0, 0, 0}.1.1,
    hitchin_thorpe_topological_obstructions.{0, 0, 0}.2.2.2.1⟩⟩

end EverythingIsALie.Topology.Curvature4D
