/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import EverythingIsALie.Lie.Algebras.SimpleLieData
import EverythingIsALie.Gauge.RG.ExtensionsAndRG

/-!
# 5D Kawamura Orbifold GUTs & 6D Box-Anomaly Cancellation

Machine-checked formalization of higher-dimensional orbifold gauge symmetry breaking and
6D gravitational / box-anomaly cancellation:

1. **5D Kawamura Orbifold GUTs (`S¹ / (ℤ₂ × ℤ₂')`):**
   - Exact `ℤ₂ × ℤ₂'` orbifold parity matrices `kawamuraP = I₅` and
     `kawamuraP' = diag(-1, -1, -1, 1, 1)` (`P'² = I₅`, `det P' = -1`).
   - `kawamura_orbifold_doublet_triplet_projection`: exact algebraic proof that `P' v = v`
     projects out the color-triplet Higgs (`v 0 = v 1 = v 2 = 0`) while leaving the
     electroweak doublet `(v 3, v 4)` free, and that `P' X P' = X` kills all `12` off-diagonal
     leptoquark `(X, Y)` entries, leaving exactly the `8 + 3 + 1 = 12` zero-mode generators of
     `𝔤_SM = 𝔰𝔲(3)_c ⊕ 𝔰𝔲(2)_L ⊕ 𝔲(1)_Y` inside `𝔰𝔲(5)`.
   - `orbifold_5d_parameter_floor`: formalizes 5D orbifold compactification parameter counts
     (compactification radius `M_c = 1/R` and non-universal brane-localized gauge kinetic
     terms `δ_a` at the `G_SM`-preserving fixed point), proving `2 ≤ O.continuousParamCount`.

2. **6D `𝒩 = (1, 0)` Gravitational & Box-Anomaly Cancellation (`I₈ = (1/4) X₄ ∧ X̃₄`):**
   - `sixDGravAnomaly nH nV nT := nH - nV + 29 * nT - 273`.
   - `six_d_grav_anomaly_canonical_solutions`: exact K3 (`nT = 1`, `nH - nV = 244`) anomaly-free
     heterotic spectra for `(24, 0)` `E₇ × E₈` (`10 × (56, 1) + 65` neutral: `nH = 625, nV = 381`)
     and `(12 + 2m, 12 - 2m)` `E₇ × E₇` (`(4 + m) × (56, 1) + (4 - m) × (1, 56) + 62` neutral:
     `nH = 510, nV = 266`, including `(12, 12)` and `(18, 6)`), together with the direct
     Alvarez-Gaumé–Witten spectrum computation proving `I₈ = (1/4) X₄ ∧ X̃₄` for both families.
   - `six_d_zero_tensor_bound`: exact lower bounds `nH = nV + 273 ≥ 273` (`nT = 0`) and
     `nH = nV + 244 ≥ 244` (`nT = 1`).
-/

namespace EverythingIsALie.Gauge.StandardModel
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Gauge.RG
open scoped Matrix
open EverythingIsALie.Lie

/-! ### 1. 5D Kawamura Orbifold GUTs (`S¹ / (ℤ₂ × ℤ₂')`) -/

/-- Trivial `ℤ₂` orbifold parity matrix `P = diag(1, 1, 1, 1, 1)` on the `SU(5)` fundamental `5`
(preserving full `SU(5)` at the `y = 0` brane). -/
def kawamuraP : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.diagonal ![1, 1, 1, 1, 1]

/-- Symmetry-breaking `ℤ₂'` orbifold parity matrix `P' = diag(-1, -1, -1, 1, 1)` on the `SU(5)`
fundamental `5` (breaking `SU(5) → SU(3)_c × SU(2)_L × U(1)_Y` at the `y = πR/2` brane). -/
def kawamuraP' : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.diagonal ![-1, -1, -1, 1, 1]

/-- Canonical hypercharge generator `Y ∝ diag(-2, -2, -2, 3, 3)` inside `𝔰𝔲(5)`. -/
def su5HyperchargeDiag : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.diagonal ![-2, -2, -2, 3, 3]

/-- Basic group-theoretic invariants of the Kawamura `ℤ₂ × ℤ₂'` parity matrices:
`P = I₅`, `P² = I₅`, `det P = 1`, `P'² = I₅`, `det P' = -1`, and `P P' = P' P`. -/
theorem kawamura_parity_invariants :
    kawamuraP = 1 ∧
    kawamuraP * kawamuraP = 1 ∧
    kawamuraP.det = 1 ∧
    kawamuraP' * kawamuraP' = 1 ∧
    kawamuraP'.det = -1 ∧
    kawamuraP * kawamuraP' = kawamuraP' * kawamuraP := by
  have hP1 : kawamuraP = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kawamuraP]
  have hPP : kawamuraP * kawamuraP = 1 := by
    rw [hP1, mul_one]
  have hdetP : kawamuraP.det = 1 := by
    rw [hP1, Matrix.det_one]
  have hP'P' : kawamuraP' * kawamuraP' = 1 := by
    rw [kawamuraP', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp
  have hdetP' : kawamuraP'.det = -1 := by
    rw [kawamuraP', Matrix.det_diagonal, Fin.prod_univ_five]
    simp
  have hcomm : kawamuraP * kawamuraP' = kawamuraP' * kawamuraP := by
    rw [hP1, one_mul, mul_one]
  exact ⟨hP1, hPP, hdetP, hP'P', hdetP', hcomm⟩

/-- **Kawamura Orbifold Doublet–Triplet & `G_SM` Zero-Mode Projection (`kawamura_orbifold_doublet_triplet_projection`):**
1. **Fundamental Higgs `5_H = (T₃, H₂)`:** `P' v = v` holds if and only if the colored triplet
   vanishes (`v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0`), leaving the electroweak doublet `(v 3, v 4)`
   completely unconstrained (explicitly witnessed by `![0, 0, 0, h₁, h₂]`).
2. **Adjoint Gauge Algebra `𝔰𝔲(5)`:** `P' X P' = X` holds if and only if all off-diagonal
   leptoquark `(X, Y)` blocks vanish (`(i < 3 ∧ 3 ≤ j) ∨ (3 ≤ i ∧ j < 3) → X i j = 0`).
3. **Exact Zero-Mode & Leptoquark Counting:** There are exactly `12` projected-out `(X, Y)`
   off-diagonal entries and `13` surviving block-diagonal entries (`3×3` + `2×2`); imposing
   the single `𝔰𝔲(5)` tracelessness constraint leaves `8 + 3 + 1 = 12 = dim(G_SM)` unbroken
   zero-mode generators (including the traceless `P'`-even hypercharge `su5HyperchargeDiag`)
   and `24 - 12 = 12` massive KK `(X, Y)` modes. -/
theorem kawamura_orbifold_doublet_triplet_projection :
    (∀ v : Fin 5 → ℚ,
      kawamuraP'.mulVec v = v ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∧
    (∀ h₁ h₂ : ℚ,
      kawamuraP'.mulVec ![0, 0, 0, h₁, h₂] = ![0, 0, 0, h₁, h₂]) ∧
    (∀ X : Matrix (Fin 5) (Fin 5) ℚ,
      kawamuraP' * X * kawamuraP' = X ↔
        ∀ i j : Fin 5, ((i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3)) → X i j = 0) ∧
    (kawamuraP' * su5HyperchargeDiag * kawamuraP' = su5HyperchargeDiag ∧
      Matrix.trace su5HyperchargeDiag = 0 ∧
      su5HyperchargeDiag ≠ 0) ∧
    ((Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        (p.1.val < 3 ∧ 3 ≤ p.2.val) ∨ (3 ≤ p.1.val ∧ p.2.val < 3)).card = 12 ∧
      (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        (p.1.val < 3 ∧ p.2.val < 3) ∨ (3 ≤ p.1.val ∧ 3 ≤ p.2.val)).card = 13 ∧
      8 + 3 + 1 = ReductiveGaugeAlgebra.smAlgebra.totalDim ∧
      ReductiveGaugeAlgebra.smAlgebra.totalDim + 12 = ReductiveGaugeAlgebra.su5Algebra.totalDim) := by
  have hvec : ∀ v : Fin 5 → ℚ,
      kawamuraP'.mulVec v = v ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    intro v
    constructor
    · intro hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      have h2 := congrFun hv 2
      simp [kawamuraP', Matrix.mulVec_diagonal] at h0 h1 h2
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩
      ext i
      fin_cases i <;> simp [kawamuraP', Matrix.mulVec_diagonal, h0, h1, h2]
  have hwit : ∀ h₁ h₂ : ℚ,
      kawamuraP'.mulVec ![0, 0, 0, h₁, h₂] = ![0, 0, 0, h₁, h₂] := by
    intro h₁ h₂
    rw [hvec]
    simp
  have hadj : ∀ X : Matrix (Fin 5) (Fin 5) ℚ,
      kawamuraP' * X * kawamuraP' = X ↔
        ∀ i j : Fin 5, ((i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3)) → X i j = 0 := by
    intro X
    constructor
    · intro hX i j hij
      have hentry := congrFun (congrFun hX i) j
      simp only [kawamuraP', Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
      fin_cases i <;> fin_cases j <;> simp at hij hentry ⊢ <;> linarith
    · intro hzero
      ext i j
      simp only [kawamuraP', Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : (i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3)
      · rw [hzero i j hij]; ring
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hY : kawamuraP' * su5HyperchargeDiag * kawamuraP' = su5HyperchargeDiag ∧
      Matrix.trace su5HyperchargeDiag = 0 ∧ su5HyperchargeDiag ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hadj]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [su5HyperchargeDiag, Matrix.diagonal] at hij ⊢
    · simp [su5HyperchargeDiag, Matrix.trace, Matrix.diag, Fin.sum_univ_five]
      norm_num
    · intro h0
      have h00 := congrFun (congrFun h0 0) 0
      simp [su5HyperchargeDiag, Matrix.diagonal] at h00
  have hcounts :
      (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        (p.1.val < 3 ∧ 3 ≤ p.2.val) ∨ (3 ≤ p.1.val ∧ p.2.val < 3)).card = 12 ∧
      (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        (p.1.val < 3 ∧ p.2.val < 3) ∨ (3 ≤ p.1.val ∧ 3 ≤ p.2.val)).card = 13 ∧
      8 + 3 + 1 = ReductiveGaugeAlgebra.smAlgebra.totalDim ∧
      ReductiveGaugeAlgebra.smAlgebra.totalDim + 12 = ReductiveGaugeAlgebra.su5Algebra.totalDim := by
    decide
  exact ⟨hvec, hwit, hadj, hY, hcounts⟩

/-- Concrete parameter-accounting record for a 5D `S¹ / (ℤ₂ × ℤ₂')` orbifold GUT
(zero uninterpreted `Prop` fields).
Tracks the compactification radius / KK threshold scales (`M_c = 1/R`), the non-universal
brane-localized gauge kinetic splitting parameters `δ_a` at the `G_SM`-symmetric fixed brane,
the continuous bulk/brane matter & Yukawa parameters, and discrete orbifold/localization choices. -/
structure Orbifold5DCompactification where
  name : String
  bulkGauge : ReductiveGaugeAlgebra
  zeroModeGauge : ReductiveGaugeAlgebra
  /-- Number of compactification radii / KK scales (`M_c = 1/R`). -/
  kkScaleCount : ℕ
  /-- Number of independent brane-localized gauge kinetic splittings `δ_a(y = πR/2)`. -/
  braneKineticSplitCount : ℕ
  /-- Continuous bulk/brane Yukawa, neutrino/seesaw, and dark/PQ parameters. -/
  matterParamCount : ℕ
  /-- Discrete orbifold twist and matter-localization choices. -/
  discreteChoiceCount : ℕ
  deriving DecidableEq, Repr

namespace Orbifold5DCompactification

/-- Total continuous 4D EFT parameters of a 5D orbifold compactification:
brane-localized kinetic splittings + bulk/brane matter parameters + KK threshold scales. -/
def continuousParamCount (O : Orbifold5DCompactification) : ℕ :=
  O.braneKineticSplitCount + O.matterParamCount + O.kkScaleCount

/-- Canonical Kawamura 5D `SU(5)` orbifold GUT witness on `S¹ / (ℤ₂ × ℤ₂')`:
`1` compactification scale `M_c = 1/R`, `2` independent non-universal brane-localized kinetic
splittings `(δ₁ - δ₃, δ₂ - δ₃)` at `y = πR/2`, plus minimal matter/seesaw/PQ completion (`20`). -/
def kawamuraSU5Witness : Orbifold5DCompactification :=
  { name := "Kawamura5DSU5Orbifold"
    bulkGauge := ReductiveGaugeAlgebra.su5Algebra
    zeroModeGauge := ReductiveGaugeAlgebra.smAlgebra
    kkScaleCount := 1
    braneKineticSplitCount := 2
    matterParamCount := 20
    discreteChoiceCount := 3 }

end Orbifold5DCompactification

/-- **5D Orbifold Parameter Floor (`orbifold_5d_parameter_floor`):**
1. **Universal brane kinetic shifts preserve the 1-loop `B`-ratio:** adding a universal shift `Δ`
   to `(1/α₃, 1/α₂, 1/α₁)` (equivalently to `(b₃, b₂, b₁^{GUT})`) leaves `B = 218/115`
   unchanged, so matching the observed low-energy SM gauge couplings at `M_c = 1/R` requires
   non-universal brane-localized kinetic terms (`δ_a`) and/or split KK running.
2. **Strict Parameter Floor:** Any 5D orbifold GUT with at least one compactification radius
   (`1 ≤ O.kkScaleCount`) and at least one non-universal brane-localized gauge kinetic splitting
   (`1 ≤ O.braneKineticSplitCount`) satisfies `2 ≤ O.continuousParamCount`
   (`0 < O.continuousParamCount`).
3. **Non-vacuity:** Witnessed explicitly by `Orbifold5DCompactification.kawamuraSU5Witness`
   (`kkScaleCount = 1`, `braneKineticSplitCount = 2`, `continuousParamCount = 23 > 0`). -/
theorem orbifold_5d_parameter_floor :
    (∀ Δ : ℚ, bRatio (smB3 + Δ) (smB2 + Δ) (smB1GUT + Δ) = 218 / 115) ∧
    (∀ O : Orbifold5DCompactification,
      1 ≤ O.kkScaleCount →
      1 ≤ O.braneKineticSplitCount →
      2 ≤ O.continuousParamCount ∧
      0 < O.continuousParamCount ∧
      O.continuousParamCount ≠ 0) ∧
    (Orbifold5DCompactification.kawamuraSU5Witness.kkScaleCount = 1 ∧
      Orbifold5DCompactification.kawamuraSU5Witness.braneKineticSplitCount = 2 ∧
      Orbifold5DCompactification.kawamuraSU5Witness.continuousParamCount = 23) := by
  refine ⟨?_, ?_, by decide⟩
  · intro Δ
    rw [complete_gut_multiplet_b_ratio_invariant, sm_b_ratio_exact]
  · intro O hkk hbr
    unfold Orbifold5DCompactification.continuousParamCount
    refine ⟨by omega, by omega, by omega⟩

/-! ### 2. 6D `𝒩 = (1, 0)` Gravitational & Green–Schwarz Box-Anomaly Factorization -/

/-- Exact 6D `𝒩 = (1, 0)` supergravity irreducible `tr R⁴` gravitational anomaly coefficient:
`A_grav^(6D)(nH, nV, nT) = nH - nV + 29 nT - 273`.
Cancellation requires `sixDGravAnomaly nH nV nT = 0`, i.e., `nH - nV + 29 nT = 273`. -/
def sixDGravAnomaly (nH nV nT : ℕ) : ℤ :=
  (nH : ℤ) - (nV : ℤ) + 29 * (nT : ℤ) - 273

/-- Alvarez-Gaumé–Witten 6D `𝒩 = (1, 0)` 8-form anomaly polynomial `I₈` for a two-factor
gauge group with `nT = 1`, `nH - nV = 244` (so `tr R⁴` cancels and the `(tr R²)²` coefficient is
`(244 + 1) / 4608 + 215 / 23040 = 1 / 16`, i.e., `(1 / 4) r₂²` in `r₂ = (1/2) tr R²`), and no
bifundamental matter, evaluated directly from the adjoint and matter quadratic/quartic traces. -/
def sixDTwoFactorI8 (r2 trAdj1F2 trAdj1F4 trMat1F2 trMat1F4
    trAdj2F2 trAdj2F4 trMat2F2 trMat2F4 : ℚ) : ℚ :=
  (1 / 4) * r2 ^ 2
    - (1 / 48) * r2 * ((trMat1F2 - trAdj1F2) + (trMat2F2 - trAdj2F2))
    + (1 / 24) * ((trMat1F4 - trAdj1F4) + (trMat2F4 - trAdj2F4))

/-- First Green–Schwarz 4-form factor `X₄ = r₂ - f₁ - f₂` in instanton-normalized variables
`r₂ = (1/2) tr R²` and `f_a = (1 / (2 h∨_a)) Tr_adj F_a²` (`(1/36) Tr_adj` for `E₇`,
`(1/60) Tr_adj` for `E₈`). -/
def sixDBoxX4 (r2 f1 f2 : ℚ) : ℚ := r2 - f1 - f2

/-- Second Green–Schwarz 4-form factor `X̃₄ = r₂ - a₁ f₁ - a₂ f₂`. -/
def sixDBoxX4Tilde (r2 f1 f2 a1 a2 : ℚ) : ℚ := r2 - a1 * f1 - a2 * f2

/-- **6D Heterotic K3 Anomaly-Free Spectra & Spectrum-Computed `I₈ = (1/4) X₄ ∧ X̃₄` Factorization:**
1. For `nT = 1`, gravitational anomaly cancellation is `nH - nV = 244`.
2. Real anomaly-free heterotic K3 spectra:
   - `(24, 0)` `E₇ × E₈`: `10 × (56, 1) + 65` neutral (`nH = 625, nV = 133 + 248 = 381`);
   - `(12, 12)` `E₇ × E₇`: `4 × (56, 1) + 4 × (1, 56) + 62` neutral (`nH = 510, nV = 266`);
   - `(18, 6)` `E₇ × E₇`: `7 × (56, 1) + 1 × (1, 56) + 62` neutral (`nH = 510, nV = 266`).
3. Using the `E₇` trace identities (`Tr_adj F² = 36 f = 3 Tr_56 F²`,
   `Tr_adj F⁴ = 24 f² = (1/6)(Tr_56 F²)²`, `Tr_56 F⁴ = 6 f² = (1/24)(Tr_56 F²)²`) and `E₈`
   identities (`Tr_adj F² = 60 f`, `Tr_adj F⁴ = 36 f² = (1/100)(Tr_adj F²)²`), the actual
   spectrum-computed 8-form polynomial `sixDTwoFactorI8` factorizes identically as:
   - `(24, 0)` `E₇ × E₈`: `I₈ = (1/4)(r₂ - f₁ - f₂)(r₂ - 6 f₁ + 6 f₂)`;
   - `(12 + 2m, 12 - 2m)` `E₇ × E₇` (`(4 + m) × (56, 1) + (4 - m) × (1, 56) + 62` neutral):
     `I₈ = (1/4)(r₂ - f₁ - f₂)(r₂ - m f₁ + m f₂)` (in particular `(1/4)(r₂ - f₁ - f₂) r₂` at `m = 0`). -/
theorem six_d_grav_anomaly_canonical_solutions :
    (∀ nH nV : ℕ, sixDGravAnomaly nH nV 1 = 0 ↔ (nH : ℤ) - (nV : ℤ) = 244) ∧
    (10 * 56 + 65 = 625 ∧ sixDGravAnomaly 625 (SimpleLieType.E7.dim + SimpleLieType.E8.dim) 1 = 0) ∧
    (4 * 56 + 4 * 56 + 62 = 510 ∧ sixDGravAnomaly 510 (SimpleLieType.E7.dim + SimpleLieType.E7.dim) 1 = 0) ∧
    (7 * 56 + 1 * 56 + 62 = 510 ∧ sixDGravAnomaly 510 (SimpleLieType.E7.dim + SimpleLieType.E7.dim) 1 = 0) ∧
    (∀ f1 f2 : ℚ,
      24 * f1 ^ 2 = (1 / 6) * (12 * f1) ^ 2 ∧
      6 * f1 ^ 2 = (1 / 24) * (12 * f1) ^ 2 ∧
      36 * f2 ^ 2 = (1 / 100) * (60 * f2) ^ 2) ∧
    (∀ r2 f1 f2 : ℚ,
      sixDTwoFactorI8 r2 (36 * f1) (24 * f1 ^ 2) (10 * (12 * f1)) (10 * (6 * f1 ^ 2))
        (60 * f2) (36 * f2 ^ 2) 0 0 =
        (1 / 4) * sixDBoxX4 r2 f1 f2 * sixDBoxX4Tilde r2 f1 f2 6 (-6)) ∧
    (∀ r2 f1 f2 m : ℚ,
      sixDTwoFactorI8 r2 (36 * f1) (24 * f1 ^ 2) ((4 + m) * (12 * f1)) ((4 + m) * (6 * f1 ^ 2))
        (36 * f2) (24 * f2 ^ 2) ((4 - m) * (12 * f2)) ((4 - m) * (6 * f2 ^ 2)) =
        (1 / 4) * sixDBoxX4 r2 f1 f2 * sixDBoxX4Tilde r2 f1 f2 m (-m)) := by
  refine ⟨?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro nH nV
    unfold sixDGravAnomaly
    omega
  · intro f1 f2
    refine ⟨by ring, by ring, by ring⟩
  · intro r2 f1 f2
    unfold sixDTwoFactorI8 sixDBoxX4 sixDBoxX4Tilde
    ring
  · intro r2 f1 f2 m
    unfold sixDTwoFactorI8 sixDBoxX4 sixDBoxX4Tilde
    ring

/-- **6D Zero- and Single-Tensor Hypermultiplet Floors (`six_d_zero_tensor_bound`):**
1. For `nT = 0`: `sixDGravAnomaly nH nV 0 = 0 ↔ nH = nV + 273`; in particular `273 ≤ nH`,
   and even a completely trivial gauge group (`nV = 0`) forces `nH = 273` neutral hypermultiplets.
2. For `nT = 1`: `sixDGravAnomaly nH nV 1 = 0 ↔ nH = nV + 244`; in particular `244 ≤ nH`,
   and even a completely trivial gauge group (`nV = 0`) forces `nH = 244` neutral hypermultiplets.
3. More generally, for any `nT ≤ 9`, `sixDGravAnomaly nH nV nT = 0 → 273 - 29 * nT ≤ nH`
   (showing why `nT ≥ 10` is necessary to reach `nH = 0` non-Higgsable clusters in 6D F-theory). -/
theorem six_d_zero_tensor_bound :
    (∀ nH nV : ℕ, sixDGravAnomaly nH nV 0 = 0 ↔ nH = nV + 273) ∧
    (∀ nH : ℕ, sixDGravAnomaly nH 0 0 = 0 ↔ nH = 273) ∧
    (∀ nH nV : ℕ, sixDGravAnomaly nH nV 0 = 0 → 273 ≤ nH) ∧
    (∀ nH nV : ℕ, sixDGravAnomaly nH nV 1 = 0 ↔ nH = nV + 244) ∧
    (∀ nH : ℕ, sixDGravAnomaly nH 0 1 = 0 ↔ nH = 244) ∧
    (∀ nH nV : ℕ, sixDGravAnomaly nH nV 1 = 0 → 244 ≤ nH) ∧
    (∀ nH nV nT : ℕ, nT ≤ 9 → sixDGravAnomaly nH nV nT = 0 → 273 - 29 * nT ≤ nH) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nH nV; unfold sixDGravAnomaly; omega
  · intro nH; unfold sixDGravAnomaly; omega
  · intro nH nV h; unfold sixDGravAnomaly at h; omega
  · intro nH nV; unfold sixDGravAnomaly; omega
  · intro nH; unfold sixDGravAnomaly; omega
  · intro nH nV h; unfold sixDGravAnomaly at h; omega
  · intro nH nV nT hT h; unfold sixDGravAnomaly at h; omega

end EverythingIsALie.Gauge.StandardModel