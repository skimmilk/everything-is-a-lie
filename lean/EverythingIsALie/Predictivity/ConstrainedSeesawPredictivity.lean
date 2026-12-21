/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import EverythingIsALie.Predictivity.LagrangianParameterCount
import EverythingIsALie.Likelihood.PDGCouplingBox
import EverythingIsALie.Data.PDG2024

/-!
# Constrained Flavor/Texture-Zero Seesaw Predictivity & PDG-Derived `B`-Ratio Box

Separates **generic-mechanism** predictivity ceilings from
**constrained** flavor/texture mechanisms where a positive prediction margin is achievable,
and derives the gauge-unification `B`-ratio bounds directly from the PDG 2024 `α_i(M_Z)` box:

1. **PDG 2024 `α_i(M_Z)`-Derived `B`-Ratio Box:** derives `InPDG2024GaugeBox` from PDG 2024
   `(α_em⁻¹, sin²θ_W, α_s)` and uses `pdg2024_box_exp_b_ratio_bounds` directly to prove
   `canonical_gut_pdg_alpha_box_forces_split_threshold` (`g.predictionMargin ≤ 0`).
2. **Constrained Mechanism 1 (`A₄` / Tribimaximal Seesaw):** explicit `3 × 3` symmetric
   `tbmMassMatrix` with `mulVec`-verified orthogonal eigenvectors `(2,-1,-1), (1,1,1), (0,1,-1)`.
   Minimal 2-coupling `A₄` specialization (`3` real parameters, `rank = 3`, prediction margin `+6 > 0`)
   predicts `sin²θ₁₃ = 0`, empirically falsified by Daya Bay / PDG 2024 `[213/10000, 227/10000]`.
3. **Constrained Mechanism 2 (Two-Zero Weinberg Texture `A₁`, `M_{ee} = M_{eμ} = 0`):**
   `4` complex entries minus faithful `U(1)_L³` rephasings = `5` derived real parameters;
   full-rank witness `!![0, 0, 1; 0, 1, 0; 1, 0, 1]` (`det = -1`, `rank = 3`) achieves
   prediction margin `+4 > 0` with sharp `0νββ` prediction `M_{ee} = 0` (`m_{ββ} = 0`).
4. **Unified `ConstrainedNeutrinoMechanism`:** scopes `generic_subclass_nonpositive_margin`
   explicitly to generic mechanisms and proves
   `constrained_twoZeroA1_disproves_universal_nonpositive_margin`.
-/

namespace EverythingIsALie.Predictivity
open SymmetryPhysics.Gauge.RG EverythingIsALie.Likelihood
open Matrix EverythingIsALie.Data

private lemma csp_rank_eq_three_of_det_ne_zero (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : M.det ≠ 0) : M.rank = 3 := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have h1 : (M * M⁻¹).rank = 3 := by rw [hmul, Matrix.rank_one]; simp
  have h2 : (M * M⁻¹).rank ≤ M.rank := Matrix.rank_mul_le_left M M⁻¹
  have h3 : M.rank ≤ 3 := by simpa using Matrix.rank_le_card_height M
  omega

/-- Number of independent low-energy Majorana neutrino observables at mass-matrix rank `r`:
`0 → 0`, `1 → 5`, `2 → 7`, `r ≥ 3 → 9`. -/
def lowEnergyNeutrinoObsOfRank : ℕ → ℕ
  | 0 => 0
  | 1 => 5
  | 2 => 7
  | _ => 9

private lemma lowEnergyNeutrinoObsOfRank_le_nine : ∀ r, lowEnergyNeutrinoObsOfRank r ≤ 9
  | 0 | 1 | 2 => by decide
  | _ + 3 => by simp [lowEnergyNeutrinoObsOfRank]

/-- Linear-algebraic Type-I seesaw rank bound: `rank (Y * invMR * Yᵀ) ≤ min 3 nR`. -/
theorem seesaw_massMatrix_rank_le (nR : ℕ)
    (Y : Matrix (Fin 3) (Fin nR) ℂ) (invMR : Matrix (Fin nR) (Fin nR) ℂ) :
    (Y * invMR * Y.transpose).rank ≤ nR ∧ (Y * invMR * Y.transpose).rank ≤ 3 := by
  have h1 : (Y * invMR * Y.transpose).rank ≤ (Y * invMR).rank :=
    Matrix.rank_mul_le_left (Y * invMR) Y.transpose
  have h2 : (Y * invMR).rank ≤ invMR.rank := Matrix.rank_mul_le_right Y invMR
  have h3 : invMR.rank ≤ Fintype.card (Fin nR) := Matrix.rank_le_card_width invMR
  have h4 : (Y * invMR * Y.transpose).rank ≤ Fintype.card (Fin 3) :=
    Matrix.rank_le_card_height (Y * invMR * Y.transpose)
  simp only [Fintype.card_fin] at h3 h4
  exact ⟨le_trans (le_trans h1 h2) h3, h4⟩

/-- Concrete 1-loop gauge sector: either pure SM or a canonical simple GUT with `δb` and
`nSplitThresholds` intermediate split mass scales. -/
inductive GaugeSectorSpec where
  | smOnly
  | canonicalGUT (δb : BetaShift) (nSplitThresholds : ℕ)

/-- Net gauge-sector prediction margin relative to the 3 SM gauge couplings (`1 - k`). -/
def GaugeSectorSpec.predictionMargin : GaugeSectorSpec → ℤ
  | .smOnly => 0
  | .canonicalGUT _ k => 1 - (k : ℤ)

/-! ### 1. PDG 2024 `α_i(M_Z)`-Derived `B`-Ratio Box -/

/-- **Direct Derivation of `InPDG2024GaugeBox` from PDG 2024 `(α_em⁻¹, sin²θ_W, α_s)`:**
Every point in `PDG2024ElectroweakBox` maps via
`(α₃⁻¹, α₂⁻¹, α₁^{GUT -1}) = (1/α_s, α_em⁻¹ sin²θ_W, (3/5) α_em⁻¹ (1 - sin²θ_W))`
into `InPDG2024GaugeBox` (`PDGCouplingBox.lean`). -/
theorem pdg2024_ew_box_implies_gauge_box (alphaEmInv sin2ThetaW alphaS : ℚ)
    (hEW : PDG2024ElectroweakBox alphaEmInv sin2ThetaW alphaS) :
    InPDG2024GaugeBox (1 / alphaS) (alphaEmInv * sin2ThetaW)
      ((3 / 5) * alphaEmInv * (1 - sin2ThetaW)) := by
  rcases hEW with ⟨⟨hEmLo, hEmHi⟩, ⟨hWLo, hWHi⟩, ⟨hSLo, hSHi⟩⟩
  have hSpos : (0 : ℚ) < alphaS := by linarith
  have h3lo : (835 / 100 : ℚ) ≤ 1 / alphaS := by
    rw [le_div_iff₀ hSpos]; nlinarith
  have h3hi : 1 / alphaS ≤ (860 / 100 : ℚ) := by
    rw [div_le_iff₀ hSpos]; nlinarith
  have h2lo : (12790 / 100 : ℚ) * (2311 / 10000) ≤ alphaEmInv * sin2ThetaW :=
    mul_le_mul hEmLo hWLo (by norm_num) (by linarith)
  have h2hi : alphaEmInv * sin2ThetaW ≤ (12796 / 100 : ℚ) * (2315 / 10000) :=
    mul_le_mul hEmHi hWHi (by linarith) (by norm_num)
  have h1lo : (12790 / 100 : ℚ) * (1 - 2315 / 10000) ≤ alphaEmInv * (1 - sin2ThetaW) :=
    mul_le_mul hEmLo (by linarith) (by norm_num) (by linarith)
  have h1hi : alphaEmInv * (1 - sin2ThetaW) ≤ (12796 / 100 : ℚ) * (1 - 2311 / 10000) :=
    mul_le_mul hEmHi (by linarith) (by linarith) (by norm_num)
  unfold InPDG2024GaugeBox
  exact ⟨⟨h3lo, h3hi⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- PDG 2024 `α_i(M_Z)`-derived 1-loop gauge unification predicate:
requires `bRatio (smB3 + δb.d3) (smB2 + δb.d2) (smB1GUT + δb.d1GUT)` to equal
`expBRatio a3Inv a2Inv a1GUTInv` at some coupling triple inside `InPDG2024GaugeBox`,
with complete GUT multiplets whenever `k = 0`. -/
def GaugeSectorSpec.matchesPDG2024AlphaBox : GaugeSectorSpec → Prop
  | .smOnly => True
  | .canonicalGUT δb k =>
      (k = 0 → ∃ Δ : ℚ, δb = ⟨Δ, Δ, Δ⟩) ∧
      ∃ a3Inv a2Inv a1GUTInv : ℚ,
        InPDG2024GaugeBox a3Inv a2Inv a1GUTInv ∧
        bRatio (smB3 + δb.d3) (smB2 + δb.d2) (smB1GUT + δb.d1GUT) =
          expBRatio a3Inv a2Inv a1GUTInv

/-- **PDG 2024 `α_i(M_Z)`-Box Canonical GUT Obstruction:**
1. No zero-threshold complete-multiplet canonical GUT `⟨Δ, Δ, Δ⟩, k = 0` matches
   `InPDG2024GaugeBox` (proved directly from `pdg2024_box_exp_b_ratio_bounds`).
2. Consequently, every `GaugeSectorSpec` satisfying `matchesPDG2024AlphaBox` has
   `g.predictionMargin ≤ 0`. -/
theorem canonical_gut_pdg_alpha_box_forces_split_threshold :
    (∀ Δ : ℚ, ¬ (GaugeSectorSpec.canonicalGUT ⟨Δ, Δ, Δ⟩ 0).matchesPDG2024AlphaBox) ∧
    (∀ g : GaugeSectorSpec, g.matchesPDG2024AlphaBox → g.predictionMargin ≤ 0) := by
  have hNoComp : ∀ Δ : ℚ,
      ¬ (GaugeSectorSpec.canonicalGUT ⟨Δ, Δ, Δ⟩ 0).matchesPDG2024AlphaBox := by
    intro Δ hM
    rcases hM with ⟨_, a3, a2, a1, hIn, hEq⟩
    have hInv := complete_gut_multiplet_b_ratio_invariant smB3 smB2 smB1GUT Δ
    have hLt := (pdg2024_box_exp_b_ratio_bounds a3 a2 a1 hIn).2.2.2.2
    rw [hInv] at hEq
    linarith
  refine ⟨hNoComp, ?_⟩
  intro g hM
  cases g with
  | smOnly => simp [GaugeSectorSpec.predictionMargin]
  | canonicalGUT δb k =>
    cases k with
    | zero =>
      rcases hM.1 rfl with ⟨Δ, rfl⟩
      exact absurd hM (hNoComp Δ)
    | succ k' =>
      simp only [GaugeSectorSpec.predictionMargin]
      omega

/-! ### 2. Constrained Mechanism 1 — `A₄` / Tribimaximal (TBM) Minimal Seesaw -/

/-- Unnormalized orthogonal Harrison–Perkins–Scott tribimaximal eigenvectors over `ℂ`. -/
def tbmV1 : Fin 3 → ℂ := ![2, -1, -1]
def tbmV2 : Fin 3 → ℂ := ![1, 1, 1]
def tbmV3 : Fin 3 → ℂ := ![0, 1, -1]

/-- Normalized real tribimaximal PMNS columns `u₁, u₂, u₃`. -/
noncomputable def tbmU1 : Fin 3 → ℝ := ![2 / Real.sqrt 6, -1 / Real.sqrt 6, -1 / Real.sqrt 6]
noncomputable def tbmU2 : Fin 3 → ℝ := ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
noncomputable def tbmU3 : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, -1 / Real.sqrt 2]

/-- General tribimaximal symmetric `3 × 3` complex Majorana neutrino mass matrix
`M_TBM(m₁, m₂, m₃) = (m₁/6) v₁ v₁ᵀ + (m₂/3) v₂ v₂ᵀ + (m₃/2) v₃ v₃ᵀ`. -/
noncomputable def tbmMassMatrix (m₁ m₂ m₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(2 / 3) * m₁ + (1 / 3) * m₂, -(1 / 3) * m₁ + (1 / 3) * m₂, -(1 / 3) * m₁ + (1 / 3) * m₂;
     -(1 / 3) * m₁ + (1 / 3) * m₂,
       (1 / 6) * m₁ + (1 / 3) * m₂ + (1 / 2) * m₃,
       (1 / 6) * m₁ + (1 / 3) * m₂ - (1 / 2) * m₃;
     -(1 / 3) * m₁ + (1 / 3) * m₂,
       (1 / 6) * m₁ + (1 / 3) * m₂ - (1 / 2) * m₃,
       (1 / 6) * m₁ + (1 / 3) * m₂ + (1 / 2) * m₃]

/-- Minimal Altarelli–Feruglio `A₄` seesaw mass matrix with two complex couplings `(a, b)`:
eigenvalues `(m₁, m₂, m₃) = (a + b, a, b - a)` obeying the exact sum rule `m₁ - m₃ = 2 m₂`. -/
noncomputable def a4TBMMassMatrix (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  tbmMassMatrix (a + b) a (b - a)

theorem tbmMassMatrix_symm (m₁ m₂ m₃ : ℂ) :
    (tbmMassMatrix m₁ m₂ m₃).transpose = tbmMassMatrix m₁ m₂ m₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tbmMassMatrix]

theorem a4TBMMassMatrix_explicit (a b : ℂ) :
    a4TBMMassMatrix a b =
      !![a + (2 / 3) * b, -(1 / 3) * b, -(1 / 3) * b;
         -(1 / 3) * b, (2 / 3) * b, a - (1 / 3) * b;
         -(1 / 3) * b, a - (1 / 3) * b, (2 / 3) * b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a4TBMMassMatrix, tbmMassMatrix] <;> ring

theorem tbmMassMatrix_mulVec_v1 (m₁ m₂ m₃ : ℂ) :
    tbmMassMatrix m₁ m₂ m₃ *ᵥ tbmV1 = m₁ • tbmV1 := by
  ext i; fin_cases i <;>
    simp [tbmMassMatrix, tbmV1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem tbmMassMatrix_mulVec_v2 (m₁ m₂ m₃ : ℂ) :
    tbmMassMatrix m₁ m₂ m₃ *ᵥ tbmV2 = m₂ • tbmV2 := by
  ext i; fin_cases i <;>
    simp [tbmMassMatrix, tbmV2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem tbmMassMatrix_mulVec_v3 (m₁ m₂ m₃ : ℂ) :
    tbmMassMatrix m₁ m₂ m₃ *ᵥ tbmV3 = m₃ • tbmV3 := by
  ext i; fin_cases i <;>
    simp [tbmMassMatrix, tbmV3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem tbmMassMatrix_det (m₁ m₂ m₃ : ℂ) :
    (tbmMassMatrix m₁ m₂ m₃).det = m₁ * m₂ * m₃ := by
  rw [Matrix.det_fin_three]; simp [tbmMassMatrix]; ring

/-- The normalized TBM basis `(u₁, u₂, u₃)` is orthonormal over `ℝ`, and `u₃` is an exact
eigenvector of `tbmMassMatrix m₁ m₂ m₃` with eigenvalue `m₃`. -/
theorem tbm_orthonormal_and_u3_eigenvector (m₁ m₂ m₃ : ℂ) :
    (∑ i : Fin 3, (tbmU1 i) ^ 2 = 1) ∧
    (∑ i : Fin 3, (tbmU2 i) ^ 2 = 1) ∧
    (∑ i : Fin 3, (tbmU3 i) ^ 2 = 1) ∧
    (∑ i : Fin 3, tbmU1 i * tbmU2 i = 0) ∧
    (∑ i : Fin 3, tbmU1 i * tbmU3 i = 0) ∧
    (∑ i : Fin 3, tbmU2 i * tbmU3 i = 0) ∧
    tbmMassMatrix m₁ m₂ m₃ *ᵥ (fun i => (tbmU3 i : ℂ)) = m₃ • (fun i => (tbmU3 i : ℂ)) := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, tbmU1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h6ne : Real.sqrt 6 ≠ 0 := by positivity
    field_simp [h6ne]; nlinarith
  · simp only [Fin.sum_univ_three, tbmU2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3ne]; nlinarith
  · simp only [Fin.sum_univ_three, tbmU3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2ne]; nlinarith
  · simp [Fin.sum_univ_three, tbmU1, tbmU2]; ring
  · simp [Fin.sum_univ_three, tbmU1, tbmU3]; ring
  · simp [Fin.sum_univ_three, tbmU2, tbmU3]; ring
  · ext i
    fin_cases i <;>
      simp [tbmMassMatrix, tbmU3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Exact Tribimaximal Mixing Predictions:**
`sin²θ₁₃ = |u₃ 0|² = 0`, `sin²θ₁₂ = |u₂ 0|² = 1/3`, `sin²θ₂₃ = |u₃ 1|² = 1/2`, and every
scalar multiple of `v₃` has vanishing electron component. -/
theorem tbm_predicts_theta13_zero :
    (tbmU3 0) ^ 2 = 0 ∧
    (tbmU2 0) ^ 2 = 1 / 3 ∧
    (tbmU3 1) ^ 2 = 1 / 2 ∧
    (∀ c : ℂ, (c • tbmV3) 0 = 0) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp [tbmU3], ?_, ?_, fun c => by simp [tbmV3]⟩
  · simp only [tbmU2, Matrix.cons_val_zero, div_pow, one_pow, hs3]
  · simp only [tbmU3, Matrix.cons_val_one, Matrix.cons_val_zero, div_pow, one_pow, hs2]

/-- **Empirical Falsification of `A₄` / Tribimaximal Seesaw by Daya Bay / PDG 2024:**
Exact `sin²θ₁₃ = 0` lies strictly below the Daya Bay measurement `[213/10000, 227/10000]`. -/
theorem daya_bay_pdg2024_falsifies_tbm :
    ¬ InPDG2024Sin2Theta13Box ((tbmU3 0) ^ 2) := by
  intro ⟨hlo, _⟩
  rw [tbm_predicts_theta13_zero.1] at hlo
  norm_num at hlo

/-- Derived real parameter count for the minimal 2-coupling Altarelli–Feruglio `A₄` seesaw:
`2` complex couplings `(a, b)` modulo `1` overall `U(1)_L` phase (`dimComplexMat 1 2 - dimUnitary 1 = 3`:
`|a|, |b|, arg(b/a)`). -/
def a4TBMParamCount : ℕ :=
  dimComplexMat 1 2 - dimUnitary 1

theorem a4TBMParamCount_eq_three : a4TBMParamCount = 3 := by
  decide

theorem a4TBM_full_rank_witness :
    (a4TBMMassMatrix 1 2).det = 3 ∧
    (a4TBMMassMatrix 1 2).rank = 3 ∧
    lowEnergyNeutrinoObsOfRank (a4TBMMassMatrix 1 2).rank = 9 := by
  have hdet : (a4TBMMassMatrix 1 2).det = 3 := by
    unfold a4TBMMassMatrix
    rw [tbmMassMatrix_det]
    norm_num
  have hrk : (a4TBMMassMatrix 1 2).rank = 3 :=
    csp_rank_eq_three_of_det_ne_zero _ (by rw [hdet]; norm_num)
  exact ⟨hdet, hrk, by simp [hrk, lowEnergyNeutrinoObsOfRank]⟩

/-! ### 3. Constrained Mechanism 2 — Two-Zero Weinberg Texture `A₁` (`M_{ee} = M_{eμ} = 0`) -/

/-- Frampton–Glashow–Marfatia two-zero symmetric Weinberg texture `A₁` (`M_{ee} = M_{eμ} = 0`),
parameterized by its `4` unconstrained symmetric complex entries `(c_{eτ}, c_{μμ}, c_{μτ}, c_{ττ})`. -/
structure TwoZeroTextureA1 where
  cETau : ℂ
  cMuMu : ℂ
  cMuTau : ℂ
  cTauTau : ℂ

/-- Explicit `3 × 3` symmetric complex Majorana matrix for texture `A₁`. -/
def TwoZeroTextureA1.toMatrix (t : TwoZeroTextureA1) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,       0,       t.cETau;
     0,       t.cMuMu, t.cMuTau;
     t.cETau, t.cMuTau, t.cTauTau]

theorem TwoZeroTextureA1.toMatrix_symm (t : TwoZeroTextureA1) :
    t.toMatrix.transpose = t.toMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TwoZeroTextureA1.toMatrix]

/-- **Sharp Testable `0νββ` Prediction of Texture `A₁`:**
Every `TwoZeroTextureA1` matrix has `M_{ee} = 0` (`m_{ββ} = |M_{ee}| = 0`, falsifiable by
LEGEND-1000 / nEXO) as well as `M_{eμ} = M_{μe} = 0`. -/
theorem twoZeroA1_predicts_zero_mbb (t : TwoZeroTextureA1) :
    t.toMatrix 0 0 = 0 ∧ t.toMatrix 0 1 = 0 ∧ t.toMatrix 1 0 = 0 := by
  simp [TwoZeroTextureA1.toMatrix]

/-- Phase-weight matrix of `U(1)_e × U(1)_μ × U(1)_τ` on `(c_{eτ}, c_{μμ}, c_{ττ})`:
`det = 4 ≠ 0` confirms zero continuous stabilizer, so all `3` phases are removed. -/
def twoZeroA1PhaseChargeMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 1; 0, 2, 0; 0, 0, 2]

theorem twoZeroA1_phase_action_faithful :
    twoZeroA1PhaseChargeMatrix.det = 4 ∧ twoZeroA1PhaseChargeMatrix.det ≠ 0 := by
  have hdet : twoZeroA1PhaseChargeMatrix.det = 4 := by
    rw [Matrix.det_fin_three]; simp [twoZeroA1PhaseChargeMatrix]; norm_num
  exact ⟨hdet, by rw [hdet]; norm_num⟩

/-- Derived real parameters for `TwoZeroTextureA1`: `4` complex entries (`8` real) minus `3`
faithful `U(1)_L³` charged-lepton rephasings = `5`. -/
def twoZeroA1DerivedParams : ℕ := dimComplexMat 1 4 - 3

theorem twoZeroA1_derived_params_eq_five :
    twoZeroA1DerivedParams = 5 ∧ (dimSymComplexMat 3 - 4) - 3 = 5 ∧ dimComplexMat 1 4 - 3 = 5 := by
  decide

/-- Explicit invertible `TwoZeroTextureA1` witness `M_{A₁} = !![0, 0, 1; 0, 1, 0; 1, 0, 1]`. -/
def twoZeroA1Witness : TwoZeroTextureA1 := ⟨1, 1, 0, 1⟩

/-- **Full-Rank `TwoZeroTextureA1` Witness (`det = -1 ≠ 0`, `rank = 3`):** -/
theorem twoZeroA1_full_rank_witness :
    twoZeroA1Witness.toMatrix.transpose = twoZeroA1Witness.toMatrix ∧
    twoZeroA1Witness.toMatrix 0 0 = 0 ∧ twoZeroA1Witness.toMatrix 0 1 = 0 ∧
    twoZeroA1Witness.toMatrix.det = -1 ∧ twoZeroA1Witness.toMatrix.rank = 3 ∧
    2 ≤ twoZeroA1Witness.toMatrix.rank := by
  have hdet : twoZeroA1Witness.toMatrix.det = -1 := by
    rw [Matrix.det_fin_three]; simp [twoZeroA1Witness, TwoZeroTextureA1.toMatrix]
  have hrk : twoZeroA1Witness.toMatrix.rank = 3 :=
    csp_rank_eq_three_of_det_ne_zero _ (by rw [hdet]; norm_num)
  exact ⟨twoZeroA1Witness.toMatrix_symm, (twoZeroA1_predicts_zero_mbb twoZeroA1Witness).1,
    (twoZeroA1_predicts_zero_mbb twoZeroA1Witness).2.1, hdet, hrk, by omega⟩

/-- **Genuine Positive Prediction Margin (`+4 > 0`) for Texture `A₁`:**
At rank `3`, `computedNewObs = 9` and `twoZeroA1DerivedParams = 5`, yielding prediction margin `+4 > 0`. -/
theorem twoZeroA1_positive_prediction_margin :
    lowEnergyNeutrinoObsOfRank twoZeroA1Witness.toMatrix.rank = 9 ∧
    (lowEnergyNeutrinoObsOfRank twoZeroA1Witness.toMatrix.rank : ℤ) -
      (twoZeroA1DerivedParams : ℤ) = 4 ∧
    0 < (lowEnergyNeutrinoObsOfRank twoZeroA1Witness.toMatrix.rank : ℤ) -
      (twoZeroA1DerivedParams : ℤ) := by
  rw [twoZeroA1_full_rank_witness.2.2.2.2.1, twoZeroA1_derived_params_eq_five.1]
  simp [lowEnergyNeutrinoObsOfRank]

/-! ### 4. Unified `ConstrainedNeutrinoMechanism` & Disproof of Universal Non-Positive Margin -/

/-- Unified neutrino-mass mechanism class containing both **generic** mechanisms (`pureSM`,
`typeISeesaw`, `weinbergDim5`) and **constrained** flavor/texture mechanisms (`a4TBM`,
`twoZeroA1`), making the universal ceiling testable and falsifiable. -/
inductive ConstrainedNeutrinoMechanism where
  | pureSM
  | typeISeesaw (nR : ℕ) (Y : Matrix (Fin 3) (Fin nR) ℂ) (invMR : Matrix (Fin nR) (Fin nR) ℂ)
  | weinbergDim5 (C : Matrix (Fin 3) (Fin 3) ℂ)
  | a4TBM (a b : ℂ)
  | twoZeroA1 (t : TwoZeroTextureA1)

/-- Classifies whether a mechanism belongs to the unconstrained generic EFT/seesaw subclass. -/
def ConstrainedNeutrinoMechanism.isGeneric : ConstrainedNeutrinoMechanism → Bool
  | .pureSM => true
  | .typeISeesaw _ _ _ => true
  | .weinbergDim5 _ => true
  | .a4TBM _ _ => false
  | .twoZeroA1 _ => false

/-- Computed `3 × 3` complex light Majorana mass matrix `M_ν`. -/
noncomputable def ConstrainedNeutrinoMechanism.massMatrix :
    ConstrainedNeutrinoMechanism → Matrix (Fin 3) (Fin 3) ℂ
  | .pureSM => 0
  | .typeISeesaw _ Y invMR => Y * invMR * Y.transpose
  | .weinbergDim5 C => C
  | .a4TBM a b => a4TBMMassMatrix a b
  | .twoZeroA1 t => t.toMatrix

/-- Derived continuous real parameter count from orbit–stabilizer counting. -/
def ConstrainedNeutrinoMechanism.derivedNewParams : ConstrainedNeutrinoMechanism → ℕ
  | .pureSM => 0
  | .typeISeesaw nR _ _ => if nR = 0 then 0 else seesawOrbitStabilizerExtraParams 3 nR
  | .weinbergDim5 _ => weinbergOrbitStabilizerExtraParams 3
  | .a4TBM _ _ => a4TBMParamCount
  | .twoZeroA1 _ => twoZeroA1DerivedParams

/-- Low-energy neutrino observables computed from `Matrix.rank`. -/
noncomputable def ConstrainedNeutrinoMechanism.computedNewObs
    (m : ConstrainedNeutrinoMechanism) : ℕ :=
  lowEnergyNeutrinoObsOfRank m.massMatrix.rank

/-- Net neutrino-sector prediction margin `(computedNewObs : ℤ) - (derivedNewParams : ℤ)`. -/
noncomputable def ConstrainedNeutrinoMechanism.predictionMargin
    (m : ConstrainedNeutrinoMechanism) : ℤ :=
  (m.computedNewObs : ℤ) - (m.derivedNewParams : ℤ)

/-- **Generic-Mechanism Predictivity Ceiling (Explicitly Scoped to `isGeneric = true`):**
Scopes non-positive prediction margin strictly to generic unconstrained
mechanisms (`pureSM`, `typeISeesaw`, `weinbergDim5`) with `rank M_ν ≥ 2`. -/
theorem generic_subclass_nonpositive_margin (m : ConstrainedNeutrinoMechanism)
    (hGen : m.isGeneric = true) (hRank : 2 ≤ m.massMatrix.rank) :
    9 ≤ m.derivedNewParams ∧ m.predictionMargin ≤ 0 := by
  cases m with
  | pureSM =>
    have h0 : (ConstrainedNeutrinoMechanism.pureSM).massMatrix.rank = 0 := by
      simp [ConstrainedNeutrinoMechanism.massMatrix]
    omega
  | typeISeesaw nR Y invMR =>
    have hle := seesaw_massMatrix_rank_le nR Y invMR
    have hnR : 2 ≤ nR := le_trans hRank hle.1
    have hSant := (seesaw_orbit_stabilizer_exact.1 3 nR (by omega) (by omega)).2.2.1
    have hP : (ConstrainedNeutrinoMechanism.typeISeesaw nR Y invMR).derivedNewParams = 7 * nR - 3 := by
      simp only [ConstrainedNeutrinoMechanism.derivedNewParams, show nR ≠ 0 by omega, ↓reduceIte]
      omega
    have hObsLe := lowEnergyNeutrinoObsOfRank_le_nine
      (ConstrainedNeutrinoMechanism.typeISeesaw nR Y invMR).massMatrix.rank
    refine ⟨by omega, ?_⟩
    unfold ConstrainedNeutrinoMechanism.predictionMargin ConstrainedNeutrinoMechanism.computedNewObs
    by_cases h2 : nR = 2
    · subst h2
      have hrk : (ConstrainedNeutrinoMechanism.typeISeesaw 2 Y invMR).massMatrix.rank = 2 := by
        dsimp only [ConstrainedNeutrinoMechanism.massMatrix] at hRank ⊢
        omega
      rw [hrk]
      simp [lowEnergyNeutrinoObsOfRank]
      omega
    · omega
  | weinbergDim5 C =>
    have hP : (ConstrainedNeutrinoMechanism.weinbergDim5 C).derivedNewParams = 9 :=
      weinberg_orbit_stabilizer_exact.2.2.1
    have hObsLe := lowEnergyNeutrinoObsOfRank_le_nine
      (ConstrainedNeutrinoMechanism.weinbergDim5 C).massMatrix.rank
    unfold ConstrainedNeutrinoMechanism.predictionMargin ConstrainedNeutrinoMechanism.computedNewObs
    omega
  | a4TBM _ _ => simp [ConstrainedNeutrinoMechanism.isGeneric] at hGen
  | twoZeroA1 _ => simp [ConstrainedNeutrinoMechanism.isGeneric] at hGen

/-- **Constrained `A₄`/TBM Mechanism: Positive Prediction Margin (`+6 > 0`), Empirically Falsified:** -/
theorem constrained_a4TBM_positive_margin_but_falsified :
    let m := ConstrainedNeutrinoMechanism.a4TBM 1 2
    m.massMatrix.rank = 3 ∧ m.derivedNewParams = 3 ∧ m.predictionMargin = 6 ∧
    0 < m.predictionMargin ∧ ¬ InPDG2024Sin2Theta13Box ((tbmU3 0) ^ 2) := by
  dsimp only
  have hrk : (ConstrainedNeutrinoMechanism.a4TBM 1 2).massMatrix.rank = 3 :=
    a4TBM_full_rank_witness.2.1
  have hP : (ConstrainedNeutrinoMechanism.a4TBM 1 2).derivedNewParams = 3 :=
    a4TBMParamCount_eq_three
  have hMargin : (ConstrainedNeutrinoMechanism.a4TBM 1 2).predictionMargin = 6 := by
    simp [ConstrainedNeutrinoMechanism.predictionMargin,
      ConstrainedNeutrinoMechanism.computedNewObs, hrk, hP, lowEnergyNeutrinoObsOfRank]
  exact ⟨hrk, hP, hMargin, by omega, daya_bay_pdg2024_falsifies_tbm⟩

/-- **Explicit Disproof of Universal Non-Positive Prediction Margin (`TwoZeroTextureA1` Counterexample):**
Once constrained texture-zero mechanisms are included alongside generic mechanisms,
`∀ m, 2 ≤ rank M_ν → predictionMargin ≤ 0` is **FALSE**: witnessed by `twoZeroA1Witness`
with `rank = 3`, `derivedNewParams = 5`, `predictionMargin = +4 > 0`, and `M_{ee} = 0`. -/
theorem constrained_twoZeroA1_disproves_universal_nonpositive_margin :
    (let m := ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness
     m.massMatrix.rank = 3 ∧ m.derivedNewParams = 5 ∧ m.predictionMargin = 4 ∧
     0 < m.predictionMargin ∧ m.massMatrix 0 0 = 0) ∧
    ¬ (∀ m : ConstrainedNeutrinoMechanism,
        2 ≤ m.massMatrix.rank → m.predictionMargin ≤ 0) := by
  have hrk : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness).massMatrix.rank = 3 :=
    twoZeroA1_full_rank_witness.2.2.2.2.1
  have hP : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness).derivedNewParams = 5 :=
    twoZeroA1_derived_params_eq_five.1
  have hMargin : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness).predictionMargin = 4 := by
    simp [ConstrainedNeutrinoMechanism.predictionMargin,
      ConstrainedNeutrinoMechanism.computedNewObs, hrk, hP, lowEnergyNeutrinoObsOfRank]
  have hMee : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness).massMatrix 0 0 = 0 :=
    twoZeroA1_full_rank_witness.2.1
  refine ⟨⟨hrk, hP, hMargin, by omega, hMee⟩, ?_⟩
  intro hAll
  have hle := hAll (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness) (by omega)
  omega

/-- Existential summary: the constrained mechanism class admits strictly positive prediction
margin at full rank `3` with a sharp testable `m_{ββ} = 0` prediction. -/
theorem constrained_class_admits_positive_margin :
    ∃ m : ConstrainedNeutrinoMechanism,
      2 ≤ m.massMatrix.rank ∧ 0 < m.predictionMargin ∧ m.massMatrix 0 0 = 0 := by
  refine ⟨ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness, ?_⟩
  have h := constrained_twoZeroA1_disproves_universal_nonpositive_margin.1
  exact ⟨by omega, h.2.2.2.1, h.2.2.2.2⟩

/-- Combined constrained neutrino + PDG `α_i(M_Z)`-box gauge Lagrangian model. -/
structure ConstrainedLagrangianModel where
  neutrino : ConstrainedNeutrinoMechanism
  gauge : GaugeSectorSpec

/-- Net prediction margin across constrained neutrino and gauge sectors. -/
noncomputable def ConstrainedLagrangianModel.netPredictionMargin
    (L : ConstrainedLagrangianModel) : ℤ :=
  L.neutrino.predictionMargin + L.gauge.predictionMargin

/-- **Contrast Theorem (Generic Ceiling vs. Constrained Counterexample under PDG `α_i(M_Z)` Box):**
1. On the **generic** neutrino subclass paired with any PDG `α_i(M_Z)`-box gauge sector,
   `L.netPredictionMargin ≤ 0` and `9 ≤ L.neutrino.derivedNewParams`.
2. On the full **constrained** class, the universal non-positive ceiling is **FALSE**,
   with counterexample `⟨.twoZeroA1 twoZeroA1Witness, .smOnly⟩` attaining `netPredictionMargin = +4 > 0`. -/
theorem generic_ceiling_vs_constrained_witness_alpha_box :
    (∀ L : ConstrainedLagrangianModel,
      L.neutrino.isGeneric = true →
      2 ≤ L.neutrino.massMatrix.rank →
      L.gauge.matchesPDG2024AlphaBox →
      9 ≤ L.neutrino.derivedNewParams ∧ L.netPredictionMargin ≤ 0) ∧
    ¬ (∀ L : ConstrainedLagrangianModel,
        2 ≤ L.neutrino.massMatrix.rank →
        L.gauge.matchesPDG2024AlphaBox →
        L.netPredictionMargin ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro L hGen hRk hG
    have hN := generic_subclass_nonpositive_margin L.neutrino hGen hRk
    have hGauge := canonical_gut_pdg_alpha_box_forces_split_threshold.2 L.gauge hG
    unfold ConstrainedLagrangianModel.netPredictionMargin
    exact ⟨hN.1, by omega⟩
  · intro hAll
    let L : ConstrainedLagrangianModel :=
      ⟨ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1Witness, GaugeSectorSpec.smOnly⟩
    have h := constrained_twoZeroA1_disproves_universal_nonpositive_margin.1
    have hle := hAll L (by dsimp [L]; omega) (by trivial)
    have hval : L.netPredictionMargin = 4 := by
      simp [L, ConstrainedLagrangianModel.netPredictionMargin,
        GaugeSectorSpec.predictionMargin, h.2.2.1]
    omega

end EverythingIsALie.Predictivity