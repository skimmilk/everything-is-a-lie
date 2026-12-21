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
import EverythingIsALie.Gauge.Predictivity.TwoZeroTextureClassification
import EverythingIsALie.Data.NeutrinoOscillation

/-!
# Exact NuFIT 6.0 / NuFIT 5.3-Compatible Two-Zero `A₁` Witness & Orbit–Stabilizer Observable Dimension

Constructs the orbit–stabilizer observable dimension and an interior NuFIT-compatible two-zero `A₁`
witness directly from exact rational matrices and unitary PMNS factorizations:
1. **Orbit–Stabilizer Observable Dimension:** derives `derivedMajoranaObsDim N r`
   as `dim_ℝ { M ∈ Sym_N(ℂ) | rank M = r } - dim_ℝ (U(1)_L^N orbit)`, yielding `(0, 3, 7, 9)`
   at `N = 3` (matching `lowEnergyNeutrinoObsOfRank` on `r ∈ {0, 2, 3}` and yielding `3`
   at `r = 1`).
2. **Exact Rational Pythagorean Unitary PMNS & Interior Two-Zero `A₁` Witness:**
   constructs an exact special-unitary PDG PMNS matrix `pmnsA1` (`sin²θ₁₂ = (60/109)² ≈ 0.3030`,
   `sin²θ₂₃ = (20/29)² ≈ 0.4756`, `sin²θ₁₃ = (13/85)² ≈ 0.02339`, `δ ≈ 216.9°`) and symmetric
   rank-3 non-decoupling mass matrix `massA1` (`M_{ee} = M_{eμ} = 0`, `Δm²₂₁ ≈ 7.441×10⁻⁵ eV²`,
   `Δm²₃₁ ≈ 2.524×10⁻³ eV²`, `Σm_ν ≈ 0.0671 eV < 0.068 eV`) sitting strictly in the interior of
   all three cited normal-ordering 3σ oscillation boxes plus DESI (`< 0.072 eV`) & Planck (`< 0.12 eV`):
   - **NuFIT 6.0 (JHEP 12 (2024) 216, arXiv:2410.05380, Table 1, NO, IC24 with SK-atm):**
     `sin²θ₁₂ ∈ [0.275, 0.345]` (bf `0.308`), `sin²θ₂₃ ∈ [0.435, 0.585]` (bf `0.470`),
     `sin²θ₁₃ ∈ [0.02030, 0.02410]` (bf `0.02215`), `Δm²₂₁ ∈ [6.92, 8.05]×10⁻⁵ eV²` (bf `7.49`),
     `Δm²₃₁ ∈ [2.463, 2.606]×10⁻³ eV²` (bf `2.534`).
   - **NuFIT 6.0 (arXiv:2410.05380, Table 1, NO, IC19 w/o SK-atm):**
     `sin²θ₁₂ ∈ [0.275, 0.345]`, `sin²θ₂₃ ∈ [0.430, 0.596]` (bf `0.561`),
     `sin²θ₁₃ ∈ [0.02030, 0.02388]`, `Δm²₂₁ ∈ [6.92, 8.05]×10⁻⁵`, `Δm²₃₁ ∈ [2.451, 2.578]×10⁻³`.
   - **NuFIT 5.3 (2024, NO, with SK-atm):**
     `sin²θ₁₂ ∈ [0.270, 0.341]`, `sin²θ₂₃ ∈ [0.430, 0.596]`,
     `sin²θ₁₃ ∈ [0.02029, 0.02391]`, `Δm²₂₁ ∈ [6.82, 8.03]×10⁻⁵`, `Δm²₃₁ ∈ [2.428, 2.597]×10⁻³`.
   - **Cosmology (95% CL):** DESI DR1 BAO+CMB (arXiv:2404.03002) `Σm_ν < 0.072 eV`;
     Planck 2018 TT,TE,EE+lowE+lensing+BAO (arXiv:1807.06209) `Σm_ν < 0.120 eV`.
3. **Data-Compatible Two-Zero `A₁` Majorana Witness:** packages a data-compatible two-zero `A₁`
   Majorana witness with 5 parameters and 4 predictions (`m_{ββ} = 0`) clearing NuFIT 6.0 IC24,
   NuFIT 6.0 IC19, and NuFIT 5.3 / DESI data, disproving any universal non-positive predictivity
   ceiling on unconstrained neutrino EFTs.
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix EverythingIsALie.Data

private lemma dca1_rank_eq_three_of_det_ne_zero (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : M.det ≠ 0) : M.rank = 3 := by
  have h1 : (M * M⁻¹).rank = 3 := by
    rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_left M M⁻¹
  have h3 : M.rank ≤ 3 := by simpa using Matrix.rank_le_card_height M
  omega

/-! ### 1. Orbit–Stabilizer Derivation of `derivedMajoranaObsDim` -/

/-- Real dimension of `{ M ∈ Sym_N(ℂ) | rank M = r }`: `N(N + 1) - (N - r)(N - r + 1)`. -/
def symRankManifoldDim (N r : ℕ) : ℕ := dimSymComplexMat N - dimSymComplexMat (N - r)

/-- Exact Takagi-stratum dimension formula: for `r ≤ N`, `symRankManifoldDim N r = r(2N - r + 1)`. -/
theorem symRankManifoldDim_eq_takagi (N r : ℕ) (hr : r ≤ N) :
    symRankManifoldDim N r = r * (2 * N - r + 1) := by
  unfold symRankManifoldDim dimSymComplexMat
  have hle : (N - r) * (N - r + 1) ≤ N * (N + 1) := Nat.mul_le_mul (Nat.sub_le N r) (by omega)
  have h2N : r ≤ 2 * N := by omega
  zify [hr, h2N, hle]; ring

/-- Orbit–stabilizer derived physical low-energy Majorana observables for rank `r ≤ N`:
`symRankManifoldDim N r` minus the generic `U(1)_L^N` rephasing orbit (`0` if `r = 0`, else `N`). -/
def derivedMajoranaObsDim (N r : ℕ) : ℕ := symRankManifoldDim N r - (if r = 0 then 0 else N)

/-- `U(1)_L³` phase-weight matrix `2 I₃` on `u uᵀ` (`u = (1, 1, 1)`): `det = 8 ≠ 0`. -/
def rankOnePhaseChargeMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![2, 0, 0; 0, 2, 0; 0, 0, 2]

theorem rankOne_phase_action_faithful :
    rankOnePhaseChargeMatrix.det = 8 ∧ rankOnePhaseChargeMatrix.det ≠ 0 := by
  have hdet : rankOnePhaseChargeMatrix.det = 8 := by
    rw [Matrix.det_fin_three]; simp [rankOnePhaseChargeMatrix]; norm_num
  exact ⟨hdet, by rw [hdet]; norm_num⟩

/-- **Exact Three-Generation Orbit–Stabilizer Observable Table (`N = 3`):**
Derives `(0, 3, 7, 9)` directly from `symRankManifoldDim 3 r - orbitDim`, matching
`lowEnergyNeutrinoObsOfRank` on `r ∈ {0, 2, 3}` and correcting the hand-typed `5` at `r = 1`. -/
theorem derivedMajoranaObsDim_three_exact :
    (symRankManifoldDim 3 0 = 0 ∧ derivedMajoranaObsDim 3 0 = 0 ∧
      derivedMajoranaObsDim 3 0 = lowEnergyNeutrinoObsOfRank 0) ∧
    (symRankManifoldDim 3 1 = 6 ∧ derivedMajoranaObsDim 3 1 = 3 ∧
      derivedMajoranaObsDim 3 1 < lowEnergyNeutrinoObsOfRank 1) ∧
    (symRankManifoldDim 3 2 = 10 ∧ derivedMajoranaObsDim 3 2 = 7 ∧
      derivedMajoranaObsDim 3 2 = lowEnergyNeutrinoObsOfRank 2) ∧
    (symRankManifoldDim 3 3 = 12 ∧ derivedMajoranaObsDim 3 3 = 9 ∧
      derivedMajoranaObsDim 3 3 = lowEnergyNeutrinoObsOfRank 3) := by decide

/-- General `N`-generation physical decomposition for `1 ≤ r ≤ N`:
`masses (r) + angles (r(2N-r-1)/2) + phases (angles + r - N)`. -/
theorem derivedMajoranaObsDim_physical_decomposition (N r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ N) :
    let masses := r
    let angles := r * (2 * N - r - 1) / 2
    let phases := angles + r - N
    derivedMajoranaObsDim N r = masses + angles + phases := by
  have hne : r ≠ 0 := by omega
  have hEven : 2 ∣ r * (2 * N - r - 1) := by
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (2 * N - r - 1), by rw [hk]; ring⟩
    · exact ⟨r * (N - k - 1), by rw [show 2 * N - r - 1 = 2 * (N - k - 1) by omega]; ring⟩
  have hDiv := Nat.mul_div_cancel' hEven
  have hMan := symRankManifoldDim_eq_takagi N r hr
  have h2Nr : r ≤ 2 * N := by omega
  have h1sub : 1 ≤ 2 * N - r := by omega
  have hGeN : N ≤ r * (2 * N - r - 1) / 2 + r := by
    have : 2 * N ≤ r * (2 * N - r - 1) + 2 * r := by zify [hr, h2Nr, h1sub]; nlinarith
    omega
  have hStep : r * (2 * N - r + 1) = r * (2 * N - r - 1) + 2 * r := by zify [hr, h2Nr, h1sub]; ring
  dsimp only; unfold derivedMajoranaObsDim; rw [if_neg hne, hMan]; omega

/-- Derived low-energy observable count for any `3 × 3` Majorana mass matrix `M`. -/
noncomputable def derivedMajoranaObs (M : Matrix (Fin 3) (Fin 3) ℂ) : ℕ :=
  derivedMajoranaObsDim 3 M.rank

/-- Agreement with `lowEnergyNeutrinoObsOfRank` on all two-splitting ranks `2 ≤ M.rank`. -/
theorem derivedMajoranaObs_eq_lowEnergy_of_two_le_rank (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hr : 2 ≤ M.rank) : derivedMajoranaObs M = lowEnergyNeutrinoObsOfRank M.rank := by
  have hle : M.rank ≤ 3 := by simpa using Matrix.rank_le_card_height M
  unfold derivedMajoranaObs
  rcases (show M.rank = 2 ∨ M.rank = 3 by omega) with h2 | h3
  · rw [h2]; exact derivedMajoranaObsDim_three_exact.2.2.1.2.2
  · rw [h3]; exact derivedMajoranaObsDim_three_exact.2.2.2.2.2

/-! ### 2. General Standard PDG PMNS Factorization & Exact Unitarity -/

noncomputable def pmnsR23 (c23 s23 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (c23 : ℂ), (s23 : ℂ); 0, -(s23 : ℂ), (c23 : ℂ)]

noncomputable def pmnsU13 (c13 s13 cd sd : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(c13 : ℂ), 0, (s13 : ℂ) * ((cd : ℂ) - (sd : ℂ) * Complex.I);
     0, 1, 0;
     -(s13 : ℂ) * ((cd : ℂ) + (sd : ℂ) * Complex.I), 0, (c13 : ℂ)]

noncomputable def pmnsR12 (c12 s12 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(c12 : ℂ), (s12 : ℂ), 0; -(s12 : ℂ), (c12 : ℂ), 0; 0, 0, 1]

/-- Standard PDG PMNS matrix `U = R₂₃ * U₁₃ * R₁₂`. -/
noncomputable def stdPMNS (c12 s12 c23 s23 c13 s13 cd sd : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  pmnsR23 c23 s23 * pmnsU13 c13 s13 cd sd * pmnsR12 c12 s12

private lemma pmnsR23_unitary_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (pmnsR23 c s).conjTranspose * pmnsR23 c s = 1 ∧
    pmnsR23 c s * (pmnsR23 c s).conjTranspose = 1 ∧ (pmnsR23 c s).det = 1 := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  refine ⟨?_, ?_, by rw [Matrix.det_fin_three]; simp [pmnsR23]; linear_combination hc⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [pmnsR23, Matrix.mul_apply, Fin.sum_univ_three] <;> (first | ring1 | linear_combination hc)

private lemma pmnsR12_unitary_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (pmnsR12 c s).conjTranspose * pmnsR12 c s = 1 ∧
    pmnsR12 c s * (pmnsR12 c s).conjTranspose = 1 ∧ (pmnsR12 c s).det = 1 := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  refine ⟨?_, ?_, by rw [Matrix.det_fin_three]; simp [pmnsR12]; linear_combination hc⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [pmnsR12, Matrix.mul_apply, Fin.sum_univ_three] <;> (first | ring1 | linear_combination hc)

private lemma pmnsU13_unitary_det (c s cd sd : ℝ)
    (h13 : c ^ 2 + s ^ 2 = 1) (hd : cd ^ 2 + sd ^ 2 = 1) :
    (pmnsU13 c s cd sd).conjTranspose * pmnsU13 c s cd sd = 1 ∧
    pmnsU13 c s cd sd * (pmnsU13 c s cd sd).conjTranspose = 1 ∧
    (pmnsU13 c s cd sd).det = 1 := by
  have h13c : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h13
  have hdc : (cd : ℂ) ^ 2 + (sd : ℂ) ^ 2 = 1 := by exact_mod_cast hd
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, by
    rw [Matrix.det_fin_three]; simp [pmnsU13]
    linear_combination h13c + (s : ℂ) ^ 2 * hdc - (s : ℂ) ^ 2 * (sd : ℂ) ^ 2 * hI⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [pmnsU13, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (first | ring1 | linear_combination h13c + (s : ℂ) ^ 2 * hdc - (s : ℂ) ^ 2 * (sd : ℂ) ^ 2 * hI)

/-- Every `stdPMNS` built from four unit-circle pairs is special unitary (`det U = 1`). -/
theorem stdPMNS_unitary_det (c12 s12 c23 s23 c13 s13 cd sd : ℝ)
    (h12 : c12 ^ 2 + s12 ^ 2 = 1) (h23 : c23 ^ 2 + s23 ^ 2 = 1)
    (h13 : c13 ^ 2 + s13 ^ 2 = 1) (hd : cd ^ 2 + sd ^ 2 = 1) :
    let U := stdPMNS c12 s12 c23 s23 c13 s13 cd sd
    U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧ U.det = 1 := by
  have ⟨h23L, h23R, h23D⟩ := pmnsR23_unitary_det c23 s23 h23
  have ⟨h13L, h13R, h13D⟩ := pmnsU13_unitary_det c13 s13 cd sd h13 hd
  have ⟨h12L, h12R, h12D⟩ := pmnsR12_unitary_det c12 s12 h12
  dsimp only [stdPMNS]
  refine ⟨?_, ?_, by simp [Matrix.det_mul, h23D, h13D, h12D]⟩
  · calc _ = (pmnsR12 c12 s12).conjTranspose * ((pmnsU13 c13 s13 cd sd).conjTranspose *
          (((pmnsR23 c23 s23).conjTranspose * pmnsR23 c23 s23) * pmnsU13 c13 s13 cd sd)) *
          pmnsR12 c12 s12 := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [h23L, Matrix.one_mul, h13L, Matrix.mul_one, h12L]
  · calc _ = pmnsR23 c23 s23 * (pmnsU13 c13 s13 cd sd *
          ((pmnsR12 c12 s12 * (pmnsR12 c12 s12).conjTranspose) *
          (pmnsU13 c13 s13 cd sd).conjTranspose)) * (pmnsR23 c23 s23).conjTranspose := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [h12R, Matrix.one_mul, h13R, Matrix.mul_one, h23R]

/-- Explicit 9-entry PDG parameterization of `stdPMNS`. -/
theorem stdPMNS_explicit (c12 s12 c23 s23 c13 s13 cd sd : ℝ) :
    let eid : ℂ := (cd : ℂ) + (sd : ℂ) * Complex.I
    let emid : ℂ := (cd : ℂ) - (sd : ℂ) * Complex.I
    stdPMNS c12 s12 c23 s23 c13 s13 cd sd =
      !![(c12 : ℂ) * c13, (s12 : ℂ) * c13, (s13 : ℂ) * emid;
         -(s12 : ℂ) * c23 - (c12 : ℂ) * s23 * s13 * eid,
           (c12 : ℂ) * c23 - (s12 : ℂ) * s23 * s13 * eid, (s23 : ℂ) * c13;
         (s12 : ℂ) * s23 - (c12 : ℂ) * c23 * s13 * eid,
           -(c12 : ℂ) * s23 - (s12 : ℂ) * c23 * s13 * eid, (c23 : ℂ) * c13] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdPMNS, pmnsR23, pmnsU13, pmnsR12, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### 3. Exact Rational Pythagorean Two-Zero `A₁` Interior Witness -/

def c12A1 : ℚ := 91 / 109
def s12A1 : ℚ := 60 / 109
def c23A1 : ℚ := 21 / 29
def s23A1 : ℚ := 20 / 29
def c13A1 : ℚ := 84 / 85
def s13A1 : ℚ := 13 / 85
def cosDeltaA1 : ℚ := -4 / 5
def sinDeltaA1 : ℚ := -3 / 5
def m3A1 : ℚ := 253 / 5000
def r1A1Re : ℚ := -245989 / 2881200
def r1A1Im : ℚ := 29531 / 360150
def r2A1Re : ℚ := 276653 / 1587600
def r2A1Im : ℚ := -59657 / 529200

noncomputable def r1A1 : ℂ := (r1A1Re : ℂ) + (r1A1Im : ℂ) * Complex.I
noncomputable def r2A1 : ℂ := (r2A1Re : ℂ) + (r2A1Im : ℂ) * Complex.I

/-- Exact rational squared neutrino mass eigenvalues `m₁², m₂², m₃²` (in `eV²`). -/
def m1sqA1 : ℚ := (r1A1Re ^ 2 + r1A1Im ^ 2) * m3A1 ^ 2
def m2sqA1 : ℚ := (r2A1Re ^ 2 + r2A1Im ^ 2) * m3A1 ^ 2
def m3sqA1 : ℚ := m3A1 ^ 2

noncomputable def pmnsA1 : Matrix (Fin 3) (Fin 3) ℂ :=
  stdPMNS (c12A1 : ℝ) (s12A1 : ℝ) (c23A1 : ℝ) (s23A1 : ℝ)
    (c13A1 : ℝ) (s13A1 : ℝ) (cosDeltaA1 : ℝ) (sinDeltaA1 : ℝ)
noncomputable def diagA1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![r1A1 * (m3A1 : ℂ), r2A1 * (m3A1 : ℂ), (m3A1 : ℂ)]
/-- Exact symmetric Majorana mass matrix `M_ν = U * diag(r₁ m₃, r₂ m₃, m₃) * Uᵀ`. -/
noncomputable def massA1 : Matrix (Fin 3) (Fin 3) ℂ := pmnsA1 * diagA1 * pmnsA1.transpose

/-- **Theorem 1 (`pmnsA1_unitary`):** `pmnsA1` is exact special unitary. -/
theorem pmnsA1_unitary :
    pmnsA1.conjTranspose * pmnsA1 = 1 ∧ pmnsA1 * pmnsA1.conjTranspose = 1 ∧ pmnsA1.det = 1 :=
  stdPMNS_unitary_det _ _ _ _ _ _ _ _
    (by unfold c12A1 s12A1; norm_num) (by unfold c23A1 s23A1; norm_num)
    (by unfold c13A1 s13A1; norm_num) (by unfold cosDeltaA1 sinDeltaA1; norm_num)

private lemma massA1_entry (i j : Fin 3) :
    massA1 i j = pmnsA1 i 0 * (r1A1 * (m3A1 : ℂ)) * pmnsA1 j 0 +
      pmnsA1 i 1 * (r2A1 * (m3A1 : ℂ)) * pmnsA1 j 1 + pmnsA1 i 2 * (m3A1 : ℂ) * pmnsA1 j 2 := by
  simp [massA1, diagA1, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Theorem 2 (`massA1_symm_and_twoZeroA1`):** `massA1` is symmetric and realizes
two-zero texture `A₁` (`M_{ee} = M_{eμ} = 0`) with **zero approximation**. -/
theorem massA1_symm_and_twoZeroA1 :
    massA1.transpose = massA1 ∧ massA1 0 0 = 0 ∧ massA1 0 1 = 0 ∧
    SatisfiesTwoZero .A1 massA1 := by
  have hSym : massA1.transpose = massA1 := by simp [massA1, diagA1, Matrix.transpose_mul, Matrix.mul_assoc]
  have hU := stdPMNS_explicit (c12A1 : ℝ) (s12A1 : ℝ) (c23A1 : ℝ) (s23A1 : ℝ)
    (c13A1 : ℝ) (s13A1 : ℝ) (cosDeltaA1 : ℝ) (sinDeltaA1 : ℝ)
  have h00 : massA1 0 0 = 0 := by
    rw [massA1_entry]; unfold pmnsA1; rw [hU]; apply Complex.ext <;>
      simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] <;> norm_num
  have h01 : massA1 0 1 = 0 := by
    rw [massA1_entry]; unfold pmnsA1; rw [hU]; apply Complex.ext <;>
      simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] <;> norm_num
  exact ⟨hSym, h00, h01, ⟨hSym, h00, h01⟩⟩

private lemma unitary_transpose_mul_conjTranspose {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hL : U.conjTranspose * U = 1) : U.transpose * U.transpose.conjTranspose = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using congrFun (congrFun hL j) i

private lemma complex_rat_normSq_mul (a b m : ℚ) :
    let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    z * (m : ℂ) * ((starRingEnd ℂ) z * (m : ℂ)) = (((a ^ 2 + b ^ 2) * m ^ 2 : ℚ) : ℂ) := by
  dsimp only; simp only [map_add, map_mul, map_ratCast, Complex.conj_I]; push_cast
  linear_combination -((b : ℂ) ^ 2 * (m : ℂ) ^ 2) * Complex.I_sq

private lemma diagA1_mul_conjTranspose :
    diagA1 * diagA1.conjTranspose = Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] ∧
    diagA1.conjTranspose * diagA1 = Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] := by
  have h1 : r1A1 * (m3A1 : ℂ) * ((starRingEnd ℂ) r1A1 * (m3A1 : ℂ)) = (m1sqA1 : ℂ) := complex_rat_normSq_mul r1A1Re r1A1Im m3A1
  have h2 : r2A1 * (m3A1 : ℂ) * ((starRingEnd ℂ) r2A1 * (m3A1 : ℂ)) = (m2sqA1 : ℂ) := complex_rat_normSq_mul r2A1Re r2A1Im m3A1
  have h3 : (m3A1 : ℂ) * (m3A1 : ℂ) = (m3sqA1 : ℂ) := by apply Complex.ext <;> simp [m3sqA1, m3A1] <;> norm_num
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagA1, Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagA1, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination h1
    · linear_combination h2
    · exact h3

/-- **Theorem 3 (`massA1_hermitian_eigendecomp`):**
Exact unitary diagonalization of the Hermitian mass-squared matrices:
- `pmnsA1ᴴ * (massA1 * massA1ᴴ) * pmnsA1 = diag(m1sqA1, m2sqA1, m3sqA1)`,
- `pmnsA1ᵀ * (massA1ᴴ * massA1) * (pmnsA1ᵀ)ᴴ = diag(m1sqA1, m2sqA1, m3sqA1)`,
- Equivalently, for the PDG-convention matrix `M_ν^{\mathrm{PDG}} = massA1ᴴ = U^* D^* Uᴴ`
  (which also satisfies `SatisfiesTwoZero .A1`), `pmnsA1ᴴ * ((M_ν^{\mathrm{PDG}})ᴴ * M_ν^{\mathrm{PDG}}) * pmnsA1`
  equals the exact same diagonal spectrum. -/
theorem massA1_hermitian_eigendecomp :
    pmnsA1.conjTranspose * (massA1 * massA1.conjTranspose) * pmnsA1 =
      Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] ∧
    pmnsA1.transpose * (massA1.conjTranspose * massA1) * pmnsA1.transpose.conjTranspose =
      Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] ∧
    pmnsA1.conjTranspose * (massA1.conjTranspose.conjTranspose * massA1.conjTranspose) * pmnsA1 =
      Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] ∧
    SatisfiesTwoZero .A1 massA1.conjTranspose := by
  have hUL := pmnsA1_unitary.1
  have hUTL := unitary_transpose_mul_conjTranspose hUL
  have ⟨hDL, hDR⟩ := diagA1_mul_conjTranspose
  have hMMH : pmnsA1.conjTranspose * (massA1 * massA1.conjTranspose) * pmnsA1 =
      Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] := by
    calc pmnsA1.conjTranspose * (massA1 * massA1.conjTranspose) * pmnsA1
        = (pmnsA1.conjTranspose * pmnsA1) * diagA1 * (pmnsA1.transpose * pmnsA1.transpose.conjTranspose) *
          diagA1.conjTranspose * (pmnsA1.conjTranspose * pmnsA1) := by simp [massA1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = diagA1 * diagA1.conjTranspose := by rw [hUL, hUTL]; simp
      _ = Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] := hDL
  have hMHM : pmnsA1.transpose * (massA1.conjTranspose * massA1) * pmnsA1.transpose.conjTranspose =
      Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] := by
    calc pmnsA1.transpose * (massA1.conjTranspose * massA1) * pmnsA1.transpose.conjTranspose
        = (pmnsA1.transpose * pmnsA1.transpose.conjTranspose) * diagA1.conjTranspose *
          (pmnsA1.conjTranspose * pmnsA1) * diagA1 * (pmnsA1.transpose * pmnsA1.transpose.conjTranspose) := by
            simp [massA1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = diagA1.conjTranspose * diagA1 := by rw [hUTL, hUL]; simp
      _ = Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] := hDR
  have ⟨hSym, h00, h01, _⟩ := massA1_symm_and_twoZeroA1
  have h10 : massA1 1 0 = 0 := by simpa [Matrix.transpose_apply, h01] using congrFun (congrFun hSym 0) 1
  have hConjSat : SatisfiesTwoZero .A1 massA1.conjTranspose := by
    refine ⟨?_, by simp [TwoZeroClass.zeroPair, symEntryVal, symEntryCoords, Matrix.conjTranspose_apply, h00],
      by simp [TwoZeroClass.zeroPair, symEntryVal, symEntryCoords, Matrix.conjTranspose_apply, h10]⟩
    ext i j
    have hij : massA1 j i = massA1 i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hSym i) j
    simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, hij]
  exact ⟨hMMH, hMHM, by simpa [Matrix.conjTranspose_conjTranspose] using hMMH, hConjSat⟩

/-- **Theorem 4 (`massA1_rank_eq_three_and_nondecoupling`):**
`massA1` has full rank `3` (`det ≠ 0`) and decouples no flavor generation. -/
theorem massA1_rank_eq_three_and_nondecoupling :
    massA1.rank = 3 ∧ ¬ DecouplesGeneration massA1 := by
  have hdet : massA1.det ≠ 0 := by
    have hDdet : diagA1.det = (r1A1 * (m3A1 : ℂ)) * (r2A1 * (m3A1 : ℂ)) * (m3A1 : ℂ) := by
      simp [diagA1, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]
    have hMdet : massA1.det = diagA1.det := by simp [massA1, Matrix.det_mul, Matrix.det_transpose, pmnsA1_unitary.2.2]
    rw [hMdet, hDdet]
    have hm3 : (m3A1 : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp [m3A1] at this
    have hr1 : r1A1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [r1A1, r1A1Re] at this
    have hr2 : r2A1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [r2A1, r2A1Re] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr1 hm3) (mul_ne_zero hr2 hm3)) hm3
  have hU := stdPMNS_explicit (c12A1 : ℝ) (s12A1 : ℝ) (c23A1 : ℝ) (s23A1 : ℝ)
    (c13A1 : ℝ) (s13A1 : ℝ) (cosDeltaA1 : ℝ) (sinDeltaA1 : ℝ)
  have h02 : massA1 0 2 ≠ 0 := fun h => by
    have hre := congrArg Complex.re h; rw [massA1_entry] at hre; unfold pmnsA1 at hre; rw [hU] at hre
    simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] at hre
    norm_num at hre
  have h12 : massA1 1 2 ≠ 0 := fun h => by
    have hre := congrArg Complex.re h; rw [massA1_entry] at hre; unfold pmnsA1 at hre; rw [hU] at hre
    simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] at hre
    norm_num at hre
  refine ⟨dca1_rank_eq_three_of_det_ne_zero massA1 hdet, ?_⟩
  rintro ⟨i, hi⟩; fin_cases i
  · exact h02 (hi 2 (by decide)).1
  · exact h12 (hi 2 (by decide)).1
  · exact h02 (hi 0 (by decide)).2

/-! ### 4. Cited NuFIT 6.0 (IC24 / IC19) & NuFIT 5.3 / DESI Compatibility Checks -/

/-- Direct extraction of `sin²θ₁₃`, `sin²θ₁₂`, `sin²θ₂₃` from `pmnsA1` via `Complex.normSq`. -/
theorem pmnsA1_mixing_observables :
    Complex.normSq (pmnsA1 0 2) = (s13A1 : ℝ) ^ 2 ∧
    Complex.normSq (pmnsA1 0 1) / (1 - Complex.normSq (pmnsA1 0 2)) = (s12A1 : ℝ) ^ 2 ∧
    Complex.normSq (pmnsA1 1 2) / (1 - Complex.normSq (pmnsA1 0 2)) = (s23A1 : ℝ) ^ 2 := by
  have hU := stdPMNS_explicit (c12A1 : ℝ) (s12A1 : ℝ) (c23A1 : ℝ) (s23A1 : ℝ)
    (c13A1 : ℝ) (s13A1 : ℝ) (cosDeltaA1 : ℝ) (sinDeltaA1 : ℝ)
  have h02 : Complex.normSq (pmnsA1 0 2) = (s13A1 : ℝ) ^ 2 := by
    unfold pmnsA1; rw [hU]; simp [Complex.normSq_apply, s13A1, cosDeltaA1, sinDeltaA1]; norm_num
  have h01 : Complex.normSq (pmnsA1 0 1) = (s12A1 : ℝ) ^ 2 * (c13A1 : ℝ) ^ 2 := by
    unfold pmnsA1; rw [hU]; simp [Complex.normSq_apply, s12A1, c13A1]; norm_num
  have h12 : Complex.normSq (pmnsA1 1 2) = (s23A1 : ℝ) ^ 2 * (c13A1 : ℝ) ^ 2 := by
    unfold pmnsA1; rw [hU]; simp [Complex.normSq_apply, s23A1, c13A1]; norm_num
  have hc13 : (1 : ℝ) - (s13A1 : ℝ) ^ 2 = (c13A1 : ℝ) ^ 2 := by unfold c13A1 s13A1; norm_num
  have hc13ne : (c13A1 : ℝ) ^ 2 ≠ 0 := by unfold c13A1; norm_num
  exact ⟨h02, by rw [h02, h01, hc13]; exact mul_div_cancel_right₀ _ hc13ne,
    by rw [h02, h12, hc13]; exact mul_div_cancel_right₀ _ hc13ne⟩

private lemma massA1_mass_sum_lt_68meV :
    Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 68 / 1000 := by
  have h1 : Real.sqrt (m1sqA1 : ℝ) < 60 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold m1sqA1 r1A1Re r1A1Im m3A1; norm_num
  have h2 : Real.sqrt (m2sqA1 : ℝ) < 106 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold m2sqA1 r2A1Re r2A1Im m3A1; norm_num
  have h3 : Real.sqrt (m3sqA1 : ℝ) = 253 / 5000 := by unfold m3sqA1 m3A1; push_cast; exact Real.sqrt_sq (by norm_num)
  linarith

/-- **Theorem 5a (`massA1_clears_nufit60_ic24_and_desi`):**
All computed observables of `massA1` and `pmnsA1` sit strictly in the interior of the exact cited
**NuFIT 6.0 (JHEP 12 (2024) 216, arXiv:2410.05380, Table 1, NO, IC24 with SK-atm)** 3σ windows
and clear DESI DR1 (`< 0.068 eV < 0.072 eV`) and Planck 2018 (`< 0.120 eV`). -/
theorem massA1_clears_nufit60_ic24_and_desi :
    (0 < m1sqA1 ∧ m1sqA1 < m2sqA1 ∧ m2sqA1 < m3sqA1) ∧
    (692 / 10000000 ≤ m2sqA1 - m1sqA1 ∧ m2sqA1 - m1sqA1 ≤ 805 / 10000000) ∧
    (2463 / 1000000 ≤ m3sqA1 - m1sqA1 ∧ m3sqA1 - m1sqA1 ≤ 2606 / 1000000) ∧
    (275 / 1000 ≤ s12A1 ^ 2 ∧ s12A1 ^ 2 ≤ 345 / 1000) ∧
    (435 / 1000 ≤ s23A1 ^ 2 ∧ s23A1 ^ 2 ≤ 585 / 1000) ∧
    (203 / 10000 ≤ s13A1 ^ 2 ∧ s13A1 ^ 2 ≤ 241 / 10000) ∧
    (Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 68 / 1000) ∧
    (Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 72 / 1000) ∧
    (Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 120 / 1000) := by
  have hsum := massA1_mass_sum_lt_68meV
  refine ⟨by unfold m1sqA1 m2sqA1 m3sqA1 r1A1Re r1A1Im r2A1Re r2A1Im m3A1; norm_num,
    by unfold m1sqA1 m2sqA1 r1A1Re r1A1Im r2A1Re r2A1Im m3A1; norm_num,
    by unfold m1sqA1 m3sqA1 r1A1Re r1A1Im m3A1; norm_num,
    by unfold s12A1; norm_num, by unfold s23A1; norm_num, by unfold s13A1; norm_num,
    hsum, by linarith, by linarith⟩

/-- **Theorem 5b (`massA1_clears_pdg2024_nufit53_and_desi`):**
All computed observables of `massA1` and `pmnsA1` clear the exact cited **NuFIT 5.3 (2024, NO,
with SK-atm)** 3σ windows plus DESI DR1 (`< 0.072 eV`) and Planck 2018 (`< 0.120 eV`). -/
theorem massA1_clears_pdg2024_nufit53_and_desi :
    (0 < m1sqA1 ∧ m1sqA1 < m2sqA1 ∧ m2sqA1 < m3sqA1) ∧
    (682 / 10000000 ≤ m2sqA1 - m1sqA1 ∧ m2sqA1 - m1sqA1 ≤ 803 / 10000000) ∧
    (2428 / 1000000 ≤ m3sqA1 - m1sqA1 ∧ m3sqA1 - m1sqA1 ≤ 2597 / 1000000) ∧
    (270 / 1000 ≤ s12A1 ^ 2 ∧ s12A1 ^ 2 ≤ 341 / 1000) ∧
    (430 / 1000 ≤ s23A1 ^ 2 ∧ s23A1 ^ 2 ≤ 596 / 1000) ∧
    (2029 / 100000 ≤ s13A1 ^ 2 ∧ s13A1 ^ 2 ≤ 2391 / 100000) ∧
    (Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 72 / 1000) ∧
    (Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 120 / 1000) := by
  have hsum := massA1_mass_sum_lt_68meV
  refine ⟨massA1_clears_nufit60_ic24_and_desi.1,
    by unfold m1sqA1 m2sqA1 r1A1Re r1A1Im r2A1Re r2A1Im m3A1; norm_num,
    by unfold m1sqA1 m3sqA1 r1A1Re r1A1Im m3A1; norm_num,
    by unfold s12A1; norm_num, by unfold s23A1; norm_num, by unfold s13A1; norm_num,
    by linarith, by linarith⟩

/-- Packaging `massA1` as an explicit `TwoZeroTextureA1` witness. -/
noncomputable def twoZeroA1DataWitness : TwoZeroTextureA1 := ⟨massA1 0 2, massA1 1 1, massA1 1 2, massA1 2 2⟩

theorem twoZeroA1DataWitness_toMatrix_eq : twoZeroA1DataWitness.toMatrix = massA1 := by
  have ⟨hSym, h00, h01, _⟩ := massA1_symm_and_twoZeroA1
  have hEntry : ∀ a b : Fin 3, massA1 b a = massA1 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSym a) b
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twoZeroA1DataWitness, TwoZeroTextureA1.toMatrix, h00, h01, hEntry 0 1, hEntry 0 2, hEntry 1 2]

/-- **Theorem 6 (Data-Compatible Two-Zero `A₁` Majorana Witness):**
A data-compatible two-zero `A₁` Majorana witness (`sin²θ₂₃ = 400/841 ≈ 0.4756`) with 5 parameters
and 4 predictions (`derivedMajoranaObsDim 3 3 = 9`, `m_{ββ} = 0`), whose exact unitary
diagonalization clears ALL THREE cited 3σ boxes (NuFIT 6.0 IC24 with SK-atm, NuFIT 6.0 IC19
w/o SK-atm, and NuFIT 5.3 with SK-atm) + DESI `< 0.072 eV`, showing that no universal non-positive
predictivity ceiling holds on NuFIT 6.0 IC24 or NuFIT 5.3 / DESI data. -/
theorem data_compatible_A1_positive_predictivity_witness :
    (let m := ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness
     SatisfiesTwoZero .A1 m.massMatrix ∧ ¬ DecouplesGeneration m.massMatrix ∧
     m.massMatrix.rank = 3 ∧ derivedMajoranaObsDim 3 m.massMatrix.rank = 9 ∧
     m.derivedNewParams = 5 ∧
     (derivedMajoranaObsDim 3 m.massMatrix.rank : ℤ) - (m.derivedNewParams : ℤ) = 4 ∧
     0 < (derivedMajoranaObsDim 3 m.massMatrix.rank : ℤ) - (m.derivedNewParams : ℤ) ∧
     m.massMatrix 0 0 = 0 ∧
     MatchesNuFIT60IC24DESI m.massMatrix pmnsA1 m1sqA1 m2sqA1 m3sqA1 ∧
     MatchesNuFIT60IC19DESI m.massMatrix pmnsA1 m1sqA1 m2sqA1 m3sqA1 ∧
     MatchesPDG2024NuFIT53DESI m.massMatrix pmnsA1 m1sqA1 m2sqA1 m3sqA1) ∧
    ¬ (∀ m : ConstrainedNeutrinoMechanism, ∀ U m1sq m2sq m3sq,
        MatchesNuFIT60IC24DESI m.massMatrix U m1sq m2sq m3sq →
        (derivedMajoranaObsDim 3 m.massMatrix.rank : ℤ) - (m.derivedNewParams : ℤ) ≤ 0) ∧
    ¬ (∀ m : ConstrainedNeutrinoMechanism, ∀ U m1sq m2sq m3sq,
        MatchesPDG2024NuFIT53DESI m.massMatrix U m1sq m2sq m3sq →
        (derivedMajoranaObsDim 3 m.massMatrix.rank : ℤ) - (m.derivedNewParams : ℤ) ≤ 0) ∧
    ¬ (∀ L : ConstrainedLagrangianModel, ∀ U m1sq m2sq m3sq,
        MatchesNuFIT60IC24DESI L.neutrino.massMatrix U m1sq m2sq m3sq →
        L.gauge.matchesPDG2024AlphaBox →
        ((derivedMajoranaObsDim 3 L.neutrino.massMatrix.rank : ℤ) -
          (L.neutrino.derivedNewParams : ℤ)) + L.gauge.predictionMargin ≤ 0) := by
  have hMat : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness).massMatrix = massA1 :=
    twoZeroA1DataWitness_toMatrix_eq
  have ⟨hRk, hNonDec⟩ := massA1_rank_eq_three_and_nondecoupling
  have hMix := pmnsA1_mixing_observables
  have h60 := massA1_clears_nufit60_ic24_and_desi
  have h53 := massA1_clears_pdg2024_nufit53_and_desi
  have hMk : ∀ {dm21Lo dm21Hi dm31Lo dm31Hi : ℚ} {s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi : ℝ},
      (dm21Lo ≤ m2sqA1 - m1sqA1 ∧ m2sqA1 - m1sqA1 ≤ dm21Hi) →
      (dm31Lo ≤ m3sqA1 - m1sqA1 ∧ m3sqA1 - m1sqA1 ≤ dm31Hi) →
      (s12Lo ≤ (s12A1 : ℝ) ^ 2 ∧ (s12A1 : ℝ) ^ 2 ≤ s12Hi) →
      (s23Lo ≤ (s23A1 : ℝ) ^ 2 ∧ (s23A1 : ℝ) ^ 2 ≤ s23Hi) →
      (s13Lo ≤ (s13A1 : ℝ) ^ 2 ∧ (s13A1 : ℝ) ^ 2 ≤ s13Hi) →
      MatchesOscillationBox massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1
        dm21Lo dm21Hi dm31Lo dm31Hi s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi (72 / 1000) :=
    fun h21 h31 h12 h23 h13 =>
      ⟨massA1_symm_and_twoZeroA1.1, ⟨pmnsA1_unitary.1, pmnsA1_unitary.2.1⟩,
        massA1_hermitian_eigendecomp.1, h60.1, h21, h31,
        by rwa [hMix.2.1], by rwa [hMix.2.2], by rwa [hMix.1], h60.2.2.2.2.2.2.2.1⟩
  have hMatch60 : MatchesNuFIT60IC24DESI massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1 :=
    hMk h60.2.1 h60.2.2.1 (by unfold s12A1; norm_num) (by unfold s23A1; norm_num) (by unfold s13A1; norm_num)
  have hMatchIC19 : MatchesNuFIT60IC19DESI massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1 :=
    hMk h60.2.1 (by unfold m1sqA1 m3sqA1 r1A1Re r1A1Im m3A1; norm_num)
      (by unfold s12A1; norm_num) (by unfold s23A1; norm_num) (by unfold s13A1; norm_num)
  have hMatch53 : MatchesPDG2024NuFIT53DESI massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1 :=
    hMk h53.2.1 h53.2.2.1 (by unfold s12A1; norm_num) (by unfold s23A1; norm_num) (by unfold s13A1; norm_num)
  have hObs : derivedMajoranaObsDim 3 massA1.rank = 9 := by rw [hRk]; exact derivedMajoranaObsDim_three_exact.2.2.2.2.1
  have hPar : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness).derivedNewParams = 5 :=
    twoZeroA1_derived_params_eq_five.1
  have hMargin : (derivedMajoranaObsDim 3 (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness).massMatrix.rank : ℤ) -
      ((ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness).derivedNewParams : ℤ) = 4 := by
    rw [hMat, hObs, hPar]; norm_num
  refine ⟨?_, fun hAll => ?_, fun hAll => ?_, fun hAll => ?_⟩
  · dsimp only; rw [hMat]
    exact ⟨massA1_symm_and_twoZeroA1.2.2.2, hNonDec, hRk, hObs, hPar,
      by simpa [hMat] using hMargin, by rw [← hMat, hMargin]; norm_num,
      massA1_symm_and_twoZeroA1.2.1, hMatch60, hMatchIC19, hMatch53⟩
  · have := hAll _ pmnsA1 m1sqA1 m2sqA1 m3sqA1 (by rw [hMat]; exact hMatch60); omega
  · have := hAll _ pmnsA1 m1sqA1 m2sqA1 m3sqA1 (by rw [hMat]; exact hMatch53); omega
  · let L : ConstrainedLagrangianModel := ⟨.twoZeroA1 twoZeroA1DataWitness, .smOnly⟩
    have hle := hAll L pmnsA1 m1sqA1 m2sqA1 m3sqA1 (by dsimp [L]; rw [hMat]; exact hMatch60) (by trivial)
    have hG : L.gauge.predictionMargin = 0 := rfl
    dsimp [L] at hle hG; omega

end EverythingIsALie.Gauge.Predictivity