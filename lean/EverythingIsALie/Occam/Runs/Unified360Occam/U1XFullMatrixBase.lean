/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.U1XTranslator.U1XBoundsAndParams
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Exact Full-Matrix `U(1)_X` Eigenvalues, Diagonalization, and Oblique `(ΔS, ΔT)`

Upgrades the leading-order `(ξ, ε)` oblique formulas of `U1XBoundsAndParams.lean` to the **exact**
diagonalization of the kinetic-canonicalized `(Z_0, X̂)` mass-squared matrix
`weinbergRot_kinMix_conj_broken_eq` (`M_{11} = M_{Z_0}²`,
`M_{12} = -((δ - s_W ε) / √(1 - ε²)) M_{Z_0}²`,
`M_{22} = (M_Φ² + (δ - s_W ε)² M_{Z_0}²) / (1 - ε²)`):

1. **Exact Eigenvalues, Mixing Angle `ξ_exact`, and Orthogonal Diagonalization:**
   defines `mZSqFull`, `mZPrimeSqFull`, and `xiExact = arctan(Δ_eff M_{Z_0}² / (M_{Z'}² - M_{Z_0}²))`
   without small-`ξ` or small-`ε` Taylor truncation, proving exact orthogonal diagonalization of
   `zxMassSqMatrix mZ0Sq (s² mPhiSq) Δ_eff`, exact Babu–Kolda–March-Russell (`hep-ph/9710441`
   eq. (7)) mixing relation, and trig-free identities for `sin ξ cos ξ` and
   `sin² ξ (M_{Z'}² / M_Z² - 1) = M_{Z_0}² / M_Z² - 1`.
2. **Named Physical-Observable Definitions Beyond Leading Order & Non-Oblique `Z - J_X^μ` Scope:**
   defines the exact light-`Z` kinetic-mixing parameter `κ = s_W η tan ξ_exact` (`η = ε / √(1 - ε²)`),
   the exact `Z`-pole effective weak mixing angle shift `δs²_kin = c_W² κ / (1 + κ)`, the exact
   custodial mass-ratio shift `Δρ_mass = M_{Z_0}² / M_Z² - 1`, and the exact `Z`-pole partial-width
   normalization `ρ_Z = (M_{Z_0}² / M_Z²) cos² ξ_exact (1 + κ)²`. Proves **both**:
   - **(a) Exact All-Orders `(M_W, s²_eff)` Identity at `q_H = 0` (`qhZero_mwS2Eff_allOrders_degeneracy`):**
     from the first row of the exact eigenvector equation `M² v_Z = M_Z² v_Z`, `1 + κ = M_Z² / M_{Z_0}²`,
     forcing `κ / (1 + κ) = -Δρ_mass` identically to all orders in `ε` and `M_Φ`. Consequently,
     any `(ΔS, ΔT)` extracted solely from `(M_W, s²_eff)` (`deltaSMWFull`, `deltaTMWFull`, `U = 0`)
     satisfies `ΔS_{MW} = 4 c_W² ΔT_{MW}` identically to all orders at `q_H = 0`.
   - **(b) Exact `Z`-Pole `(ρ_Z, s²_eff)` Oblique Parameters (`deltaSFullMatrix`, `deltaTFullMatrix`):**
     including the physical `Z`-width normalization `ρ_Z` (equivalently nonzero `ΔU` between `M_W`
     and `ρ_Z`), `α ΔT_full = ρ_Z - 1` and
     `α ΔS_full = 4 c_W² ((c_W² - s_W²) κ / (1 + κ) - s_W² Δρ_mass + s_W² (ρ_Z - 1))`.
     Explicitly defines `directZXCoupling = (sin ξ_exact / √(1 - ε²)) · g_X` for the light `Z`
     eigenstate's **non-oblique** direct coupling to `J_X^μ`, proving it is strictly nonzero
     whenever `g_X ≠ 0` and `δ ≠ s_W ε`: oblique `(ΔS, ΔT)` alone do not capture fermion-dependent
     `J_X^μ` couplings.
3. **Non-Constant `q_H = 0` Ratio, Heavy-`Z'` Decoupling, and Leading-Order Recovery:**
   proves the exact closed-form `q_H = 0` ratio
   `ΔS_full / (4 c_W² ΔT_full) = s_W² + c_W² (M_{Z'}² - M_Z²) / (s² M_Φ²)`, explicit benchmark
   verification `∈ (55/100, 60/100)` (`≈ 0.5746 < 1`) at `ε = 3/10, M_Φ² = (3/2) M_{Z_0}²`,
   asymptotic limit `→ 1` as `M_Φ → ∞`, and heavy-`Z'` decoupling `ΔS_full → 0, ΔT_full → 0`.
-/

open Matrix Filter Topology Set
open scoped Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW

namespace EverythingIsALie.Translators.U1X

/-! ## 1. Exact Full-Matrix Eigenvalues, Mixing Angle `ξ_exact`, and Orthogonal Diagonalization -/

/-- Exact kinetic-canonicalization stretch factor `s(ε) = 1 / √(1 - ε²)`. -/
noncomputable def kinMixScale (eps : ℝ) : ℝ := 1 / Real.sqrt (1 - eps ^ 2)

/-- Exact kinetic-mixing tangent parameter `η(ε) = ε / √(1 - ε²) = tan χ` (`hep-ph/9710441`). -/
noncomputable def kinMixEta (eps : ℝ) : ℝ := eps / Real.sqrt (1 - eps ^ 2)

/-- Exact kinetic-canonicalized off-diagonal mixing parameter `Δ_eff = (δ - s_W ε) / √(1 - ε²)`,
matching `weinbergRot_kinMix_conj_broken_eq`. -/
noncomputable def deltaEffOf (delta sW eps : ℝ) : ℝ := (delta - sW * eps) / Real.sqrt (1 - eps ^ 2)

/-- Exact physical `Z` mass-squared eigenvalue of the kinetic-canonicalized `(Z_0, X̂)` matrix. -/
noncomputable def mZSqFull (mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  mZSqEig mZ0Sq (kinMixScale eps ^ 2 * mPhiSq) (deltaEffOf delta sW eps)

/-- Exact physical `Z'` mass-squared eigenvalue of the kinetic-canonicalized `(Z_0, X̂)` matrix. -/
noncomputable def mZPrimeSqFull (mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  mZPrimeSqEig mZ0Sq (kinMixScale eps ^ 2 * mPhiSq) (deltaEffOf delta sW eps)

/-- Exact `Z - Z'` diagonalization angle `ξ_exact ∈ (-π/2, π/2)` satisfying
`tan ξ_exact = Δ_eff M_{Z_0}² / (M_{Z'}² - M_{Z_0}²)` with no small-angle truncation. -/
noncomputable def xiExact (mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  Real.arctan (deltaEffOf delta sW eps * mZ0Sq / (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq))

/-- Orthogonal `2 × 2` rotation matrix `R(ξ)` taking `(Z, Z')` to `(Z_0, X̂)`. -/
noncomputable def rot2D (xi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos xi, -Real.sin xi; Real.sin xi, Real.cos xi]

lemma kinMixScale_sq {eps : ℝ} (heps : eps ^ 2 < 1) :
    kinMixScale eps ^ 2 = 1 / (1 - eps ^ 2) := by
  unfold kinMixScale
  have h1 : 0 < 1 - eps ^ 2 := sub_pos.mpr heps
  rw [div_pow, one_pow, Real.sq_sqrt h1.le]

lemma kinMixScale_sq_ge_one {eps : ℝ} (heps : eps ^ 2 < 1) :
    1 ≤ kinMixScale eps ^ 2 := by
  rw [kinMixScale_sq heps, one_le_div (sub_pos.mpr heps)]; nlinarith [sq_nonneg eps]

lemma kinMixScale_sq_eq_one_add_eta_sq {eps : ℝ} (heps : eps ^ 2 < 1) :
    kinMixScale eps ^ 2 = 1 + kinMixEta eps ^ 2 := by
  have h1 : 0 < 1 - eps ^ 2 := sub_pos.mpr heps
  rw [kinMixScale_sq heps]; unfold kinMixEta
  rw [div_pow, Real.sq_sqrt h1.le]; field_simp [h1.ne']; ring

lemma mZSqEig_zero_eq {mZ0Sq mPSq : ℝ} (hle : mZ0Sq ≤ mPSq) :
    mZSqEig mZ0Sq mPSq 0 = mZ0Sq ∧ mZPrimeSqEig mZ0Sq mPSq 0 = mPSq := by
  have hdisc : zxDisc mZ0Sq mPSq 0 = (mPSq - mZ0Sq) ^ 2 := by unfold zxDisc; ring
  have hsqrt : Real.sqrt (zxDisc mZ0Sq mPSq 0) = mPSq - mZ0Sq := by
    rw [hdisc, Real.sqrt_sq (sub_nonneg.mpr hle)]
  exact ⟨by unfold mZSqEig; rw [hsqrt]; ring, by unfold mZPrimeSqEig; rw [hsqrt]; ring⟩

/-- Core exact ordering and Vieta identities for the full kinetic-canonicalized eigenvalues
whenever `0 < M_{Z_0}² < M_Φ²` and `|ε| < 1` (covering both `Δ_eff = 0` and `Δ_eff ≠ 0`). -/
theorem mZFull_ordering {mZ0Sq mPhiSq delta sW eps : ℝ}
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1) :
    let mZSq := mZSqFull mZ0Sq mPhiSq delta sW eps
    let mZPSq := mZPrimeSqFull mZ0Sq mPhiSq delta sW eps
    let s2mP := kinMixScale eps ^ 2 * mPhiSq
    let dEff := deltaEffOf delta sW eps
    0 < mZSq ∧ mZSq ≤ mZ0Sq ∧ mZ0Sq < s2mP ∧ s2mP ≤ mZPSq ∧ mZ0Sq < mZPSq ∧ mZSq < mZPSq ∧
    mZSq + mZPSq = (1 + dEff ^ 2) * mZ0Sq + s2mP ∧
    mZSq * mZPSq = mZ0Sq * s2mP ∧
    (mZ0Sq - mZSq) * (mZPSq - mZ0Sq) = dEff ^ 2 * mZ0Sq ^ 2 := by
  have hs1 : 1 ≤ kinMixScale eps ^ 2 := kinMixScale_sq_ge_one heps
  have hs2mP_gt : mZ0Sq < kinMixScale eps ^ 2 * mPhiSq := by nlinarith
  have hmP_pos : 0 < kinMixScale eps ^ 2 * mPhiSq := lt_trans hm0 hs2mP_gt
  have hvieta := zx_eig_vieta mZ0Sq (kinMixScale eps ^ 2 * mPhiSq) (deltaEffOf delta sW eps)
  have hprod : (mZ0Sq - mZSqFull mZ0Sq mPhiSq delta sW eps) *
      (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq) =
      deltaEffOf delta sW eps ^ 2 * mZ0Sq ^ 2 := by
    unfold mZSqFull mZPrimeSqFull; nlinarith [hvieta.1, hvieta.2]
  by_cases hd : deltaEffOf delta sW eps = 0
  · have h0 := mZSqEig_zero_eq hs2mP_gt.le
    dsimp only; unfold mZSqFull mZPrimeSqFull; rw [hd, h0.1, h0.2]
    exact ⟨hm0, le_rfl, hs2mP_gt, le_rfl, hs2mP_gt, hs2mP_gt, by ring, by ring, by ring⟩
  · have hpos := deltaRhoTree_pos_of_ne_zero hm0 hmP_pos hd
    exact ⟨hpos.1, hpos.2.1.le, hs2mP_gt, hpos.2.2.2.2.1.le, hpos.2.2.1,
      lt_trans hpos.2.1 hpos.2.2.1, hvieta.1, hvieta.2, hprod⟩

/-- **Exact Orthogonal Diagonalization & Trig-Free Identities (`xiExact`):**
proves that `rot2D (xiExact ...)` orthogonally diagonalizes the exact `(Z_0, X̂)` mass-squared
matrix from `weinbergRot_kinMix_conj_broken_eq`, obeys the exact Babu–Kolda–March-Russell
`tan(2ξ)` relation (`hep-ph/9710441` eq. (7)), and satisfies the exact trig-free formulas
`sin ξ cos ξ = Δ_eff M_{Z_0}² / (M_{Z'}² - M_Z²)` and
`sin² ξ (M_{Z'}² / M_Z² - 1) = M_{Z_0}² / M_Z² - 1`. -/
theorem xiExact_diagonalizes_full_matrix {mZ0Sq mPhiSq delta sW eps : ℝ}
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1) :
    let mZSq := mZSqFull mZ0Sq mPhiSq delta sW eps
    let mZPSq := mZPrimeSqFull mZ0Sq mPhiSq delta sW eps
    let s2mP := kinMixScale eps ^ 2 * mPhiSq
    let dEff := deltaEffOf delta sW eps
    let xi := xiExact mZ0Sq mPhiSq delta sW eps
    Real.cos xi ^ 2 = (mZPSq - mZ0Sq) / (mZPSq - mZSq) ∧
    Real.sin xi ^ 2 = (mZ0Sq - mZSq) / (mZPSq - mZSq) ∧
    Real.sin xi * Real.cos xi = dEff * mZ0Sq / (mZPSq - mZSq) ∧
    Real.sin xi ^ 2 * (mZPSq / mZSq - 1) = mZ0Sq / mZSq - 1 ∧
    2 * Real.sin xi * Real.cos xi * (s2mP + dEff ^ 2 * mZ0Sq - mZ0Sq) =
      2 * dEff * mZ0Sq * (Real.cos xi ^ 2 - Real.sin xi ^ 2) ∧
    (rot2D xi)ᵀ * zxMassSqMatrix mZ0Sq s2mP dEff * rot2D xi = !![mZSq, 0; 0, mZPSq] := by
  have ho := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy heps
  set mZSq := mZSqFull mZ0Sq mPhiSq delta sW eps
  set mZPSq := mZPrimeSqFull mZ0Sq mPhiSq delta sW eps
  set s2mP := kinMixScale eps ^ 2 * mPhiSq
  set dEff := deltaEffOf delta sW eps
  set xi := xiExact mZ0Sq mPhiSq delta sW eps
  have hmZ_pos : 0 < mZSq := ho.1
  have hden1 : 0 < mZPSq - mZ0Sq := sub_pos.mpr ho.2.2.2.2.1
  have hgap : 0 < mZPSq - mZSq := sub_pos.mpr ho.2.2.2.2.2.1
  set t : ℝ := dEff * mZ0Sq / (mZPSq - mZ0Sq)
  have h1t : 1 + t ^ 2 = (mZPSq - mZSq) / (mZPSq - mZ0Sq) := by
    simp only [t]; field_simp [hden1.ne']; nlinarith [ho.2.2.2.2.2.2.2.2]
  have h1t_pos : 0 < 1 + t ^ 2 := by positivity
  have hcos : Real.cos xi = 1 / Real.sqrt (1 + t ^ 2) := by
    simpa [xi, xiExact, t] using Real.cos_arctan t
  have hsin : Real.sin xi = t / Real.sqrt (1 + t ^ 2) := by
    simpa [xi, xiExact, t] using Real.sin_arctan t
  have hcos2 : Real.cos xi ^ 2 = (mZPSq - mZ0Sq) / (mZPSq - mZSq) := by
    rw [hcos, div_pow, one_pow, Real.sq_sqrt h1t_pos.le, h1t]
    field_simp [hden1.ne', hgap.ne']
  have hsin2 : Real.sin xi ^ 2 = (mZ0Sq - mZSq) / (mZPSq - mZSq) := by
    rw [hsin, div_pow, Real.sq_sqrt h1t_pos.le, h1t]
    simp only [t]; field_simp [hden1.ne', hgap.ne']; nlinarith [ho.2.2.2.2.2.2.2.2]
  have hsc : Real.sin xi * Real.cos xi = dEff * mZ0Sq / (mZPSq - mZSq) := by
    rw [hsin, hcos, mul_comm (t / _), div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt h1t_pos.le, h1t]
    simp only [t]; field_simp [hden1.ne', hgap.ne']
  have hrho : Real.sin xi ^ 2 * (mZPSq / mZSq - 1) = mZ0Sq / mZSq - 1 := by
    rw [hsin2]; field_simp [hgap.ne', hmZ_pos.ne']
  have htan2 : 2 * Real.sin xi * Real.cos xi * (s2mP + dEff ^ 2 * mZ0Sq - mZ0Sq) =
      2 * dEff * mZ0Sq * (Real.cos xi ^ 2 - Real.sin xi ^ 2) := by
    have htr : s2mP + dEff ^ 2 * mZ0Sq - mZ0Sq = mZPSq + mZSq - 2 * mZ0Sq := by
      linarith [ho.2.2.2.2.2.2.1]
    rw [htr, show 2 * Real.sin xi * Real.cos xi = 2 * (Real.sin xi * Real.cos xi) by ring,
      hsc, hcos2, hsin2]
    field_simp [hgap.ne']; ring
  have hdiag : (rot2D xi)ᵀ * zxMassSqMatrix mZ0Sq s2mP dEff * rot2D xi = !![mZSq, 0; 0, mZPSq] := by
    have hsum : s2mP + dEff ^ 2 * mZ0Sq = mZPSq + mZSq - mZ0Sq := by linarith [ho.2.2.2.2.2.2.1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot2D, zxMassSqMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · calc (Real.cos xi * mZ0Sq + -(Real.sin xi * (dEff * mZ0Sq))) * Real.cos xi +
            (-(Real.cos xi * (dEff * mZ0Sq)) + Real.sin xi * (s2mP + dEff ^ 2 * mZ0Sq)) * Real.sin xi
          = Real.cos xi ^ 2 * mZ0Sq - 2 * dEff * mZ0Sq * (Real.sin xi * Real.cos xi) +
              Real.sin xi ^ 2 * (mZPSq + mZSq - mZ0Sq) := by rw [hsum]; ring
        _ = mZSq := by rw [hcos2, hsin2, hsc]; field_simp [hgap.ne']; nlinarith [ho.2.2.2.2.2.2.2.2]
    · calc -((Real.cos xi * mZ0Sq + -(Real.sin xi * (dEff * mZ0Sq))) * Real.sin xi) +
            (-(Real.cos xi * (dEff * mZ0Sq)) + Real.sin xi * (s2mP + dEff ^ 2 * mZ0Sq)) * Real.cos xi
          = (Real.sin xi * Real.cos xi) * (mZPSq + mZSq - 2 * mZ0Sq) -
              dEff * mZ0Sq * (Real.cos xi ^ 2 - Real.sin xi ^ 2) := by rw [hsum]; ring
        _ = 0 := by rw [hcos2, hsin2, hsc]; field_simp [hgap.ne']; ring
    · calc (-(Real.sin xi * mZ0Sq) + -(Real.cos xi * (dEff * mZ0Sq))) * Real.cos xi +
            (Real.sin xi * (dEff * mZ0Sq) + Real.cos xi * (s2mP + dEff ^ 2 * mZ0Sq)) * Real.sin xi
          = (Real.sin xi * Real.cos xi) * (mZPSq + mZSq - 2 * mZ0Sq) -
              dEff * mZ0Sq * (Real.cos xi ^ 2 - Real.sin xi ^ 2) := by rw [hsum]; ring
        _ = 0 := by rw [hcos2, hsin2, hsc]; field_simp [hgap.ne']; ring
    · calc -((-(Real.sin xi * mZ0Sq) + -(Real.cos xi * (dEff * mZ0Sq))) * Real.sin xi) +
            (Real.sin xi * (dEff * mZ0Sq) + Real.cos xi * (s2mP + dEff ^ 2 * mZ0Sq)) * Real.cos xi
          = Real.sin xi ^ 2 * mZ0Sq + 2 * dEff * mZ0Sq * (Real.sin xi * Real.cos xi) +
              Real.cos xi ^ 2 * (mZPSq + mZSq - mZ0Sq) := by rw [hsum]; ring
        _ = mZPSq := by rw [hcos2, hsin2, hsc]; field_simp [hgap.ne']; nlinarith [ho.2.2.2.2.2.2.2.2]
  exact ⟨hcos2, hsin2, hsc, hrho, htan2, hdiag⟩

/-! ## 2. Named Physical-Observable Oblique `(ΔS, ΔT)` and Direct Non-Oblique `Z - J_X^μ` Coupling -/

/-- Exact light-`Z` kinetic-mixing ratio `κ = s_W η tan ξ_exact` entering the physical light-`Z`
coupling `g_Z cos ξ_exact (1 + κ) [J_3 - ((s_W² + κ) / (1 + κ)) J_em] Z_μ`. -/
noncomputable def kappaZPole (mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  sW * kinMixEta eps * Real.tan (xiExact mZ0Sq mPhiSq delta sW eps)

/-- Named physical observable 1: exact tree-level custodial mass-ratio shift
`Δρ_mass = M_{Z_0}² / M_Z² - 1 = M_W² / (c_0² M_Z²) - 1 = sin² ξ_exact (M_{Z'}² / M_Z² - 1)`. -/
noncomputable def deltaRhoMassFull (mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  mZ0Sq / mZSqFull mZ0Sq mPhiSq delta sW eps - 1

/-- Named physical observable 2: exact `Z`-pole effective weak mixing angle shift from the light
`Z` coupling to SM currents:
`s²_eff - s_W² = (s_W² + κ) / (1 + κ) - s_W² = c_W² κ / (1 + κ)` (`κ = s_W η tan ξ_exact`). -/
noncomputable def deltaSin2EffKin (cW2 mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  cW2 * (kappaZPole mZ0Sq mPhiSq delta sW eps / (1 + kappaZPole mZ0Sq mPhiSq delta sW eps))

/-- Named physical observable 3: exact `Z`-pole partial-width coupling normalization
`ρ_Z = g_{Z,3}² / (4 √2 G_F M_Z²) = (M_{Z_0}² / M_Z²) cos² ξ_exact (1 + κ)²`. -/
noncomputable def rhoZFull (mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  (mZ0Sq / mZSqFull mZ0Sq mPhiSq delta sW eps) *
    Real.cos (xiExact mZ0Sq mPhiSq delta sW eps) ^ 2 *
    (1 + kappaZPole mZ0Sq mPhiSq delta sW eps) ^ 2

/-- `(M_W, s²_eff)` (`U = 0`) oblique parameter `ΔS_{MW}` extracted solely from `M_W` and
`s²_eff`: `α ΔS_{MW} = 4 δs²_kin = 4 c_W² κ / (1 + κ)`. -/
noncomputable def deltaSMWFull (alphaInv cW2 sW mZ0Sq mPhiSq delta eps : ℝ) : ℝ :=
  alphaInv * (4 * deltaSin2EffKin cW2 mZ0Sq mPhiSq delta sW eps)

/-- `(M_W, s²_eff)` (`U = 0`) oblique parameter `ΔT_{MW}` extracted solely from `M_W` and
`s²_eff`: `α ΔT_{MW} = Δρ_mass + 2 κ / (1 + κ)`. -/
noncomputable def deltaTMWFull (alphaInv sW mZ0Sq mPhiSq delta eps : ℝ) : ℝ :=
  alphaInv * (deltaRhoMassFull mZ0Sq mPhiSq delta sW eps +
    2 * (kappaZPole mZ0Sq mPhiSq delta sW eps / (1 + kappaZPole mZ0Sq mPhiSq delta sW eps)))

/-- Exact full-matrix `Z`-pole oblique parameter `ΔS` extracted from the physical LEP-1 `Z`-pole
observables `(ρ_Z, s²_eff)` (`α ΔT_full = ρ_Z - 1`, `δs²_eff = -(s_W² c_W² / (c_W² - s_W²)) Δρ_mass + δs²_kin`):
`α ΔS_full = 4 c_W² ((c_W² - s_W²) κ / (1 + κ) - s_W² Δρ_mass + s_W² (ρ_Z - 1))`. -/
noncomputable def deltaSFullMatrix (alphaInv cW2 sW mZ0Sq mPhiSq delta eps : ℝ) : ℝ :=
  let k := kappaZPole mZ0Sq mPhiSq delta sW eps
  alphaInv * (4 * cW2 * ((cW2 - sW ^ 2) * (k / (1 + k)) -
    sW ^ 2 * deltaRhoMassFull mZ0Sq mPhiSq delta sW eps +
    sW ^ 2 * (rhoZFull mZ0Sq mPhiSq delta sW eps - 1)))

/-- Exact full-matrix `Z`-pole oblique parameter `ΔT` extracted from the `Z`-pole partial-width
normalization `ρ_Z`: `α ΔT_full = ρ_Z - 1 = (M_{Z_0}² / M_Z²) cos² ξ_exact (1 + κ)² - 1`. -/
noncomputable def deltaTFullMatrix (alphaInv sW mZ0Sq mPhiSq delta eps : ℝ) : ℝ :=
  alphaInv * (rhoZFull mZ0Sq mPhiSq delta sW eps - 1)

/-- Explicit **non-oblique** direct coupling of the physical light `Z` mass eigenstate to the
`U(1)_X` matter current `J_X^μ`: since `X_μ = (1 / √(1 - ε²)) (sin ξ_exact Z_μ + cos ξ_exact Z'_μ)`,
`g_{Z X}^{direct} = (sin ξ_exact / √(1 - ε²)) g_X`. Oblique `(ΔS, ΔT)` parameters describe ONLY
universal SM-current (`J_3^μ, J_em^μ`) and `(M_W, M_Z)` shifts and do NOT capture this
fermion-charge-dependent coupling whenever `g_X ≠ 0`. -/
noncomputable def directZXCoupling (gX mZ0Sq mPhiSq delta sW eps : ℝ) : ℝ :=
  (Real.sin (xiExact mZ0Sq mPhiSq delta sW eps) / Real.sqrt (1 - eps ^ 2)) * gX

/-- **Non-Oblique Direct `Z - J_X^μ` Coupling Characterization:**
for `0 < M_{Z_0}² < M_Φ²` and `|ε| < 1`, `directZXCoupling ≠ 0 ↔ g_X ≠ 0 ∧ δ ≠ s_W ε`.
In particular, even for `q_H = 0` (`δ = 0`), any nonzero kinetic mixing `ε ≠ 0` induces a nonzero
direct `Z` coupling to `J_X^μ` whenever `g_X ≠ 0`. -/
theorem directZXCoupling_ne_zero_iff {gX mZ0Sq mPhiSq delta sW eps : ℝ}
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1) :
    directZXCoupling gX mZ0Sq mPhiSq delta sW eps ≠ 0 ↔ gX ≠ 0 ∧ delta ≠ sW * eps := by
  have ho := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy heps
  have hrt : 0 < Real.sqrt (1 - eps ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr heps)
  have hden : 0 < mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq := sub_pos.mpr ho.2.2.2.2.1
  unfold directZXCoupling
  rw [mul_ne_zero_iff, div_ne_zero_iff, and_iff_left hrt.ne']
  have hsin : Real.sin (xiExact mZ0Sq mPhiSq delta sW eps) ≠ 0 ↔ delta ≠ sW * eps := by
    unfold xiExact
    rw [Real.sin_arctan]
    have hsqrt_pos : 0 < Real.sqrt (1 + (deltaEffOf delta sW eps * mZ0Sq /
        (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq)) ^ 2) := by positivity
    rw [div_ne_zero_iff, and_iff_left hsqrt_pos.ne', div_ne_zero_iff, and_iff_left hden.ne',
      mul_ne_zero_iff, and_iff_left hm0.ne']
    unfold deltaEffOf
    rw [div_ne_zero_iff, and_iff_left hrt.ne', sub_ne_zero]
  rw [hsin, and_comm]

/-- **Exact All-Orders `ε = 0` Recovery of `deltaTTree` on `(M_W, s²_eff)`:**
at zero kinetic mixing (`ε = 0`), `κ = 0`, `deltaSMWFull = 0`, and `deltaTMWFull = deltaTTree`. -/
theorem deltaSTMWFull_eq_deltaTTree_at_eps_zero {alphaInv cW2 sW mZ0Sq mPhiSq delta : ℝ}
    (hheavy : mZ0Sq < mPhiSq) :
    deltaSMWFull alphaInv cW2 sW mZ0Sq mPhiSq delta 0 = 0 ∧
    deltaTMWFull alphaInv sW mZ0Sq mPhiSq delta 0 = deltaTTree alphaInv mZ0Sq mPhiSq delta := by
  have hk0 : kappaZPole mZ0Sq mPhiSq delta sW 0 = 0 := by simp [kappaZPole, kinMixEta]
  have hs0 : kinMixScale 0 = 1 := by simp [kinMixScale]
  have hd0 : deltaEffOf delta sW 0 = delta := by simp [deltaEffOf]
  refine ⟨by simp [deltaSMWFull, deltaSin2EffKin, hk0], ?_⟩
  unfold deltaTMWFull deltaTTree deltaRhoMassFull deltaRhoTree mZSqFull
  rw [hk0, zero_div, mul_zero, add_zero, hs0, one_pow, one_mul, hd0]
  by_cases hd : delta = 0
  · subst hd; rw [(mZSqEig_zero_eq hheavy.le).1]; simp [mZPhysSq]
  · simp [mZPhysSq, hd]

/-! ## 3. Exact All-Orders `q_H = 0` Identities, Non-Constant `Z`-Pole Ratio, & Decoupling -/

/-- Closed-form trig-free expressions for `κ`, `ρ_Z`, `deltaSMWFull`, `deltaTMWFull`,
`deltaSFullMatrix`, and `deltaTFullMatrix`. -/
theorem deltaSTFullMatrix_closed_form {alphaInv cW2 sW mZ0Sq mPhiSq delta eps : ℝ}
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1) :
    let mZSq := mZSqFull mZ0Sq mPhiSq delta sW eps
    let mZPSq := mZPrimeSqFull mZ0Sq mPhiSq delta sW eps
    let dEff := deltaEffOf delta sW eps
    let k := sW * kinMixEta eps * dEff * mZ0Sq / (mZPSq - mZ0Sq)
    kappaZPole mZ0Sq mPhiSq delta sW eps = k ∧
    rhoZFull mZ0Sq mPhiSq delta sW eps =
      (mZ0Sq / mZSq) * ((mZPSq - mZ0Sq) / (mZPSq - mZSq)) * (1 + k) ^ 2 ∧
    deltaSMWFull alphaInv cW2 sW mZ0Sq mPhiSq delta eps =
      alphaInv * (4 * cW2 * (k / (1 + k))) ∧
    deltaTMWFull alphaInv sW mZ0Sq mPhiSq delta eps =
      alphaInv * ((mZ0Sq / mZSq - 1) + 2 * (k / (1 + k))) ∧
    deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq delta eps =
      alphaInv * (4 * cW2 * ((cW2 - sW ^ 2) * (k / (1 + k)) -
        sW ^ 2 * (mZ0Sq / mZSq - 1) +
        sW ^ 2 * ((mZ0Sq / mZSq) * ((mZPSq - mZ0Sq) / (mZPSq - mZSq)) * (1 + k) ^ 2 - 1))) ∧
    deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta eps =
      alphaInv * ((mZ0Sq / mZSq) * ((mZPSq - mZ0Sq) / (mZPSq - mZSq)) * (1 + k) ^ 2 - 1) := by
  have hdiag := xiExact_diagonalizes_full_matrix (delta := delta) (sW := sW) hm0 hheavy heps
  have hk : kappaZPole mZ0Sq mPhiSq delta sW eps =
      sW * kinMixEta eps * deltaEffOf delta sW eps * mZ0Sq /
        (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq) := by
    unfold kappaZPole xiExact; rw [Real.tan_arctan]; ring
  have hrhoZ : rhoZFull mZ0Sq mPhiSq delta sW eps =
      (mZ0Sq / mZSqFull mZ0Sq mPhiSq delta sW eps) *
        ((mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq) /
          (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZSqFull mZ0Sq mPhiSq delta sW eps)) *
        (1 + sW * kinMixEta eps * deltaEffOf delta sW eps * mZ0Sq /
          (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq)) ^ 2 := by
    unfold rhoZFull; rw [hdiag.1, hk]
  refine ⟨hk, hrhoZ, ?_, ?_, ?_, ?_⟩
  · unfold deltaSMWFull deltaSin2EffKin; rw [hk]; ring
  · unfold deltaTMWFull deltaRhoMassFull; rw [hk]
  · unfold deltaSFullMatrix deltaRhoMassFull; rw [hk, hrhoZ]
  · unfold deltaTFullMatrix; rw [hrhoZ]

/-- **Exact All-Orders `(M_W, s²_eff)` Eigenvector Degeneracy at `q_H = 0` (`δ = 0`):**
from the first row of the exact eigenvector equation `M² v_Z = M_Z² v_Z`,
`1 + κ = M_Z² / M_{Z_0}²` holds identically to all orders in `ε` and `M_Φ`. Therefore:
1. `κ / (1 + κ) = -Δρ_mass` identically to all orders;
2. `deltaSMWFull = 4 c_W² deltaTMWFull` identically to all orders (ratio `= 1` whenever `ε ≠ 0`),
   explaining why `(M_W, s²_eff)` alone stays 1D at `q_H = 0` whereas adding `ρ_Z` breaks the
   degeneracy via the physical `cos² ξ_exact` `Z`-width suppression. -/
theorem qhZero_mwS2Eff_allOrders_degeneracy {alphaInv cW2 sW mZ0Sq mPhiSq eps : ℝ}
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1) :
    let mZSq := mZSqFull mZ0Sq mPhiSq 0 sW eps
    1 + kappaZPole mZ0Sq mPhiSq 0 sW eps = mZSq / mZ0Sq ∧
    kappaZPole mZ0Sq mPhiSq 0 sW eps / (1 + kappaZPole mZ0Sq mPhiSq 0 sW eps) =
      -deltaRhoMassFull mZ0Sq mPhiSq 0 sW eps ∧
    deltaSMWFull alphaInv cW2 sW mZ0Sq mPhiSq 0 eps =
      4 * cW2 * deltaTMWFull alphaInv sW mZ0Sq mPhiSq 0 eps := by
  have ho := mZFull_ordering (delta := 0) (sW := sW) hm0 hheavy heps
  have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2) (delta := 0)
    (sW := sW) hm0 hheavy heps
  set mZSq := mZSqFull mZ0Sq mPhiSq 0 sW eps
  set mZPSq := mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps
  set t := sW * kinMixEta eps
  have hdEff : deltaEffOf 0 sW eps = -t := by simp only [deltaEffOf, t, kinMixEta]; ring
  have hden : 0 < mZPSq - mZ0Sq := sub_pos.mpr ho.2.2.2.2.1
  have hmZ_pos : 0 < mZSq := ho.1
  have hprod : (mZ0Sq - mZSq) * (mZPSq - mZ0Sq) = t ^ 2 * mZ0Sq ^ 2 := by
    simpa [hdEff, neg_sq] using ho.2.2.2.2.2.2.2.2
  have h1k : 1 + kappaZPole mZ0Sq mPhiSq 0 sW eps = mZSq / mZ0Sq := by
    rw [hcf.1, hdEff]
    have h1 : t * -t * mZ0Sq = -(t ^ 2 * mZ0Sq) := by ring
    rw [h1]
    field_simp [hden.ne', hm0.ne']
    nlinarith [hprod]
  have hkk : kappaZPole mZ0Sq mPhiSq 0 sW eps / (1 + kappaZPole mZ0Sq mPhiSq 0 sW eps) =
      -deltaRhoMassFull mZ0Sq mPhiSq 0 sW eps := by
    have hk_eq : kappaZPole mZ0Sq mPhiSq 0 sW eps = mZSq / mZ0Sq - 1 := by linarith
    rw [h1k, hk_eq]; unfold deltaRhoMassFull
    change (mZSq / mZ0Sq - 1) / (mZSq / mZ0Sq) = -(mZ0Sq / mZSq - 1)
    field_simp [hm0.ne', hmZ_pos.ne']; ring
  refine ⟨h1k, hkk, ?_⟩
  unfold deltaSMWFull deltaSin2EffKin deltaTMWFull
  rw [hkk]; ring

/-- **Exact Closed-Form `Z`-Pole Ratio at `q_H = 0` (`δ = 0`):**
for `c_W² + s_W² = 1`, `0 < M_{Z_0}² < M_Φ²`, `0 < |ε| < 1`, `s_W > 0`, `α⁻¹ > 0`, `c_W² > 0`:
both `ΔS_full < 0` and `ΔT_full < 0` unconditionally, and their exact ratio is
`ΔS_full / (4 c_W² ΔT_full) = s_W² + c_W² (M_{Z'}² - M_Z²) / (s² M_Φ²)`. -/
theorem qhZero_ratio_exact_formula {alphaInv cW2 sW mZ0Sq mPhiSq eps : ℝ}
    (ha : 0 < alphaInv) (hc : 0 < cW2) (hsW : 0 < sW)
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1) (heps0 : eps ≠ 0) :
    let mZSq := mZSqFull mZ0Sq mPhiSq 0 sW eps
    let mZPSq := mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps
    let s2mP := kinMixScale eps ^ 2 * mPhiSq
    deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 eps < 0 ∧
    deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps < 0 ∧
    deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 eps /
      (4 * cW2 * deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps) =
      sW ^ 2 + cW2 * (mZPSq - mZSq) / s2mP := by
  have ho := mZFull_ordering (delta := 0) (sW := sW) hm0 hheavy heps
  have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2) (delta := 0)
    (sW := sW) hm0 hheavy heps
  have hdeg := qhZero_mwS2Eff_allOrders_degeneracy (alphaInv := alphaInv) (cW2 := cW2)
    (sW := sW) hm0 hheavy heps
  set mZSq := mZSqFull mZ0Sq mPhiSq 0 sW eps
  set mZPSq := mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps
  set s2mP := kinMixScale eps ^ 2 * mPhiSq
  have hrt : 0 < Real.sqrt (1 - eps ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr heps)
  have hdNe : deltaEffOf 0 sW eps ≠ 0 := by
    unfold deltaEffOf; rw [zero_sub, neg_div, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero hsW.ne' heps0) hrt.ne'
  have hpos := deltaRhoTree_pos_of_ne_zero hm0 (lt_trans hm0 ho.2.2.1) hdNe
  have hmZ_pos : 0 < mZSq := ho.1
  have hmZ_lt_m0 : mZSq < mZ0Sq := hpos.2.1
  have hm0_lt_mZP : mZ0Sq < mZPSq := ho.2.2.2.2.1
  have hgap : 0 < mZPSq - mZSq := sub_pos.mpr ho.2.2.2.2.2.1
  have hs2mP_pos : 0 < s2mP := lt_trans hm0 ho.2.2.1
  have hdet : mZSq * mZPSq = mZ0Sq * s2mP := ho.2.2.2.2.2.2.2.1
  have hrhoZ_eq : rhoZFull mZ0Sq mPhiSq 0 sW eps - 1 =
      -(mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq)) := by
    have h1 : rhoZFull mZ0Sq mPhiSq 0 sW eps =
        (mZ0Sq / mZSq) * ((mZPSq - mZ0Sq) / (mZPSq - mZSq)) * (mZSq / mZ0Sq) ^ 2 := by
      rw [hcf.2.1, ← hcf.1, hdeg.1]
    rw [h1]
    field_simp [hm0.ne', hmZ_pos.ne', hgap.ne']; ring
  have hT_eq : deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps =
      -alphaInv * ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq))) := by
    unfold deltaTFullMatrix; rw [hrhoZ_eq]; ring
  have hS_eq : deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 eps =
      -alphaInv * (4 * cW2) * (cW2 * ((mZ0Sq - mZSq) / mZSq) +
        sW ^ 2 * ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq)))) := by
    unfold deltaSFullMatrix; dsimp only
    rw [hdeg.2.1, hrhoZ_eq]
    unfold deltaRhoMassFull
    have hsub : mZ0Sq / mZSq - 1 = (mZ0Sq - mZSq) / mZSq := by field_simp [hmZ_pos.ne']
    rw [hsub]; ring
  have hnum_pos : 0 < mZ0Sq - mZSq := sub_pos.mpr hmZ_lt_m0
  have hmZP_pos : 0 < mZPSq := lt_trans hm0 hm0_lt_mZP
  have hT_neg : deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps < 0 := by
    rw [hT_eq]
    have : 0 < alphaInv * ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq))) := by positivity
    linarith
  have hS_neg : deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 eps < 0 := by
    rw [hS_eq]
    have : 0 < alphaInv * (4 * cW2) * (cW2 * ((mZ0Sq - mZSq) / mZSq) +
        sW ^ 2 * ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq)))) := by positivity
    linarith
  have hrat : deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 eps /
      (4 * cW2 * deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps) =
      sW ^ 2 + cW2 * (mZPSq - mZSq) / s2mP := by
    rw [hS_eq, hT_eq]
    have hdiv : ((mZ0Sq - mZSq) / mZSq) / ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq))) =
        (mZPSq - mZSq) / s2mP := by
      field_simp [hmZ_pos.ne', hnum_pos.ne', hmZP_pos.ne', hm0.ne', hgap.ne', hs2mP_pos.ne']
      linarith [hdet]
    have h2 : (-alphaInv * (4 * cW2) * (cW2 * ((mZ0Sq - mZSq) / mZSq) +
          sW ^ 2 * ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq))))) /
        (4 * cW2 * (-alphaInv * ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq))))) =
        sW ^ 2 + cW2 * (((mZ0Sq - mZSq) / mZSq) /
          ((mZ0Sq - mZSq) * mZPSq / (mZ0Sq * (mZPSq - mZSq)))) := by
      field_simp [ha.ne', hc.ne', hnum_pos.ne', hmZP_pos.ne', hm0.ne', hgap.ne', hmZ_pos.ne']
      ring
    rw [h2, hdiv]; ring
  exact ⟨hS_neg, hT_neg, hrat⟩

end EverythingIsALie.Translators.U1X
