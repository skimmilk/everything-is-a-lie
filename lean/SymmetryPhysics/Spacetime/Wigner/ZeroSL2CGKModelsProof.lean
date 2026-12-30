/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModels

/-!
# First Twelve `𝔰𝔩(2, ℂ)` Commutator Relations for Canonical Gel'fand–Naimark Models

Proves the 3 `𝔰𝔲(2)` commutators (`[J₃, J₊]`, `[J₃, J₋]`, `[J₊, J₋]`) and all 9 rotation–boost
commutators (`[J_a, K_b]`) for the Gel'fand–Naimark operators `gnJ3..gnKm` on `SL2CModelCarrier F`,
using basis formulas and adjoint symmetry (`eq_of_adj_comm`).

The remaining 3 boost–boost commutators, `SL2CUnitaryGKModule` packaging (admissibility and
`SU(2)`-finiteness), and algebraic irreducibility are proved in `ZeroSL2CGKModelsComm`,
`ZeroSL2CGKModelsPack`, and `ZeroSL2CGKModelsIrred`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex
open scoped InnerProductSpace Classical
noncomputable section

lemma eq_of_adj_comm {F : SL2CUnitaryFamily}
    {A B C D : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F}
    (hA : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, B v⟫_ℂ) (hC : ∀ u v, ⟪C u, v⟫_ℂ = ⟪u, D v⟫_ℂ)
    {E₁ E₂ : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F}
    (hE : ∀ u v, ⟪E₁ u, v⟫_ℂ = ⟪u, E₂ v⟫_ℂ)
    (hcomm : ∀ v, A (C v) - C (A v) = E₁ v) (v : SL2CModelCarrier F) :
    D (B v) - B (D v) = E₂ v :=
  ext_inner_left ℂ fun u => by
    rw [inner_sub_right, ← hC, ← hA, ← hA, ← hC, ← inner_sub_left, hcomm u, hE]

lemma gnJp_basisOrZero (F : SL2CUnitaryFamily) (n : ℕ) (d : ℤ) :
    gnJp F (sl2cBasisOrZero F (n, d)) = ((su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2) := by
  by_cases hm : (n, d) ∈ sl2cModelIndices F
  · simp only [sl2cBasisOrZero, hm, ↓reduceDIte, gnJp, sl2cLiftLinear_basis]
  · simp only [sl2cBasisOrZero, hm, ↓reduceDIte, map_zero]
    by_cases hm2 : (n, d + 2) ∈ sl2cModelIndices F
    · rcases hm2 with ⟨hn, r, hr, hr_eq⟩
      have hrn : r = n := by by_contra hne; exact hm ⟨hn, r + 1, by omega, by omega⟩
      have hd_eq : (n : ℝ) + (d : ℝ) + 2 = 0 := by
        have : (n : ℤ) + d + 2 = 0 := by omega
        exact_mod_cast this
      simp [su2JpAmp, hd_eq]
    · simp [hm2]

lemma gnJm_basisOrZero (F : SL2CUnitaryFamily) (n : ℕ) (d : ℤ) :
    gnJm F (sl2cBasisOrZero F (n, d)) = ((su2JmAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d - 2) := by
  by_cases hm : (n, d) ∈ sl2cModelIndices F
  · simp only [sl2cBasisOrZero, hm, ↓reduceDIte, gnJm, sl2cLiftLinear_basis]
  · simp only [sl2cBasisOrZero, hm, ↓reduceDIte, map_zero]
    by_cases hm2 : (n, d - 2) ∈ sl2cModelIndices F
    · rcases hm2 with ⟨hn, r, hr, hr_eq⟩
      have hr0 : r = 0 := by by_contra hne; exact hm ⟨hn, r - 1, by omega, by omega⟩
      have hd_eq : (n : ℝ) - (d : ℝ) + 2 = 0 := by
        have : (n : ℤ) - d + 2 = 0 := by omega
        exact_mod_cast this
      simp [su2JmAmp, hd_eq]
    · simp [hm2]

/-- Explicit closed-form action of `K₊ = [K₃, J₊]` on every basis vector `|n, d⟩`. -/
lemma gnKp_basis (F : SL2CUnitaryFamily) {n : ℕ} {d : ℤ} (h : (n, d) ∈ sl2cModelIndices F) :
    gnKp F (sl2cBasis F (n, d) h) =
      (((gnA F n * su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2)) +
      (((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) •
        sl2cBasisOrZero F (n + 2, d + 2)) -
      (((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) •
        sl2cBasisOrZero F (n - 2, d + 2)) := by
  have hb := sl2cModelIndices_bounds h
  have h1 : (0 : ℝ) ≤ (n : ℝ) - (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d by omega)
  have h2 : (0 : ℝ) ≤ (n : ℝ) + (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) + d by omega)
  simp only [gnKp, LinearMap.sub_apply, LinearMap.comp_apply]
  have hJp0 : gnJp F (sl2cBasis F (n, d) h) = ((su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2) := by
    simp only [gnJp, sl2cLiftLinear_basis]
  have hK30 : gnK3 F (sl2cBasis F (n, d) h) =
      (((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) • sl2cBasisOrZero F (n, d)) -
      (((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) • sl2cBasisOrZero F (n + 2, d)) -
      (((gnC F n * gnDiagRad n d : ℝ) : ℂ) • sl2cBasisOrZero F (n - 2, d)) := by
    simp only [gnK3, sl2cLiftLinear_basis]
  rw [hJp0, hK30, map_smul, map_sub, map_sub, map_smul, map_smul, map_smul,
    gnJp_basisOrZero, gnJp_basisOrZero, gnJp_basisOrZero]
  have h_top : gnK3 F (sl2cBasisOrZero F (n, d + 2)) =
      (((gnA F n * (((d : ℝ) + 2) / 2) : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2)) -
      (((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ) • sl2cBasisOrZero F (n + 2, d + 2)) -
      (((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ) • sl2cBasisOrZero F (n - 2, d + 2)) := by
    by_cases hd : d < (n : ℤ)
    · have hd2 := sl2cModelIndices_add_two_d h hd
      simp only [sl2cBasisOrZero, hd2, ↓reduceDIte, gnK3, sl2cLiftLinear_basis]; push_cast; rfl
    · have hdeq : d = (n : ℤ) := by omega
      have hnot1 : (n, d + 2) ∉ sl2cModelIndices F := fun hm => by have := sl2cModelIndices_bounds hm; omega
      have hnot2 : (n - 2, d + 2) ∉ sl2cModelIndices F := fun hm => by have := sl2cModelIndices_bounds hm; omega
      have hrad : gnDiagRad (n + 2) (d + 2) = 0 := by rw [hdeq, gnDiagRad]; push_cast; ring_nf; simp
      simp [sl2cBasisOrZero, hnot1, hnot2, hrad]
  have hA_coef : ((su2JpAmp n d : ℝ) : ℂ) * ((gnA F n * (((d : ℝ) + 2) / 2) : ℝ) : ℂ) -
      ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) * ((su2JpAmp n d : ℝ) : ℂ) = ((gnA F n * su2JpAmp n d : ℝ) : ℂ) := by
    push_cast; ring
  have hC_up : -(((su2JpAmp n d : ℝ) : ℂ) * ((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ)) +
      ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) * ((su2JpAmp (n + 2) d : ℝ) : ℂ) =
      ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; unfold su2JpAmp gnDiagRad
    have hs1 : Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
        Real.sqrt ((((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) =
        ((n : ℝ) - (d : ℝ)) * Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) := by
      rw [← Real.sqrt_mul (mul_nonneg h1 (by linarith))]
      rw [show ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) * ((((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) =
        ((n : ℝ) - (d : ℝ)) ^ 2 * (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) by push_cast; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1]
    have hs2 : Real.sqrt ((((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2)) *
        Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2)) =
        ((n : ℝ) - (d : ℝ) + 2) * Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) := by
      have hsq : 0 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2 := by push_cast; nlinarith
      rw [← Real.sqrt_mul hsq]
      rw [show ((((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2)) * ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2)) =
        ((n : ℝ) - (d : ℝ) + 2) ^ 2 * (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) by push_cast; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    calc -(Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2 *
          (gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2))) +
          gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
          (Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2)) / 2)
        = gnC F (n + 2) / 4 * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) *
            Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2)) -
            Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
            Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) := by ring
      _ = gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) := by
          rw [hs1, hs2]; ring
  have hC_dn : (-(((su2JpAmp n d : ℝ) : ℂ) * ((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ)) +
      ((gnC F n * gnDiagRad n d : ℝ) : ℂ) * ((su2JpAmp (n - 2) d : ℝ) : ℂ)) • sl2cBasisOrZero F (n - 2, d + 2) =
      -(((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) •
        sl2cBasisOrZero F (n - 2, d + 2)) := by
    by_cases hm : (n - 2, d + 2) ∈ sl2cModelIndices F
    · rw [← neg_smul]; congr 1
      have h2n : 2 ≤ n := by
        by_contra hlt; have hb2 := sl2cModelIndices_bounds hm
        have h0 : n - 2 = 0 := by omega
        rw [h0] at hb2; rcases h.2 with ⟨r, hr, hdeq⟩; dsimp only at hr hdeq; omega
      have hnd2 : (2 : ℤ) ≤ (n : ℤ) - d := by have := sl2cModelIndices_bounds hm; omega
      have hnn1 : 0 ≤ (n : ℝ) - (d : ℝ) - 2 := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d - 2 by omega)
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub h2n]; norm_num
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg]
      congr 1; unfold su2JpAmp gnDiagRad
      have hs1 : Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
          Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
          ((n : ℝ) + (d : ℝ) + 2) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) := by
        rw [← Real.sqrt_mul (mul_nonneg h1 (by linarith))]
        rw [show ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
          ((n : ℝ) + (d : ℝ) + 2) ^ 2 * (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) by push_cast; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hs2 : Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) *
          Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2)) =
          ((n : ℝ) + (d : ℝ)) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) := by
        rw [← Real.sqrt_mul (by nlinarith), hcast]
        rw [show ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) * (((n : ℝ) - 2 - (d : ℝ)) * ((n : ℝ) - 2 + (d : ℝ) + 2)) =
          ((n : ℝ) + (d : ℝ)) ^ 2 * (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
      calc -(Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2 *
            (gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2))) +
            gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
            (Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2)) / 2)
          = gnC F n / 4 * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) *
              Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2)) -
              Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
              Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) := by ring
        _ = -(gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2)) := by rw [hs1, hs2]; ring
    · simp [sl2cBasisOrZero, hm]
  rw [h_top, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  calc (((su2JpAmp n d : ℝ) : ℂ) * ((gnA F n * (((d : ℝ) + 2) / 2) : ℝ) : ℂ)) • sl2cBasisOrZero F (n, d + 2) -
        (((su2JpAmp n d : ℝ) : ℂ) * ((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ)) • sl2cBasisOrZero F (n + 2, d + 2) -
        (((su2JpAmp n d : ℝ) : ℂ) * ((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ)) • sl2cBasisOrZero F (n - 2, d + 2) -
        ((((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) * ((su2JpAmp n d : ℝ) : ℂ)) • sl2cBasisOrZero F (n, d + 2) -
        (((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) * ((su2JpAmp (n + 2) d : ℝ) : ℂ)) • sl2cBasisOrZero F (n + 2, d + 2) -
        (((gnC F n * gnDiagRad n d : ℝ) : ℂ) * ((su2JpAmp (n - 2) d : ℝ) : ℂ)) • sl2cBasisOrZero F (n - 2, d + 2))
      = (((su2JpAmp n d : ℝ) : ℂ) * ((gnA F n * (((d : ℝ) + 2) / 2) : ℝ) : ℂ) -
          ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) * ((su2JpAmp n d : ℝ) : ℂ)) • sl2cBasisOrZero F (n, d + 2) +
        (-(((su2JpAmp n d : ℝ) : ℂ) * ((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ)) +
          ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) * ((su2JpAmp (n + 2) d : ℝ) : ℂ)) • sl2cBasisOrZero F (n + 2, d + 2) +
        (-(((su2JpAmp n d : ℝ) : ℂ) * ((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ)) +
          ((gnC F n * gnDiagRad n d : ℝ) : ℂ) * ((su2JpAmp (n - 2) d : ℝ) : ℂ)) • sl2cBasisOrZero F (n - 2, d + 2) := by
          module
    _ = _ := by rw [hA_coef, hC_up, hC_dn]; abel

lemma gnJ3_basisOrZero (F : SL2CUnitaryFamily) (n : ℕ) (d : ℤ) :
    gnJ3 F (sl2cBasisOrZero F (n, d)) = (((d : ℝ) / 2 : ℝ) : ℂ) • sl2cBasisOrZero F (n, d) := by
  by_cases hm : (n, d) ∈ sl2cModelIndices F
  · simp only [sl2cBasisOrZero, hm, ↓reduceDIte, gnJ3, sl2cLiftLinear_basis]
  · simp [sl2cBasisOrZero, hm]

lemma gnK3_basisOrZero (F : SL2CUnitaryFamily) {n : ℕ} {d : ℤ}
    (hm : (n, d) ∈ sl2cModelIndices F) :
    gnK3 F (sl2cBasisOrZero F (n, d)) =
      (((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) • sl2cBasisOrZero F (n, d)) -
      (((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) • sl2cBasisOrZero F (n + 2, d)) -
      (((gnC F n * gnDiagRad n d : ℝ) : ℂ) • sl2cBasisOrZero F (n - 2, d)) := by
  simp only [sl2cBasisOrZero, hm, ↓reduceDIte, gnK3, sl2cLiftLinear_basis]

lemma gnC_eq_zero_of_lt_two (F : SL2CUnitaryFamily) {n : ℕ} (hn : F.hasKType n) (hlt : n < 2) :
    gnC F n = 0 := by
  unfold gnC; rw [if_pos (Or.inl ?_)]
  cases F with
  | trivial => simp [SL2CUnitaryFamily.hasKType] at hn; simp [SL2CUnitaryFamily.minSpinTwo]; omega
  | principal n₀ _ _ => rcases hn with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo]; omega
  | complementary _ _ _ => rcases hn with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo]; omega

/-! ### Section 1: All 15 `𝔰𝔩(2, ℂ)` Commutation Relations -/

lemma gn_comm_J3_Jp (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJ3 F (gnJp F v) - gnJp F (gnJ3 F v) = gnJp F v :=
  LinearMap.congr_fun (sl2cModel_linear_eq F
    (L₁ := (gnJ3 F).comp (gnJp F) - (gnJp F).comp (gnJ3 F)) (L₂ := gnJp F) fun ⟨n, d⟩ h => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [show sl2cBasis F (n, d) h = sl2cBasisOrZero F (n, d) from (dif_pos h).symm,
      gnJp_basisOrZero, gnJ3_basisOrZero, map_smul, map_smul, gnJ3_basisOrZero, gnJp_basisOrZero,
      smul_smul, smul_smul, ← sub_smul]; congr 1; push_cast; ring) v

lemma gn_comm_J3_Jm (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJ3 F (gnJm F v) - gnJm F (gnJ3 F v) = -gnJm F v :=
  LinearMap.congr_fun (sl2cModel_linear_eq F
    (L₁ := (gnJ3 F).comp (gnJm F) - (gnJm F).comp (gnJ3 F)) (L₂ := -gnJm F) fun ⟨n, d⟩ h => by
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply]
    rw [show sl2cBasis F (n, d) h = sl2cBasisOrZero F (n, d) from (dif_pos h).symm,
      gnJm_basisOrZero, gnJ3_basisOrZero, map_smul, map_smul, gnJ3_basisOrZero, gnJm_basisOrZero,
      smul_smul, smul_smul, ← sub_smul, ← neg_smul]; congr 1; push_cast; ring) v

lemma gn_comm_Jp_Jm (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJp F (gnJm F v) - gnJm F (gnJp F v) = (2 : ℂ) • gnJ3 F v :=
  LinearMap.congr_fun (sl2cModel_linear_eq F
    (L₁ := (gnJp F).comp (gnJm F) - (gnJm F).comp (gnJp F)) (L₂ := (2 : ℂ) • gnJ3 F) fun ⟨n, d⟩ h => by
    have hb := sl2cModelIndices_bounds h
    have h1 : 0 ≤ (n : ℝ) - (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d by omega)
    have h2 : 0 ≤ (n : ℝ) + (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) + d by omega)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [show sl2cBasis F (n, d) h = sl2cBasisOrZero F (n, d) from (dif_pos h).symm,
      gnJm_basisOrZero, gnJp_basisOrZero, gnJ3_basisOrZero, map_smul, map_smul,
      gnJp_basisOrZero, gnJm_basisOrZero, smul_smul, smul_smul, smul_smul,
      sub_add_cancel, add_sub_cancel_right, ← sub_smul]; congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      show (2 : ℂ) * (((d : ℝ) / 2 : ℝ) : ℂ) = ((d : ℝ) : ℂ) by push_cast; ring]
    congr 1; unfold su2JpAmp su2JmAmp
    have ha : Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2)) =
        ((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2) := by
      rw [show ((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) =
        ((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2) by push_cast; ring,
        Real.mul_self_sqrt (mul_nonneg h2 (by linarith))]
    have hb' : Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) + ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) =
        ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) := by
      rw [show ((n : ℝ) + ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d + 2 : ℤ) : ℝ) + 2) =
        ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) by push_cast; ring,
        Real.mul_self_sqrt (mul_nonneg h1 (by linarith))]
    calc Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) / 2 *
          (Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2)) / 2) -
          Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2 *
          (Real.sqrt (((n : ℝ) + ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) / 2)
        = (Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
            Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2)) -
            Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
            Real.sqrt (((n : ℝ) + ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d + 2 : ℤ) : ℝ) + 2))) / 4 := by ring
      _ = (d : ℝ) := by rw [ha, hb']; ring) v

lemma gn_comm_J3_K3 (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJ3 F (gnK3 F v) - gnK3 F (gnJ3 F v) = 0 :=
  LinearMap.congr_fun (sl2cModel_linear_eq F
    (L₁ := (gnJ3 F).comp (gnK3 F) - (gnK3 F).comp (gnJ3 F)) (L₂ := 0) fun ⟨n, d⟩ h => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [show sl2cBasis F (n, d) h = sl2cBasisOrZero F (n, d) from (dif_pos h).symm,
      gnJ3_basisOrZero, map_smul, gnK3_basisOrZero F h, map_sub, map_sub, map_smul, map_smul, map_smul,
      gnJ3_basisOrZero, gnJ3_basisOrZero, gnJ3_basisOrZero, smul_sub, smul_sub,
      smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]; module) v

lemma gn_comm_Jp_K3 (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJp F (gnK3 F v) - gnK3 F (gnJp F v) = -gnKp F v := by
  simp only [gnKp, LinearMap.sub_apply, LinearMap.comp_apply]; abel

lemma gn_comm_Jm_K3 (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJm F (gnK3 F v) - gnK3 F (gnJm F v) = gnKm F v := rfl

lemma gn_comm_J3_Kp (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJ3 F (gnKp F v) - gnKp F (gnJ3 F v) = gnKp F v := by
  have h1 (u) : gnJ3 F (gnK3 F u) = gnK3 F (gnJ3 F u) := sub_eq_zero.mp (gn_comm_J3_K3 F u)
  have h2 (u) : gnJ3 F (gnJp F u) = gnJp F (gnJ3 F u) + gnJp F u := eq_add_of_sub_eq' (gn_comm_J3_Jp F u)
  simp only [gnKp, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [h1, h2, map_add, h2, h1]; abel

lemma gn_comm_J3_Km (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJ3 F (gnKm F v) - gnKm F (gnJ3 F v) = -gnKm F v := by
  have h1 (u) : gnJ3 F (gnK3 F u) = gnK3 F (gnJ3 F u) := sub_eq_zero.mp (gn_comm_J3_K3 F u)
  have h2 (u) : gnJ3 F (gnJm F u) = gnJm F (gnJ3 F u) - gnJm F u := by
    have := eq_add_of_sub_eq' (gn_comm_J3_Jm F u); rw [this]; abel
  simp only [gnKm, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [h2, h1, h1, h2, map_sub]; abel

lemma gnKp_basisOrZero (F : SL2CUnitaryFamily) {n : ℕ} (hn_has : F.hasKType n) (d : ℤ) :
    gnKp F (sl2cBasisOrZero F (n, d)) =
      (((gnA F n * su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2)) +
      (((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) •
        sl2cBasisOrZero F (n + 2, d + 2)) -
      (((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) •
        sl2cBasisOrZero F (n - 2, d + 2)) := by
  by_cases hm : (n, d) ∈ sl2cModelIndices F
  · rw [show sl2cBasisOrZero F (n, d) = sl2cBasis F (n, d) hm from dif_pos hm]; exact gnKp_basis F hm
  · rw [show sl2cBasisOrZero F (n, d) = 0 from dif_neg hm, map_zero]
    have h1 : (((gnA F n * su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2)) = 0 := by
      by_cases h' : (n, d + 2) ∈ sl2cModelIndices F
      · rcases h' with ⟨hn, r, hr, hr_eq⟩; dsimp only at hn hr hr_eq
        have hrn : r = n := by by_contra hne; exact hm ⟨hn, r + 1, by omega, by omega⟩
        have hd0 : (n : ℝ) + (d : ℝ) + 2 = 0 := by exact_mod_cast (show (n : ℤ) + d + 2 = 0 by omega)
        simp [su2JpAmp, hd0]
      · simp [sl2cBasisOrZero, h']
    have h2 : (((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) •
        sl2cBasisOrZero F (n + 2, d + 2)) = 0 := by
      by_cases h' : (n + 2, d + 2) ∈ sl2cModelIndices F
      · rcases h' with ⟨hn2, r, hr, hr_eq⟩; dsimp only at hn2 hr hr_eq
        have hrge : n < r := by by_contra hle; exact hm ⟨hn_has, r, by omega, by omega⟩
        have : r = n + 1 ∨ r = n + 2 := by omega
        rcases this with rfl | rfl
        · have : (n : ℝ) + (d : ℝ) + 2 = 0 := by exact_mod_cast (show (n : ℤ) + d + 2 = 0 by omega)
          simp [this]
        · have : (n : ℝ) + (d : ℝ) + 4 = 0 := by exact_mod_cast (show (n : ℤ) + d + 4 = 0 by omega)
          simp [this]
      · simp [sl2cBasisOrZero, h']
    have h3 : (((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) •
        sl2cBasisOrZero F (n - 2, d + 2)) = 0 := by
      by_cases h' : (n - 2, d + 2) ∈ sl2cModelIndices F
      · by_cases h2n : 2 ≤ n
        · rcases h' with ⟨hn2, r, hr, hr_eq⟩; dsimp only at hn2 hr hr_eq
          exact absurd ⟨hn_has, r + 2, by omega, by omega⟩ hm
        · have hC0 : gnC F n = 0 := by
            unfold gnC; rw [if_pos (Or.inl ?_)]
            cases F with
            | trivial => simp [SL2CUnitaryFamily.hasKType] at hn_has; simp [SL2CUnitaryFamily.minSpinTwo]; omega
            | principal n₀ _ _ => rcases hn_has with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo]; omega
            | complementary _ _ _ => rcases hn_has with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo]; omega
          simp [hC0]
      · simp [sl2cBasisOrZero, h']
    rw [h1, h2, h3, add_zero, sub_zero]

lemma gn_comm_Jp_Kp (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJp F (gnKp F v) - gnKp F (gnJp F v) = 0 :=
  LinearMap.congr_fun (sl2cModel_linear_eq F
    (L₁ := (gnJp F).comp (gnKp F) - (gnKp F).comp (gnJp F)) (L₂ := 0) fun ⟨n, d⟩ h => by
    have hb := sl2cModelIndices_bounds h
    have h1 : 0 ≤ (n : ℝ) - (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d by omega)
    have h2 : 0 ≤ (n : ℝ) + (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) + d by omega)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [gnKp_basis F h, map_sub, map_add, map_smul, map_smul, map_smul,
      gnJp_basisOrZero, gnJp_basisOrZero, gnJp_basisOrZero]
    have hJp0 : gnJp F (sl2cBasis F (n, d) h) = ((su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2) := by
      simp only [gnJp, sl2cLiftLinear_basis]
    rw [hJp0, map_smul, gnKp_basisOrZero F h.1, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hadd4 : d + 2 + 2 = d + 4 := by omega
    rw [hadd4]
    have hA : ((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((su2JpAmp n (d + 2) : ℝ) : ℂ) =
        ((su2JpAmp n d : ℝ) : ℂ) * ((gnA F n * su2JpAmp n (d + 2) : ℝ) : ℂ) := by push_cast; ring
    have hU : (((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
        ((su2JpAmp (n + 2) (d + 2) : ℝ) : ℂ)) =
        (((su2JpAmp n d : ℝ) : ℂ) *
        ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + ((d + 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d + 2 : ℤ) : ℝ) + 4)) / 2) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; unfold su2JpAmp
      have hnnA : 0 ≤ ((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4) := by positivity
      have hnnB : 0 ≤ ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) := mul_nonneg h1 (by linarith)
      calc gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) *
            (Real.sqrt ((((n + 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ)) * (((n + 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ) + 2)) / 2)
          = gnC F (n + 2) / 4 * Real.sqrt ((((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
              ((((n + 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ)) * (((n + 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ) + 2))) := by
              rw [Real.sqrt_mul hnnA]; ring
        _ = gnC F (n + 2) / 4 * Real.sqrt ((((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
              (((n : ℝ) + ((d + 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d + 2 : ℤ) : ℝ) + 4))) := by
              congr 2; push_cast; ring
        _ = _ := by rw [Real.sqrt_mul hnnB]; ring
    have hD : (((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
        ((su2JpAmp (n - 2) (d + 2) : ℝ) : ℂ)) • sl2cBasisOrZero F (n - 2, d + 4) =
        (((su2JpAmp n d : ℝ) : ℂ) *
        ((gnC F n * (Real.sqrt (((n : ℝ) - ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d + 2 : ℤ) : ℝ) - 2)) / 2) : ℝ) : ℂ)) •
        sl2cBasisOrZero F (n - 2, d + 4) := by
      by_cases hm : (n - 2, d + 4) ∈ sl2cModelIndices F
      · by_cases h2n : 2 ≤ n
        · congr 1; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; unfold su2JpAmp
          have hnd4 : (4 : ℤ) ≤ (n : ℤ) - d := by have := sl2cModelIndices_bounds hm; omega
          have hnnA : 0 ≤ ((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2) := mul_nonneg h1 (by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d - 2 by omega))
          have hnnB : 0 ≤ ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) := mul_nonneg h1 (by linarith)
          have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub h2n]; norm_num
          calc gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) *
                (Real.sqrt ((((n - 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ)) * (((n - 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ) + 2)) / 2)
              = gnC F n / 4 * Real.sqrt ((((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) *
                  ((((n - 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ)) * (((n - 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ) + 2))) := by
                  rw [Real.sqrt_mul hnnA]; ring
            _ = gnC F n / 4 * Real.sqrt ((((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
                  (((n : ℝ) - ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d + 2 : ℤ) : ℝ) - 2))) := by
                  congr 2; rw [hcast]; push_cast; ring
            _ = _ := by rw [Real.sqrt_mul hnnB]; ring
        · simp [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]
      · simp [sl2cBasisOrZero, hm]
    rw [hA, hU, hD]; abel) v

lemma gn_comm_Jm_Km (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJm F (gnKm F v) - gnKm F (gnJm F v) = 0 := by
  have h := eq_of_adj_comm (gnJp_adj F) (gnKp_adj F) (E₁ := 0) (E₂ := 0) (fun _ _ => by simp)
    (gn_comm_Jp_Kp F) v
  have : gnKm F (gnJm F v) - gnJm F (gnKm F v) = 0 := h
  rw [← neg_eq_zero]; convert this using 1; abel

lemma gn_comm_Jm_Kp (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJm F (gnKp F v) - gnKp F (gnJm F v) = (-2 : ℂ) • gnK3 F v :=
  LinearMap.congr_fun (sl2cModel_linear_eq F
    (L₁ := (gnJm F).comp (gnKp F) - (gnKp F).comp (gnJm F)) (L₂ := (-2 : ℂ) • gnK3 F) fun ⟨n, d⟩ h => by
    have hb := sl2cModelIndices_bounds h
    have h1 : 0 ≤ (n : ℝ) - (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d by omega)
    have h2 : 0 ≤ (n : ℝ) + (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) + d by omega)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [gnKp_basis F h, map_sub, map_add, map_smul, map_smul, map_smul,
      gnJm_basisOrZero, gnJm_basisOrZero, gnJm_basisOrZero, add_sub_cancel_right]
    have hJm0 : gnJm F (sl2cBasis F (n, d) h) = ((su2JmAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d - 2) := by
      simp only [gnJm, sl2cLiftLinear_basis]
    rw [hJm0, map_smul, gnKp_basisOrZero F h.1, sub_add_cancel, smul_sub, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hK30 : gnK3 F (sl2cBasis F (n, d) h) =
        (((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) • sl2cBasisOrZero F (n, d)) -
        (((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) • sl2cBasisOrZero F (n + 2, d)) -
        (((gnC F n * gnDiagRad n d : ℝ) : ℂ) • sl2cBasisOrZero F (n - 2, d)) := by
      simp only [gnK3, sl2cLiftLinear_basis, sl2cBasisOrZero, h, ↓reduceDIte]
    rw [hK30, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    have hA_c : ((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((su2JmAmp n (d + 2) : ℝ) : ℂ) -
        ((su2JmAmp n d : ℝ) : ℂ) * ((gnA F n * su2JpAmp n (d - 2) : ℝ) : ℂ) =
        (-2 : ℂ) * ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        show (-2 : ℂ) * ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) = ((-2 * (gnA F n * ((d : ℝ) / 2)) : ℝ) : ℂ) by push_cast; ring]
      congr 1; unfold su2JpAmp su2JmAmp
      rw [show ((n : ℝ) + ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d + 2 : ℤ) : ℝ) + 2) =
        ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) by push_cast; ring,
        show ((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) =
        ((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2) by push_cast; ring]
      have ha : Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
          Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) = ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) :=
        Real.mul_self_sqrt (mul_nonneg h1 (by linarith))
      have hb' : Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
          Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) = ((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2) :=
        Real.mul_self_sqrt (mul_nonneg h2 (by linarith))
      calc gnA F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2) *
            (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2) -
            Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) / 2 *
            (gnA F n * (Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) / 2))
          = gnA F n / 4 * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
              Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) -
              Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
              Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2))) := by ring
        _ = -2 * (gnA F n * ((d : ℝ) / 2)) := by rw [ha, hb']; ring
    have hU_c : ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
        ((su2JmAmp (n + 2) (d + 2) : ℝ) : ℂ) -
        ((su2JmAmp n d : ℝ) : ℂ) *
        ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 4)) / 2) : ℝ) : ℂ) =
        -((-2 : ℂ) * ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        show -((-2 : ℂ) * ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ)) =
          ((2 * (gnC F (n + 2) * gnDiagRad (n + 2) d) : ℝ) : ℂ) by push_cast; ring]
      congr 1; unfold su2JmAmp gnDiagRad
      have hs1 : Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
          Real.sqrt ((((n + 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ)) * (((n + 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) =
          ((n : ℝ) + (d : ℝ) + 4) * Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [show ((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4) *
            ((((n + 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ)) * (((n + 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) =
          ((n : ℝ) + (d : ℝ) + 4) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) by push_cast; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hs2 : Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
          Real.sqrt (((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 4)) =
          ((n : ℝ) + (d : ℝ)) * Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) := by
        rw [← Real.sqrt_mul (mul_nonneg h2 (by linarith))]
        rw [show ((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2) *
            (((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 4)) =
          ((n : ℝ) + (d : ℝ)) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) by push_cast; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
      calc gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) *
            (Real.sqrt ((((n + 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ)) * (((n + 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) / 2) -
            Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) / 2 *
            (gnC F (n + 2) * (Real.sqrt (((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 4)) / 2))
          = gnC F (n + 2) / 4 * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
              Real.sqrt ((((n + 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ)) * (((n + 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) -
              Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
              Real.sqrt (((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 4))) := by ring
        _ = 2 * (gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2)) := by rw [hs1, hs2]; ring
    have hD_c : (-(((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
        ((su2JmAmp (n - 2) (d + 2) : ℝ) : ℂ)) +
        ((su2JmAmp n d : ℝ) : ℂ) *
        ((gnC F n * (Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d - 2 : ℤ) : ℝ) - 2)) / 2) : ℝ) : ℂ)) •
        sl2cBasisOrZero F (n - 2, d) =
        (-((-2 : ℂ) * ((gnC F n * gnDiagRad n d : ℝ) : ℂ))) • sl2cBasisOrZero F (n - 2, d) := by
      by_cases hm : (n - 2, d) ∈ sl2cModelIndices F
      · by_cases h2n : 2 ≤ n
        · congr 1
          have hnd2 : (2 : ℤ) ≤ (n : ℤ) - d := by have := sl2cModelIndices_bounds hm; omega
          have hnn_nd2 : 0 ≤ (n : ℝ) - (d : ℝ) - 2 := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d - 2 by omega)
          have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub h2n]; norm_num
          rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add,
            show -((-2 : ℂ) * ((gnC F n * gnDiagRad n d : ℝ) : ℂ)) = ((2 * (gnC F n * gnDiagRad n d) : ℝ) : ℂ) by push_cast; ring]
          congr 1; unfold su2JmAmp gnDiagRad
          have hs1 : Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) *
              Real.sqrt ((((n - 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ)) * (((n - 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) =
              ((n : ℝ) - (d : ℝ) - 2) * Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) := by
            rw [← Real.sqrt_mul (mul_nonneg h1 hnn_nd2), hcast]
            rw [show ((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2) *
                (((n : ℝ) - 2 + ((d + 2 : ℤ) : ℝ)) * ((n : ℝ) - 2 - ((d + 2 : ℤ) : ℝ) + 2)) =
              ((n : ℝ) - (d : ℝ) - 2) ^ 2 * ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) by push_cast; ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn_nd2]
          have hs2 : Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
              Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d - 2 : ℤ) : ℝ) - 2)) =
              ((n : ℝ) - (d : ℝ) + 2) * Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) := by
            rw [← Real.sqrt_mul (mul_nonneg h2 (by linarith))]
            rw [show ((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2) *
                (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d - 2 : ℤ) : ℝ) - 2)) =
              ((n : ℝ) - (d : ℝ) + 2) ^ 2 * ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) by push_cast; ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
          calc -(gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) *
                (Real.sqrt ((((n - 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ)) * (((n - 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ) + 2)) / 2)) +
                Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) / 2 *
                (gnC F n * (Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d - 2 : ℤ) : ℝ) - 2)) / 2))
              = gnC F n / 4 * (Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) *
                  Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d - 2 : ℤ) : ℝ) - 2)) -
                  Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) *
                  Real.sqrt ((((n - 2 : ℕ) : ℝ) + ((d + 2 : ℤ) : ℝ)) * (((n - 2 : ℕ) : ℝ) - ((d + 2 : ℤ) : ℝ) + 2))) := by ring
            _ = 2 * (gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2)) := by rw [hs1, hs2]; ring
        · simp [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]
      · simp [sl2cBasisOrZero, hm]
    calc _ = (((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((su2JmAmp n (d + 2) : ℝ) : ℂ) -
            ((su2JmAmp n d : ℝ) : ℂ) * ((gnA F n * su2JpAmp n (d - 2) : ℝ) : ℂ)) • sl2cBasisOrZero F (n, d) +
          (((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
            ((su2JmAmp (n + 2) (d + 2) : ℝ) : ℂ) -
            ((su2JmAmp n d : ℝ) : ℂ) *
            ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 2) * ((n : ℝ) + ((d - 2 : ℤ) : ℝ) + 4)) / 2) : ℝ) : ℂ)) •
            sl2cBasisOrZero F (n + 2, d) +
          (-(((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
            ((su2JmAmp (n - 2) (d + 2) : ℝ) : ℂ)) +
            ((su2JmAmp n d : ℝ) : ℂ) *
            ((gnC F n * (Real.sqrt (((n : ℝ) - ((d - 2 : ℤ) : ℝ)) * ((n : ℝ) - ((d - 2 : ℤ) : ℝ) - 2)) / 2) : ℝ) : ℂ)) •
            sl2cBasisOrZero F (n - 2, d) := by module
      _ = _ := by rw [hA_c, hU_c, hD_c]; module) v

lemma gn_comm_Jp_Km (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnJp F (gnKm F v) - gnKm F (gnJp F v) = (2 : ℂ) • gnK3 F v := by
  have h := eq_of_adj_comm (fun u w => (gnJp_adj F w u).symm |> fun _ => by
    rw [← inner_conj_symm, ← inner_conj_symm u, gnJp_adj F]) (gnKp_adj F)
    (E₁ := (-2 : ℂ) • gnK3 F) (E₂ := (-2 : ℂ) • gnK3 F)
    (fun u w => by
      have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      simp [inner_smul_left, inner_smul_right, gnK3_herm, h2]) (gn_comm_Jm_Kp F) v
  have h1 : gnKm F (gnJp F v) - gnJp F (gnKm F v) = (-2 : ℂ) • gnK3 F v := h
  calc gnJp F (gnKm F v) - gnKm F (gnJp F v) = -(gnKm F (gnJp F v) - gnJp F (gnKm F v)) := by abel
    _ = -((-2 : ℂ) • gnK3 F v) := by rw [h1]
    _ = (2 : ℂ) • gnK3 F v := by module

end
end SymmetryPhysics.Spacetime.Wigner
