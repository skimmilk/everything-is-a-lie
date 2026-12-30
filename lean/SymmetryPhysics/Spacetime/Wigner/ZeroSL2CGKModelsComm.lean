/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModelsProof

/-!
# Boost-Boost Commutators for the Canonical Gel'fand–Naimark `(𝔰𝔩(2, ℂ), SU(2))`-Module Models

Proves the three boost-boost commutation relations on `SL2CModelCarrier F` for every
`F : SL2CUnitaryFamily` (`trivial`, `principal n ρ`, and `complementary σ`):
- `gn_comm_K3_Kp`: `[K₃, K₊] = -J₊` (via `gnA_step` and `gnC_gnA_quad_id`),
- `gn_comm_K3_Km`: `[K₃, K₋] = J₋` (by adjoint symmetry from `gn_comm_K3_Kp`),
- `gn_comm_Kp_Km`: `[K₊, K₋] = -2 J₃` (by the Jacobi identity from `K₋ = [J₋, K₃]`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex SL2CUnitaryGKModule
open scoped InnerProductSpace Classical
noncomputable section

private lemma gnA_step_zero_or_pos (F : SL2CUnitaryFamily) {n : ℕ} (hn : F.hasKType n) :
    ((n : ℝ) + 4) * gnA F (n + 2) = (n : ℝ) * gnA F n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hc2 : F.casimir2Val = 0 := by
      cases F with
      | trivial => rfl
      | principal n₀ _ _ =>
        rcases hn with ⟨k, hk⟩; have : n₀ = 0 := by omega
        subst this; simp [SL2CUnitaryFamily.casimir2Val]
      | complementary _ _ _ => rfl
    simp [gnA, hc2]
  · have h := gnA_step F (Nat.one_le_iff_ne_zero.mpr hn0); linarith

private lemma gnC_mul_gnA_step_dn (F : SL2CUnitaryFamily) {n : ℕ} (hn : F.hasKType n) :
    gnC F n * (((n : ℝ) - 2) * gnA F (n - 2) - ((n : ℝ) + 2) * gnA F n) = 0 := by
  by_cases h2 : 2 ≤ n
  · by_cases hgt : F.minSpinTwo < n
    · have hn2 : F.hasKType (n - 2) := by
        cases F with
        | trivial => simp [SL2CUnitaryFamily.hasKType] at hn; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
        | principal n₀ _ _ => rcases hn with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
        | complementary _ _ _ => rcases hn with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
      have hst := gnA_step_zero_or_pos F hn2
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub h2]; norm_num
      rw [Nat.sub_add_cancel h2, hcast] at hst
      rw [show ((n : ℝ) - 2) * gnA F (n - 2) - ((n : ℝ) + 2) * gnA F n = 0 by linarith, mul_zero]
    · have hC0 : gnC F n = 0 := by unfold gnC; rw [if_pos (Or.inl (not_lt.mp hgt))]
      rw [hC0, zero_mul]
  · rw [gnC_eq_zero_of_lt_two F hn (not_le.mp h2), zero_mul]

private lemma gnK3_smul_basisOrZero (F : SL2CUnitaryFamily) {m : ℕ} {d : ℤ} {c : ℂ}
    (hc : (m, d) ∉ sl2cModelIndices F → c = 0) :
    c • gnK3 F (sl2cBasisOrZero F (m, d)) =
      (c * ((gnA F m * ((d : ℝ) / 2) : ℝ) : ℂ)) • sl2cBasisOrZero F (m, d) -
      (c * ((gnC F (m + 2) * gnDiagRad (m + 2) d : ℝ) : ℂ)) • sl2cBasisOrZero F (m + 2, d) -
      (c * ((gnC F m * gnDiagRad m d : ℝ) : ℂ)) • sl2cBasisOrZero F (m - 2, d) := by
  by_cases hm : (m, d) ∈ sl2cModelIndices F
  · rw [gnK3_basisOrZero F hm, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  · rw [hc hm]; simp

private lemma gnKp_smul_basisOrZero (F : SL2CUnitaryFamily) {m : ℕ} {d : ℤ} {c : ℂ}
    (hc : (m, d) ∉ sl2cModelIndices F → c = 0) :
    c • gnKp F (sl2cBasisOrZero F (m, d)) =
      (c * ((gnA F m * su2JpAmp m d : ℝ) : ℂ)) • sl2cBasisOrZero F (m, d + 2) +
      (c * ((gnC F (m + 2) * (Real.sqrt (((m : ℝ) + (d : ℝ) + 2) * ((m : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ)) •
        sl2cBasisOrZero F (m + 2, d + 2) -
      (c * ((gnC F m * (Real.sqrt (((m : ℝ) - (d : ℝ)) * ((m : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ)) •
        sl2cBasisOrZero F (m - 2, d + 2) := by
  by_cases hm : (m, d) ∈ sl2cModelIndices F
  · rw [show sl2cBasisOrZero F (m, d) = sl2cBasis F (m, d) hm from dif_pos hm, gnKp_basis F hm,
      smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  · rw [hc hm]; simp

private lemma gn_comm_K3_Kp_basis (F : SL2CUnitaryFamily) {n : ℕ} {d : ℤ}
    (h : (n, d) ∈ sl2cModelIndices F) :
    gnK3 F (gnKp F (sl2cBasis F (n, d) h)) - gnKp F (gnK3 F (sl2cBasis F (n, d) h)) =
      -gnJp F (sl2cBasis F (n, d) h) := by
  have hb := sl2cModelIndices_bounds h
  have h1 : 0 ≤ (n : ℝ) - (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d by omega)
  have h2 : 0 ≤ (n : ℝ) + (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) + d by omega)
  have hJp0 : gnJp F (sl2cBasis F (n, d) h) = ((su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2) :=
    sl2cLiftLinear_basis _ _ h
  have hK30 : gnK3 F (sl2cBasis F (n, d) h) =
      (((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) • sl2cBasisOrZero F (n, d)) -
      (((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) • sl2cBasisOrZero F (n + 2, d)) -
      (((gnC F n * gnDiagRad n d : ℝ) : ℂ) • sl2cBasisOrZero F (n - 2, d)) := sl2cLiftLinear_basis _ _ h
  have hc_top : (n, d + 2) ∉ sl2cModelIndices F → ((gnA F n * su2JpAmp n d : ℝ) : ℂ) = 0 := fun hnot => by
    have hdeq : d = (n : ℤ) := by by_contra hlt; exact hnot (sl2cModelIndices_add_two_d h (by omega))
    simp [su2JpAmp, hdeq]
  have hc_up_p : (n + 2, d + 2) ∉ sl2cModelIndices F →
      ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) = 0 := fun hnot => by
    have hnt : ¬F.hasKType (n + 2) := fun hn2 => hnot (by
      rcases h with ⟨_, r, hr, hdeq⟩; dsimp only at hr hdeq; exact ⟨hn2, r, by omega, by omega⟩)
    have htriv : F = .trivial := by
      cases F with
      | trivial => rfl
      | principal n₀ _ _ => exfalso; rcases h.1 with ⟨k, hk⟩; exact hnt ⟨k + 1, by omega⟩
      | complementary _ _ _ => exfalso; rcases h.1 with ⟨k, hk⟩; exact hnt ⟨k + 1, by omega⟩
    have hC0 : gnC F (n + 2) = 0 := by unfold gnC; rw [if_pos (Or.inr htriv)]
    rw [hC0]; simp
  have hc_dn_p : (n - 2, d + 2) ∉ sl2cModelIndices F →
      ((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) = 0 := fun hnot => by
    by_cases h2n : 2 ≤ n
    · by_cases hgt : F.minSpinTwo < n
      · have hn2 : F.hasKType (n - 2) := by
          cases F with
          | trivial => have h1' := h.1; simp [SL2CUnitaryFamily.hasKType] at h1'; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
          | principal n₀ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
          | complementary _ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
        rcases h.2 with ⟨r, hr, hdeq⟩; dsimp only at hr hdeq
        have hr2 : r = 0 ∨ r = 1 := by by_contra hge; exact hnot ⟨hn2, r - 2, by omega, by omega⟩
        rcases hr2 with rfl | rfl <;> rw [hdeq] <;> norm_num
      · have hC0 : gnC F n = 0 := by unfold gnC; rw [if_pos (Or.inl (not_lt.mp hgt))]
        rw [hC0]; simp
    · rw [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]; simp
  have hc_up_3 : (n + 2, d) ∉ sl2cModelIndices F → ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) = 0 := fun hnot => by
    have hnt : ¬F.hasKType (n + 2) := fun hn2 => hnot (sl2cModelIndices_add_two_n h hn2)
    have htriv : F = .trivial := by
      cases F with
      | trivial => rfl
      | principal n₀ _ _ => exfalso; rcases h.1 with ⟨k, hk⟩; exact hnt ⟨k + 1, by omega⟩
      | complementary _ _ _ => exfalso; rcases h.1 with ⟨k, hk⟩; exact hnt ⟨k + 1, by omega⟩
    have hC0 : gnC F (n + 2) = 0 := by unfold gnC; rw [if_pos (Or.inr htriv)]
    rw [hC0]; simp
  have hc_dn_3 : (n - 2, d) ∉ sl2cModelIndices F → ((gnC F n * gnDiagRad n d : ℝ) : ℂ) = 0 := fun hnot => by
    by_cases h2n : 2 ≤ n
    · by_cases hgt : F.minSpinTwo < n
      · have hn2 : F.hasKType (n - 2) := by
          cases F with
          | trivial => have h1' := h.1; simp [SL2CUnitaryFamily.hasKType] at h1'; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
          | principal n₀ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
          | complementary _ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
        have hbd : d = -(n : ℤ) ∨ d = (n : ℤ) := by
          by_contra hmid; push Not at hmid
          rcases h.2 with ⟨r, hr, hdeq⟩; dsimp only at hr hdeq
          exact hnot ⟨hn2, r - 1, by omega, by omega⟩
        rcases hbd with rfl | rfl <;> simp [gnDiagRad]
      · have hC0 : gnC F n = 0 := by unfold gnC; rw [if_pos (Or.inl (not_lt.mp hgt))]
        rw [hC0]; simp
    · rw [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]; simp
  rw [gnKp_basis F h, hK30, hJp0, map_sub, map_add, map_sub, map_sub,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    gnK3_smul_basisOrZero F hc_top, gnK3_smul_basisOrZero F hc_up_p, gnK3_smul_basisOrZero F hc_dn_p,
    gnKp_smul_basisOrZero F (fun hn => absurd h hn), gnKp_smul_basisOrZero F hc_up_3, gnKp_smul_basisOrZero F hc_dn_3]
  have hadd4 : n + 2 + 2 = n + 4 := by omega
  have hsub_add : n + 2 - 2 = n := by omega
  rw [hadd4, hsub_add]
  have h_n4 : (-(((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
      ((gnC F (n + 4) * gnDiagRad (n + 4) (d + 2) : ℝ) : ℂ)) +
      ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) *
      ((gnC F (n + 4) * (Real.sqrt ((((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ)) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_zero]; congr 1; unfold gnDiagRad
    have hnn1 : 0 ≤ ((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4) := by positivity
    have hnn2 : 0 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2 := by push_cast; nlinarith
    calc -(gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) *
          (gnC F (n + 4) * (Real.sqrt (((n + 4 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2))) +
          gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
          (gnC F (n + 4) * (Real.sqrt ((((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2))
        = gnC F (n + 2) * gnC F (n + 4) / 4 *
          (Real.sqrt ((((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) *
              ((((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 4))) -
            Real.sqrt ((((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
              (((n + 4 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2))) := by
            rw [Real.sqrt_mul hnn2, Real.sqrt_mul hnn1]; ring
      _ = 0 := by
          rw [show ((((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) *
              ((((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 4))) =
            (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
              (((n + 4 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) by push_cast; ring, sub_self, mul_zero]
  have h_nm4 : ((((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
      ((gnC F (n - 2) * gnDiagRad (n - 2) (d + 2) : ℝ) : ℂ)) -
      (((gnC F n * gnDiagRad n d : ℝ) : ℂ) *
      ((gnC F (n - 2) * (Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ))) •
      sl2cBasisOrZero F (n - 2 - 2, d + 2) = 0 := by
    by_cases hm : (n - 2 - 2, d + 2) ∈ sl2cModelIndices F
    · by_cases h4n : 4 ≤ n
      · rw [← zero_smul ℂ (sl2cBasisOrZero F (n - 2 - 2, d + 2))]; congr 1
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_zero]; congr 1
        unfold gnDiagRad
        have hnd4 : (4 : ℤ) ≤ (n : ℤ) - d := by have := sl2cModelIndices_bounds hm; omega
        have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        have hnn1 : 0 ≤ ((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2) :=
          mul_nonneg h1 (by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d - 2 by omega))
        have hnn2 : 0 ≤ (n : ℝ) ^ 2 - (d : ℝ) ^ 2 := by nlinarith
        calc gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) *
              (gnC F (n - 2) * (Real.sqrt (((n - 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2)) -
              gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
              (gnC F (n - 2) * (Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) - (d : ℝ) - 2)) / 2))
            = gnC F n * gnC F (n - 2) / 4 *
              (Real.sqrt ((((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) *
                  (((n - 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) -
                Real.sqrt (((n : ℝ) ^ 2 - (d : ℝ) ^ 2) *
                  ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) - (d : ℝ) - 2)))) := by
                rw [Real.sqrt_mul hnn1, Real.sqrt_mul hnn2]; ring
          _ = 0 := by
              rw [show ((((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) *
                  (((n - 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) =
                ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) *
                  ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) - (d : ℝ) - 2)) by rw [hcast]; push_cast; ring,
                sub_self, mul_zero]
      · by_cases h2n : 2 ≤ n
        · have hn2 : F.hasKType (n - 2) ∨ gnC F n = 0 := by
            by_cases hgt : F.minSpinTwo < n
            · left; cases F with
              | trivial => have h1' := h.1; simp [SL2CUnitaryFamily.hasKType] at h1'; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
              | principal n₀ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
              | complementary _ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
            · right; unfold gnC; rw [if_pos (Or.inl (not_lt.mp hgt))]
          rcases hn2 with hn2 | hC0
          · rw [gnC_eq_zero_of_lt_two F hn2 (by omega)]; simp
          · rw [hC0]; simp
        · rw [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]; simp
    · simp [sl2cBasisOrZero, hm]
  have h_n2 : (-(((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ)) +
      ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
        ((gnA F (n + 2) * (((d + 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ) -
      ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) +
      ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) * ((gnA F (n + 2) * su2JpAmp (n + 2) d : ℝ) : ℂ)) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]
    congr 1; unfold su2JpAmp gnDiagRad
    have hs1 : Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
        Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
        ((n : ℝ) - (d : ℝ)) * Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) := by
      rw [← Real.sqrt_mul (mul_nonneg h1 (by linarith))]
      rw [show ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
        ((n : ℝ) - (d : ℝ)) ^ 2 * (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) by push_cast; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1]
    have hs2 : Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) *
        Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2)) =
        ((n : ℝ) - (d : ℝ) + 2) * Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) := by
      rw [← Real.sqrt_mul (by push_cast; nlinarith)]
      rw [show (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) * ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2)) =
        ((n : ℝ) - (d : ℝ) + 2) ^ 2 * (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) by push_cast; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hA_id := gnA_step_zero_or_pos F h.1
    calc -(gnA F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2) *
          (gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2))) +
          gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) *
            (gnA F (n + 2) * (((d + 2 : ℤ) : ℝ) / 2)) -
          gnA F n * ((d : ℝ) / 2) *
            (gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2)) +
          gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
            (gnA F (n + 2) * (Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2)) / 2))
        = gnC F (n + 2) / 4 * (-gnA F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
            Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) +
            gnA F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) *
              Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2))) +
            (gnA F (n + 2) * (((d + 2 : ℤ) : ℝ)) - gnA F n * (d : ℝ)) *
              Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4))) := by ring
      _ = gnC F (n + 2) / 4 * Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
            (((n : ℝ) + 4) * gnA F (n + 2) - (n : ℝ) * gnA F n) := by rw [hs1, hs2]; push_cast; ring
      _ = 0 := by rw [hA_id, sub_self, mul_zero]
  have h_nm2 : (-(((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ)) -
      ((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
        ((gnA F (n - 2) * (((d + 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ) +
      ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) +
      ((gnC F n * gnDiagRad n d : ℝ) : ℂ) * ((gnA F (n - 2) * su2JpAmp (n - 2) d : ℝ) : ℂ)) •
      sl2cBasisOrZero F (n - 2, d + 2) = 0 := by
    by_cases hm : (n - 2, d + 2) ∈ sl2cModelIndices F
    · by_cases h2n : 2 ≤ n
      · rw [← zero_smul ℂ (sl2cBasisOrZero F (n - 2, d + 2))]; congr 1
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
          ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]
        congr 1; unfold su2JpAmp gnDiagRad
        have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub h2n]; norm_num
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
        have hA_id := gnC_mul_gnA_step_dn F h.1
        calc -(gnA F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2) *
              (gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2))) -
              gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) *
                (gnA F (n - 2) * (((d + 2 : ℤ) : ℝ) / 2)) +
              gnA F n * ((d : ℝ) / 2) *
                (gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2)) +
              gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
                (gnA F (n - 2) * (Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2)) / 2))
            = gnC F n / 4 * (-gnA F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) *
                Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2)) +
                gnA F (n - 2) * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) *
                  Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2))) +
                (gnA F n * (d : ℝ) - gnA F (n - 2) * (((d + 2 : ℤ) : ℝ))) *
                  Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2))) := by ring
          _ = Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 4 *
                (gnC F n * (((n : ℝ) - 2) * gnA F (n - 2) - ((n : ℝ) + 2) * gnA F n)) := by rw [hs1, hs2]; push_cast; ring
          _ = 0 := by rw [hA_id, mul_zero]
      · rw [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]; simp
    · simp [sl2cBasisOrZero, hm]
  have h_n0 : ((((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((gnA F n * (((d + 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) -
      (((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
        ((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ)) +
      (((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
        ((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ)) -
      (((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) * ((gnA F n * su2JpAmp n d : ℝ) : ℂ)) -
      (((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) *
        ((gnC F (n + 2) * (Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ)) +
      (((gnC F n * gnDiagRad n d : ℝ) : ℂ) *
        ((gnC F n * (Real.sqrt ((((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ))) •
      sl2cBasisOrZero F (n, d + 2) = -(((su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2)) := by
    by_cases hm : (n, d + 2) ∈ sl2cModelIndices F
    · rw [← neg_smul]; congr 1
      have hnd2 : (2 : ℤ) ≤ (n : ℤ) - d := by have := sl2cModelIndices_bounds hm; omega
      have h1n : 1 ≤ n := by omega
      have hnn_nd2 : 0 ≤ (n : ℝ) - (d : ℝ) - 2 := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - d - 2 by omega)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg]
      congr 1; unfold su2JpAmp gnDiagRad
      have hsU1 : Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
          Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
          ((n : ℝ) + (d : ℝ) + 4) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [show ((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4) * (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
          ((n : ℝ) + (d : ℝ) + 4) ^ 2 * (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) by push_cast; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hsU2 : Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) *
          Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) - (d : ℝ) - 2)) =
          ((n : ℝ) - (d : ℝ) + 2) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) := by
        rw [← Real.sqrt_mul (by push_cast; nlinarith)]
        rw [show (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) * ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) - (d : ℝ) - 2)) =
          ((n : ℝ) - (d : ℝ) + 2) ^ 2 * (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) by push_cast; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hsD1 : Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) *
          Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
          ((n : ℝ) - (d : ℝ) - 2) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) := by
        rw [← Real.sqrt_mul (mul_nonneg h1 hnn_nd2)]
        rw [show ((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2) * ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) =
          ((n : ℝ) - (d : ℝ) - 2) ^ 2 * (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) by push_cast; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn_nd2]
      have hD2_term : gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
          (gnC F n * (Real.sqrt ((((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2)) =
          gnC F n ^ 2 * ((n : ℝ) + (d : ℝ)) / 4 * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) := by
        by_cases h2n : 2 ≤ n
        · have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub h2n]; norm_num
          have hsD2 : Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) *
              Real.sqrt ((((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 4)) =
              ((n : ℝ) + (d : ℝ)) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) := by
            rw [← Real.sqrt_mul (by nlinarith), hcast]
            rw [show ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) * (((n : ℝ) - 2 + (d : ℝ) + 2) * ((n : ℝ) - 2 + (d : ℝ) + 4)) =
              ((n : ℝ) + (d : ℝ)) ^ 2 * (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) by ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
          calc _ = gnC F n ^ 2 / 4 * (Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) *
                Real.sqrt ((((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 4))) := by ring
            _ = _ := by rw [hsD2]; ring
        · simp [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]
      have hquad := gnC_gnA_quad_id F h.1 h1n
      rw [hD2_term]
      calc gnA F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2) *
            (gnA F n * (((d + 2 : ℤ) : ℝ) / 2)) -
            gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) *
              (gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2)) +
            gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) *
              (gnC F n * (Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) / 2)) -
            gnA F n * ((d : ℝ) / 2) *
              (gnA F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2)) -
            gnC F (n + 2) * (Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2) *
              (gnC F (n + 2) * (Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) - (d : ℝ) - 2)) / 2)) +
            gnC F n ^ 2 * ((n : ℝ) + (d : ℝ)) / 4 * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2))
          = gnA F n ^ 2 / 4 * (((d + 2 : ℤ) : ℝ) - (d : ℝ)) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) -
            gnC F (n + 2) ^ 2 / 4 * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) *
              Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) +
              Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) *
              Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) - (d : ℝ) - 2))) +
            gnC F n ^ 2 / 4 * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) *
              Real.sqrt ((n : ℝ) ^ 2 - ((d + 2 : ℤ) : ℝ) ^ 2) +
              ((n : ℝ) + (d : ℝ)) * Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2))) := by ring
        _ = (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2) *
              (((n : ℝ) - 1) * gnC F n ^ 2 - ((n : ℝ) + 3) * gnC F (n + 2) ^ 2 + gnA F n ^ 2) := by
              rw [hsU1, hsU2, hsD1]; push_cast; ring
        _ = -(Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2) := by rw [hquad]; ring
    · simp [sl2cBasisOrZero, hm]
  calc _ = (-(((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
          ((gnC F (n + 4) * gnDiagRad (n + 4) (d + 2) : ℝ) : ℂ)) +
          ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) *
          ((gnC F (n + 4) * (Real.sqrt ((((n + 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ)) •
          sl2cBasisOrZero F (n + 4, d + 2) +
        ((((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
          ((gnC F (n - 2) * gnDiagRad (n - 2) (d + 2) : ℝ) : ℂ)) -
          (((gnC F n * gnDiagRad n d : ℝ) : ℂ) *
          ((gnC F (n - 2) * (Real.sqrt ((((n - 2 : ℕ) : ℝ) - (d : ℝ)) * (((n - 2 : ℕ) : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ))) •
          sl2cBasisOrZero F (n - 2 - 2, d + 2) +
        (-(((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ)) +
          ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
            ((gnA F (n + 2) * (((d + 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ) -
          ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) *
            ((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) +
          ((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) * ((gnA F (n + 2) * su2JpAmp (n + 2) d : ℝ) : ℂ)) •
          sl2cBasisOrZero F (n + 2, d + 2) +
        (-(((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ)) -
          ((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
            ((gnA F (n - 2) * (((d + 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ) +
          ((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) *
            ((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) +
          ((gnC F n * gnDiagRad n d : ℝ) : ℂ) * ((gnA F (n - 2) * su2JpAmp (n - 2) d : ℝ) : ℂ)) •
          sl2cBasisOrZero F (n - 2, d + 2) +
        ((((gnA F n * su2JpAmp n d : ℝ) : ℂ) * ((gnA F n * (((d + 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) -
          (((gnC F (n + 2) * (Real.sqrt (((n : ℝ) + (d : ℝ) + 2) * ((n : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ) *
            ((gnC F (n + 2) * gnDiagRad (n + 2) (d + 2) : ℝ) : ℂ)) -
          (((gnA F n * ((d : ℝ) / 2) : ℝ) : ℂ) * ((gnA F n * su2JpAmp n d : ℝ) : ℂ)) -
          (((gnC F (n + 2) * gnDiagRad (n + 2) d : ℝ) : ℂ) *
            ((gnC F (n + 2) * (Real.sqrt ((((n + 2 : ℕ) : ℝ) - (d : ℝ)) * (((n + 2 : ℕ) : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ))) •
          sl2cBasisOrZero F (n, d + 2) +
        ((((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
          ((gnC F (n - 2 + 2) * gnDiagRad (n - 2 + 2) (d + 2) : ℝ) : ℂ)) +
          (((gnC F n * gnDiagRad n d : ℝ) : ℂ) *
          ((gnC F (n - 2 + 2) * (Real.sqrt ((((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ))) •
          sl2cBasisOrZero F (n - 2 + 2, d + 2) := by module
    _ = -(((su2JpAmp n d : ℝ) : ℂ) • sl2cBasisOrZero F (n, d + 2)) := by
        have hfix : ((((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
            ((gnC F (n - 2 + 2) * gnDiagRad (n - 2 + 2) (d + 2) : ℝ) : ℂ)) +
            (((gnC F n * gnDiagRad n d : ℝ) : ℂ) *
            ((gnC F (n - 2 + 2) * (Real.sqrt ((((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ))) •
            sl2cBasisOrZero F (n - 2 + 2, d + 2) =
            ((((gnC F n * (Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) - (d : ℝ) - 2)) / 2) : ℝ) : ℂ) *
            ((gnC F n * gnDiagRad n (d + 2) : ℝ) : ℂ)) +
            (((gnC F n * gnDiagRad n d : ℝ) : ℂ) *
            ((gnC F n * (Real.sqrt ((((n - 2 : ℕ) : ℝ) + (d : ℝ) + 2) * (((n - 2 : ℕ) : ℝ) + (d : ℝ) + 4)) / 2) : ℝ) : ℂ))) •
            sl2cBasisOrZero F (n, d + 2) := by
          by_cases h2n : 2 ≤ n
          · rw [Nat.sub_add_cancel h2n]
          · simp [gnC_eq_zero_of_lt_two F h.1 (not_le.mp h2n)]
        rw [h_n4, zero_smul, h_nm4, h_n2, zero_smul, h_nm2, hfix, zero_add, zero_add, zero_add, zero_add, ← add_smul]
        convert h_n0 using 2; ring

lemma gn_comm_K3_Kp (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnK3 F (gnKp F v) - gnKp F (gnK3 F v) = -gnJp F v :=
  LinearMap.congr_fun (sl2cModel_linear_eq F
    (L₁ := (gnK3 F).comp (gnKp F) - (gnKp F).comp (gnK3 F)) (L₂ := -gnJp F)
    fun ⟨_, _⟩ h => gn_comm_K3_Kp_basis F h) v

lemma gn_comm_K3_Km (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnK3 F (gnKm F v) - gnKm F (gnK3 F v) = gnJm F v := by
  have h := eq_of_adj_comm (gnK3_herm F) (gnKp_adj F) (E₁ := -gnJp F) (E₂ := -gnJm F)
    (fun u w => by simp [inner_neg_left, inner_neg_right, gnJp_adj F]) (gn_comm_K3_Kp F) v
  have h1 : gnKm F (gnK3 F v) - gnK3 F (gnKm F v) = -gnJm F v := h
  calc gnK3 F (gnKm F v) - gnKm F (gnK3 F v) = -(gnKm F (gnK3 F v) - gnK3 F (gnKm F v)) := by abel
    _ = -(-gnJm F v) := by rw [h1]
    _ = gnJm F v := neg_neg _

lemma gn_comm_Kp_Km (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    gnKp F (gnKm F v) - gnKm F (gnKp F v) = (-2 : ℂ) • gnJ3 F v := by
  have hKm (w : SL2CModelCarrier F) : gnKm F w = gnJm F (gnK3 F w) - gnK3 F (gnJm F w) := rfl
  have h1 := gn_comm_Jm_Kp F (gnK3 F v)
  have h2 := congr_arg (gnK3 F) (gn_comm_Jm_Kp F v)
  have h3 := congr_arg (gnJm F) (gn_comm_K3_Kp F v)
  have h4 := gn_comm_K3_Kp F (gnJm F v)
  have h5 := gn_comm_Jp_Jm F v
  simp only [map_sub, map_smul, map_neg] at h2 h3
  rw [hKm v, hKm (gnKp F v), map_sub]
  have hsum : (gnKp F (gnJm F (gnK3 F v)) - gnKp F (gnK3 F (gnJm F v))) -
      (gnJm F (gnK3 F (gnKp F v)) - gnK3 F (gnJm F (gnKp F v))) =
      -(gnJm F (gnKp F (gnK3 F v)) - gnKp F (gnJm F (gnK3 F v))) +
      (gnK3 F (gnJm F (gnKp F v)) - gnK3 F (gnKp F (gnJm F v))) -
      (gnJm F (gnK3 F (gnKp F v)) - gnJm F (gnKp F (gnK3 F v))) +
      (gnK3 F (gnKp F (gnJm F v)) - gnKp F (gnK3 F (gnJm F v))) := by abel
  rw [hsum, h1, h2, h3, h4]
  calc -((-2 : ℂ) • gnK3 F (gnK3 F v)) + (-2 : ℂ) • gnK3 F (gnK3 F v) - -gnJm F (gnJp F v) + -gnJp F (gnJm F v)
      = -(gnJp F (gnJm F v) - gnJm F (gnJp F v)) := by abel
    _ = -((2 : ℂ) • gnJ3 F v) := by rw [h5]
    _ = (-2 : ℂ) • gnJ3 F v := by module

end
end SymmetryPhysics.Spacetime.Wigner
