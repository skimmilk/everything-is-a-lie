/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Parameters.SMEFTFlavorTensors
import EverythingIsALie.Parameters.SMEFTFourFermionTensors
import EverythingIsALie.Parameters.SMEFTBNVTensors

/-!
# Dimension-6 SMEFT Warsaw-Basis Parameter Count and Output-Side `paramsOn` Bridge

Formalizes the exact dimension-6 SMEFT Warsaw-basis real parameter count
(Grzadkowski–Iskrzyński–Misiak–Rosiek 2010; Alonso–Jenkins–Manohar–Trott 2013) as a
function of the number of fermion generations `N_f : ℕ`, with every operator's count
proved equal to `Module.finrank ℝ` of its concrete flavor-symmetry Wilson-coefficient
vector space:

1. Exact flavor-symmetry dimension bridge (`flavorSymmetry_finrank_bridge`) tying all 10
   symmetry classes to the `Module.finrank ℝ` theorems proved in `SMEFTFlavorTensors`,
   `SMEFTFourFermionTensors`, and `SMEFTBNVTensors`.
2. Complete enumeration of all **59** baryon-number-conserving Warsaw operator structures
   across Classes 1–8 (`X³`, `H⁶`, `H⁴D²`, `X²H²`, `ψ²H³`, `ψ²XH`, `ψ²H²D`, `ψ⁴`) and all
   **4** baryon-number-violating (`ΔB = 1`) operator structures (`Q_duq, Q_qqu, Q_qqq, Q_duu`).
3. Closed-form polynomials in `N_f` and exact evaluations for `N_f = 0, 1, 2, 3`:
   - B-conserving: `76 = 53 + 23` at `N_f = 1`, `2499 = 1350 + 1149` at `N_f = 3`.
   - B-violating (`ΔB = 1`): `8 = 4 + 4` at `N_f = 1`, `546 = 273 + 273` at `N_f = 3`.
   - Combined dim-6 SMEFT: `84` at `N_f = 1`, `3045` at `N_f = 3`.
4. Output-side `paramsOn` bridge (`smeft_linearized_observable_paramsOn`,
   `smeft_eom_redundancy_invariance`) and the concrete 9-parameter CP-even bosonic Warsaw
   + 2 IBP/EOM-redundant (`Q_{H∂}, Q_{DH}`) collapse theorem on `Obs 10`
   (`bosonicSMEFT_paramsOn_collapse`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Parameters
noncomputable section

/-! ## 1. Flavor-Symmetry Types, Divisibility Helpers, and `Module.finrank ℝ` Bridge -/

/-- The ten algebraic flavor-index symmetry types appearing in dimension-6 SMEFT
(Warsaw basis, baryon-number-conserving and `ΔB = 1`). -/
inductive FlavorSymmetry
  | realScalar | imagScalar | complexMat2 | hermMat2 | complexTen4
  | hermTen4 | hermSwapTen4 | hermFierzTen4 | complexSym12Ten4 | complexQqqTen4
  deriving DecidableEq, Repr

/-- Exact CP-even real parameter count of a single operator with symmetry `s` for `N_f` generations. -/
def flavorCPEvenCount (s : FlavorSymmetry) (N_f : ℕ) : ℕ :=
  match s with
  | .realScalar => 1 | .imagScalar => 0 | .complexMat2 => N_f ^ 2
  | .hermMat2 => N_f * (N_f + 1) / 2 | .complexTen4 => N_f ^ 4
  | .hermTen4 => N_f ^ 2 * (N_f ^ 2 + 1) / 2 | .hermSwapTen4 => N_f ^ 2 * (N_f ^ 2 + 3) / 4
  | .hermFierzTen4 => let K := N_f * (N_f + 1) / 2; K * (K + 1) / 2
  | .complexSym12Ten4 => N_f ^ 3 * (N_f + 1) / 2
  | .complexQqqTen4 => N_f ^ 2 * (2 * N_f ^ 2 + 1) / 3

/-- Exact CP-odd real parameter count of a single operator with symmetry `s` for `N_f` generations. -/
def flavorCPOddCount (s : FlavorSymmetry) (N_f : ℕ) : ℕ :=
  match s with
  | .realScalar => 0 | .imagScalar => 1 | .complexMat2 => N_f ^ 2
  | .hermMat2 => N_f * (N_f - 1) / 2 | .complexTen4 => N_f ^ 4
  | .hermTen4 => N_f ^ 2 * (N_f ^ 2 - 1) / 2 | .hermSwapTen4 => N_f ^ 2 * (N_f ^ 2 - 1) / 4
  | .hermFierzTen4 => let K := N_f * (N_f + 1) / 2; K * (K - 1) / 2
  | .complexSym12Ten4 => N_f ^ 3 * (N_f + 1) / 2
  | .complexQqqTen4 => N_f ^ 2 * (2 * N_f ^ 2 + 1) / 3

/-- Total real parameter count of a single operator with symmetry `s` for `N_f` generations. -/
def flavorTotalCount (s : FlavorSymmetry) (N_f : ℕ) : ℕ :=
  flavorCPEvenCount s N_f + flavorCPOddCount s N_f

private lemma mul_succ_div_two (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have := card_symPair_mul_two n; rwa [card_symPair] at this

private lemma mul_pred_div_two (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have h2 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by simp; ring⟩
  obtain ⟨q, hq⟩ := h2; rw [hq, Nat.mul_div_right _ (by decide)]

private lemma mul_pred_add_self (n : ℕ) : n * (n - 1) + n = n ^ 2 := by
  cases n with | zero => simp | succ k => simp; ring

private lemma herm_split_sum (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  have h1 := mul_succ_div_two n
  have h2 := mul_pred_div_two n
  have h3 := mul_pred_add_self n
  have h4 : n * (n + 1) = n ^ 2 + n := by ring
  omega

private lemma smeft_divisibility_identities (N_f : ℕ) :
    2 * (N_f * (N_f + 1) / 2) = N_f * (N_f + 1) ∧
    2 * (N_f * (N_f - 1) / 2) = N_f * (N_f - 1) ∧
    2 * (N_f ^ 2 * (N_f ^ 2 + 1) / 2) = N_f ^ 2 * (N_f ^ 2 + 1) ∧
    2 * (N_f ^ 2 * (N_f ^ 2 - 1) / 2) = N_f ^ 2 * (N_f ^ 2 - 1) ∧
    4 * (N_f ^ 2 * (N_f ^ 2 + 3) / 4) = N_f ^ 2 * (N_f ^ 2 + 3) ∧
    4 * (N_f ^ 2 * (N_f ^ 2 - 1) / 4) = N_f ^ 2 * (N_f ^ 2 - 1) ∧
    8 * ((N_f * (N_f + 1) / 2) * (N_f * (N_f + 1) / 2 + 1) / 2) =
      N_f ^ 4 + 2 * N_f ^ 3 + 3 * N_f ^ 2 + 2 * N_f ∧
    8 * ((N_f * (N_f + 1) / 2) * (N_f * (N_f + 1) / 2 - 1) / 2) + 2 * N_f + N_f ^ 2 =
      N_f ^ 4 + 2 * N_f ^ 3 ∧
    2 * (N_f ^ 3 * (N_f + 1) / 2) = N_f ^ 3 * (N_f + 1) ∧
    3 * (N_f ^ 2 * (2 * N_f ^ 2 + 1) / 3) = N_f ^ 2 * (2 * N_f ^ 2 + 1) := by
  have hK := mul_succ_div_two N_f; have hKm := mul_pred_div_two N_f
  have hM2p := mul_succ_div_two (N_f ^ 2); have hM2m := mul_pred_div_two (N_f ^ 2)
  have hM4p : 4 * (N_f ^ 2 * (N_f ^ 2 + 3) / 4) = N_f ^ 2 * (N_f ^ 2 + 3) := by
    have h4 : 4 ∣ N_f ^ 2 * (N_f ^ 2 + 3) := by
      rcases Nat.even_or_odd N_f with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m ^ 2 * (4 * m ^ 2 + 3), by ring⟩
      · exact ⟨(2 * m + 1) ^ 2 * (m ^ 2 + m + 1), by ring⟩
    obtain ⟨q, hq⟩ := h4; rw [hq, Nat.mul_div_right _ (by decide)]
  have hM4m : 4 * (N_f ^ 2 * (N_f ^ 2 - 1) / 4) = N_f ^ 2 * (N_f ^ 2 - 1) := by
    have h4 : 4 ∣ N_f ^ 2 * (N_f ^ 2 - 1) := by
      rcases Nat.even_or_odd N_f with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨m ^ 2 * (4 * m ^ 2 - 1), ?_⟩; rw [show (m + m) ^ 2 = 4 * m ^ 2 by ring]; ring
      · refine ⟨(2 * m + 1) ^ 2 * (m ^ 2 + m), ?_⟩
        have h1 : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
        have hsub : (2 * m + 1) ^ 2 - 1 = 4 * (m ^ 2 + m) := by omega
        rw [hsub]; ring
    obtain ⟨q, hq⟩ := h4; rw [hq, Nat.mul_div_right _ (by decide)]
  set K := N_f * (N_f + 1) / 2
  have hK2p := mul_succ_div_two K; have hK2m := mul_pred_div_two K; have hKsub := mul_pred_add_self K
  have hKsq : 4 * K ^ 2 = N_f ^ 4 + 2 * N_f ^ 3 + N_f ^ 2 := by
    have h1 : (2 * K) ^ 2 = (N_f * (N_f + 1)) ^ 2 := congrArg (· ^ 2) hK
    linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring,
      show (N_f * (N_f + 1)) ^ 2 = N_f ^ 4 + 2 * N_f ^ 3 + N_f ^ 2 by ring]
  have hKlin : 2 * K = N_f ^ 2 + N_f := by linarith [show N_f * (N_f + 1) = N_f ^ 2 + N_f by ring]
  have hFzEven : 8 * (K * (K + 1) / 2) = N_f ^ 4 + 2 * N_f ^ 3 + 3 * N_f ^ 2 + 2 * N_f := by
    linarith [show K * (K + 1) = K ^ 2 + K by ring]
  have hFzOdd : 8 * (K * (K - 1) / 2) + 2 * N_f + N_f ^ 2 = N_f ^ 4 + 2 * N_f ^ 3 := by linarith
  have hS12 : 2 * (N_f ^ 3 * (N_f + 1) / 2) = N_f ^ 3 * (N_f + 1) := by
    have h2 : 2 ∣ N_f ^ 3 * (N_f + 1) :=
      ⟨N_f ^ 2 * K, by rw [show 2 * (N_f ^ 2 * K) = N_f ^ 2 * (2 * K) by ring, hK]; ring⟩
    obtain ⟨q, hq⟩ := h2; rw [hq, Nat.mul_div_right _ (by decide)]
  have hQ3 : 3 * (N_f ^ 2 * (2 * N_f ^ 2 + 1) / 3) = N_f ^ 2 * (2 * N_f ^ 2 + 1) := by
    have h3 : 3 ∣ N_f ^ 2 * (2 * N_f ^ 2 + 1) := by
      have hmod := Nat.div_add_mod N_f 3; set r := N_f % 3; set q := N_f / 3
      have hr : r < 3 := Nat.mod_lt N_f (by decide)
      interval_cases r
      · exact ⟨3 * q ^ 2 * (2 * (3 * q) ^ 2 + 1), by rw [← hmod]; ring⟩
      · exact ⟨(3 * q + 1) ^ 2 * (6 * q ^ 2 + 4 * q + 1), by rw [← hmod]; ring⟩
      · exact ⟨(3 * q + 2) ^ 2 * (6 * q ^ 2 + 8 * q + 3), by rw [← hmod]; ring⟩
    obtain ⟨q, hq⟩ := h3; rw [hq, Nat.mul_div_right _ (by decide)]
  exact ⟨hK, hKm, hM2p, hM2m, hM4p, hM4m, hFzEven, hFzOdd, hS12, hQ3⟩

/-- Every flavor-symmetry count equals the exact real `Module.finrank ℝ` of its concrete
CP-even, CP-odd, and total Wilson-coefficient vector spaces. -/
theorem flavorSymmetry_finrank_bridge (N_f : ℕ) :
    (Module.finrank ℝ ℝ = flavorCPEvenCount .realScalar N_f ∧ Module.finrank ℝ (Fin 0 → ℝ) = flavorCPOddCount .realScalar N_f) ∧
    (Module.finrank ℝ (Fin 0 → ℝ) = flavorCPEvenCount .imagScalar N_f ∧ Module.finrank ℝ ℝ = flavorCPOddCount .imagScalar N_f) ∧
    (Module.finrank ℝ (ComplexMat2CPEven N_f) = flavorCPEvenCount .complexMat2 N_f ∧ Module.finrank ℝ (ComplexMat2CPOdd N_f) = flavorCPOddCount .complexMat2 N_f ∧ Module.finrank ℝ (ComplexMat2Space N_f) = flavorTotalCount .complexMat2 N_f) ∧
    (Module.finrank ℝ (HermMat2CPEven N_f) = flavorCPEvenCount .hermMat2 N_f ∧ Module.finrank ℝ (HermMat2CPOdd N_f) = flavorCPOddCount .hermMat2 N_f ∧ Module.finrank ℝ (HermMat2Space N_f) = flavorTotalCount .hermMat2 N_f) ∧
    (Module.finrank ℝ (ComplexTen4CPEven N_f) = flavorCPEvenCount .complexTen4 N_f ∧ Module.finrank ℝ (ComplexTen4CPOdd N_f) = flavorCPOddCount .complexTen4 N_f ∧ Module.finrank ℝ (ComplexTen4Space N_f) = flavorTotalCount .complexTen4 N_f) ∧
    (Module.finrank ℝ (HermTen4CPEven N_f) = flavorCPEvenCount .hermTen4 N_f ∧ Module.finrank ℝ (HermTen4CPOdd N_f) = flavorCPOddCount .hermTen4 N_f ∧ Module.finrank ℝ (HermTen4Space N_f) = flavorTotalCount .hermTen4 N_f) ∧
    (Module.finrank ℝ (HermSwapTen4CPEven N_f) = flavorCPEvenCount .hermSwapTen4 N_f ∧ Module.finrank ℝ (HermSwapTen4CPOdd N_f) = flavorCPOddCount .hermSwapTen4 N_f ∧ Module.finrank ℝ (HermSwapTen4Space N_f) = flavorTotalCount .hermSwapTen4 N_f) ∧
    (Module.finrank ℝ (HermFierzTen4CPEven N_f) = flavorCPEvenCount .hermFierzTen4 N_f ∧ Module.finrank ℝ (HermFierzTen4CPOdd N_f) = flavorCPOddCount .hermFierzTen4 N_f ∧ Module.finrank ℝ (HermFierzTen4Space N_f) = flavorTotalCount .hermFierzTen4 N_f) ∧
    (Module.finrank ℝ (RealSym12Ten4 N_f) = flavorCPEvenCount .complexSym12Ten4 N_f ∧ Module.finrank ℝ (ComplexSym12Ten4 N_f) = flavorTotalCount .complexSym12Ten4 N_f) ∧
    (Module.finrank ℝ (RealQqqTen4 N_f) = flavorCPEvenCount .complexQqqTen4 N_f ∧ Module.finrank ℝ (ComplexQqqTen4 N_f) = flavorTotalCount .complexQqqTen4 N_f) := by
  have hcm2 := finrank_complexMat2 N_f; have hhm2 := finrank_hermMat2 N_f
  have hct4 := finrank_complexTen4 N_f; have hht4 := finrank_hermTen4 N_f
  have hsw4 := finrank_hermSwapTen4 N_f; have hfz4 := finrank_hermFierzTen4 N_f
  have hs12 := finrank_complexSym12Ten4 N_f; have hqqq := finrank_complexQqqTen4 N_f
  have ⟨_, _, h3, _, h5, h6, _, _, h9, _⟩ := smeft_divisibility_identities N_f
  have hsw_tot : N_f ^ 2 * (N_f ^ 2 + 1) / 2 =
      N_f ^ 2 * (N_f ^ 2 + 3) / 4 + N_f ^ 2 * (N_f ^ 2 - 1) / 4 := by
    have hsub := mul_pred_add_self (N_f ^ 2)
    have h1 : N_f ^ 2 * (N_f ^ 2 + 3) = (N_f ^ 2) ^ 2 + 3 * N_f ^ 2 := by ring
    have h2 : N_f ^ 2 * (N_f ^ 2 + 1) = (N_f ^ 2) ^ 2 + N_f ^ 2 := by ring
    omega
  refine ⟨⟨by simp [flavorCPEvenCount], by simp [flavorCPOddCount]⟩,
    ⟨by simp [flavorCPEvenCount], by simp [flavorCPOddCount]⟩,
    ⟨hcm2.1, hcm2.2.1, by rw [hcm2.2.2]; simp [flavorTotalCount, flavorCPEvenCount, flavorCPOddCount]; ring⟩,
    ⟨hhm2.1, hhm2.2.1, by rw [hhm2.2.2]; exact (herm_split_sum N_f).symm⟩,
    ⟨hct4.1, hct4.2.1, by rw [hct4.2.2]; simp [flavorTotalCount, flavorCPEvenCount, flavorCPOddCount]; ring⟩,
    ⟨hht4.1, hht4.2.1, by
      rw [hht4.2.2]; simp only [flavorTotalCount, flavorCPEvenCount, flavorCPOddCount]
      have := (herm_split_sum (N_f ^ 2)).symm
      rwa [show (N_f ^ 2) ^ 2 = N_f ^ 4 by ring] at this⟩,
    ⟨hsw4.1, hsw4.2.1, by rw [hsw4.2.2]; exact hsw_tot⟩,
    ⟨hfz4.1, hfz4.2.1, by rw [hfz4.2.2]; exact (herm_split_sum (N_f * (N_f + 1) / 2)).symm⟩,
    ⟨hs12.1, by rw [hs12.2]; simp only [flavorTotalCount, flavorCPEvenCount, flavorCPOddCount]; omega⟩,
    ⟨hqqq.1, by rw [hqqq.2]; simp [flavorTotalCount, flavorCPEvenCount, flavorCPOddCount]; ring⟩⟩

/-! ## 2. Complete Warsaw-Basis Operator Catalog (59 B-Conserving + 4 `ΔB = 1`) -/

/-- The eight baryon-number-conserving operator classes of the Warsaw basis. -/
inductive WarsawClass
  | X3 | H6 | H4D2 | X2H2 | Psi2H3 | Psi2XH | Psi2H2D | Psi4
  deriving DecidableEq, Repr

/-- Complete enumeration of the **59** independent baryon-number-conserving dimension-6
Warsaw-basis operator types (Grzadkowski–Iskrzyński–Misiak–Rosiek 2010). -/
inductive WarsawBNCOp
  | Q_G | Q_Gtilde | Q_W | Q_Wtilde
  | Q_H
  | Q_Hbox | Q_HD
  | Q_HG | Q_HGtilde | Q_HW | Q_HWtilde | Q_HB | Q_HBtilde | Q_HWB | Q_HWBtilde
  | Q_eH | Q_uH | Q_dH
  | Q_eW | Q_eB | Q_uG | Q_uW | Q_uB | Q_dG | Q_dW | Q_dB
  | Q_Hl1 | Q_Hl3 | Q_He | Q_Hq1 | Q_Hq3 | Q_Hu | Q_Hd | Q_Hud
  | Q_ll | Q_qq1 | Q_qq3 | Q_lq1 | Q_lq3
  | Q_ee | Q_uu | Q_dd | Q_eu | Q_ed | Q_ud1 | Q_ud8
  | Q_le | Q_lu | Q_ld | Q_qe | Q_qu1 | Q_qu8 | Q_qd1 | Q_qd8
  | Q_ledq | Q_quqd1 | Q_quqd8 | Q_lequ1 | Q_lequ3
  deriving DecidableEq, Repr

/-- Explicit duplicate-free list of all 59 baryon-number-conserving Warsaw operators. -/
def allWarsawBNCOps : List WarsawBNCOp :=
  [.Q_G, .Q_Gtilde, .Q_W, .Q_Wtilde, .Q_H, .Q_Hbox, .Q_HD,
   .Q_HG, .Q_HGtilde, .Q_HW, .Q_HWtilde, .Q_HB, .Q_HBtilde, .Q_HWB, .Q_HWBtilde,
   .Q_eH, .Q_uH, .Q_dH,
   .Q_eW, .Q_eB, .Q_uG, .Q_uW, .Q_uB, .Q_dG, .Q_dW, .Q_dB,
   .Q_Hl1, .Q_Hl3, .Q_He, .Q_Hq1, .Q_Hq3, .Q_Hu, .Q_Hd, .Q_Hud,
   .Q_ll, .Q_qq1, .Q_qq3, .Q_lq1, .Q_lq3,
   .Q_ee, .Q_uu, .Q_dd, .Q_eu, .Q_ed, .Q_ud1, .Q_ud8,
   .Q_le, .Q_lu, .Q_ld, .Q_qe, .Q_qu1, .Q_qu8, .Q_qd1, .Q_qd8,
   .Q_ledq, .Q_quqd1, .Q_quqd8, .Q_lequ1, .Q_lequ3]

theorem allWarsawBNCOps_complete (op : WarsawBNCOp) : op ∈ allWarsawBNCOps := by cases op <;> decide
theorem allWarsawBNCOps_nodup : allWarsawBNCOps.Nodup := by decide
theorem allWarsawBNCOps_length : allWarsawBNCOps.length = 59 := by decide

/-- Warsaw class assignment for each of the 59 baryon-number-conserving operators. -/
def warsawBNCClass : WarsawBNCOp → WarsawClass
  | .Q_G | .Q_Gtilde | .Q_W | .Q_Wtilde => .X3
  | .Q_H => .H6
  | .Q_Hbox | .Q_HD => .H4D2
  | .Q_HG | .Q_HGtilde | .Q_HW | .Q_HWtilde | .Q_HB | .Q_HBtilde | .Q_HWB | .Q_HWBtilde => .X2H2
  | .Q_eH | .Q_uH | .Q_dH => .Psi2H3
  | .Q_eW | .Q_eB | .Q_uG | .Q_uW | .Q_uB | .Q_dG | .Q_dW | .Q_dB => .Psi2XH
  | .Q_Hl1 | .Q_Hl3 | .Q_He | .Q_Hq1 | .Q_Hq3 | .Q_Hu | .Q_Hd | .Q_Hud => .Psi2H2D
  | .Q_ll | .Q_qq1 | .Q_qq3 | .Q_lq1 | .Q_lq3
  | .Q_ee | .Q_uu | .Q_dd | .Q_eu | .Q_ed | .Q_ud1 | .Q_ud8
  | .Q_le | .Q_lu | .Q_ld | .Q_qe | .Q_qu1 | .Q_qu8 | .Q_qd1 | .Q_qd8
  | .Q_ledq | .Q_quqd1 | .Q_quqd8 | .Q_lequ1 | .Q_lequ3 => .Psi4

/-- Exact flavor-index symmetry type of each of the 59 baryon-number-conserving operators. -/
def warsawBNCSymmetry : WarsawBNCOp → FlavorSymmetry
  | .Q_G | .Q_W | .Q_H | .Q_Hbox | .Q_HD | .Q_HG | .Q_HW | .Q_HB | .Q_HWB => .realScalar
  | .Q_Gtilde | .Q_Wtilde | .Q_HGtilde | .Q_HWtilde | .Q_HBtilde | .Q_HWBtilde => .imagScalar
  | .Q_eH | .Q_uH | .Q_dH | .Q_eW | .Q_eB | .Q_uG | .Q_uW | .Q_uB
  | .Q_dG | .Q_dW | .Q_dB | .Q_Hud => .complexMat2
  | .Q_Hl1 | .Q_Hl3 | .Q_He | .Q_Hq1 | .Q_Hq3 | .Q_Hu | .Q_Hd => .hermMat2
  | .Q_ll | .Q_qq1 | .Q_qq3 | .Q_uu | .Q_dd => .hermSwapTen4
  | .Q_ee => .hermFierzTen4
  | .Q_lq1 | .Q_lq3 | .Q_eu | .Q_ed | .Q_ud1 | .Q_ud8
  | .Q_le | .Q_lu | .Q_ld | .Q_qe | .Q_qu1 | .Q_qu8 | .Q_qd1 | .Q_qd8 => .hermTen4
  | .Q_ledq | .Q_quqd1 | .Q_quqd8 | .Q_lequ1 | .Q_lequ3 => .complexTen4

/-- The **4** baryon-number-violating (`ΔB = 1`) dimension-6 Warsaw operators (+ h.c.). -/
inductive WarsawBNVOp
  | Q_duq | Q_qqu | Q_qqq | Q_duu
  deriving DecidableEq, Repr

def allWarsawBNVOps : List WarsawBNVOp := [.Q_duq, .Q_qqu, .Q_qqq, .Q_duu]

theorem allWarsawBNVOps_complete (op : WarsawBNVOp) : op ∈ allWarsawBNVOps := by cases op <;> decide

/-- Exact flavor-index symmetry type of each `ΔB = 1` operator. -/
def warsawBNVSymmetry : WarsawBNVOp → FlavorSymmetry
  | .Q_duq => .complexTen4
  | .Q_qqu => .complexSym12Ten4
  | .Q_qqq => .complexQqqTen4
  | .Q_duu => .complexTen4

/-! ## 3. Exact Per-Class and Grand-Total Polynomials in `N_f` -/

def warsawClassOpCount (c : WarsawClass) : ℕ :=
  (allWarsawBNCOps.filter fun op => warsawBNCClass op == c).length
def smeftClassCPEven (c : WarsawClass) (N_f : ℕ) : ℕ :=
  ((allWarsawBNCOps.filter fun op => warsawBNCClass op == c).map
    fun op => flavorCPEvenCount (warsawBNCSymmetry op) N_f).sum
def smeftClassCPOdd (c : WarsawClass) (N_f : ℕ) : ℕ :=
  ((allWarsawBNCOps.filter fun op => warsawBNCClass op == c).map
    fun op => flavorCPOddCount (warsawBNCSymmetry op) N_f).sum
def smeftDim6BNC_cpEven (N_f : ℕ) : ℕ :=
  (allWarsawBNCOps.map fun op => flavorCPEvenCount (warsawBNCSymmetry op) N_f).sum
def smeftDim6BNC_cpOdd (N_f : ℕ) : ℕ :=
  (allWarsawBNCOps.map fun op => flavorCPOddCount (warsawBNCSymmetry op) N_f).sum
def smeftDim6BNC_total (N_f : ℕ) : ℕ :=
  (allWarsawBNCOps.map fun op => flavorTotalCount (warsawBNCSymmetry op) N_f).sum
def smeftDim6BNV_cpEven (N_f : ℕ) : ℕ :=
  (allWarsawBNVOps.map fun op => flavorCPEvenCount (warsawBNVSymmetry op) N_f).sum
def smeftDim6BNV_cpOdd (N_f : ℕ) : ℕ :=
  (allWarsawBNVOps.map fun op => flavorCPOddCount (warsawBNVSymmetry op) N_f).sum
def smeftDim6BNV_total (N_f : ℕ) : ℕ :=
  (allWarsawBNVOps.map fun op => flavorTotalCount (warsawBNVSymmetry op) N_f).sum

/-- Exact operator-type breakdown across all 8 Warsaw classes: `4+1+2+8+3+8+8+25 = 59`. -/
theorem warsaw_class_op_counts :
    warsawClassOpCount .X3 = 4 ∧ warsawClassOpCount .H6 = 1 ∧
      warsawClassOpCount .H4D2 = 2 ∧ warsawClassOpCount .X2H2 = 8 ∧
      warsawClassOpCount .Psi2H3 = 3 ∧ warsawClassOpCount .Psi2XH = 8 ∧
      warsawClassOpCount .Psi2H2D = 8 ∧ warsawClassOpCount .Psi4 = 25 ∧
      allWarsawBNCOps.length = 59 ∧ allWarsawBNVOps.length = 4 := by decide

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem smeftDim6BNC_total_eq_add (N_f : ℕ) :
    smeftDim6BNC_total N_f = smeftDim6BNC_cpEven N_f + smeftDim6BNC_cpOdd N_f :=
  list_sum_map_add allWarsawBNCOps _ _

theorem smeftDim6BNV_total_eq_add (N_f : ℕ) :
    smeftDim6BNV_total N_f = smeftDim6BNV_cpEven N_f + smeftDim6BNV_cpOdd N_f ∧
      smeftDim6BNV_cpOdd N_f = smeftDim6BNV_cpEven N_f := by
  refine ⟨list_sum_map_add allWarsawBNVOps _ _, ?_⟩
  simp only [smeftDim6BNV_cpOdd, smeftDim6BNV_cpEven, allWarsawBNVOps, warsawBNVSymmetry,
    flavorCPEvenCount, flavorCPOddCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

/-- **Exact Closed-Form Polynomials for Dimension-6 SMEFT (All `N_f : ℕ`):**
Derived directly by summing the proved tensor-basis dimensions across all 59 BNC and 4 BNV
Warsaw operators (Alonso–Jenkins–Manohar–Trott 2013). -/
theorem smeftDim6_closed_form_polynomials (N_f : ℕ) :
    8 * smeftDim6BNC_cpEven N_f = 107 * N_f ^ 4 + 2 * N_f ^ 3 + 213 * N_f ^ 2 + 30 * N_f + 72 ∧
    smeftDim6BNC_cpEven N_f = (107 * N_f ^ 4 + 2 * N_f ^ 3 + 213 * N_f ^ 2 + 30 * N_f + 72) / 8 ∧
    8 * smeftDim6BNC_cpOdd N_f + 30 * N_f = 107 * N_f ^ 4 + 2 * N_f ^ 3 + 57 * N_f ^ 2 + 48 ∧
    smeftDim6BNC_cpOdd N_f = (107 * N_f ^ 4 + 2 * N_f ^ 3 + 57 * N_f ^ 2 + 48 - 30 * N_f) / 8 ∧
    4 * smeftDim6BNC_total N_f = 107 * N_f ^ 4 + 2 * N_f ^ 3 + 135 * N_f ^ 2 + 60 ∧
    smeftDim6BNC_total N_f = (107 * N_f ^ 4 + 2 * N_f ^ 3 + 135 * N_f ^ 2 + 60) / 4 ∧
    6 * smeftDim6BNV_cpEven N_f = 19 * N_f ^ 4 + 3 * N_f ^ 3 + 2 * N_f ^ 2 ∧
    3 * smeftDim6BNV_total N_f = 19 * N_f ^ 4 + 3 * N_f ^ 3 + 2 * N_f ^ 2 := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := smeft_divisibility_identities N_f
  have hsN := mul_pred_add_self N_f; have hsM := mul_pred_add_self (N_f ^ 2)
  have hM4 : (N_f ^ 2) ^ 2 = N_f ^ 4 := by ring
  have hNp : N_f * (N_f + 1) = N_f ^ 2 + N_f := by ring
  have hMp : N_f ^ 2 * (N_f ^ 2 + 1) = N_f ^ 4 + N_f ^ 2 := by ring
  have hM3 : N_f ^ 2 * (N_f ^ 2 + 3) = N_f ^ 4 + 3 * N_f ^ 2 := by ring
  have hS12p : N_f ^ 3 * (N_f + 1) = N_f ^ 4 + N_f ^ 3 := by ring
  have hQ3p : N_f ^ 2 * (2 * N_f ^ 2 + 1) = 2 * N_f ^ 4 + N_f ^ 2 := by ring
  have hEvGrp : smeftDim6BNC_cpEven N_f =
      9 + 12 * N_f ^ 2 + 7 * (N_f * (N_f + 1) / 2) + 5 * N_f ^ 4 +
        14 * (N_f ^ 2 * (N_f ^ 2 + 1) / 2) + 5 * (N_f ^ 2 * (N_f ^ 2 + 3) / 4) +
        (N_f * (N_f + 1) / 2) * (N_f * (N_f + 1) / 2 + 1) / 2 := by
    simp only [smeftDim6BNC_cpEven, allWarsawBNCOps, warsawBNCSymmetry, flavorCPEvenCount,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hOdGrp : smeftDim6BNC_cpOdd N_f =
      6 + 12 * N_f ^ 2 + 7 * (N_f * (N_f - 1) / 2) + 5 * N_f ^ 4 +
        14 * (N_f ^ 2 * (N_f ^ 2 - 1) / 2) + 5 * (N_f ^ 2 * (N_f ^ 2 - 1) / 4) +
        (N_f * (N_f + 1) / 2) * (N_f * (N_f + 1) / 2 - 1) / 2 := by
    simp only [smeftDim6BNC_cpOdd, allWarsawBNCOps, warsawBNCSymmetry, flavorCPOddCount,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hEv : 8 * smeftDim6BNC_cpEven N_f =
      107 * N_f ^ 4 + 2 * N_f ^ 3 + 213 * N_f ^ 2 + 30 * N_f + 72 := by rw [hEvGrp]; linarith
  have hOd : 8 * smeftDim6BNC_cpOdd N_f + 30 * N_f =
      107 * N_f ^ 4 + 2 * N_f ^ 3 + 57 * N_f ^ 2 + 48 := by rw [hOdGrp]; linarith
  have hTot : 4 * smeftDim6BNC_total N_f =
      107 * N_f ^ 4 + 2 * N_f ^ 3 + 135 * N_f ^ 2 + 60 := by
    rw [smeftDim6BNC_total_eq_add]; linarith
  have hBnvE : 6 * smeftDim6BNV_cpEven N_f = 19 * N_f ^ 4 + 3 * N_f ^ 3 + 2 * N_f ^ 2 := by
    have hGrp : smeftDim6BNV_cpEven N_f =
        2 * N_f ^ 4 + N_f ^ 3 * (N_f + 1) / 2 + N_f ^ 2 * (2 * N_f ^ 2 + 1) / 3 := by
      simp only [smeftDim6BNV_cpEven, allWarsawBNVOps, warsawBNVSymmetry, flavorCPEvenCount,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [hGrp]; linarith
  have hBnvT : 3 * smeftDim6BNV_total N_f = 19 * N_f ^ 4 + 3 * N_f ^ 3 + 2 * N_f ^ 2 := by
    have ⟨ht, ho⟩ := smeftDim6BNV_total_eq_add N_f; linarith
  have hEvD : smeftDim6BNC_cpEven N_f =
      (107 * N_f ^ 4 + 2 * N_f ^ 3 + 213 * N_f ^ 2 + 30 * N_f + 72) / 8 := by
    rw [← hEv, Nat.mul_div_right _ (by decide)]
  have hOdD : smeftDim6BNC_cpOdd N_f =
      (107 * N_f ^ 4 + 2 * N_f ^ 3 + 57 * N_f ^ 2 + 48 - 30 * N_f) / 8 := by
    rw [← hOd, Nat.add_sub_cancel, Nat.mul_div_right _ (by decide)]
  have hTotD : smeftDim6BNC_total N_f =
      (107 * N_f ^ 4 + 2 * N_f ^ 3 + 135 * N_f ^ 2 + 60) / 4 := by
    rw [← hTot, Nat.mul_div_right _ (by decide)]
  exact ⟨hEv, hEvD, hOd, hOdD, hTot, hTotD, hBnvE, hBnvT⟩

/-- **Exact Sanity Checks for `N_f = 0, 1, 2, 3`** (B-conserving, `ΔB = 1`, and combined totals). -/
theorem smeftDim6_generation_table :
    (smeftDim6BNC_cpEven 0 = 9 ∧ smeftDim6BNC_cpOdd 0 = 6 ∧ smeftDim6BNC_total 0 = 15 ∧
      smeftDim6BNV_cpEven 0 = 0 ∧ smeftDim6BNV_cpOdd 0 = 0 ∧ smeftDim6BNV_total 0 = 0) ∧
    (smeftDim6BNC_cpEven 1 = 53 ∧ smeftDim6BNC_cpOdd 1 = 23 ∧ smeftDim6BNC_total 1 = 76 ∧
      smeftDim6BNV_cpEven 1 = 4 ∧ smeftDim6BNV_cpOdd 1 = 4 ∧ smeftDim6BNV_total 1 = 8 ∧
      smeftDim6BNC_total 1 + smeftDim6BNV_total 1 = 84) ∧
    (smeftDim6BNC_cpEven 2 = 339 ∧ smeftDim6BNC_cpOdd 2 = 243 ∧ smeftDim6BNC_total 2 = 582 ∧
      smeftDim6BNV_cpEven 2 = 56 ∧ smeftDim6BNV_cpOdd 2 = 56 ∧ smeftDim6BNV_total 2 = 112 ∧
      smeftDim6BNC_total 2 + smeftDim6BNV_total 2 = 694) ∧
    (smeftDim6BNC_cpEven 3 = 1350 ∧ smeftDim6BNC_cpOdd 3 = 1149 ∧ smeftDim6BNC_total 3 = 2499 ∧
      smeftDim6BNV_cpEven 3 = 273 ∧ smeftDim6BNV_cpOdd 3 = 273 ∧ smeftDim6BNV_total 3 = 546 ∧
      smeftDim6BNC_total 3 + smeftDim6BNV_total 3 = 3045) := by
  have p0 := smeftDim6_closed_form_polynomials 0; have b0 := smeftDim6BNV_total_eq_add 0
  have p1 := smeftDim6_closed_form_polynomials 1; have b1 := smeftDim6BNV_total_eq_add 1
  have p2 := smeftDim6_closed_form_polynomials 2; have b2 := smeftDim6BNV_total_eq_add 2
  have p3 := smeftDim6_closed_form_polynomials 3; have b3 := smeftDim6BNV_total_eq_add 3
  refine ⟨⟨by rw [p0.2.1]; norm_num, by rw [p0.2.2.2.1]; norm_num, by rw [p0.2.2.2.2.2.1]; norm_num,
      by linarith only [p0.2.2.2.2.2.2.1], by linarith only [p0.2.2.2.2.2.2.1, b0.2],
      by linarith only [p0.2.2.2.2.2.2.2]⟩,
    ⟨by rw [p1.2.1]; norm_num, by rw [p1.2.2.2.1]; norm_num, by rw [p1.2.2.2.2.2.1]; norm_num,
      by linarith only [p1.2.2.2.2.2.2.1], by linarith only [p1.2.2.2.2.2.2.1, b1.2],
      by linarith only [p1.2.2.2.2.2.2.2], by linarith only [p1.2.2.2.2.1, p1.2.2.2.2.2.2.2]⟩,
    ⟨by rw [p2.2.1]; norm_num, by rw [p2.2.2.2.1]; norm_num, by rw [p2.2.2.2.2.2.1]; norm_num,
      by linarith only [p2.2.2.2.2.2.2.1], by linarith only [p2.2.2.2.2.2.2.1, b2.2],
      by linarith only [p2.2.2.2.2.2.2.2], by linarith only [p2.2.2.2.2.1, p2.2.2.2.2.2.2.2]⟩,
    ⟨by rw [p3.2.1]; norm_num, by rw [p3.2.2.2.1]; norm_num, by rw [p3.2.2.2.2.2.1]; norm_num,
      by linarith only [p3.2.2.2.2.2.2.1], by linarith only [p3.2.2.2.2.2.2.1, b3.2],
      by linarith only [p3.2.2.2.2.2.2.2], by linarith only [p3.2.2.2.2.1, p3.2.2.2.2.2.2.2]⟩⟩

/-- **Exact Per-Class Subtotals at `N_f = 3`** (matching AJMT 2013 Tables 1–3). -/
theorem smeftDim6_per_class_subtotals :
    (smeftClassCPEven .X3 3 = 2 ∧ smeftClassCPOdd .X3 3 = 2) ∧
    (smeftClassCPEven .H6 3 = 1 ∧ smeftClassCPOdd .H6 3 = 0) ∧
    (smeftClassCPEven .H4D2 3 = 2 ∧ smeftClassCPOdd .H4D2 3 = 0) ∧
    (smeftClassCPEven .X2H2 3 = 4 ∧ smeftClassCPOdd .X2H2 3 = 4) ∧
    (smeftClassCPEven .Psi2H3 3 = 27 ∧ smeftClassCPOdd .Psi2H3 3 = 27) ∧
    (smeftClassCPEven .Psi2XH 3 = 72 ∧ smeftClassCPOdd .Psi2XH 3 = 72) ∧
    (smeftClassCPEven .Psi2H2D 3 = 51 ∧ smeftClassCPOdd .Psi2H2D 3 = 30) ∧
    (smeftClassCPEven .Psi4 3 = 1191 ∧ smeftClassCPOdd .Psi4 3 = 1014) ∧
    (flavorCPEvenCount (warsawBNVSymmetry .Q_duq) 3 = 81 ∧
      flavorCPEvenCount (warsawBNVSymmetry .Q_qqu) 3 = 54 ∧
      flavorCPEvenCount (warsawBNVSymmetry .Q_qqq) 3 = 57 ∧
      flavorCPEvenCount (warsawBNVSymmetry .Q_duu) 3 = 81) := by decide

/-! ## 4. Output-Side `paramsOn` Bridge & EOM-Redundancy Invariance -/

/-- **Linearized SMEFT Observable `paramsOn` Rank Theorem:**
For any SM baseline `O₀ : Obs m`, linearized Wilson-coefficient response matrix
`M : Matrix (Fin m) (Fin p) ℝ`, and perturbative domain `D : Set (Fin p → ℝ)` containing
a neighborhood of some `c₀`, the output-side parameter count `paramsOn` equals `Matrix.rank M`. -/
theorem smeft_linearized_observable_paramsOn {m p : ℕ} (O₀ : Obs m)
    (M : Matrix (Fin m) (Fin p) ℝ) {D : Set (Fin p → ℝ)} {c₀ : Fin p → ℝ} (hD : D ∈ 𝓝 c₀) :
    paramsOn (fun c => O₀ + M *ᵥ c) D = Matrix.rank M := by
  let L : (Fin p → ℝ) →L[ℝ] Obs m := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  have hDiff : HasStrictFDerivAt (fun c => O₀ + M *ᵥ c) L c₀ := by
    simpa [L, Matrix.mulVecLin_apply] using (hasStrictFDerivAt_const O₀ c₀).add L.hasStrictFDerivAt
  have hlow : Matrix.rank M ≤ paramsOn (fun c => O₀ + M *ᵥ c) D :=
    matrix_rank_le_paramsOn hDiff hD
  set V := LinearMap.range (Matrix.mulVecLin M)
  set r := Module.finrank ℝ V
  let e : (Fin r → ℝ) ≃ₗ[ℝ] V := (Module.finBasis ℝ V).equivFun.symm
  let g : (Fin r → ℝ) → Obs m := fun u => O₀ + (e u : Obs m)
  let h : (Fin p → ℝ) → (Fin r → ℝ) := fun c => e.symm ⟨M *ᵥ c, ⟨c, rfl⟩⟩
  have hg : Differentiable ℝ g :=
    (differentiable_const O₀).add
      (LinearMap.toContinuousLinearMap (V.subtype.comp e.toLinearMap)).differentiable
  have hcomp : (fun c => O₀ + M *ᵥ c) = g ∘ h := funext fun c => by
    simp [g, h, Function.comp_apply]
  have hup : paramsOn (fun c => O₀ + M *ᵥ c) D ≤ Matrix.rank M := by
    rw [hcomp, matrix_rank_eq_finrank_range_mulVecLin]
    exact paramsOn_le_of_factorOn g hg.differentiableOn h (mapsTo_univ _ _)
  exact le_antisymm hup hlow

/-- Horizontal block matrix `[I_p | E]` implementing EOM / IBP reduction `c_eff = c + E *ᵥ c_red`. -/
def eomReductionMatrix {p k : ℕ} (E : Matrix (Fin p) (Fin k) ℝ) :
    Matrix (Fin p) (Fin (p + k)) ℝ :=
  Matrix.of fun i j => if hj : j.1 < p then (if i.1 = j.1 then 1 else 0)
    else E i ⟨j.1 - p, by omega⟩

private lemma eomReductionMatrix_mulVec_surj {p k : ℕ} (E : Matrix (Fin p) (Fin k) ℝ) :
    Function.Surjective (Matrix.mulVecLin (eomReductionMatrix E)) := by
  intro c
  refine ⟨fun j : Fin (p + k) => if hj : j.1 < p then c ⟨j.1, hj⟩ else 0, funext fun i => ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, eomReductionMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  have hR : ∑ j : Fin k, (if hj : (Fin.natAdd p j).1 < p then
      (if i.1 = (Fin.natAdd p j).1 then (1 : ℝ) else 0)
      else E i ⟨(Fin.natAdd p j).1 - p, by omega⟩) *
      (if hj : (Fin.natAdd p j).1 < p then c ⟨(Fin.natAdd p j).1, hj⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [Fin.natAdd]
  rw [hR, add_zero]
  have hL : ∑ j : Fin p, (if hj : (Fin.castAdd k j).1 < p then
      (if i.1 = (Fin.castAdd k j).1 then (1 : ℝ) else 0)
      else E i ⟨(Fin.castAdd k j).1 - p, by omega⟩) *
      (if hj : (Fin.castAdd k j).1 < p then c ⟨(Fin.castAdd k j).1, hj⟩ else 0) =
      ∑ j : Fin p, (if i = j then (1 : ℝ) else 0) * c j :=
    Finset.sum_congr rfl fun j _ => by simp [Fin.castAdd, Fin.ext_iff]
  rw [hL]; simp

/-- **EOM / IBP Redundancy Invariance Theorem:**
Adding `k` redundant operators eliminated in favor of the `p` Warsaw-basis operators via
`c_eff = c + E *ᵥ c_red` leaves `Matrix.rank` and output-side `paramsOn` strictly invariant
on any perturbative neighborhood `D_ext ∈ 𝓝 w₀`. -/
theorem smeft_eom_redundancy_invariance {m p k : ℕ} (O₀ : Obs m)
    (M : Matrix (Fin m) (Fin p) ℝ) (E : Matrix (Fin p) (Fin k) ℝ)
    {D : Set (Fin p → ℝ)} {c₀ : Fin p → ℝ} (hD : D ∈ 𝓝 c₀)
    {D_ext : Set (Fin (p + k) → ℝ)} {w₀ : Fin (p + k) → ℝ} (hDext : D_ext ∈ 𝓝 w₀) :
    paramsOn (fun w => O₀ + (M * eomReductionMatrix E) *ᵥ w) D_ext =
      paramsOn (fun c => O₀ + M *ᵥ c) D ∧
    paramsOn (fun w => O₀ + (M * eomReductionMatrix E) *ᵥ w) D_ext = Matrix.rank M := by
  have hRange : LinearMap.range (Matrix.mulVecLin (M * eomReductionMatrix E)) =
      LinearMap.range (Matrix.mulVecLin M) := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (eomReductionMatrix_mulVec_surj E), Submodule.map_top]
  have hRank : Matrix.rank (M * eomReductionMatrix E) = Matrix.rank M := by
    rw [matrix_rank_eq_finrank_range_mulVecLin, matrix_rank_eq_finrank_range_mulVecLin, hRange]
  rw [smeft_linearized_observable_paramsOn O₀ (M * eomReductionMatrix E) hDext,
    smeft_linearized_observable_paramsOn O₀ M hD, hRank]
  exact ⟨rfl, rfl⟩

/-! ## 5. Concrete CP-Even Bosonic Warsaw Sector + IBP/EOM Redundancy Collapse (`Obs 10`) -/

/-- Illustrative tree-level linearized `10 × 9` response matrix of the **9** CP-even bosonic
Warsaw operators `(c_G, c_W, c_H, c_{H□}, c_{HD}, c_{HG}, c_{HW}, c_{HB}, c_{HWB})` in
dimensionless normalized shifts `c_i v² / Λ²` onto **10** linear combinations
`(δg_{ggg}, λ_Z, δκ_λ, δg_{hZZ}, T̂, δg_{hgg}, δg_{hWW}, δg_{hBB}, Ŝ, δg_{hγγ})`.
The first 9 rows form an invertible triangular basis of the 9 bosonic directions; the 10th row
imposes the tree-level `SU(2)_L × U(1)_Y` gauge-invariance linear dependence
`δg_{hγγ} = δg_{hWW} + δg_{hBB} - Ŝ`, yielding 1 linear prediction on these 10 combinations.
This matrix illustrates EOM-redundancy invariance on a rank-9 toy observable map; published
correlated collider datasets live in `HEPDataColliderDatasets.lean`. -/
def bosonicWarsawResponse : Matrix (Fin 10) (Fin 9) ℝ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, -3 / 2, 3 / 8, 0, 0, 0, 0], ![0, 0, 0, 1, -1 / 4, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1 / 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 1, -1]]

/-- IBP and bosonic Higgs-EOM reduction matrix `E : Matrix (Fin 9) (Fin 2) ℝ` eliminating the two
redundant bosonic operators `Q_{H∂} = (∂_μ(H†H))² ≡ -Q_{H□}` (IBP) and
`Q_{DH} = (D_μ H† D^μ H)(H†H) ≡ (1/2) Q_{H□} + 2 λ Q_H` (bosonic Higgs EOM for
`V(H) = λ (H†H - v²/2)²`, so `D² H = -2 λ (H†H) H + …`, with Yukawa terms and the
dimension-4 mass term dropped in this purely bosonic dimension-6 reduction). -/
def bosonicEOMMatrix (lam : ℝ) : Matrix (Fin 9) (Fin 2) ℝ :=
  ![![0, 0], ![0, 0], ![0, 2 * lam], ![-1, 1 / 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- 9-input CP-even bosonic Warsaw observable map into `Obs 10`. -/
def bosonicWarsawMap (O₀ : Obs 10) (c : Fin 9 → ℝ) : Obs 10 :=
  O₀ + bosonicWarsawResponse *ᵥ c

/-- Extended 11-input map adding redundant `c_{H∂}, c_{DH}` (naively `11 > 10` inputs). -/
def bosonicRedundantMap (lam : ℝ) (O₀ : Obs 10) (w : Fin (9 + 2) → ℝ) : Obs 10 :=
  O₀ + (bosonicWarsawResponse * eomReductionMatrix (bosonicEOMMatrix lam)) *ᵥ w

private lemma bosonicWarsawResponse_rank : Matrix.rank bosonicWarsawResponse = 9 := by
  have hInj : Function.Injective (Matrix.mulVecLin bosonicWarsawResponse) := by
    intro u v huv
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at huv
    set w := u - v
    have h0 : ∀ i : Fin 10, (bosonicWarsawResponse *ᵥ w) i = 0 := fun i => by
      simp [w, Matrix.mulVec_sub, huv]
    have e0 := h0 0; have e1 := h0 1; have e2 := h0 2; have e3 := h0 3; have e4 := h0 4
    have e5 := h0 5; have e6 := h0 6; have e7 := h0 7; have e8 := h0 8
    simp [bosonicWarsawResponse, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4 e5 e6 e7 e8
    have hw4 : w 4 = 0 := by linarith
    have hw3 : w 3 = 0 := by linarith
    have hw2 : w 2 = 0 := by linarith
    funext j; apply sub_eq_zero.mp; change w j = 0
    fin_cases j <;> first | exact e0 | exact e1 | exact hw2 | exact hw3 | exact hw4 | exact e5 | exact e6 | exact e7 | exact e8
  rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hInj,
    Module.finrank_fin_fun]

/-- **Bosonic SMEFT `paramsOn` Collapse Theorem (11 inputs → 9 parameters → 1 prediction):**
Adding the two IBP/EOM-redundant bosonic operators `Q_{H∂}` and `Q_{DH}` to the 9 CP-even
bosonic Warsaw operators produces 11 inputs (`11 > 10` observables), yet on any perturbative
neighborhood of the SM point `0`:
- `paramsOn` stays strictly equal to `9 = smeftDim6BNC_cpEven 0`;
- `predictionsOn` stays strictly equal to `1` (`δg_{hγγ} = δg_{hWW} + δg_{hBB} - Ŝ`);
- the outcome set has Lebesgue measure zero in `Obs 10`. -/
theorem bosonicSMEFT_paramsOn_collapse (lam : ℝ) (O₀ : Obs 10)
    {D : Set (Fin 9 → ℝ)} (hD : D ∈ 𝓝 (0 : Fin 9 → ℝ))
    {D_ext : Set (Fin (9 + 2) → ℝ)} (hDext : D_ext ∈ 𝓝 (0 : Fin (9 + 2) → ℝ)) :
    paramsOn (bosonicWarsawMap O₀) D = smeftDim6BNC_cpEven 0 ∧
      paramsOn (bosonicRedundantMap lam O₀) D_ext = 9 ∧
      paramsOn (bosonicRedundantMap lam O₀) D_ext = paramsOn (bosonicWarsawMap O₀) D ∧
      predictionsOn (bosonicRedundantMap lam O₀) D_ext = 1 ∧
      volume (bosonicRedundantMap lam O₀ '' D_ext) = 0 := by
  have ⟨_, hEq⟩ := smeft_eom_redundancy_invariance O₀ bosonicWarsawResponse
    (bosonicEOMMatrix lam) hD hDext
  have hW : paramsOn (bosonicWarsawMap O₀) D = 9 := by
    unfold bosonicWarsawMap
    rw [smeft_linearized_observable_paramsOn O₀ bosonicWarsawResponse hD,
      bosonicWarsawResponse_rank]
  have hExt : paramsOn (bosonicRedundantMap lam O₀) D_ext = 9 := by
    unfold bosonicRedundantMap
    rw [hEq, bosonicWarsawResponse_rank]
  have hPred : predictionsOn (bosonicRedundantMap lam O₀) D_ext = 1 := by
    unfold predictionsOn; omega
  exact ⟨by rw [hW, smeftDim6_generation_table.1.1], hExt, by rw [hExt, hW], hPred,
    volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-- Non-vacuous perturbative-ball witness for `bosonicSMEFT_paramsOn_collapse` at SM `λ = 129/1000`. -/
theorem bosonicSMEFT_paramsOn_collapse_ball :
    paramsOn (bosonicRedundantMap (129 / 1000) 0) (Metric.ball 0 1) = 9 ∧
      predictionsOn (bosonicRedundantMap (129 / 1000) 0) (Metric.ball 0 1) = 1 ∧
      volume (bosonicRedundantMap (129 / 1000) 0 '' Metric.ball 0 1) = 0 := by
  have h := bosonicSMEFT_paramsOn_collapse (129 / 1000) 0
    (Metric.ball_mem_nhds 0 zero_lt_one) (Metric.ball_mem_nhds 0 zero_lt_one)
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end
end EverythingIsALie.Parameters
