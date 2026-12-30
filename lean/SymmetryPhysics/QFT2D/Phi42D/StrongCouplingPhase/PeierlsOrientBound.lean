/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.TileEquivariance

/-!
# Subset Chessboard Bounds and Orientation-0 Peierls Contour Inequality

Combines `Chessboard2D`, `PeierlsTileBounds`, and `TileEquivariance` to establish:
1. `dw_subset_barrier_le`: subset barrier product bound `≤ (peierlsBarrierConst m lam * exp (-(1/16) σ²))^{|S|}`.
2. `dw_subset_domino_jump_le`: subset domino jump product bound `≤ (peierlsJumpConst m lam * exp (-(1/6) σ²))^{|D|}`.
3. `dw_orient0_contour_le`: orientation-0 domino-set contour probability bound
   `≤ (3 * √(peierlsTileConst m lam) * exp (-(1/32) σ²))^{|D|}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Uniform Peierls tile prefactor `C_pc = max (peierlsBarrierConst m lam) (peierlsJumpConst m lam)`. -/
def peierlsTileConst (m lam : ℝ) : ℝ :=
  max (peierlsBarrierConst m lam) (peierlsJumpConst m lam)

theorem peierlsTileConst_pos (m lam : ℝ) : 0 < peierlsTileConst m lam :=
  lt_of_lt_of_le (peierlsBarrierConst_pos m lam) (le_max_left _ _)

/-- **Subset Barrier Bound on `T²_{2 * (2 * h₁)}`:** for any subset `S` of cells,
`𝔼[∏_{p ∈ S} g_A(φ̄_p)] ≤ (peierlsBarrierConst m lam * exp (-(1/16) σ²))^{|S|}`. -/
theorem dw_subset_barrier_le {h₁ : ℕ} (hh₁ : 1 ≤ h₁) {m lam σ a bTilde : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ : Real.exp (-(((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 * (2 * h₁)) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)))
    (S : Finset (Fin (2 * (2 * h₁)) × Fin (2 * (2 * h₁)))) :
    have hNm0 : 0 < torusMass (2 * (2 * h₁)) dwRescaleMass := torusMass_pos (by omega) dwRescaleMass_pos
    have hlamN : 0 < ((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
    ∫ ω, (∏ p ∈ S, peierlsBarrierFn a σ (cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1 ω))
      ∂dwMeasure (torusMass (2 * (2 * h₁)) dwRescaleMass) hNm0 (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)) ≤
      (peierlsBarrierConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2)) ^ S.card := by
  intro hNm0 hlamN
  let h : ℕ := 2 * h₁
  let N : ℕ := 2 * h
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Lψ, hLψ, hlip⟩ := peierlsBarrierFn_lipschitz (a := a) (σ := σ) (by linarith) (by linarith)
  let μ := dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
    ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * (a * σ ^ 2 / 2))
  have hcb := dw_chessboard_2d_subset_lip_field (torusMass N dwRescaleMass) hNm0 hlamN
    ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * (a * σ ^ 2 / 2)) (h₁ := h) (h₂ := h) (by omega) (by omega)
    (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y)
    (fun y _ hy => by unfold cellInd; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; rw [if_neg]; intro hc; linarith [hc.2.1])
    (fun y _ hy => by unfold cellInd; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; rw [if_neg]; intro hc; linarith [hc.2.2.2])
    (measurable_peierlsBarrierFn a σ) hLψ hlip (peierlsBarrierFn_nonneg a σ) (peierlsBarrierFn_le_one a σ) S
  have hall_ae : ∀ T : Finset (Fin N × Fin N),
      (fun ω => ∏ p ∈ T, peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap N N p.1.1 p.2.1 ω))) =ᵐ[μ]
      fun ω => ∏ p ∈ T, peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1 ω) := fun T => by
    refine ae_dw_of_ae_gff hNm0 hlamN ?_
    have hpt : ∀ p ∈ T, ∀ᵐ ω ∂gffMeasure (torusMass N dwRescaleMass) hNm0,
        peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap N N p.1.1 p.2.1 ω)) =
        peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1 ω) := fun p _ =>
      (cellAvgRep_comp_tileMap_ae hN1 dwRescaleMass_pos p.1.2 p.2.2).mono fun ω hω => congrArg (peierlsBarrierFn a σ) hω
    exact (Filter.eventually_all_finset T |>.mpr hpt).mono fun ω hω => Finset.prod_congr rfl fun p hp => hω p hp
  have hcb' : (∫ ω, ∏ p ∈ S, peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1 ω) ∂μ) ^ (N ^ 2) ≤
      (∫ ω, ∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1 ω) ∂μ) ^ S.card := by
    have h1 : (∫ ω, ∏ p ∈ S, peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap N N p.1.1 p.2.1 ω)) ∂μ) ^ (N * N) ≤
        (∫ ω, ∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap N N p.1.1 p.2.1 ω)) ∂μ) ^ S.card := hcb
    rw [integral_congr_ae (hall_ae S), integral_congr_ae (hall_ae Finset.univ)] at h1
    rwa [sq]
  have hall := dw_all_cells_barrier_le hN1 hm hlam hσ ha_lo ha_hi hb_lo hb_hi hZ
  have hpow : (∫ ω, ∏ p ∈ S, peierlsBarrierFn a σ (cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1 ω) ∂μ) ^ (N ^ 2) ≤
      ((peierlsBarrierConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2)) ^ S.card) ^ (N ^ 2) := by
    refine hcb'.trans ((pow_le_pow_left₀ (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => peierlsBarrierFn_nonneg _ _ _) hall S.card).trans_eq ?_)
    rw [← pow_mul, mul_comm (N ^ 2), pow_mul]
  exact le_of_pow_le_pow_left₀ (by positivity : N ^ 2 ≠ 0)
    (pow_nonneg (mul_nonneg (peierlsBarrierConst_pos m lam).le (Real.exp_pos _).le) S.card) hpow

/-- **Subset Domino Jump Bound on `T²_{2 * (2 * h₁)}`:** for any subset `D` of horizontal dominoes,
`𝔼[∏_{d ∈ D} g_C(ξ_d)] ≤ (peierlsJumpConst m lam * exp (-(1/6) σ²))^{|D|}`. -/
theorem dw_subset_domino_jump_le {h₁ : ℕ} (hh₁ : 1 ≤ h₁) {m lam σ a bTilde : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ : Real.exp (-(((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 * (2 * h₁)) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)))
    (D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁)))) :
    have hNm0 : 0 < torusMass (2 * (2 * h₁)) dwRescaleMass := torusMass_pos (by omega) dwRescaleMass_pos
    have hlamN : 0 < ((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
    ∫ ω, (∏ d ∈ D, peierlsJumpFn σ (dominoJumpRep (2 * h₁) (by omega) dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1 ω))
      ∂dwMeasure (torusMass (2 * (2 * h₁)) dwRescaleMass) hNm0 (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)) ≤
      (peierlsJumpConst m lam * Real.exp (-(1 / 6 : ℝ) * σ ^ 2)) ^ D.card := by
  intro hNm0 hlamN
  let h : ℕ := 2 * h₁
  let N : ℕ := 2 * h
  have hh1 : 1 ≤ h := by omega
  obtain ⟨Lψ, hLψ, hlip⟩ := peierlsJumpFn_lipschitz (by linarith : 0 < σ)
  let μ := dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
    ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * (a * σ ^ 2 / 2))
  have hcb := dw_chessboard_2d_subset_lip_field (torusMass N dwRescaleMass) hNm0 hlamN
    ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * (a * σ ^ 2 / 2)) (h₁ := h₁) (h₂ := h) hh₁ hh1
    (measurable_dominoDiffInd h 0 0) (by positivity) (fun y _ => abs_dominoDiffInd_le h 0 0 y)
    (fun y _ hy => by
      unfold dominoDiffInd cellInd; simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_zero]
      have h1 : ¬ ((1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((1 : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by
        have h2 : ((1 : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ = ((2 * h₁ : ℕ) : ℝ)⁻¹ := by dsimp [h]; push_cast; field_simp; ring
        linarith [hc.2.1]
      have h0 : ¬ ((0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by
        have h2 : (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ ((2 * h₁ : ℕ) : ℝ)⁻¹ := by
          rw [one_mul, inv_le_inv₀ (by positivity) (by positivity)]; exact_mod_cast (by omega : 2 * h₁ ≤ 2 * h)
        linarith [hc.2.1]
      rw [if_neg h1, if_neg h0, sub_self])
    (fun y _ hy => by
      unfold dominoDiffInd cellInd; simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_zero]
      have h1 : ¬ ((1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((1 : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by linarith [hc.2.2.2]
      have h0 : ¬ ((0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by linarith [hc.2.2.2]
      rw [if_neg h1, if_neg h0, sub_self])
    (measurable_peierlsJumpFn σ) hLψ hlip (peierlsJumpFn_nonneg σ) (peierlsJumpFn_le_one σ) D
  have hall_ae : ∀ T : Finset (Fin h × Fin N),
      (fun ω => ∏ d ∈ T, peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap h N d.1.1 d.2.1 ω))) =ᵐ[μ]
      fun ω => ∏ d ∈ T, peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1 ω) := fun T => by
    refine ae_dw_of_ae_gff hNm0 hlamN ?_
    have hpt : ∀ d ∈ T, ∀ᵐ ω ∂gffMeasure (torusMass N dwRescaleMass) hNm0,
        peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap h N d.1.1 d.2.1 ω)) =
        peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1 ω) := fun d _ =>
      peierlsJump_dominoJumpRep_comp_tileMap_ae hh1 dwRescaleMass_pos σ d.1.2 d.2.2
    exact (Filter.eventually_all_finset T |>.mpr hpt).mono fun ω hω => Finset.prod_congr rfl fun d hd => hω d hd
  have hcb' : (∫ ω, ∏ d ∈ D, peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1 ω) ∂μ) ^ (h * N) ≤
      (∫ ω, ∏ d : Fin h × Fin N, peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1 ω) ∂μ) ^ D.card := by
    have h1 : (∫ ω, ∏ d ∈ D, peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap h N d.1.1 d.2.1 ω)) ∂μ) ^ (h * N) ≤
        (∫ ω, ∏ d : Fin h × Fin N, peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos 0 0 (tileMap h N d.1.1 d.2.1 ω)) ∂μ) ^ D.card := hcb
    rwa [integral_congr_ae (hall_ae D), integral_congr_ae (hall_ae Finset.univ)] at h1
  have hall := dw_all_dominoes_jump_le hh1 hm hlam hσ ha_lo ha_hi hb_lo hb_hi hZ
  have hpow : (∫ ω, ∏ d ∈ D, peierlsJumpFn σ (dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1 ω) ∂μ) ^ (h * N) ≤
      ((peierlsJumpConst m lam * Real.exp (-(1 / 6 : ℝ) * σ ^ 2)) ^ D.card) ^ (h * N) := by
    refine hcb'.trans ((pow_le_pow_left₀ (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => peierlsJumpFn_nonneg _ _) hall D.card).trans_eq ?_)
    rw [← pow_mul, mul_comm (h * N), pow_mul]
  exact le_of_pow_le_pow_left₀ (by positivity : h * N ≠ 0)
    (pow_nonneg (mul_nonneg (peierlsJumpConst_pos m lam).le (Real.exp_pos _).le) D.card) hpow

/-- **Orientation-0 Domino-Set Contour Bound:** for any set `D` of horizontal even-column dominoes
on `T²_{2 * (2 * h₁)}`, the probability that every domino in `D` has opposite-sign adjacent cells
is at most `(3 * √(peierlsTileConst m lam) * exp (-(1/32) σ²))^{|D|}`. -/
theorem dw_orient0_contour_le {h₁ : ℕ} (hh₁ : 1 ≤ h₁) {m lam σ a bTilde : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ : Real.exp (-(((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 * (2 * h₁)) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)))
    (D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁)))) :
    have hNm0 : 0 < torusMass (2 * (2 * h₁)) dwRescaleMass := torusMass_pos (by omega) dwRescaleMass_pos
    have hlamN : 0 < ((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
    let μ := dwMeasure (torusMass (2 * (2 * h₁)) dwRescaleMass) hNm0 (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
      (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2))
    μ.real {ω | ∀ d ∈ D, cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1) d.2.1 ω *
        cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1 + 1) d.2.1 ω ≤ 0} ≤
      (3 * Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) ^ D.card := by
  intro hNm0 hlamN μ
  let h : ℕ := 2 * h₁
  let N : ℕ := 2 * h
  have hN1 : 1 ≤ N := by omega
  have hh1 : 1 ≤ h := by omega
  let φbar : ℕ → ℕ → GFFSample → ℝ := fun i j => cellAvgRep N hN1 dwRescaleMass dwRescaleMass_pos i j
  let ξ : ℕ → ℕ → GFFSample → ℝ := fun i j => dominoJumpRep h hh1 dwRescaleMass dwRescaleMass_pos i j
  let E : Set GFFSample := {ω | ∀ d ∈ D, φbar (2 * d.1.1) d.2.1 ω * φbar (2 * d.1.1 + 1) d.2.1 ω ≤ 0}
  have hE_m : MeasurableSet E := by
    have : E = ⋂ d ∈ D, {ω | φbar (2 * d.1.1) d.2.1 ω * φbar (2 * d.1.1 + 1) d.2.1 ω ≤ 0} := by ext ω; simp [E]
    rw [this]; exact Finset.measurableSet_biInter D fun d _ =>
      measurableSet_le ((measurable_cellAvgRep _ _ _ _ _ _).mul (measurable_cellAvgRep _ _ _ _ _ _)) measurable_const
  let q : ℝ := Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)
  have hq_nn : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  by_cases hq1 : q ≤ 1
  · let term : (Fin h × Fin N) → Fin 3 → GFFSample → ℝ := fun d r ω =>
      if r = 0 then peierlsBarrierFn a σ (φbar (2 * d.1.1) d.2.1 ω)
      else if r = 1 then peierlsBarrierFn a σ (φbar (2 * d.1.1 + 1) d.2.1 ω)
      else peierlsJumpFn σ (ξ d.1.1 d.2.1 ω)
    have hterm_m : ∀ d r, Measurable (term d r) := fun d r => by
      dsimp only [term]; split_ifs
      · exact (measurable_peierlsBarrierFn a σ).comp (measurable_cellAvgRep _ _ _ _ _ _)
      · exact (measurable_peierlsBarrierFn a σ).comp (measurable_cellAvgRep _ _ _ _ _ _)
      · exact (measurable_peierlsJumpFn σ).comp (measurable_dominoJumpRep _ _ _ _ _ _)
    have hterm_nn : ∀ d r ω, 0 ≤ term d r ω := fun d r ω => by
      dsimp only [term]; split_ifs <;> [exact peierlsBarrierFn_nonneg _ _ _; exact peierlsBarrierFn_nonneg _ _ _; exact peierlsJumpFn_nonneg _ _]
    have hterm_le1 : ∀ d r ω, term d r ω ≤ 1 := fun d r ω => by
      dsimp only [term]; split_ifs <;> [exact peierlsBarrierFn_le_one _ _ _; exact peierlsBarrierFn_le_one _ _ _; exact peierlsJumpFn_le_one _ _]
    have hdom_ae : ∀ᵐ ω ∂μ, E.indicator (fun _ => (1 : ℝ)) ω ≤
        ∏ d ∈ D, (∑ r : Fin 3, term d r ω) := by
      have hae_sub : ∀ᵐ ω ∂μ, ∀ d ∈ D, ξ d.1.1 d.2.1 ω = φbar (2 * d.1.1 + 1) d.2.1 ω - φbar (2 * d.1.1) d.2.1 ω := by
        refine ae_dw_of_ae_gff hNm0 hlamN ?_
        exact (Filter.eventually_all_finset D).mpr fun d _ => dominoJumpRep_ae_eq_sub h hh1 dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1
      filter_upwards [hae_sub] with ω hsub
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        refine (Finset.prod_le_prod (fun _ _ => zero_le_one) fun d hd => ?_).trans_eq' (by simp)
        rw [Fin.sum_univ_three]; dsimp only [term]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
        rw [hsub d hd]
        exact peierls_indicator_le (by linarith) (by linarith) _ _ (hω d hd)
      · rw [Set.indicator_of_notMem hω]
        exact Finset.prod_nonneg fun d _ => Finset.sum_nonneg fun r _ => hterm_nn d r ω
    have hexpand : ∀ ω, (∏ d ∈ D, ∑ r : Fin 3, term d r ω) =
        ∑ c : {d // d ∈ D} → Fin 3, ∏ d : {d // d ∈ D}, term d.1 (c d) ω := fun ω => by
      rw [← Finset.prod_coe_sort D (fun d => ∑ r : Fin 3, term d r ω),
        Fintype.prod_sum (fun (d : {d // d ∈ D}) (r : Fin 3) => term d.1 r ω)]
    have hsingle_term : ∀ c : {d // d ∈ D} → Fin 3,
        ∫ ω, (∏ d : {d // d ∈ D}, term d.1 (c d) ω) ∂μ ≤ q ^ D.card := fun c => by
      let D0 : Finset {d // d ∈ D} := Finset.univ.filter fun d => c d = 0 ∨ c d = 1
      let D2 : Finset {d // d ∈ D} := Finset.univ.filter fun d => c d = 2
      have hcard_sum : D0.card + D2.card = D.card := by
        have hdisj : Disjoint D0 D2 := Finset.disjoint_filter.mpr fun d _ h0 h2 => by rcases h0 with h' | h' <;> rw [h'] at h2 <;> exact absurd h2 (by decide)
        have hun : D0 ∪ D2 = Finset.univ := by
          ext d; simp only [D0, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          match c d with
          | ⟨0, _⟩ => simp
          | ⟨1, _⟩ => simp
          | ⟨2, _⟩ => simp
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_coe]
      have hpA : peierlsBarrierConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2) ≤ q ^ 2 := by
        dsimp only [q]; rw [mul_pow, Real.sq_sqrt (peierlsTileConst_pos m lam).le, ← Real.exp_nat_mul]
        exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by ring_nf; linarith)) (Real.exp_pos _).le (peierlsTileConst_pos m lam).le
      have hpC : peierlsJumpConst m lam * Real.exp (-(1 / 6 : ℝ) * σ ^ 2) ≤ q ^ 2 := by
        dsimp only [q]; rw [mul_pow, Real.sq_sqrt (peierlsTileConst_pos m lam).le, ← Real.exp_nat_mul]
        exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ])) (Real.exp_pos _).le (peierlsTileConst_pos m lam).le
      have hint_c : Integrable (fun ω => ∏ d : {d // d ∈ D}, term d.1 (c d) ω) μ :=
        (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun d _ => hterm_m d.1 (c d)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun d _ => hterm_nn d.1 (c d) ω)]
            exact (Finset.prod_le_prod (fun d _ => hterm_nn d.1 (c d) ω) (fun d _ => hterm_le1 d.1 (c d) ω)).trans_eq (by simp))
      by_cases hcmp : D2.card ≤ D0.card
      · let S_A : Finset (Fin N × Fin N) := D0.image fun d =>
          (⟨if c d = 0 then 2 * d.1.1.1 else 2 * d.1.1.1 + 1, by have := d.1.1.2; split_ifs <;> omega⟩, d.1.2)
        have hcard_SA : S_A.card = D0.card := by
          refine Finset.card_image_of_injOn fun a _ b _ hab => ?_
          rcases Prod.mk.inj hab with ⟨hx, hy⟩
          have hx' := congrArg Fin.val hx; dsimp only at hx'
          exact Subtype.ext (Prod.ext (Fin.ext (by split_ifs at hx' <;> omega)) hy)
        have hle_SA : ∀ ω, (∏ d : {d // d ∈ D}, term d.1 (c d) ω) ≤
            ∏ p ∈ S_A, peierlsBarrierFn a σ (φbar p.1.1 p.2.1 ω) := fun ω => by
          calc (∏ d : {d // d ∈ D}, term d.1 (c d) ω)
              ≤ ∏ d ∈ D0, term d.1 (c d) ω := by
                have h1 : (∏ d : {d // d ∈ D}, if d ∈ D0 then term d.1 (c d) ω else 1) = ∏ d ∈ D0, term d.1 (c d) ω := by
                  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext d; simp
                rw [← h1]; refine Finset.prod_le_prod (fun d _ => hterm_nn d.1 (c d) ω) fun d _ => ?_
                by_cases hd : d ∈ D0
                · rw [if_pos hd]
                · rw [if_neg hd]; exact hterm_le1 _ _ _
            _ = ∏ p ∈ S_A, peierlsBarrierFn a σ (φbar p.1.1 p.2.1 ω) := by
                refine Finset.prod_nbij (fun d => (⟨if c d = 0 then 2 * d.1.1.1 else 2 * d.1.1.1 + 1, by have := d.1.1.2; split_ifs <;> omega⟩, d.1.2))
                  (fun d hd => Finset.mem_image_of_mem _ hd)
                  (fun x _ y _ hxy => by
                    rcases Prod.mk.inj hxy with ⟨hx, hy⟩; have hx' := congrArg Fin.val hx; dsimp only at hx'
                    exact Subtype.ext (Prod.ext (Fin.ext (by split_ifs at hx' <;> omega)) hy))
                  (fun p hp => by obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp; exact ⟨d, hd, rfl⟩)
                  fun d hd => by
                    have h01 := (Finset.mem_filter.mp hd).2
                    dsimp only [term]; rcases h01 with h0 | h1
                    · simp [h0]
                    · simp [h1]
        have hint_SA : Integrable (fun ω => ∏ p ∈ S_A, peierlsBarrierFn a σ (φbar p.1.1 p.2.1 ω)) μ :=
          (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun p _ =>
            (measurable_peierlsBarrierFn a σ).comp (measurable_cellAvgRep _ _ _ _ _ _)).aestronglyMeasurable
            (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => peierlsBarrierFn_nonneg _ _ _)]
              exact (Finset.prod_le_prod (fun _ _ => peierlsBarrierFn_nonneg _ _ _) (fun _ _ => peierlsBarrierFn_le_one _ _ _)).trans_eq (by simp))
        refine (integral_mono hint_c hint_SA hle_SA).trans ((dw_subset_barrier_le hh₁ hm hlam hσ ha_lo ha_hi hb_lo hb_hi hZ S_A).trans ?_)
        rw [hcard_SA]
        refine (pow_le_pow_left₀ (mul_nonneg (peierlsBarrierConst_pos m lam).le (Real.exp_pos _).le) hpA D0.card).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hq_nn hq1 (by omega)
      · push Not at hcmp
        let D_C : Finset (Fin h × Fin N) := D2.image Subtype.val
        have hcard_DC : D_C.card = D2.card := Finset.card_image_of_injective D2 Subtype.val_injective
        have hle_DC : ∀ ω, (∏ d : {d // d ∈ D}, term d.1 (c d) ω) ≤
            ∏ d ∈ D_C, peierlsJumpFn σ (ξ d.1.1 d.2.1 ω) := fun ω => by
          calc (∏ d : {d // d ∈ D}, term d.1 (c d) ω)
              ≤ ∏ d ∈ D2, term d.1 (c d) ω := by
                have h1 : (∏ d : {d // d ∈ D}, if d ∈ D2 then term d.1 (c d) ω else 1) = ∏ d ∈ D2, term d.1 (c d) ω := by
                  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext d; simp
                rw [← h1]; refine Finset.prod_le_prod (fun d _ => hterm_nn d.1 (c d) ω) fun d _ => ?_
                by_cases hd : d ∈ D2
                · rw [if_pos hd]
                · rw [if_neg hd]; exact hterm_le1 _ _ _
            _ = ∏ d ∈ D_C, peierlsJumpFn σ (ξ d.1.1 d.2.1 ω) := by
                refine Finset.prod_nbij Subtype.val (fun d hd => Finset.mem_image_of_mem _ hd)
                  (fun x _ y _ hxy => Subtype.ext hxy)
                  (fun d hd => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd; exact ⟨u, hu, rfl⟩)
                  fun d hd => by
                    have h2 := (Finset.mem_filter.mp hd).2
                    dsimp only [term]; rw [h2]; simp
        have hint_DC : Integrable (fun ω => ∏ d ∈ D_C, peierlsJumpFn σ (ξ d.1.1 d.2.1 ω)) μ :=
          (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun d _ =>
            (measurable_peierlsJumpFn σ).comp (measurable_dominoJumpRep _ _ _ _ _ _)).aestronglyMeasurable
            (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => peierlsJumpFn_nonneg _ _)]
              exact (Finset.prod_le_prod (fun _ _ => peierlsJumpFn_nonneg _ _) (fun _ _ => peierlsJumpFn_le_one _ _)).trans_eq (by simp))
        refine (integral_mono hint_c hint_DC hle_DC).trans ((dw_subset_domino_jump_le hh₁ hm hlam hσ ha_lo ha_hi hb_lo hb_hi hZ D_C).trans ?_)
        rw [hcard_DC]
        refine (pow_le_pow_left₀ (mul_nonneg (peierlsJumpConst_pos m lam).le (Real.exp_pos _).le) hpC D2.card).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hq_nn hq1 (by omega)
    have hmeas : μ.real E = ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂μ := (integral_indicator_one hE_m).symm
    rw [hmeas]
    have hint_E : Integrable (E.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hE_m
    have hint_c_all : ∀ c : {d // d ∈ D} → Fin 3, Integrable (fun ω => ∏ d : {d // d ∈ D}, term d.1 (c d) ω) μ := fun c =>
      (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun d _ => hterm_m d.1 (c d)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun d _ => hterm_nn d.1 (c d) ω)]
          exact (Finset.prod_le_prod (fun d _ => hterm_nn d.1 (c d) ω) (fun d _ => hterm_le1 d.1 (c d) ω)).trans_eq (by simp))
    have hint_sum : Integrable (fun ω => ∑ c : {d // d ∈ D} → Fin 3, ∏ d : {d // d ∈ D}, term d.1 (c d) ω) μ :=
      integrable_finsetSum _ fun c _ => hint_c_all c
    have hdom' : ∀ᵐ ω ∂μ, E.indicator (fun _ => (1 : ℝ)) ω ≤ ∑ c : {d // d ∈ D} → Fin 3, ∏ d : {d // d ∈ D}, term d.1 (c d) ω :=
      hdom_ae.mono fun ω hω => hω.trans_eq (hexpand ω)
    calc ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂μ
        ≤ ∫ ω, (∑ c : {d // d ∈ D} → Fin 3, ∏ d : {d // d ∈ D}, term d.1 (c d) ω) ∂μ :=
          integral_mono_ae hint_E hint_sum hdom'
      _ = ∑ c : {d // d ∈ D} → Fin 3, ∫ ω, (∏ d : {d // d ∈ D}, term d.1 (c d) ω) ∂μ :=
          integral_finsetSum _ fun c _ => hint_c_all c
      _ ≤ ∑ _c : {d // d ∈ D} → Fin 3, q ^ D.card := Finset.sum_le_sum fun c _ => hsingle_term c
      _ = (3 * Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) ^ D.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul,
            show (3 : ℝ) * Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2) = 3 * q by dsimp [q]; ring, mul_pow]
          push_cast; ring
  · push Not at hq1
    have h1 : μ.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have h3q : (3 * Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) = 3 * q := by dsimp [q]; ring
    rw [h3q]
    exact h1.trans (one_le_pow₀ (by linarith : 1 ≤ 3 * q))

end

end SymmetryPhysics.QFT2D.Phi42D
