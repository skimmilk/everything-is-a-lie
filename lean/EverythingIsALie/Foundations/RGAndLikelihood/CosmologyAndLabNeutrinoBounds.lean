/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import EverythingIsALie.Data.ExperimentalBenchmarks
import EverythingIsALie.Data.NeutrinoOscillation
import EverythingIsALie.Foundations.Parameters.A1SharpMassBound
import EverythingIsALie.Foundations.Parameters.A2SharpMassBound

/-!
# Cosmological and Laboratory Neutrino Mass Bounds

Pre-registered laboratory and cosmological neutrino mass bounds alongside the output-side
distinction between **parameter constraints** on free-`m₁` gauge models (`SM_3 + 3 ν_R`, Dirac
`SM_3 + 3 ν_R`, two-scale `SO(10)`) and genuine **predictions** of rank-2 `SM_3 + 2 ν_R`
(`m_lightest = 0`, removing one output-side mass dial) and of the outside-the-menu two-zero
Majorana flavor textures `A₁` and `A₂`.

- **Provenance separation:** KATRIN (`m_β < 0.45 eV`, `rawDirect`) and the KamLAND-Zen 800
  half-life limit (`T_{1/2}^{0ν}(¹³⁶Xe) > 3.8 × 10²⁶ yr`, `rawDirect`) are separated from
  model-dependent inferences: the KamLAND-Zen NME band `m_{ββ}^{max} ∈ [0.028, 0.122] eV`
  (`modelInferred` NME) and DESI DR2 + CMB `Σm_ν < 0.0642 eV` (`modelInferred`, `flat ΛCDM`).
- **Dial constraints vs. predictions:** For free-`m₁` models, KATRIN and DESI DR2 constrain the
  free lightest-mass dial (`m₁ < 0.45 eV` direct; `m₁ < 0.0049 eV` in NO under `flat ΛCDM`), while
  **Inverted Ordering (IO)** is a dial-space region excluded under `flat ΛCDM` (`Σm_ν > 0.097 eV`)
  yet still clearing all direct laboratory limits.
- **Rank-2 `SM_3 + 2 ν_R` (`m_lightest = 0`):** Over the NuFIT 6.0 `IC24` 3σ boxes
  (`arXiv:2410.05380`, Table 1), NO predicts `Σm_ν ∈ (0.0579, 0.0601) eV`,
  `m_β ∈ (0.0082, 0.0095) eV`, `m_{ββ} ∈ (0.0009, 0.0043) eV`; IO predicts `m_β < 0.051 eV` and
  `m_{ββ} ∈ (0.013, 0.051) eV` (destructive-phase minimum `< 0.028 eV`) with `Σm_ν > 0.097 eV`.
- **Outside-the-menu flavor textures:** `flavor_textures_a1_a2_outside_menu_summary` packages the
  DESI DR2 slivers `(0.0631, 0.0642) eV` (`A₁`) and `(0.0625, 0.0642) eV` (`A₂`) with `m_{ββ} = 0`.
-/

namespace EverythingIsALie.Foundations
open EverythingIsALie.Foundations.Parameters

open EverythingIsALie.Data

noncomputable section

/-! ## 1. Pre-registered Experimental Bounds, Provenance Records, and NuFIT 6.0 3σ Boxes -/

/-- Epistemic provenance: direct kinematic/counting limit vs. NME/cosmological model inference. -/
inductive BoundProvenance | rawDirect | modelInferred deriving DecidableEq, Repr

/-- Explicit rational experimental bound with primary literature citation and provenance tag. -/
structure NeutrinoBoundRecord where
  label      : String
  citation   : String
  assumption : String
  unit       : String
  provenance : BoundProvenance
  boundValue : ℚ

/-- KATRIN (*Science* **388**, 180 (2025), `arXiv:2406.13516`): 90% CL `m_β < 0.45 eV` (`rawDirect`). -/
def katrin2025BetaMassBoundEv : ℚ := 45 / 100
/-- KamLAND-Zen 800 (`arXiv:2406.11438`): 90% CL `¹³⁶Xe` floor `T_{1/2}^{0ν} > 3.8 × 10²⁶ yr`. -/
def kamlandZen800HalfLifeMinYr : ℚ := 38 * 10 ^ 25
/-- KamLAND-Zen 800 (`arXiv:2406.11438`) tightest NME ceiling `m_{ββ}^{max} = 0.028 eV`. -/
def kamlandZen800MbbTightEv : ℚ := 28 / 1000
/-- KamLAND-Zen 800 (`arXiv:2406.11438`) most permissive NME ceiling `m_{ββ}^{max} = 0.122 eV`. -/
def kamlandZen800MbbPermissiveEv : ℚ := 122 / 1000
/-- Clears KamLAND-Zen 800 NME band `[0.028, 0.122] eV` iff minimum `m_{ββ} ≤ 0.122 eV`. -/
def ClearsKamlandZenBand (mbbMin : ℝ) : Prop := mbbMin ≤ (kamlandZen800MbbPermissiveEv : ℝ)
/-- Lies below even the tightest KamLAND-Zen 800 NME ceiling `0.028 eV`. -/
def BelowKamlandZenTight (mbbMax : ℝ) : Prop := mbbMax ≤ (kamlandZen800MbbTightEv : ℝ)

def katrin2025Record : NeutrinoBoundRecord :=
  ⟨"KATRIN 2025 tritium β-decay limit", "Science 388, 180 (2025), arXiv:2406.13516 (90% CL)",
   "Kinematic energy-momentum conservation only", "eV", .rawDirect, katrin2025BetaMassBoundEv⟩
def kamlandZenHalfLifeRecord : NeutrinoBoundRecord :=
  ⟨"KamLAND-Zen 800 136Xe 0νββ half-life", "KamLAND-Zen Collaboration, arXiv:2406.11438 (90% CL)",
   "Direct counting limit on T_{1/2}^{0ν}(136Xe)", "yr", .rawDirect, kamlandZen800HalfLifeMinYr⟩
def kamlandZenMbbTightRecord : NeutrinoBoundRecord :=
  ⟨"KamLAND-Zen 800 m_{ββ} tight NME", "KamLAND-Zen Collaboration, arXiv:2406.11438 (90% CL)",
   "Light-Majorana exchange, largest NME in band", "eV", .modelInferred, kamlandZen800MbbTightEv⟩
def kamlandZenMbbPermissiveRecord : NeutrinoBoundRecord :=
  ⟨"KamLAND-Zen 800 m_{ββ} permissive NME", "KamLAND-Zen Collaboration, arXiv:2406.11438 (90% CL)",
   "Light-Majorana exchange, smallest NME in band", "eV", .modelInferred, kamlandZen800MbbPermissiveEv⟩
def desiDR2MassSumRecord : NeutrinoBoundRecord :=
  ⟨"DESI DR2 + CMB neutrino mass-sum limit", "DESI Collaboration, arXiv:2503.14744 (95% CL)",
   "flat ΛCDM cosmological model", "eV", .modelInferred, 642 / 10000⟩

/-- Anchors `desiDR2MassSumRecord` to `desiDR2MassSumBoundEv` and verifies bound ordering. -/
theorem experimental_neutrino_bounds_sanity :
    (desiDR2MassSumRecord.boundValue : ℝ) = desiDR2MassSumBoundEv ∧
    katrin2025Record.provenance = .rawDirect ∧
    kamlandZenHalfLifeRecord.provenance = .rawDirect ∧
    kamlandZenMbbTightRecord.provenance = .modelInferred ∧
    kamlandZenMbbPermissiveRecord.provenance = .modelInferred ∧
    desiDR2MassSumRecord.provenance = .modelInferred ∧
    (0 : ℝ) < (kamlandZen800MbbTightEv : ℝ) ∧
    (kamlandZen800MbbTightEv : ℝ) < desiDR2MassSumBoundEv ∧
    desiDR2MassSumBoundEv < (kamlandZen800MbbPermissiveEv : ℝ) ∧
    (kamlandZen800MbbPermissiveEv : ℝ) < (katrin2025BetaMassBoundEv : ℝ) := by
  simp only [desiDR2MassSumRecord, desiDR2MassSumBoundEv, katrin2025Record,
    kamlandZenHalfLifeRecord, kamlandZenMbbTightRecord, kamlandZenMbbPermissiveRecord,
    kamlandZen800MbbTightEv, kamlandZen800MbbPermissiveEv, katrin2025BetaMassBoundEv]
  norm_num

/-- NuFIT 6.0 `IC24` (`arXiv:2410.05380`, Table 1) 3σ box for **Normal Ordering**. -/
def MatchesNuFIT60NO3Sigma (dm21 dm31 s12sq s13sq : ℝ) : Prop :=
  ((692 / 10000000 : ℝ) ≤ dm21 ∧ dm21 ≤ 805 / 10000000) ∧
  ((2463 / 1000000 : ℝ) ≤ dm31 ∧ dm31 ≤ 2606 / 1000000) ∧
  ((275 / 1000 : ℝ) ≤ s12sq ∧ s12sq ≤ 345 / 1000) ∧
  ((203 / 10000 : ℝ) ≤ s13sq ∧ s13sq ≤ 241 / 10000)

/-- NuFIT 6.0 `IC24` (`arXiv:2410.05380`, Table 1) 3σ box for **Inverted Ordering**, where
`m₂² - m₃² = |Δm²₃₂|` and `m₁² = m₂² - Δm²₂₁`. -/
def MatchesNuFIT60IO3Sigma (dm21 absDm32 s12sq s13sq : ℝ) : Prop :=
  ((692 / 10000000 : ℝ) ≤ dm21 ∧ dm21 ≤ 805 / 10000000) ∧
  ((2406 / 1000000 : ℝ) ≤ absDm32 ∧ absDm32 ≤ 2555 / 1000000) ∧
  ((275 / 1000 : ℝ) ≤ s12sq ∧ s12sq ≤ 345 / 1000) ∧
  ((203 / 10000 : ℝ) ≤ s13sq ∧ s13sq ≤ 241 / 10000)

/-- Normal-ordering neutrino mass sum `Σm_ν = m₁ + √(m₁² + Δm²₂₁) + √(m₁² + Δm²₃₁)`. -/
def noMassSum (m1 dm21 dm31 : ℝ) : ℝ := m1 + Real.sqrt (m1 ^ 2 + dm21) + Real.sqrt (m1 ^ 2 + dm31)
/-- Inverted-ordering neutrino mass sum `Σm_ν = √(m₃² + |Δm²₃₂| - Δm²₂₁) + √(m₃² + |Δm²₃₂|) + m₃`. -/
def ioMassSum (m3 dm21 absDm32 : ℝ) : ℝ := Real.sqrt (m3 ^ 2 + absDm32 - dm21) + Real.sqrt (m3 ^ 2 + absDm32) + m3
/-- Normal-ordering effective tritium β-decay mass `m_β = √(∑ |U_{ei}|² m_i²)`. -/
def noMBeta (m1 dm21 dm31 s12sq s13sq : ℝ) : ℝ :=
  Real.sqrt ((1 - s13sq) * (1 - s12sq) * m1 ^ 2 + (1 - s13sq) * s12sq * (m1 ^ 2 + dm21) + s13sq * (m1 ^ 2 + dm31))
/-- Inverted-ordering effective tritium β-decay mass `m_β = √(∑ |U_{ei}|² m_i²)`. -/
def ioMBeta (m3 dm21 absDm32 s12sq s13sq : ℝ) : ℝ :=
  Real.sqrt ((1 - s13sq) * (1 - s12sq) * (m3 ^ 2 + absDm32 - dm21) + (1 - s13sq) * s12sq * (m3 ^ 2 + absDm32) + s13sq * m3 ^ 2)
/-- Rank-2 NO (`m₁ = 0`) effective Majorana mass `m_{ββ}(α) = ‖c₁₃² s₁₂² m₂ + s₁₃² m₃ e^{iα}‖`. -/
def rank2NoMbb (dm21 dm31 s12sq s13sq α : ℝ) : ℝ :=
  ‖(((1 - s13sq) * s12sq * Real.sqrt dm21 : ℝ) : ℂ) + ((s13sq * Real.sqrt dm31 : ℝ) : ℂ) * cis α‖
/-- Rank-2 IO (`m₃ = 0`) effective Majorana mass `m_{ββ}(α) = ‖c₁₃² c₁₂² m₁ + c₁₃² s₁₂² m₂ e^{iα}‖`. -/
def rank2IoMbb (dm21 absDm32 s12sq s13sq α : ℝ) : ℝ :=
  ‖(((1 - s13sq) * (1 - s12sq) * Real.sqrt (absDm32 - dm21) : ℝ) : ℂ) +
    (((1 - s13sq) * s12sq * Real.sqrt absDm32 : ℝ) : ℂ) * cis α‖
/-- Exact lepton-number conservation in Dirac `SM_3 + 3 ν_R` forces `m_{ββ} = 0` identically. -/
def diracMbb : ℝ := 0

/-! ## 2. Rank-2 Seesaw Masslessness Theorem -/

/-- Light-neutrino mass matrix of a 2-`ν_R` Type-I seesaw `y₁ (M₁⁻¹ y₁ᵀ) + y₂ (M₂⁻¹ y₂ᵀ)`. -/
def seesawRank2Matrix (y₁ y₂ : Fin 3 → ℝ) (invM₁ invM₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => y₁ i * (invM₁ * y₁ j) + y₂ i * (invM₂ * y₂ j)

private lemma seesawRank2Matrix_mulVec (y₁ y₂ : Fin 3 → ℝ) (invM₁ invM₂ : ℝ) (w : Fin 3 → ℝ) :
    (seesawRank2Matrix y₁ y₂ invM₁ invM₂).mulVec w =
      (invM₁ * ∑ j : Fin 3, y₁ j * w j) • y₁ + (invM₂ * ∑ j : Fin 3, y₂ j * w j) • y₂ := by
  ext i
  simp [seesawRank2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Every 2-`ν_R` Type-I seesaw matrix has rank at most `2`. -/
theorem seesaw_rank2_rank_le_two (y₁ y₂ : Fin 3 → ℝ) (invM₁ invM₂ : ℝ) :
    (seesawRank2Matrix y₁ y₂ invM₁ invM₂).rank ≤ 2 := by
  have hle : LinearMap.range (seesawRank2Matrix y₁ y₂ invM₁ invM₂).mulVecLin ≤
      Submodule.span ℝ ({y₁, y₂} : Set (Fin 3 → ℝ)) := by
    rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, seesawRank2Matrix_mulVec]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  calc (seesawRank2Matrix y₁ y₂ invM₁ invM₂).rank
      = Module.finrank ℝ (LinearMap.range (seesawRank2Matrix y₁ y₂ invM₁ invM₂).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ ({y₁, y₂} : Set (Fin 3 → ℝ))) := Submodule.finrank_mono hle
    _ ≤ ({y₁, y₂} : Finset (Fin 3 → ℝ)).card := by
        simpa [Finset.coe_insert, Finset.coe_singleton] using
          finrank_span_le_card (R := ℝ) ({y₁, y₂} : Set (Fin 3 → ℝ))
    _ ≤ 2 := Finset.card_le_two

/-- **Rank-2 Seesaw Masslessness Theorem:**
Any three linearly independent eigenvectors `v : Fin 3 → (Fin 3 → ℝ)` of `seesawRank2Matrix`
with eigenvalues `m : Fin 3 → ℝ` have `∃ k : Fin 3, m k = 0`. -/
theorem seesaw_rank2_forces_zero_eigenvalue
    (y₁ y₂ : Fin 3 → ℝ) (invM₁ invM₂ : ℝ) (v : Fin 3 → (Fin 3 → ℝ)) (m : Fin 3 → ℝ)
    (hv : LinearIndependent ℝ v)
    (heig : ∀ k : Fin 3, (seesawRank2Matrix y₁ y₂ invM₁ invM₂).mulVec (v k) = m k • v k) :
    ∃ k : Fin 3, m k = 0 := by
  set M := seesawRank2Matrix y₁ y₂ invM₁ invM₂
  have hnotinj : ¬ Function.Injective M.mulVecLin := by
    intro hinj
    have hfin := LinearMap.finrank_range_of_inj hinj
    have hcard : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    have hrank : M.rank ≤ 2 := seesaw_rank2_rank_le_two y₁ y₂ invM₁ invM₂
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) ≤ 2 at hrank
    omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot => hnotinj (LinearMap.ker_eq_bot.mp hbot))
  let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hb_eq : ∀ k : Fin 3, b k = v k := fun k => by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hw_sum : ∑ k : Fin 3, b.repr w k • v k = w := by simpa [hb_eq] using b.sum_repr w
  have hex_nz : ∃ k : Fin 3, b.repr w k ≠ 0 := by
    by_contra hall; push Not at hall; apply hw_ne
    rw [← hw_sum]; exact Finset.sum_eq_zero fun k _ => by simp [hall k]
  obtain ⟨k₀, hk₀⟩ := hex_nz
  have hzero : ∑ k : Fin 3, (b.repr w k * m k) • v k = 0 := by
    have h1 : M.mulVecLin (∑ k : Fin 3, b.repr w k • v k) = 0 := by
      rw [hw_sum]; exact LinearMap.mem_ker.mp hw_ker
    rw [map_sum] at h1
    simpa only [map_smul, Matrix.mulVecLin_apply, heig, smul_smul] using h1
  exact ⟨k₀, (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hzero k₀)).resolve_left hk₀⟩

/-- For any non-negative Normal Ordering (`0 ≤ m 0 ≤ m 1 ≤ m 2`) or Inverted Ordering
(`0 ≤ m 2 ≤ m 0 ≤ m 1`) spectrum, a 2-`ν_R` seesaw forces `m_lightest = 0`, removing one
output-side neutrino mass dial relative to `3 ν_R`. -/
theorem seesaw_rank2_forces_lightest_zero
    (y₁ y₂ : Fin 3 → ℝ) (invM₁ invM₂ : ℝ) (v : Fin 3 → (Fin 3 → ℝ)) (m : Fin 3 → ℝ)
    (hv : LinearIndependent ℝ v)
    (heig : ∀ k : Fin 3, (seesawRank2Matrix y₁ y₂ invM₁ invM₂).mulVec (v k) = m k • v k) :
    ((0 ≤ m 0 ∧ m 0 ≤ m 1 ∧ m 1 ≤ m 2) → m 0 = 0) ∧
    ((0 ≤ m 2 ∧ m 2 ≤ m 0 ∧ m 0 ≤ m 1) → m 2 = 0) := by
  obtain ⟨k, hk⟩ := seesaw_rank2_forces_zero_eigenvalue y₁ y₂ invM₁ invM₂ v m hv heig
  constructor <;> intro hord <;> fin_cases k <;> dsimp at hk <;> linarith

/-- Non-vacuity sanity check: an explicit diagonal rank-2 seesaw matrix satisfies all hypotheses
with eigenvalues `(1, 2, 0)`, whereas the full-rank 3-`ν_R` identity matrix has all eigenvalues `1`. -/
theorem seesaw_rank2_sanity_check :
    (let M := seesawRank2Matrix ![1, 0, 0] ![0, 1, 0] 1 2
     let v : Fin 3 → (Fin 3 → ℝ) := fun k => Pi.single k (1 : ℝ)
     let m : Fin 3 → ℝ := ![1, 2, 0]
     LinearIndependent ℝ v ∧ (∀ k : Fin 3, M.mulVec (v k) = m k • v k) ∧ m 2 = 0) ∧
    (∀ k : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (Pi.single k (1 : ℝ)) =
      (1 : ℝ) • Pi.single k (1 : ℝ)) ∧ (1 : ℝ) ≠ 0) := by
  refine ⟨⟨Pi.linearIndependent_single_one (Fin 3) ℝ, ?_, rfl⟩,
    fun k => ⟨by rw [Matrix.one_mulVec, one_smul], one_ne_zero⟩⟩
  intro k; fin_cases k <;> ext i <;> fin_cases i <;>
    simp [seesawRank2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## 3. Square-Root & Complex-Phase Helpers -/

private lemma lt_sqrt_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) : a < Real.sqrt x := by
  have hsq : Real.sqrt (a ^ 2) < Real.sqrt x := Real.sqrt_lt_sqrt (sq_nonneg a) h
  rwa [Real.sqrt_sq ha] at hsq

private lemma sqrt_lt_of_lt_sq {x b : ℝ} (hb : 0 < b) (h : x < b ^ 2) : Real.sqrt x < b :=
  (Real.sqrt_lt' hb).mpr h

private lemma norm_cis_eq_one (α : ℝ) : ‖cis α‖ = 1 := by
  have hns : Complex.normSq (cis α) = 1 := by
    simp only [cis, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    linarith [Real.cos_sq_add_sin_sq α]
  rw [Complex.norm_def, hns, Real.sqrt_one]

private lemma norm_real_add_real_mul_cis_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (α : ℝ) :
    a - b ≤ ‖(a : ℂ) + (b : ℂ) * cis α‖ ∧ ‖(a : ℂ) + (b : ℂ) * cis α‖ ≤ a + b := by
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
  have hnb : ‖(b : ℂ) * cis α‖ = b := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, norm_cis_eq_one, mul_one]
  refine ⟨?_, by linarith [norm_add_le (a : ℂ) ((b : ℂ) * cis α)]⟩
  have htri : ‖(a : ℂ)‖ ≤ ‖(a : ℂ) + (b : ℂ) * cis α‖ + ‖(b : ℂ) * cis α‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le ((a : ℂ) + (b : ℂ) * cis α) ((b : ℂ) * cis α)
  linarith

private lemma norm_real_add_real_mul_cis_pi {a b : ℝ} (hba : b ≤ a) :
    ‖(a : ℂ) + (b : ℂ) * cis Real.pi‖ = a - b := by
  have hpi : cis Real.pi = (-1 : ℂ) := by apply Complex.ext <;> simp [cis]
  rw [hpi, show (a : ℂ) + (b : ℂ) * (-1 : ℂ) = ((a - b : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hba)]

/-- Proved NuFIT 6.0 `IC24` 3σ upper endpoint for rank-2 NO (`m₁ = 0`) neutrino mass sum `Σm_ν` (eV). -/
def rank2NoMassSumUpperEv : ℚ := 601 / 10000
/-- Proved NuFIT 6.0 `IC24` 3σ upper endpoint for rank-2 NO (`m₁ = 0`) tritium β-decay mass `m_β` (eV). -/
def rank2NoMBetaUpperEv : ℚ := 95 / 10000
/-- Proved NuFIT 6.0 `IC24` 3σ upper endpoint for rank-2 NO (`m₁ = 0`) `0νββ` mass `m_{ββ}` (eV). -/
def rank2NoMbbUpperEv : ℚ := 43 / 10000
/-- Proved NuFIT 6.0 `IC24` 3σ lower endpoint for Inverted Ordering neutrino mass sum `Σm_ν` (eV). -/
def ioMassSumLowerEv : ℚ := 97 / 1000
/-- Proved NuFIT 6.0 `IC24` 3σ upper endpoint for rank-2 IO (`m₃ = 0`) `m_β` and `m_{ββ}` (eV). -/
def rank2IoMBetaUpperEv : ℚ := 51 / 1000

/-! ## 4. Kinematic Mass-Sum Bounds & DESI DR2 `flat ΛCDM` Analysis (NuFIT 6.0 3σ) -/

/-- **Normal Ordering Kinematic Floor:**
For every `m₁ ≥ 0` in NuFIT 6.0 `IC24` NO 3σ, `0.0579 eV < m₁ + m₂ + m₃`. -/
theorem no_kinematic_sum_lower_bound {m1 dm21 dm31 s12sq s13sq : ℝ}
    (hm1 : 0 ≤ m1) (hNO : MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq) :
    (579 / 10000 : ℝ) < noMassSum m1 dm21 dm31 := by
  rcases hNO with ⟨⟨h21Lo, _⟩, ⟨h31Lo, _⟩, _, _⟩
  have hm2 : (831 / 100000 : ℝ) < Real.sqrt (m1 ^ 2 + dm21) := lt_sqrt_of_sq_lt (by norm_num) (by nlinarith)
  have hm3 : (4962 / 100000 : ℝ) < Real.sqrt (m1 ^ 2 + dm31) := lt_sqrt_of_sq_lt (by norm_num) (by nlinarith)
  unfold noMassSum; linarith

/-- **DESI DR2 Normal Ordering Dial Constraint (Free-`m₁` Models):**
Across NuFIT 6.0 `IC24` NO 3σ, DESI DR2 + CMB (`Σm_ν < 0.0642 eV` under `flat ΛCDM`) constrains
the free lightest-mass dial to `m₁ < 0.0049 eV` (a parameter constraint, not a prediction), while
the explicit witness `m₁ = 0.001 eV` at central NuFIT 6.0 splittings confirms the surviving NO dial
region is non-empty. -/
theorem no_desi_dr2_m1_dial_constraint :
    (∀ m1 dm21 dm31 s12sq s13sq : ℝ,
      0 ≤ m1 → MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq →
      noMassSum m1 dm21 dm31 < desiDR2MassSumBoundEv → m1 < 49 / 10000) ∧
    (0 < (1 / 1000 : ℝ) ∧
      MatchesNuFIT60NO3Sigma (749 / 10000000) (2534 / 1000000) (308 / 1000) (2215 / 100000) ∧
      noMassSum (1 / 1000) (749 / 10000000) (2534 / 1000000) < desiDR2MassSumBoundEv) := by
  constructor
  · intro m1 dm21 dm31 s12sq s13sq _ hNO hDESI
    rcases hNO with ⟨⟨h21Lo, _⟩, ⟨h31Lo, _⟩, _, _⟩
    by_contra hge; push Not at hge
    have hm1sq : (49 / 10000 : ℝ) ^ 2 ≤ m1 ^ 2 := by nlinarith
    have hm2 : (965 / 100000 : ℝ) < Real.sqrt (m1 ^ 2 + dm21) :=
      lt_sqrt_of_sq_lt (by norm_num)
        (by linarith [show (965 / 100000 : ℝ) ^ 2 < (49 / 10000 : ℝ) ^ 2 + 692 / 10000000 by norm_num])
    have hm3 : (4986 / 100000 : ℝ) < Real.sqrt (m1 ^ 2 + dm31) :=
      lt_sqrt_of_sq_lt (by norm_num)
        (by linarith [show (4986 / 100000 : ℝ) ^ 2 < (49 / 10000 : ℝ) ^ 2 + 2463 / 1000000 by norm_num])
    unfold noMassSum desiDR2MassSumBoundEv at hDESI; linarith
  · refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    have hm2 : Real.sqrt ((1 / 1000 : ℝ) ^ 2 + 749 / 10000000) < 88 / 10000 :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have hm3 : Real.sqrt ((1 / 1000 : ℝ) ^ 2 + 2534 / 1000000) < 504 / 10000 :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    unfold noMassSum desiDR2MassSumBoundEv; linarith

/-- **Inverted Ordering Dial-Space Region Excluded under `flat ΛCDM`:**
For every `m₃ ≥ 0` in NuFIT 6.0 `IC24` IO 3σ, `0.097 eV < Σm_ν`, violating DESI DR2 (`< 0.0642 eV`)
across every three-family neutrino model in the `flat ΛCDM` column while leaving direct laboratory
bounds untouched. -/
theorem io_region_excluded_by_desi_dr2 {m3 dm21 absDm32 s12sq s13sq : ℝ}
    (hm3 : 0 ≤ m3) (hIO : MatchesNuFIT60IO3Sigma dm21 absDm32 s12sq s13sq) :
    (ioMassSumLowerEv : ℝ) < ioMassSum m3 dm21 absDm32 ∧
      ¬ (ioMassSum m3 dm21 absDm32 < desiDR2MassSumBoundEv) := by
  rcases hIO with ⟨⟨_, h21Hi⟩, ⟨h32Lo, _⟩, _, _⟩
  have hm1 : (4822 / 100000 : ℝ) < Real.sqrt (m3 ^ 2 + absDm32 - dm21) :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith)
  have hm2 : (4905 / 100000 : ℝ) < Real.sqrt (m3 ^ 2 + absDm32) :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith)
  have hsum : (ioMassSumLowerEv : ℝ) < ioMassSum m3 dm21 absDm32 := by
    unfold ioMassSum ioMassSumLowerEv; push_cast; linarith
  exact ⟨hsum, by unfold desiDR2MassSumBoundEv ioMassSumLowerEv at *; push_cast at hsum; linarith⟩

/-! ## 5. Sharp Rank-2 `SM_3 + 2 ν_R` (`m_lightest = 0`) Future Prediction Windows -/

/-- **Rank-2 NO (`m₁ = 0`) Sharp Mass-Sum Prediction:** `Σm_ν ∈ (0.0579, 0.0601) eV < 0.0642 eV`. -/
theorem rank2_no_sum_window {dm21 dm31 s12sq s13sq : ℝ}
    (hNO : MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq) :
    (579 / 10000 : ℝ) < noMassSum 0 dm21 dm31 ∧
      noMassSum 0 dm21 dm31 < (rank2NoMassSumUpperEv : ℝ) ∧
      noMassSum 0 dm21 dm31 < desiDR2MassSumBoundEv := by
  have hlo := no_kinematic_sum_lower_bound (le_refl 0) hNO
  rcases hNO with ⟨⟨_, h21Hi⟩, ⟨_, h31Hi⟩, _, _⟩
  have hm2 : Real.sqrt ((0 : ℝ) ^ 2 + dm21) < 898 / 100000 := sqrt_lt_of_lt_sq (by norm_num) (by linarith)
  have hm3 : Real.sqrt ((0 : ℝ) ^ 2 + dm31) < 5105 / 100000 := sqrt_lt_of_lt_sq (by norm_num) (by linarith)
  have hhi : noMassSum 0 dm21 dm31 < (rank2NoMassSumUpperEv : ℝ) := by
    unfold noMassSum rank2NoMassSumUpperEv; push_cast; linarith
  exact ⟨hlo, hhi, by unfold desiDR2MassSumBoundEv rank2NoMassSumUpperEv at *; push_cast at hhi; linarith⟩

/-- **Rank-2 NO (`m₁ = 0`) Sharp `m_β` and `m_{ββ}` Future Prediction Windows:**
`m_β ∈ (0.0082, 0.0095) eV` (`< 0.45 eV`) and `m_{ββ}(α) ∈ (0.0009, 0.0043) eV` (strictly nonzero
and below even the tightest KamLAND-Zen NME ceiling `0.028 eV`) for every phase `α : ℝ`. -/
theorem rank2_no_katrin_and_mbb_windows {dm21 dm31 s12sq s13sq : ℝ}
    (hNO : MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq) (α : ℝ) :
    ((82 / 10000 : ℝ) < noMBeta 0 dm21 dm31 s12sq s13sq ∧
      noMBeta 0 dm21 dm31 s12sq s13sq < (rank2NoMBetaUpperEv : ℝ) ∧
      noMBeta 0 dm21 dm31 s12sq s13sq < (katrin2025BetaMassBoundEv : ℝ)) ∧
    ((9 / 10000 : ℝ) < rank2NoMbb dm21 dm31 s12sq s13sq α ∧
      rank2NoMbb dm21 dm31 s12sq s13sq α < (rank2NoMbbUpperEv : ℝ) ∧
      BelowKamlandZenTight (rank2NoMbb dm21 dm31 s12sq s13sq α) ∧
      ClearsKamlandZenBand (rank2NoMbb dm21 dm31 s12sq s13sq α)) := by
  rcases hNO with ⟨⟨h21Lo, h21Hi⟩, ⟨h31Lo, h31Hi⟩, ⟨hs12Lo, hs12Hi⟩, ⟨hs13Lo, hs13Hi⟩⟩
  have hc13Lo : (9759 / 10000 : ℝ) ≤ 1 - s13sq := by linarith
  have hc13Hi : 1 - s13sq ≤ 9797 / 10000 := by linarith
  have hmb_eq : noMBeta 0 dm21 dm31 s12sq s13sq =
      Real.sqrt ((1 - s13sq) * s12sq * dm21 + s13sq * dm31) := by unfold noMBeta; congr 1; ring
  have hprod1Lo : (9759 / 10000 : ℝ) * (275 / 1000) * (692 / 10000000) ≤ (1 - s13sq) * s12sq * dm21 :=
    mul_le_mul (mul_le_mul hc13Lo hs12Lo (by norm_num) (by linarith)) h21Lo (by norm_num) (by positivity)
  have hprod2Lo : (203 / 10000 : ℝ) * (2463 / 1000000) ≤ s13sq * dm31 :=
    mul_le_mul hs13Lo h31Lo (by norm_num) (by linarith)
  have hprod1Hi : (1 - s13sq) * s12sq * dm21 ≤ (9797 / 10000 : ℝ) * (345 / 1000) * (805 / 10000000) :=
    mul_le_mul (mul_le_mul hc13Hi hs12Hi (by linarith) (by norm_num)) h21Hi (by linarith) (by norm_num)
  have hprod2Hi : s13sq * dm31 ≤ (241 / 10000 : ℝ) * (2606 / 1000000) :=
    mul_le_mul hs13Hi h31Hi (by linarith) (by norm_num)
  have hnumLo : (82 / 10000 : ℝ) ^ 2 <
      (9759 / 10000 : ℝ) * (275 / 1000) * (692 / 10000000) + (203 / 10000 : ℝ) * (2463 / 1000000) := by
    norm_num
  have hnumHi : (9797 / 10000 : ℝ) * (345 / 1000) * (805 / 10000000) +
      (241 / 10000 : ℝ) * (2606 / 1000000) < (95 / 10000 : ℝ) ^ 2 := by norm_num
  have hmbLo : (82 / 10000 : ℝ) < noMBeta 0 dm21 dm31 s12sq s13sq := by
    rw [hmb_eq]; exact lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hmbHi : noMBeta 0 dm21 dm31 s12sq s13sq < (rank2NoMBetaUpperEv : ℝ) := by
    rw [hmb_eq]; unfold rank2NoMBetaUpperEv; push_cast; exact sqrt_lt_of_lt_sq (by norm_num) (by linarith)
  have hm2Lo : (831 / 100000 : ℝ) < Real.sqrt dm21 := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hm2Hi : Real.sqrt dm21 < 898 / 100000 := sqrt_lt_of_lt_sq (by norm_num) (by linarith)
  have hm3Hi : Real.sqrt dm31 < 5105 / 100000 := sqrt_lt_of_lt_sq (by norm_num) (by linarith)
  set a : ℝ := (1 - s13sq) * s12sq * Real.sqrt dm21
  set b : ℝ := s13sq * Real.sqrt dm31
  have haLo : (9759 / 10000 : ℝ) * (275 / 1000) * (831 / 100000) ≤ a :=
    mul_le_mul (mul_le_mul hc13Lo hs12Lo (by norm_num) (by linarith)) hm2Lo.le (by norm_num) (by positivity)
  have haHi : a ≤ (9797 / 10000 : ℝ) * (345 / 1000) * (898 / 100000) :=
    mul_le_mul (mul_le_mul hc13Hi hs12Hi (by linarith) (by norm_num)) hm2Hi.le (Real.sqrt_nonneg _) (by norm_num)
  have hbHi : b ≤ (241 / 10000 : ℝ) * (5105 / 100000) :=
    mul_le_mul hs13Hi hm3Hi.le (Real.sqrt_nonneg _) (by norm_num)
  have htri := norm_real_add_real_mul_cis_bounds (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) α
  have hmbbLo : (9 / 10000 : ℝ) < rank2NoMbb dm21 dm31 s12sq s13sq α := by
    change (9 / 10000 : ℝ) < ‖(a : ℂ) + (b : ℂ) * cis α‖
    have hnum : (9 / 10000 : ℝ) < (9759 / 10000 : ℝ) * (275 / 1000) * (831 / 100000) -
        (241 / 10000 : ℝ) * (5105 / 100000) := by norm_num
    linarith [htri.1]
  have hmbbHi : rank2NoMbb dm21 dm31 s12sq s13sq α < (rank2NoMbbUpperEv : ℝ) := by
    change ‖(a : ℂ) + (b : ℂ) * cis α‖ < (rank2NoMbbUpperEv : ℝ)
    unfold rank2NoMbbUpperEv; push_cast
    have hnum : (9797 / 10000 : ℝ) * (345 / 1000) * (898 / 100000) +
        (241 / 10000 : ℝ) * (5105 / 100000) < 43 / 10000 := by norm_num
    linarith [htri.2]
  refine ⟨⟨hmbLo, hmbHi, ?_⟩, ⟨hmbbLo, hmbbHi, ?_, ?_⟩⟩
  · unfold katrin2025BetaMassBoundEv rank2NoMBetaUpperEv at *; norm_num at *; linarith
  · unfold BelowKamlandZenTight kamlandZen800MbbTightEv rank2NoMbbUpperEv at *; norm_num at *; linarith
  · unfold ClearsKamlandZenBand kamlandZen800MbbPermissiveEv rank2NoMbbUpperEv at *; norm_num at *; linarith

/-- **Rank-2 IO (`m₃ = 0`) Laboratory Clearance vs. `flat ΛCDM` Exclusion:**
Across NuFIT 6.0 `IC24` IO 3σ and every phase `α : ℝ`: `m_β < 0.051 eV < 0.45 eV` (clears KATRIN),
`m_{ββ}(α) ∈ (0.013, 0.051) eV` (clears KamLAND-Zen with destructive-phase minimum at `α = π`
strictly below `0.028 eV`, setting a cosmology-independent `< 0.013 eV` target for ton-scale
`0νββ`), while `0.097 eV < Σm_ν` is excluded only under `flat ΛCDM`. -/
theorem rank2_io_lab_clears_but_lcdm_excluded {dm21 absDm32 s12sq s13sq : ℝ}
    (hIO : MatchesNuFIT60IO3Sigma dm21 absDm32 s12sq s13sq) (α : ℝ) :
    (ioMBeta 0 dm21 absDm32 s12sq s13sq < (rank2IoMBetaUpperEv : ℝ) ∧
      ioMBeta 0 dm21 absDm32 s12sq s13sq < (katrin2025BetaMassBoundEv : ℝ)) ∧
    ((13 / 1000 : ℝ) < rank2IoMbb dm21 absDm32 s12sq s13sq α ∧
      rank2IoMbb dm21 absDm32 s12sq s13sq α < (rank2IoMBetaUpperEv : ℝ) ∧
      ClearsKamlandZenBand (rank2IoMbb dm21 absDm32 s12sq s13sq α) ∧
      rank2IoMbb dm21 absDm32 s12sq s13sq Real.pi < (kamlandZen800MbbTightEv : ℝ)) ∧
    ((ioMassSumLowerEv : ℝ) < ioMassSum 0 dm21 absDm32 ∧
      ¬ (ioMassSum 0 dm21 absDm32 < desiDR2MassSumBoundEv)) := by
  have hLCDM := io_region_excluded_by_desi_dr2 (le_refl 0) hIO
  rcases hIO with ⟨⟨h21Lo, h21Hi⟩, ⟨h32Lo, h32Hi⟩, ⟨hs12Lo, hs12Hi⟩, ⟨hs13Lo, hs13Hi⟩⟩
  have hc13Lo : (9759 / 10000 : ℝ) ≤ 1 - s13sq := by linarith
  have hc13Hi : 1 - s13sq ≤ 9797 / 10000 := by linarith
  have hc12Lo : (655 / 1000 : ℝ) ≤ 1 - s12sq := by linarith
  have hmbHi : ioMBeta 0 dm21 absDm32 s12sq s13sq < (rank2IoMBetaUpperEv : ℝ) := by
    unfold rank2IoMBetaUpperEv; push_cast
    apply sqrt_lt_of_lt_sq (by norm_num)
    have hsimp : (1 - s13sq) * (1 - s12sq) * ((0 : ℝ) ^ 2 + absDm32 - dm21) +
        (1 - s13sq) * s12sq * ((0 : ℝ) ^ 2 + absDm32) + s13sq * (0 : ℝ) ^ 2 =
        (1 - s13sq) * (absDm32 - (1 - s12sq) * dm21) := by ring
    rw [hsimp]
    have hmul : (1 - s13sq) * (absDm32 - (1 - s12sq) * dm21) ≤ 1 * absDm32 :=
      mul_le_mul (by linarith) (by nlinarith) (by nlinarith) (by norm_num)
    linarith [show (2555 / 1000000 : ℝ) < (51 / 1000 : ℝ) ^ 2 by norm_num]
  have hm1Lo : (4822 / 100000 : ℝ) < Real.sqrt (absDm32 - dm21) := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hm2Hi : Real.sqrt absDm32 < 5055 / 100000 := sqrt_lt_of_lt_sq (by norm_num) (by linarith)
  have hm1_le_m2 : Real.sqrt (absDm32 - dm21) ≤ Real.sqrt absDm32 := Real.sqrt_le_sqrt (by linarith)
  set c : ℝ := (1 - s13sq) * (1 - s12sq) * Real.sqrt (absDm32 - dm21)
  set d : ℝ := (1 - s13sq) * s12sq * Real.sqrt absDm32
  have hcLo : (9759 / 10000 : ℝ) * (655 / 1000) * (4822 / 100000) ≤ c :=
    mul_le_mul (mul_le_mul hc13Lo hc12Lo (by norm_num) (by linarith)) hm1Lo.le (by norm_num) (by positivity)
  have hdHi : d ≤ (9797 / 10000 : ℝ) * (345 / 1000) * (5055 / 100000) :=
    mul_le_mul (mul_le_mul hc13Hi hs12Hi (by linarith) (by norm_num)) hm2Hi.le (Real.sqrt_nonneg _) (by norm_num)
  have htri := norm_real_add_real_mul_cis_bounds (by positivity : 0 ≤ c) (by positivity : 0 ≤ d) α
  have hmbbLo : (13 / 1000 : ℝ) < rank2IoMbb dm21 absDm32 s12sq s13sq α := by
    change (13 / 1000 : ℝ) < ‖(c : ℂ) + (d : ℂ) * cis α‖
    have hnum : (13 / 1000 : ℝ) < (9759 / 10000 : ℝ) * (655 / 1000) * (4822 / 100000) -
        (9797 / 10000 : ℝ) * (345 / 1000) * (5055 / 100000) := by norm_num
    linarith [htri.1]
  have hmbbHi : rank2IoMbb dm21 absDm32 s12sq s13sq α < (rank2IoMBetaUpperEv : ℝ) := by
    change ‖(c : ℂ) + (d : ℂ) * cis α‖ < (rank2IoMBetaUpperEv : ℝ)
    unfold rank2IoMBetaUpperEv; push_cast
    have h1 : c ≤ (1 - s13sq) * (1 - s12sq) * Real.sqrt absDm32 :=
      mul_le_mul_of_nonneg_left hm1_le_m2 (by positivity)
    have hcd : c + d ≤ (1 - s13sq) * Real.sqrt absDm32 := by
      linarith [show (1 - s13sq) * (1 - s12sq) * Real.sqrt absDm32 + d =
        (1 - s13sq) * Real.sqrt absDm32 by dsimp only [d]; ring]
    have hprod : (1 - s13sq) * Real.sqrt absDm32 ≤ 1 * (5055 / 100000) :=
      mul_le_mul (by linarith) hm2Hi.le (Real.sqrt_nonneg _) (by norm_num)
    linarith [htri.2]
  have hpi : rank2IoMbb dm21 absDm32 s12sq s13sq Real.pi < (kamlandZen800MbbTightEv : ℝ) := by
    have hd_le_c : d ≤ c := by
      have hnum : (9797 / 10000 : ℝ) * (345 / 1000) * (5055 / 100000) ≤
          (9759 / 10000 : ℝ) * (655 / 1000) * (4822 / 100000) := by norm_num
      linarith
    change ‖(c : ℂ) + (d : ℂ) * cis Real.pi‖ < (kamlandZen800MbbTightEv : ℝ)
    rw [norm_real_add_real_mul_cis_pi hd_le_c]
    have h1 : c ≤ (1 - s13sq) * (1 - s12sq) * Real.sqrt absDm32 :=
      mul_le_mul_of_nonneg_left hm1_le_m2 (by positivity)
    have hdiff : c - d ≤ (1 - s13sq) * (1 - 2 * s12sq) * Real.sqrt absDm32 := by
      linarith [show (1 - s13sq) * (1 - s12sq) * Real.sqrt absDm32 - d =
        (1 - s13sq) * (1 - 2 * s12sq) * Real.sqrt absDm32 by dsimp only [d]; ring]
    have hmul : (1 - s13sq) * (1 - 2 * s12sq) * Real.sqrt absDm32 ≤ 1 * (45 / 100) * (5055 / 100000) :=
      mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
        hm2Hi.le (Real.sqrt_nonneg _) (by norm_num)
    unfold kamlandZen800MbbTightEv; norm_num; linarith
  refine ⟨⟨hmbHi, ?_⟩, ⟨hmbbLo, hmbbHi, ?_, hpi⟩, hLCDM⟩
  · unfold katrin2025BetaMassBoundEv rank2IoMBetaUpperEv at *; norm_num at *; linarith
  · unfold ClearsKamlandZenBand kamlandZen800MbbPermissiveEv rank2IoMBetaUpperEv at *; norm_num at *; linarith

/-! ## 6. KATRIN Direct Dial Constraints & Dirac `SM_3 + 3 ν_R` Clearance -/

/-- **KATRIN Direct Dial Constraint (`rawDirect`) & Dirac `SM_3 + 3 ν_R` Clearance:**
`m_β < 0.45 eV` imposes the direct dial constraints `m₁ < 0.45 eV` (NO) and `m₃ < 0.45 eV` (IO),
while Dirac `SM_3 + 3 ν_R` (`diracMbb = 0`) clears KamLAND-Zen 800 identically. -/
theorem katrin_m1_dial_constraint :
    (∀ m1 dm21 dm31 s12sq s13sq : ℝ,
      0 ≤ m1 → MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq →
      noMBeta m1 dm21 dm31 s12sq s13sq < (katrin2025BetaMassBoundEv : ℝ) →
      m1 < (katrin2025BetaMassBoundEv : ℝ)) ∧
    (∀ m3 dm21 absDm32 s12sq s13sq : ℝ,
      0 ≤ m3 → MatchesNuFIT60IO3Sigma dm21 absDm32 s12sq s13sq →
      ioMBeta m3 dm21 absDm32 s12sq s13sq < (katrin2025BetaMassBoundEv : ℝ) →
      m3 < (katrin2025BetaMassBoundEv : ℝ)) ∧
    (BelowKamlandZenTight diracMbb ∧ ClearsKamlandZenBand diracMbb) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m1 dm21 dm31 s12sq s13sq hm1 hNO hK
    rcases hNO with ⟨⟨h21Lo, _⟩, ⟨h31Lo, _⟩, ⟨hs12Lo, _⟩, ⟨hs13Lo, hs13Hi⟩⟩
    have hge : m1 ^ 2 ≤ (1 - s13sq) * (1 - s12sq) * m1 ^ 2 +
        (1 - s13sq) * s12sq * (m1 ^ 2 + dm21) + s13sq * (m1 ^ 2 + dm31) := by
      have h1 : 0 ≤ (1 - s13sq) * s12sq * dm21 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h2 : 0 ≤ s13sq * dm31 := mul_nonneg (by linarith) (by linarith)
      linarith [show (1 - s13sq) * (1 - s12sq) * m1 ^ 2 +
        (1 - s13sq) * s12sq * (m1 ^ 2 + dm21) + s13sq * (m1 ^ 2 + dm31) =
        m1 ^ 2 + (1 - s13sq) * s12sq * dm21 + s13sq * dm31 by ring]
    have hm1_le : m1 ≤ noMBeta m1 dm21 dm31 s12sq s13sq := by
      have hsq := Real.sqrt_le_sqrt hge; rwa [Real.sqrt_sq hm1] at hsq
    linarith
  · intro m3 dm21 absDm32 s12sq s13sq hm3 hIO hK
    rcases hIO with ⟨⟨_, h21Hi⟩, ⟨h32Lo, _⟩, ⟨hs12Lo, hs12Hi⟩, ⟨_, hs13Hi⟩⟩
    have hge : m3 ^ 2 ≤ (1 - s13sq) * (1 - s12sq) * (m3 ^ 2 + absDm32 - dm21) +
        (1 - s13sq) * s12sq * (m3 ^ 2 + absDm32) + s13sq * m3 ^ 2 := by
      have h1 : 0 ≤ (1 - s13sq) * (absDm32 - (1 - s12sq) * dm21) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith [show (1 - s13sq) * (1 - s12sq) * (m3 ^ 2 + absDm32 - dm21) +
        (1 - s13sq) * s12sq * (m3 ^ 2 + absDm32) + s13sq * m3 ^ 2 =
        m3 ^ 2 + (1 - s13sq) * (absDm32 - (1 - s12sq) * dm21) by ring]
    have hm3_le : m3 ≤ ioMBeta m3 dm21 absDm32 s12sq s13sq := by
      have hsq := Real.sqrt_le_sqrt hge; rwa [Real.sqrt_sq hm3] at hsq
    linarith
  · unfold BelowKamlandZenTight ClearsKamlandZenBand diracMbb
      kamlandZen800MbbTightEv kamlandZen800MbbPermissiveEv
    norm_num

/-! ## 7. Outside-the-Menu Two-Zero Majorana Flavor Textures (`A₁` and `A₂`) -/

/-- **Outside-the-Menu Flavor-Texture Summary (`A₁` and `A₂`):**
Packages `a1_desi_dr2_sliver_fraction` (`A₁`: DESI DR2 sliver `(0.0631, 0.0642) eV`, `> 88%` cut)
and `a2_desi_dr2_sliver_fraction` (`A₂`: DESI DR2 sliver `(0.0625, 0.0642) eV`, `> 81%` cut) as
outside-the-menu flavor-texture ansätze predicting `m_{ββ} = ‖M_{ee}‖ = 0` identically. -/
theorem flavor_textures_a1_a2_outside_menu_summary :
    ((∀ y ∈ A1PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
        (631 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv) ∧
      ((88 / 100 : ℝ) < (724 / 10000 - desiDR2MassSumBoundEv) / (724 / 10000 - 631 / 10000)) ∧
      (a1DR2PhysWitness ∈ A1PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a1DR2PhysWitness)) ∧
    ((∀ y ∈ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
        (625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv) ∧
      ((81 / 100 : ℝ) < (716 / 10000 - desiDR2MassSumBoundEv) / (716 / 10000 - 625 / 10000)) ∧
      (a2DR2PhysWitness ∈ A2PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a2DR2PhysWitness)) ∧
    (∀ y ∈ A1PhysicalLocus ∪ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
      (625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv ∧
      ‖a1MEE y‖ = 0 ∧ BelowKamlandZenTight ‖a1MEE y‖ ∧ ClearsKamlandZenBand ‖a1MEE y‖) := by
  have hA1 := a1_desi_dr2_sliver_fraction
  have hA2 := a2_desi_dr2_sliver_fraction
  have hBoth := both_surviving_twoZero_sharp_windows_and_desi_dr2
  refine ⟨⟨hA1.1, hA1.2.1.2.2, hA1.2.2.1, hA1.2.2.2.1⟩,
    ⟨hA2.1, hA2.2.1.2.2, hA2.2.2.1, hA2.2.2.2.1⟩, ?_⟩
  intro y hy hDR2
  obtain ⟨hLo, hHi, hMbb⟩ := hBoth.2.2.2.2.2.2 y hy hDR2
  refine ⟨hLo, hHi, hMbb, ?_, ?_⟩
  · rw [hMbb]; unfold BelowKamlandZenTight kamlandZen800MbbTightEv; norm_num
  · rw [hMbb]; unfold ClearsKamlandZenBand kamlandZen800MbbPermissiveEv; norm_num

end
end EverythingIsALie.Foundations
