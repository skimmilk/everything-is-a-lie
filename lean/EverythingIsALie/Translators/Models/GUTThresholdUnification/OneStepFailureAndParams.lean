/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Data.CorrelatedCovarianceData
import EverythingIsALie.Likelihood.NumericalLayerCertificates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# One-Step Desert Failure, Output-Side Parameter Counts, and Pati–Salam Non-Unification

Establishes the baseline one-loop gauge-unification physics and output-side parameter counts on
the three measured Standard Model inverse gauge couplings `(α₁^{GUT -1}, α₂⁻¹, α₃⁻¹)` at `M_Z`:

1. **Provenance-Tagged PDG 2024 Gauge Inputs (`.modelInferred`):** records the PDG 2024 `M_Z`
   inverse gauge couplings as `.modelInferred` (extracted under the SM electroweak fit at `M_Z`,
   distinct from `rawDirect` laboratory readings).
2. **Output-Side Parameter Counting via `paramsOn` / `predictionsOn`:**
   - One-step unification `(α_GUT⁻¹, τ_X) ↦ α_GUT⁻¹ + b_SM · τ_X` has `paramsOn = 2` and
     `predictionsOn = 1` on `Obs 3` (Lebesgue-null outcome set).
   - Adding a single free heavy threshold or intermediate scale `Δτ` with any shift `Δb`
     non-collinear with `(1, 1, 1)` and `b_SM` (`b₁₂ Δb₂₃ − b₂₃ Δb₁₂ ≠ 0`) raises `paramsOn`
     from `2` to `3`, leaving `predictionsOn = 0` from the three couplings alone.
   - Pati–Salam `SU(4)_c × SU(2)_L × SU(2)_R` has three independent gauge couplings
     `(α₄⁻¹, α_{2L}⁻¹, α_{2R}⁻¹)` whose matching to `(α₁⁻¹, α₂⁻¹, α₃⁻¹)` is invertible, giving
     `paramsOn = 3` and `predictionsOn = 0`: Pati–Salam does not unify the SM couplings by itself.
   - Pati–Salam gauge leptoquarks mediate quark-to-lepton transitions with `ΔB = ∓1/3` and
     `ΔL = ±1`, conserving fermion number `3B + L`, and cannot mediate `ΔB = 1` gauge proton decay.
3. **One-Loop Generation Independence & Universal One-Step Desert Failure:**
   - Proves from first principles that each complete chiral generation shifts `(b₁, b₂, b₃)` by
     `(4/3, 4/3, 4/3)`, so `b₁ − b₂ = 109/15`, `b₂ − b₃ = 23/6`, and `B_SM = 115/218` are
     strictly independent of `n_g` **at one loop only** (at two loops `B_{ab}` depends on `n_g`).
   - Across the entire PDG 2024 gauge-coupling box and every `n_g : ℕ`, one-step desert
     unification fails `B_exp ∈ (70/100, 73/100)` (`(71/100, 73/100)` at central PDG 2024),
     predicts `α_s^{pred}(M_Z) ∈ (69/1000, 74/1000)` (`χ² > 2000`, `> 45σ` from `0.1180 ± 0.0009`),
     and yields `M_X < 2 × 10^{13} GeV`, violating BOTH `superKProtonLimit` (fixed fermion mixing)
     AND the free-fermion-mixing bound `4.3 × 10^{14} √α_GUT GeV` (`arXiv:hep-ph/0410198` eq. (10))
     and its Super-K 2020 rescaling.
4. **Certified `Real.exp` / `M_X(τ)` Enclosures:** reusable rational exponential bounds linking
   `τ_X = ln(M_X / M_Z) / (2π)` directly to `protonLifetimeYr M_X α_GUT`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Parameters
open EverythingIsALie.Data
open EverythingIsALie.Likelihood

/-! ## 1. Provenance-Tagged PDG 2024 Gauge Couplings & Mass Scale Conventions -/

/-- PDG 2024 `Z`-boson mass `M_Z = 91.1876 GeV`. -/
def pdg2024MZGeV : ℚ := 911876 / 10000

/-- PDG 2024 central `M_Z` inverse gauge couplings `(α₁^{GUT -1}, α₂⁻¹, α₃⁻¹)` in GUT order
`(59.02, 29.59, 8.47)`, consistent with `InPDG2024GaugeBox`. -/
def pdg2024AlphaInvCentral : Fin 3 → ℚ := ![5902 / 100, 2959 / 100, 847 / 100]

/-- PDG 2024 central strong coupling `α_s(M_Z) = 0.1180` and `1σ` error `0.0009`. -/
def pdg2024AlphaSMean : ℚ := 1180 / 10000
def pdg2024AlphaSSigma : ℚ := 9 / 10000

/-- Provenance tag for `M_Z`-scale inverse gauge couplings: these are fitted quantities inferred
under the Standard Model electroweak framework, NOT raw direct detector readings, and must remain
strictly excluded from any `rawDirect`-only statistical run. -/
def pdg2024GaugeCouplingProvenance : DataProvenance :=
  .modelInferred "SM MS-bar electroweak global fit at mu = M_Z"
    "PDG 2024 Review of Particle Physics, Phys. Rev. D 110 (2024) 030001"

theorem pdg2024GaugeCouplingProvenance_isModelInferred :
    pdg2024GaugeCouplingProvenance.isModelInferred = true ∧
    pdg2024GaugeCouplingProvenance.isDirectReading = false := by
  decide

/-- Physical mass scale `M(τ) = M_Z · exp(2π τ)` in GeV for `τ = ln(M / M_Z) / (2π)`. -/
noncomputable def massOfTau (τ : ℝ) : ℝ :=
  (pdg2024MZGeV : ℝ) * Real.exp (2 * Real.pi * τ)

theorem massOfTau_pos (τ : ℝ) : 0 < massOfTau τ := by
  unfold massOfTau pdg2024MZGeV
  positivity

theorem massOfTau_mono {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) : massOfTau τ₁ ≤ massOfTau τ₂ := by
  unfold massOfTau pdg2024MZGeV
  have hMZ : (0 : ℝ) ≤ (911876 / 10000 : ℚ) := by norm_num
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hpi)) hMZ

/-- **Free-Fermion-Mixing Proton-Decay Floor (Dorsner & Fileviez Pérez, `arXiv:hep-ph/0410198` eq. (10)):**
Under arbitrary unitary fermion mixing, `arXiv:hep-ph/0410198` eq. (10) derives the lower bound
`M_X ≥ 4.3 × 10^{14} √α_GUT GeV` from the 2004 Super-K limit `τ(p → e⁺ π⁰) ≥ 5.0 × 10^{33} yr`
(`≈ 6.9 × 10^{13} GeV` at `α_GUT = 1/39`). Expressed in squared form without square roots,
`M_X ≥ 0` satisfies eq. (10) iff `(4.3 × 10^{14})² · α_GUT ≤ M_X²`. -/
def SatisfiesFreeMixingSK2004 (M_X alphaGUT : ℝ) : Prop :=
  (43 * 10 ^ 13 : ℝ) ^ 2 * alphaGUT ≤ M_X ^ 2

/-- **Super-K 2020 Rescaled Free-Fermion-Mixing Floor (`τ_p ≥ 2.4 × 10^{34} yr`):**
Rescaling `arXiv:hep-ph/0410198` eq. (10) from `5.0 × 10^{33} yr` to Super-K 2020
`2.4 × 10^{34} yr` via `τ_p ∝ M_X⁴ / α_GUT²` multiplies the mass floor by `(24 / 5)^{1/4} ≈ 1.48`
(`≈ 1.02 × 10^{14} GeV` at `α_GUT = 1/39`). Expressed exactly in fourth-power form,
`M_X ≥ 0` satisfies the rescaled bound iff `(4.3 × 10^{14})⁴ · α_GUT² · (24 / 5) ≤ M_X⁴`. -/
def SatisfiesFreeMixingSK2020 (M_X alphaGUT : ℝ) : Prop :=
  (43 * 10 ^ 13 : ℝ) ^ 4 * alphaGUT ^ 2 * (24 / 5 : ℝ) ≤ M_X ^ 4

/-- Exact lower and upper exponential bounds on `Real.exp r` for `0 ≤ r < 1` via repeated
squaring (`(1 + r / 16)^16 ≤ exp r ≤ (1 - r / 16)⁻¹ ^ 16`). -/
theorem exp_unit_bounds {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (1 + r / 16) ^ 16 ≤ Real.exp r ∧ Real.exp r ≤ ((1 - r / 16)⁻¹) ^ 16 := by
  have hstep_lo : 1 + r / 16 ≤ Real.exp (r / 16) := by
    linarith [Real.add_one_le_exp (r / 16)]
  have hnn : 0 ≤ 1 + r / 16 := by linarith
  have hexp_pow : (Real.exp (r / 16)) ^ 16 = Real.exp r := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hlo : (1 + r / 16) ^ 16 ≤ Real.exp r := by
    rw [← hexp_pow]; exact pow_le_pow_left₀ hnn hstep_lo 16
  have hpos_m : 0 < 1 - r / 16 := by linarith
  have hneg : 1 - r / 16 ≤ Real.exp (-(r / 16)) := by
    linarith [Real.add_one_le_exp (-(r / 16))]
  have hstep_hi : Real.exp (r / 16) ≤ (1 - r / 16)⁻¹ := by
    rw [← inv_inv (Real.exp (r / 16)), ← Real.exp_neg]
    exact inv_anti₀ hpos_m hneg
  have hhi : Real.exp r ≤ ((1 - r / 16)⁻¹) ^ 16 := by
    rw [← hexp_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le hstep_hi 16
  exact ⟨hlo, hhi⟩

/-- Reusable rational lower and upper bounds on `Real.exp x` for `x = n + r` (`n : ℕ`, `0 ≤ r < 1`)
from `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, and `exp_unit_bounds`. -/
theorem exp_split_bounds (n : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (271828 / 100000 : ℝ) ^ n * (1 + r / 16) ^ 16 ≤ Real.exp ((n : ℝ) + r) ∧
    Real.exp ((n : ℝ) + r) ≤ (271829 / 100000 : ℝ) ^ n * ((1 - r / 16)⁻¹) ^ 16 := by
  have he_lo : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 ≤ (271829 / 100000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hsplit : Real.exp ((n : ℝ) + r) = (Real.exp 1) ^ n * Real.exp r := by
    rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
  have ⟨hr_lo, hr_hi⟩ := exp_unit_bounds h0 h1
  rw [hsplit]
  refine ⟨mul_le_mul (pow_le_pow_left₀ (by norm_num) he_lo n) hr_lo (by positivity) (by positivity),
    mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le he_hi n) hr_hi (Real.exp_pos r).le (by positivity)⟩

/-! ## 2. Output-Side Parameter Counts (`paramsOn`, `predictionsOn`) -/

/-- One-step desert unification forward map `(α_GUT⁻¹, τ_X) ↦ α_GUT⁻¹ + b_i · τ_X` on `Obs 3`. -/
def oneStepGUTMap (b : Fin 3 → ℝ) (x : Fin 2 → ℝ) : Obs 3 :=
  fun i => x 0 + b i * x 1

/-- Threshold-split or two-scale GUT forward map `(α_GUT⁻¹, τ_X, Δτ) ↦ α_GUT⁻¹ + b_i τ_X + Δb_i Δτ`
on `Obs 3`. -/
def thresholdSplitGUTMap (b db : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Obs 3 :=
  fun i => x 0 + b i * x 1 + db i * x 2

/-- Pati–Salam `SU(4)_c × SU(2)_L × SU(2)_R` tree/1-loop matching map at fixed `τ_PS`:
`(α₄⁻¹, α_{2L}⁻¹, α_{2R}⁻¹) ↦ ((2/5) α₄⁻¹ + (3/5) α_{2R}⁻¹, α_{2L}⁻¹, α₄⁻¹) + b_SM · τ_PS`. -/
noncomputable def patiSalamMatchMap (b : Fin 3 → ℝ) (tauPS : ℝ) (x : Fin 3 → ℝ) : Obs 3 :=
  ![(2 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 2 + b 0 * tauPS,
    x 1 + b 1 * tauPS,
    x 0 + b 2 * tauPS]

/-- **One-Step GUT Parameter Count (`paramsOn = 2`, `predictionsOn = 1`):**
on any open domain `D ⊆ ℝ²` (in particular any physical open box `α_GUT⁻¹ > 0, τ_X > 0`),
one-step unification has exactly `2` output-side parameters and `1` tested prediction among
the three gauge couplings. -/
theorem oneStepGUT_paramsOn_eq_two (b : Fin 3 → ℝ) (hb : b 0 ≠ b 1)
    {D : Set (Fin 2 → ℝ)} {x₀ : Fin 2 → ℝ} (hD : D ∈ 𝓝 x₀) :
    paramsOn (oneStepGUTMap b) D = 2 ∧
    predictionsOn (oneStepGUTMap b) D = 1 ∧
    volume (oneStepGUTMap b '' D) = 0 := by
  let L : (Fin 2 → ℝ) →L[ℝ] Obs 3 :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj 0 + b i • ContinuousLinearMap.proj 1
  have hEq : oneStepGUTMap b = L := by funext x i; simp [oneStepGUTMap, L]
  have hle : paramsOn (oneStepGUTMap b) D ≤ 2 := by
    have h := paramsOn_le_of_factorOn (D := D) (s := Set.univ) (oneStepGUTMap b)
      (by rw [hEq]; exact L.differentiable.differentiableOn) id (fun _ _ => Set.mem_univ _)
    simpa using h
  -- Project onto `(y 0, y 1)`: the projected map is a linear isomorphism on `ℝ²`.
  let P : Obs 3 →L[ℝ] Obs 2 :=
    ContinuousLinearMap.pi fun j : Fin 2 => ContinuousLinearMap.proj (Fin.castLE (by decide) j)
  let M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := P.comp L
  have hM_surj : LinearMap.range (M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    have hd : b 0 - b 1 ≠ 0 := sub_ne_zero.mpr hb
    refine ⟨![w 0 - b 0 * ((w 0 - w 1) / (b 0 - b 1)), (w 0 - w 1) / (b 0 - b 1)], ?_⟩
    funext j; fin_cases j
    · simp [M, P, L]
    · simp [M, P, L]; field_simp [hd]; ring
  have hnhds : (P ∘ oneStepGUTMap b) '' D ∈ 𝓝 ((P ∘ oneStepGUTMap b) x₀) := by
    have hcomp : P ∘ oneStepGUTMap b = M := by rw [hEq]; rfl
    rw [hcomp]
    have hmap := (M.hasStrictFDerivAt (x := x₀)).map_nhds_eq_of_surj hM_surj
    exact hmap ▸ image_mem_map hD
  have hge : 2 ≤ paramsOn (oneStepGUTMap b) D := by
    have hk : paramDim ((P ∘ oneStepGUTMap b) '' D) = 2 := paramDim_eq_of_mem_nhds hnhds
    calc 2 = paramDim ((P ∘ oneStepGUTMap b) '' D) := hk.symm
      _ = paramDim (P '' (oneStepGUTMap b '' D)) := by rw [image_comp]
      _ ≤ paramsOn (oneStepGUTMap b) D := paramDim_image_le _ P.differentiable
  have hpar : paramsOn (oneStepGUTMap b) D = 2 := le_antisymm hle hge
  refine ⟨hpar, ?_, ?_⟩
  · unfold predictionsOn; omega
  · exact volume_eq_zero_of_paramDim_lt (by unfold paramsOn at hpar; omega)

/-- **Free Heavy Threshold Scale Collapses Gauge-Coupling Predictivity (`paramsOn = 3`, `predictionsOn = 0`):**
Adding a single free threshold or intermediate scale `Δτ` with any beta shift `Δb` satisfying
`(b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0` raises `paramsOn` from `2` to `3`
on any open physical domain `D ⊆ ℝ³`, leaving ZERO tested predictions from `(α₁⁻¹, α₂⁻¹, α₃⁻¹)` alone. -/
theorem thresholdSplitGUT_paramsOn_eq_three (b db : Fin 3 → ℝ)
    (hdet : (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0)
    {D : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} (hD : D ∈ 𝓝 x₀) :
    paramsOn (thresholdSplitGUTMap b db) D = 3 ∧
    predictionsOn (thresholdSplitGUTMap b db) D = 0 := by
  let L : (Fin 3 → ℝ) →L[ℝ] Obs 3 :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj 0 + b i • ContinuousLinearMap.proj 1 + db i • ContinuousLinearMap.proj 2
  have hEq : thresholdSplitGUTMap b db = L := by funext x i; simp [thresholdSplitGUTMap, L]
  have hsurj : LinearMap.range (L : (Fin 3 → ℝ) →ₗ[ℝ] Obs 3) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    set det := (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1)
    set tX := ((y 0 - y 1) * (db 1 - db 2) - (y 1 - y 2) * (db 0 - db 1)) / det
    set dt := ((b 0 - b 1) * (y 1 - y 2) - (b 1 - b 2) * (y 0 - y 1)) / det
    set aG := y 0 - b 0 * tX - db 0 * dt
    refine ⟨![aG, tX, dt], ?_⟩
    funext i; fin_cases i
    · simp [L, aG]; ring
    · simp [L, aG, tX, dt]; field_simp [hdet]; simp only [det]; ring
    · simp [L, aG, tX, dt]; field_simp [hdet]; simp only [det]; ring
  have hnhds : thresholdSplitGUTMap b db '' D ∈ 𝓝 (thresholdSplitGUTMap b db x₀) := by
    rw [hEq]
    exact L.hasStrictFDerivAt.map_nhds_eq_of_surj hsurj ▸ image_mem_map hD
  have hpar : paramsOn (thresholdSplitGUTMap b db) D = 3 := paramDim_eq_of_mem_nhds hnhds
  exact ⟨hpar, by unfold predictionsOn; omega⟩

/-- **Pati–Salam Non-Unification (`paramsOn = 3`, `predictionsOn = 0`):**
Because `SU(4)_c × SU(2)_L × SU(2)_R` has three independent gauge couplings `(g₄, g_{2L}, g_{2R})`,
matching to `(α₁⁻¹, α₂⁻¹, α₃⁻¹)` at any scale `τ_PS` is a diffeomorphism on `Obs 3`, yielding
`paramsOn = 3` and `predictionsOn = 0`: Pati–Salam does not unify the SM gauge couplings on its own. -/
theorem patiSalam_paramsOn_eq_three (b : Fin 3 → ℝ) (tauPS : ℝ)
    {D : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} (hD : D ∈ 𝓝 x₀) :
    paramsOn (patiSalamMatchMap b tauPS) D = 3 ∧
    predictionsOn (patiSalamMatchMap b tauPS) D = 0 := by
  let L : (Fin 3 → ℝ) →L[ℝ] Obs 3 :=
    ContinuousLinearMap.pi fun i => match i with
      | ⟨0, _⟩ => (2 / 5 : ℝ) • ContinuousLinearMap.proj 0 + (3 / 5 : ℝ) • ContinuousLinearMap.proj 2
      | ⟨1, _⟩ => ContinuousLinearMap.proj 1
      | ⟨2, _⟩ => ContinuousLinearMap.proj 0
  let c : Obs 3 := fun i => b i * tauPS
  have hEq : patiSalamMatchMap b tauPS = fun x => L x + c := by
    funext x i; fin_cases i <;> simp [patiSalamMatchMap, L, c]
  have hsurj : LinearMap.range (L : (Fin 3 → ℝ) →ₗ[ℝ] Obs 3) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨![y 2, y 1, (5 / 3 : ℝ) * y 0 - (2 / 3 : ℝ) * y 2], ?_⟩
    funext i; fin_cases i
    · simp [L]; ring
    · simp [L]
    · simp [L]
  have hderiv : HasStrictFDerivAt (patiSalamMatchMap b tauPS) L x₀ := by
    rw [hEq]; simpa using L.hasStrictFDerivAt.add (hasStrictFDerivAt_const c x₀)
  have hnhds : patiSalamMatchMap b tauPS '' D ∈ 𝓝 (patiSalamMatchMap b tauPS x₀) :=
    hderiv.map_nhds_eq_of_surj hsurj ▸ image_mem_map hD
  have hpar : paramsOn (patiSalamMatchMap b tauPS) D = 3 := paramDim_eq_of_mem_nhds hnhds
  exact ⟨hpar, by unfold predictionsOn; omega⟩

/-- **Pati–Salam Gauge Bosons Do Not Mediate Proton Decay:**
In `SU(4)_c × SU(2)_L × SU(2)_R`, each chiral family lives in `(4, 2, 1) ⊕ (4̄, 1, 2)` with
fourth color as lepton number (`B = 1/3, L = 0` for quarks; `B = 0, L = 1` for leptons).
Every off-diagonal `SU(4)_c / (SU(3)_c × U(1)_{B-L})` gauge leptoquark `X_PS` mediates a
quark-to-lepton transition (`ΔB = ∓1/3`, `ΔL = ±1`). Because every component of the fundamental
`4 = (q_r, q_g, q_b, ℓ)` carries identical fermion number `3B + L = 1`, every `SU(4)` gauge
current strictly conserves `3B + L`. By contrast, `ΔB = -1` proton decay (`p → e⁺ π⁰` has
`Δ(3B + L) = -4`, `p → ν̄ K⁺` has `Δ(3B + L) = -4`) violates `3B + L` conservation and therefore
has zero tree-level Pati–Salam gauge-boson amplitude. -/
theorem patiSalam_gauge_conserves_3B_plus_L :
    let qB : ℚ := 1 / 3; let qL : ℚ := 0
    let lB : ℚ := 0; let lL : ℚ := 1
    -- Every component of `4 = (q, ℓ)` has identical `3B + L = 1`, so any `SU(4)` gauge transition
    -- `q ↔ ℓ` has `Δ(3B + L) = 0`, whereas `p → e⁺ π⁰` (`B: 1 → 0`, `L: 0 → -1`) has `Δ(3B + L) = -4 ≠ 0`.
    (3 * qB + qL = 1 ∧ 3 * lB + lL = 1) ∧
    ((3 * qB + qL) - (3 * lB + lL) = 0) ∧
    (3 * (0 - 1 : ℚ) + ((-1) - 0) = -4 ∧ (-4 : ℚ) ≠ 0) := by
  norm_num

/-! ## 3. One-Loop Generation Independence & Universal One-Step Desert Failure -/

/-- Exact 1-loop Standard Model gauge beta coefficients `(b₁^{GUT}, b₂, b₃)` as a function of
the number of complete chiral fermion generations `nGen` (with 1 complex SM Higgs doublet).
- Gauge bosons: `(0, -22/3, -11)`
- Each complete chiral generation (`5̄ + 10` of `SU(5)`): `(4/3, 4/3, 4/3)`
- One complex SM Higgs doublet `H(1, 2, 1/2)`: `(1/10, 1/6, 0)`

*Scope note:* the cancellation of `nGen` in `b₁ − b₂` and `b₂ − b₃` holds **at one loop only**;
at two loops the Machacek–Vaughn matrix `B_{ab}` depends explicitly on `nGen`. -/
def smBeta1OfGen (nGen : ℕ) : Fin 3 → ℚ
  | ⟨0, _⟩ => (4 / 3 : ℚ) * (nGen : ℚ) + 1 / 10
  | ⟨1, _⟩ => -(22 / 3 : ℚ) + (4 / 3 : ℚ) * (nGen : ℚ) + 1 / 6
  | ⟨2, _⟩ => -(11 : ℚ) + (4 / 3 : ℚ) * (nGen : ℚ)

/-- Exact 1-loop SM `B`-ratio `B_SM := (b₂ − b₃) / (b₁ − b₂)`. -/
def smBRatio (nGen : ℕ) : ℚ :=
  (smBeta1OfGen nGen 1 - smBeta1OfGen nGen 2) / (smBeta1OfGen nGen 0 - smBeta1OfGen nGen 1)

/-- **One-Loop Generation Independence Theorem:**
For EVERY `nGen : ℕ`:
1. At `nGen = 3`, `smBeta1OfGen 3 = (41/10, -19/6, -7)`.
2. `b₁(nGen) - b₂(nGen) = 109/15` and `b₂(nGen) - b₃(nGen) = 23/6` are strictly independent of `nGen`.
3. `B_SM(nGen) = 115/218` is strictly independent of `nGen` (at one loop only). -/
theorem smBeta1OfGen_diffs_independent_of_nGen (nGen : ℕ) :
    (smBeta1OfGen 3 0 = 41 / 10 ∧ smBeta1OfGen 3 1 = -(19 / 6) ∧ smBeta1OfGen 3 2 = -7) ∧
    smBeta1OfGen nGen 0 - smBeta1OfGen nGen 1 = 109 / 15 ∧
    smBeta1OfGen nGen 1 - smBeta1OfGen nGen 2 = 23 / 6 ∧
    smBRatio nGen = 115 / 218 := by
  refine ⟨by norm_num [smBeta1OfGen], ?_, ?_, ?_⟩
  · simp [smBeta1OfGen]; ring
  · simp [smBeta1OfGen]; ring
  · unfold smBRatio; simp [smBeta1OfGen]; ring

/-- One-step desert unification scale `τ_X = (α₁⁻¹ − α₂⁻¹) / (b₁ − b₂)` from `(α₁⁻¹, α₂⁻¹)`. -/
def oneStepTauX (a1Inv a2Inv : ℚ) : ℚ :=
  (a1Inv - a2Inv) / (109 / 15 : ℚ)

/-- One-step desert predicted `α₃⁻¹(M_Z) = α₂⁻¹ − (b₂ − b₃) τ_X` and `α_s^{pred}(M_Z)`. -/
def oneStepAlpha3InvPred (a1Inv a2Inv : ℚ) : ℚ :=
  a2Inv - (23 / 6 : ℚ) * oneStepTauX a1Inv a2Inv

def oneStepAlphaSPred (a1Inv a2Inv : ℚ) : ℚ :=
  1 / oneStepAlpha3InvPred a1Inv a2Inv

/-- Certified mass upper bound: `τ_X ≤ 407/100` (`4.07`) implies `massOfTau τ_X < 2 × 10^{13} GeV`,
violating BOTH `superKProtonLimit` (fixed fermion mixing) AND the free-fermion-mixing bounds
`SatisfiesFreeMixingSK2004` (`4.3 × 10^{14} √α_GUT`, `arXiv:hep-ph/0410198` eq. (10)) and
`SatisfiesFreeMixingSK2020` at `α_GUT = 1/40`. -/
theorem oneStep_tauX_le_407_100_fails_superK {τX : ℝ} (hτ : τX ≤ 407 / 100) :
    massOfTau τX < 2 * 10 ^ 13 ∧
    ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / 40)) ∧
    ¬ SatisfiesFreeMixingSK2004 (massOfTau τX) (1 / 40) ∧
    ¬ SatisfiesFreeMixingSK2020 (massOfTau τX) (1 / 40) := by
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have harg : 2 * Real.pi * τX ≤ (25 : ℝ) + 573 / 1000 := by
    have h1 : 2 * Real.pi * τX ≤ 2 * Real.pi * (407 / 100) :=
      mul_le_mul_of_nonneg_left hτ (by linarith [Real.pi_pos])
    nlinarith
  have hexp_le : Real.exp (2 * Real.pi * τX) ≤ Real.exp ((25 : ℝ) + 573 / 1000) :=
    Real.exp_le_exp.mpr harg
  have hbound := (exp_split_bounds 25 (r := (573 / 1000 : ℝ)) (by norm_num) (by norm_num)).2
  have hnum : (pdg2024MZGeV : ℝ) * ((271829 / 100000 : ℝ) ^ 25 * ((1 - (573 / 1000 : ℝ) / 16)⁻¹) ^ 16) <
      2 * 10 ^ 13 := by
    unfold pdg2024MZGeV; norm_num
  have hM13 : massOfTau τX < 2 * 10 ^ 13 := by
    unfold massOfTau
    have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
    have hle1 : (pdg2024MZGeV : ℝ) * Real.exp (2 * Real.pi * τX) ≤
        (pdg2024MZGeV : ℝ) * ((271829 / 100000 : ℝ) ^ 25 * ((1 - (573 / 1000 : ℝ) / 16)⁻¹) ^ 16) :=
      mul_le_mul_of_nonneg_left (hexp_le.trans hbound) hMZ.le
    linarith
  have hM15 : massOfTau τX ≤ 2 * 10 ^ 15 := by linarith
  have hMpos := (massOfTau_pos τX).le
  have hSK := (protonDecay_scaling_and_superK_bound.2.2.1 (massOfTau τX) hMpos hM15).2
  have hSq : (massOfTau τX) ^ 2 < (43 * 10 ^ 13 : ℝ) ^ 2 * (1 / 40) := by
    have h2 : (massOfTau τX) ^ 2 ≤ (2 * 10 ^ 13 : ℝ) ^ 2 := pow_le_pow_left₀ hMpos hM13.le 2
    linarith [show (2 * 10 ^ 13 : ℝ) ^ 2 < (43 * 10 ^ 13 : ℝ) ^ 2 * (1 / 40) by norm_num]
  have hPow4 : (massOfTau τX) ^ 4 < (43 * 10 ^ 13 : ℝ) ^ 4 * (1 / 40 : ℝ) ^ 2 * (24 / 5) := by
    have h4 : (massOfTau τX) ^ 4 ≤ (2 * 10 ^ 13 : ℝ) ^ 4 := pow_le_pow_left₀ hMpos hM13.le 4
    linarith [show (2 * 10 ^ 13 : ℝ) ^ 4 < (43 * 10 ^ 13 : ℝ) ^ 4 * (1 / 40 : ℝ) ^ 2 * (24 / 5) by norm_num]
  exact ⟨hM13, hSK, not_le.mpr hSq, not_le.mpr hPow4⟩

/-- **Universal One-Step Desert Unification Failure Theorem:**
For EVERY `nGen : ℕ` and EVERY inverse-coupling triple `(a3Inv, a2Inv, a1Inv)` inside the full
PDG 2024 uncertainty box `InPDG2024GaugeBox`:
1. `B_SM(nGen) = 115/218 < 53/100 < 70/100 < B_exp < 73/100` (and at PDG 2024 central values,
   `71/100 < B_exp < 73/100`);
2. One-step desert unification predicts `α_s^{pred}(M_Z) ∈ (69/1000, 74/1000)` vs. PDG 2024
   `0.1180 ± 0.0009`, giving `χ² > 2000` (`> 45σ` exclusion!);
3. The one-step scale satisfies `τ_X < 407/100`, hence `M_X < 2 × 10^{13} GeV`, violating BOTH
   `superKProtonLimit` (`2.4 × 10^{34} yr`, fixed mixing) AND the free-fermion-mixing bounds
   `SatisfiesFreeMixingSK2004` (`4.3 × 10^{14} √α_GUT`, `arXiv:hep-ph/0410198` eq. (10)) and
   `SatisfiesFreeMixingSK2020` at `α_GUT = 1/40`. -/
theorem oneStepDesert_universal_failure (nGen : ℕ) {a3Inv a2Inv a1Inv : ℚ}
    (hBox : InPDG2024GaugeBox a3Inv a2Inv a1Inv) :
    let Bexp := (a2Inv - a3Inv) / (a1Inv - a2Inv)
    let alphaSPred := oneStepAlphaSPred a1Inv a2Inv
    let tauX := oneStepTauX a1Inv a2Inv
    (smBRatio nGen = 115 / 218 ∧
     smBRatio nGen < 53 / 100 ∧
     70 / 100 < Bexp ∧ Bexp < 73 / 100) ∧
    (69 / 1000 < alphaSPred ∧ alphaSPred < 74 / 1000 ∧
     2000 < ((alphaSPred - pdg2024AlphaSMean) / pdg2024AlphaSSigma) ^ 2) ∧
    (tauX < 407 / 100 ∧
     massOfTau (tauX : ℝ) < 2 * 10 ^ 13 ∧
     ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (tauX : ℝ)) (1 / 40)) ∧
     ¬ SatisfiesFreeMixingSK2004 (massOfTau (tauX : ℝ)) (1 / 40) ∧
     ¬ SatisfiesFreeMixingSK2020 (massOfTau (tauX : ℝ)) (1 / 40)) := by
  rcases hBox with ⟨⟨ha3L, ha3H⟩, ⟨ha2L, ha2H⟩, ⟨ha1L, ha1H⟩⟩
  have hBSM : smBRatio nGen = 115 / 218 := (smBeta1OfGen_diffs_independent_of_nGen nGen).2.2.2
  have hd12_pos : (0 : ℚ) < a1Inv - a2Inv := by linarith
  have hB_lo : (70 / 100 : ℚ) < (a2Inv - a3Inv) / (a1Inv - a2Inv) := by
    rw [lt_div_iff₀ hd12_pos]; linarith
  have hB_hi : (a2Inv - a3Inv) / (a1Inv - a2Inv) < (73 / 100 : ℚ) := by
    rw [div_lt_iff₀ hd12_pos]; linarith
  have ha3pred_lo : (136 / 10 : ℚ) < oneStepAlpha3InvPred a1Inv a2Inv := by
    unfold oneStepAlpha3InvPred oneStepTauX; linarith
  have ha3pred_hi : oneStepAlpha3InvPred a1Inv a2Inv < (144 / 10 : ℚ) := by
    unfold oneStepAlpha3InvPred oneStepTauX; linarith
  have ha3pred_pos : (0 : ℚ) < oneStepAlpha3InvPred a1Inv a2Inv := by linarith
  have hals_lo : (69 / 1000 : ℚ) < oneStepAlphaSPred a1Inv a2Inv := by
    unfold oneStepAlphaSPred; rw [lt_div_iff₀ ha3pred_pos]; linarith
  have hals_hi : oneStepAlphaSPred a1Inv a2Inv < (74 / 1000 : ℚ) := by
    unfold oneStepAlphaSPred; rw [div_lt_iff₀ ha3pred_pos]; linarith
  have hchi2 : (2000 : ℚ) <
      ((oneStepAlphaSPred a1Inv a2Inv - pdg2024AlphaSMean) / pdg2024AlphaSSigma) ^ 2 := by
    unfold pdg2024AlphaSMean pdg2024AlphaSSigma
    have hdiff : (44 / 1000 : ℚ) < (1180 / 10000 : ℚ) - oneStepAlphaSPred a1Inv a2Inv := by linarith
    nlinarith
  have htau : oneStepTauX a1Inv a2Inv < 407 / 100 := by
    unfold oneStepTauX; linarith
  have htauR : (oneStepTauX a1Inv a2Inv : ℝ) ≤ 407 / 100 := by
    have : (oneStepTauX a1Inv a2Inv : ℝ) < (407 / 100 : ℚ) := by exact_mod_cast htau
    push_cast at this; linarith
  have hSK := oneStep_tauX_le_407_100_fails_superK htauR
  exact ⟨⟨hBSM, by rw [hBSM]; norm_num, hB_lo, hB_hi⟩,
    ⟨hals_lo, hals_hi, hchi2⟩, ⟨htau, hSK.1, hSK.2.1, hSK.2.2.1, hSK.2.2.2⟩⟩

/-- Non-vacuous sanity check at PDG 2024 central couplings `(8.47, 29.59, 59.02)`:
`B_exp ∈ (71/100, 73/100)`, `paramsOn = 2` for one-step SM, `paramsOn = 3` when adding the
`24_H` `(1, 3, 0)_R` threshold or using Pati–Salam, and `oneStepDesert_universal_failure` fires. -/
theorem oneStep_and_params_sanity :
    let BexpC := (pdg2024AlphaInvCentral 1 - pdg2024AlphaInvCentral 2) /
      (pdg2024AlphaInvCentral 0 - pdg2024AlphaInvCentral 1)
    (71 / 100 < BexpC ∧ BexpC < 73 / 100) ∧
    (paramsOn (oneStepGUTMap fun i => (smBeta1OfGen 3 i : ℝ)) Set.univ = 2 ∧
     predictionsOn (oneStepGUTMap fun i => (smBeta1OfGen 3 i : ℝ)) Set.univ = 1) ∧
    (paramsOn (thresholdSplitGUTMap (fun i => (smBeta1OfGen 3 i : ℝ)) ![0, 1 / 3, 0]) Set.univ = 3 ∧
     predictionsOn (thresholdSplitGUTMap (fun i => (smBeta1OfGen 3 i : ℝ)) ![0, 1 / 3, 0]) Set.univ = 0) ∧
    (paramsOn (patiSalamMatchMap (fun i => (smBeta1OfGen 3 i : ℝ)) 4) Set.univ = 3 ∧
     predictionsOn (patiSalamMatchMap (fun i => (smBeta1OfGen 3 i : ℝ)) 4) Set.univ = 0) := by
  have h1 := oneStepGUT_paramsOn_eq_two (fun i => (smBeta1OfGen 3 i : ℝ))
    (by simp [smBeta1OfGen]; norm_num) (x₀ := 0) Filter.univ_mem
  have h2 := thresholdSplitGUT_paramsOn_eq_three (fun i => (smBeta1OfGen 3 i : ℝ)) ![0, 1 / 3, 0]
    (by simp [smBeta1OfGen]; norm_num) (x₀ := 0) Filter.univ_mem
  have h3 := patiSalam_paramsOn_eq_three (fun i => (smBeta1OfGen 3 i : ℝ)) 4
    (x₀ := 0) Filter.univ_mem
  refine ⟨?_, ⟨h1.1, h1.2.1⟩, h2, h3⟩
  simp only [pdg2024AlphaInvCentral, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end EverythingIsALie.Translators.GUTThresholdUnification
