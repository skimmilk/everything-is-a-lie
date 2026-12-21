/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import EverythingIsALie.Gauge.Predictivity.SMAndGUTJacobianRank
import EverythingIsALie.Gauge.Predictivity.CosmologicalObstructions

/-!
# Exact `HasFDerivAt` + `Matrix.rank` Jacobian Predictivity: Inflation, Strong CP / Axion & Dark Matter

Formalizes the cosmological, Strong CP / axion, and WIMP dark-matter sectors of the
Jacobian-rank predictivity library, computing prediction counts directly from `sectorJacobianPredCount`,
`ratJacobianCLM`, and `Matrix.rank` (`SMAndGUTJacobianRank.lean`):

1. **Starobinsky `R + α R²` vs. Bare SM Quartic `λ φ⁴` Inflation:**
   - `starobinsky_jacobian_predCount_and_data` (`N_e = 55`): `rank = 1`, `predCount = +2`, clearing
     `pactlb2025.rMax95`, `planck2018.rMax95`, and Planck 2018 `2σ` `n_s` via
     `starobinsky_plateau_clears_2025_r_bound`.
   - `starobinsky_twoParam_jacobian_predCount` (free `(m_eff, N_e)`): `rank = 2`, `predCount = +1`,
     preserving the parameter-free plateau curve `r = 3 (1 - n_s)²`.
   - `starobinsky_act_dr6_ns_tension`: `P-ACT-LB` (`arXiv:2503.14452`,
     `n_s = 0.9743 ± 0.0034`, `2σ` window `[0.9675, 0.9811]`) puts standard reheating `N_e ∈ [50, 60]`
     in `2–3σ` tension (`N_e ≥ 800/13 ≈ 61.54` for `2σ`, `N_e ≥ 20000/257 ≈ 77.82` for central
     `0.9743`) while leaving `r = 3 (1 - n_s)²` (`futurePredictionsOn 2 1 = 1`) unaffected.
   - `quartic_inflation_jacobian_predCount_and_falsification`: `rank = 1`, `predCount = +2`, yet
     falsified for every coupling by `bare_sm_quartic_higgs_inflation_excluded_by_pactlb2025`.
2. **QCD Axion / Peccei–Quinn vs. Unconstrained ALP:**
   - `pqAxion_without_strongCP_naturalness_predCount_eq_one`: `(m_a, g_{aγγ})` band alone has `rank = 1`,
     `predCount = 2 - 1 = +1` (NO Tier-3 Strong-CP naturalness assumption); adding `θ̄_QCD = 0` under
     Tier-3 Strong-CP naturalness raises `(m_a, g_{aγγ}, θ̄_QCD)` to `3 - 1 = +2`.
   - `pqAxion_jacobian_predCount_and_predictions`: KSVZ `(1/f_a, θ_i) ↦ (m_a, g_{aγγ}, Ω_a h², θ̄_QCD)`
     has `rank = 2`, `predCount = +2` (where `+1` comes from the KSVZ `m_a / g_{aγγ}` band and `+1`
     from counting `θ̄_QCD = 0` under the **Tier-3 Strong-CP naturalness assumption**),
     hitting `Ω_a h² = 0.12` at `![1, 1]`; contrasted with `alp_unconstrained_jacobian_rank_four`
     (`rank = 4`, `predCount = 0`).
3. **Scalar-Singlet WIMP Portal Dark Matter (`singletDM_heavy_vs_resonant_jacobian`):**
   - Heavy-singlet `(Ω_DM h², σ_SI)`: `det = 0`, `rank = 1`, `predCount = +1`, `Ω_DM · σ_SI = 1`.
   - Resonant `(m_S, σ_SI)`: `det = 2 ≠ 0`, `rank = 2`, `predCount = 0`.
4. **Master Atlas (`cosmo_and_axion_jacobian_atlas`):** packages all verified sectors.
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix EverythingIsALie.Data

/-! ### 0. Local `Matrix.rank` & `HasFDerivAt` Helpers -/

private lemma rank_eq_card_of_det_ne_zero' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hdet : M.det ≠ 0) : M.rank = n := by
  have h1 : (M * M⁻¹).rank = n := by rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_left M M⁻¹
  have h3 : M.rank ≤ n := by simpa using Matrix.rank_le_card_height M
  omega

private lemma rank_eq_cols_of_left_inv' {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) (L : Matrix (Fin n) (Fin m) ℚ) (hLJ : L * J = 1) : J.rank = n := by
  have h1 : (L * J).rank = n := by rw [hLJ, Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_right L J
  have h3 : J.rank ≤ n := by simpa using Matrix.rank_le_card_width J
  omega

private lemma rank_eq_one_of_factor' {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ)
    (A : Matrix (Fin m) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin n) ℚ)
    (L : Matrix (Fin 1) (Fin m) ℚ) (R : Matrix (Fin n) (Fin 1) ℚ) (hAB : J = A * B) (hLJR : L * J * R = 1) : J.rank = 1 := by
  have hle : J.rank ≤ 1 := by rw [hAB]; exact le_trans (Matrix.rank_mul_le_left A B) (by simpa using Matrix.rank_le_card_width A)
  have h1 : (L * J * R).rank = 1 := by rw [hLJR, Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_left (L * J) R; have h3 := Matrix.rank_mul_le_right L J; omega

private lemma projFD {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => y j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt

private lemma hasFDerivAt_pi_ratCLM {m n : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)} {J : Matrix (Fin m) (Fin n) ℚ} {x : Fin n → ℝ}
    (hcomp : ∀ i : Fin m, HasFDerivAt (fun y => f y i) (ContinuousLinearMap.proj i ∘L ratJacobianCLM J) x) :
    HasFDerivAt f (ratJacobianCLM J) x := by
  have hpi : ratJacobianCLM J = ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L ratJacobianCLM J) := by ext v i; rfl
  rw [hpi, hasFDerivAt_pi]; exact hcomp

private lemma hasFDerivAt_comp_eq {m n : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)} {g : (Fin n → ℝ) → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] ℝ} {J : Matrix (Fin m) (Fin n) ℚ} {x : Fin n → ℝ} {i : Fin m}
    (hg : HasFDerivAt g L x) (heq : ∀ y, f y i = g y) (hL : ∀ v, L v = (ratJacobianCLM J v) i) :
    HasFDerivAt (fun y => f y i) (ContinuousLinearMap.proj i ∘L ratJacobianCLM J) x := by
  rw [show (fun y => f y i) = g from funext heq]; exact hg.congr_fderiv (ContinuousLinearMap.ext hL)

/-! ### 1. Starobinsky `R + α R²` Inflation vs. Bare SM Quartic `λ φ⁴` Inflation -/

/-- Exact Starobinsky `R + α R²` slow-roll observable map at canonical `N_e = 55`:
`m_eff ↦ (A_s, n_s, r) = (m_eff² · 55² / 24, 1 - 2/55, 12/55²)`. -/
noncomputable def starobinskyObsMap (p : Fin 1 → ℝ) : Fin 3 → ℝ :=
  ![(p 0) ^ 2 * (55 : ℝ) ^ 2 / 24, starobinskyNs 55, starobinskyR 55]

/-- Unit-normalized witness point `m_eff = 1` for Starobinsky `R²` inflation. -/
def starobinskyWitness : Fin 1 → ℝ := ![1]

/-- Exact `3 × 1` rational Jacobian of `starobinskyObsMap` at `m_eff = 1`. -/
def starobinskyJacobian : Matrix (Fin 3) (Fin 1) ℚ := !![3025 / 12; 0; 0]

/-- **Starobinsky `R + α R²` Inflation (`N_e = 55`): `+2` Jacobian Prediction Count & CMB Benchmarks.**
Proves `HasFDerivAt`, `Matrix.rank = 1`, `sectorJacobianPredCount = +2 > 0`, and bridges directly to
`starobinsky_plateau_clears_2025_r_bound` (`r = 12/3025 < pactlb2025.rMax95`, `n_s = 53/55` in
`[0.955, 0.975]` and Planck 2018 `2σ`, `r > litebirdCMB.rMax95, cmbs4CMB.rMax95`). Under `P-ACT-LB`
(`arXiv:2503.14452`, `n_s = 0.9743 ± 0.0034`), the `N_e = 55` realization sits
`> 3σ` low (`starobinsky_act_dr6_ns_tension`), while the plateau curve `r = 3 (1 - n_s)²`
(`futurePredictionsOn 2 1 = 1`) is unaffected. -/
theorem starobinsky_jacobian_predCount_and_data :
    HasFDerivAt starobinskyObsMap (ratJacobianCLM starobinskyJacobian) starobinskyWitness ∧
    Matrix.rank starobinskyJacobian = 1 ∧
    sectorJacobianPredCount starobinskyJacobian = 2 ∧
    starobinskyObsMap starobinskyWitness 2 = 12 / 3025 ∧
    starobinskyObsMap starobinskyWitness 2 < pactlb2025.rMax95 ∧
    starobinskyObsMap starobinskyWitness 2 < planck2018.rMax95 ∧
    litebirdCMB.rMax95 < starobinskyObsMap starobinskyWitness 2 ∧
    cmbs4CMB.rMax95 < starobinskyObsMap starobinskyWitness 2 ∧
    starobinskyObsMap starobinskyWitness 1 = 53 / 55 ∧
    ((955 / 1000 : ℝ) ≤ starobinskyObsMap starobinskyWitness 1 ∧
      starobinskyObsMap starobinskyWitness 1 ≤ 975 / 1000) ∧
    (planck2018.nsCentral - 2 * planck2018.nsSigma < starobinskyObsMap starobinskyWitness 1 ∧
      starobinskyObsMap starobinskyWitness 1 < planck2018.nsCentral + 2 * planck2018.nsSigma) := by
  have hfd : HasFDerivAt starobinskyObsMap (ratJacobianCLM starobinskyJacobian)
      starobinskyWitness := by
    refine hasFDerivAt_pi_ratCLM fun i => ?_
    have h0 := projFD (0 : Fin 1) starobinskyWitness
    fin_cases i
    · refine hasFDerivAt_comp_eq ((h0.mul h0).const_mul (3025 / 24 : ℝ))
        (fun y => by simp [starobinskyObsMap]; ring) (fun v => by
          simp [ratJacobianCLM, starobinskyJacobian, starobinskyWitness, Matrix.mulVec, dotProduct]
          ring)
    · refine hasFDerivAt_comp_eq (hasFDerivAt_const (starobinskyNs 55) starobinskyWitness)
        (fun _ => rfl) (fun v => by
          simp [ratJacobianCLM, starobinskyJacobian, Matrix.mulVec, dotProduct])
    · refine hasFDerivAt_comp_eq (hasFDerivAt_const (starobinskyR 55) starobinskyWitness)
        (fun _ => rfl) (fun v => by
          simp [ratJacobianCLM, starobinskyJacobian, Matrix.mulVec, dotProduct])
  have hrk : Matrix.rank starobinskyJacobian = 1 := by
    refine rank_eq_cols_of_left_inv' starobinskyJacobian !![12 / 3025, 0, 0] ?_
    ext i j; fin_cases i; fin_cases j
    simp [starobinskyJacobian, Matrix.mul_apply, Fin.sum_univ_three]
  have hData := starobinsky_plateau_clears_2025_r_bound 55 (by norm_num) (by norm_num)
  have hrVal : starobinskyObsMap starobinskyWitness 2 = 12 / 3025 := by
    simp [starobinskyObsMap, starobinskyR]; norm_num
  have hnsVal : starobinskyObsMap starobinskyWitness 1 = 53 / 55 := by
    simp [starobinskyObsMap, starobinskyNs]; norm_num
  refine ⟨hfd, hrk, by simp [sectorJacobianPredCount, hrk], hrVal,
    by simpa [starobinskyObsMap] using hData.1.2.1,
    by simpa [starobinskyObsMap] using hData.1.2.2,
    by simpa [starobinskyObsMap] using hData.2.1.2.1,
    by simpa [starobinskyObsMap] using hData.2.1.2.2, hnsVal,
    ⟨by rw [hnsVal]; norm_num, by rw [hnsVal]; norm_num⟩,
    by simpa [starobinskyObsMap] using hData.2.2.1.1,
    by simpa [starobinskyObsMap] using hData.2.2.1.2.1⟩

/-- Two-parameter Starobinsky `R²` map treating both `m_eff` and reheating `N_e` as continuous
parameters: `(m_eff, N_e) ↦ (A_s, n_s, r)`. -/
noncomputable def starobinsky2ParamObsMap (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(p 0) ^ 2 * (p 1) ^ 2 / 24, starobinskyNs (p 1), starobinskyR (p 1)]

/-- Witness point `(m_eff, N_e) = (1, 55)` for two-parameter Starobinsky inflation. -/
def starobinsky2ParamWitness : Fin 2 → ℝ := ![1, 55]

/-- Exact `3 × 2` rational Jacobian of `starobinsky2ParamObsMap` at `(1, 55)`. -/
def starobinsky2ParamJacobian : Matrix (Fin 3) (Fin 2) ℚ :=
  !![3025 / 12, 55 / 12; 0, 2 / 3025; 0, -(24 / 166375)]

/-- **Starobinsky `R²` with Free Reheating `N_e`:** even with `N_e` free, `Matrix.rank = 2` and
`sectorJacobianPredCount = +1 > 0` (`r = 3 (1 - n_s)²`). -/
theorem starobinsky_twoParam_jacobian_predCount :
    HasFDerivAt starobinsky2ParamObsMap (ratJacobianCLM starobinsky2ParamJacobian)
      starobinsky2ParamWitness ∧
    Matrix.rank starobinsky2ParamJacobian = 2 ∧
    sectorJacobianPredCount starobinsky2ParamJacobian = 1 ∧
    (∀ p : Fin 2 → ℝ, p 1 ≠ 0 →
      starobinsky2ParamObsMap p 2 = 3 * (1 - starobinsky2ParamObsMap p 1) ^ 2) := by
  have hfd : HasFDerivAt starobinsky2ParamObsMap (ratJacobianCLM starobinsky2ParamJacobian)
      starobinsky2ParamWitness := by
    refine hasFDerivAt_pi_ratCLM fun i => ?_
    have h0 := projFD (0 : Fin 2) starobinsky2ParamWitness
    have h1 := projFD (1 : Fin 2) starobinsky2ParamWitness
    have h1ne : starobinsky2ParamWitness 1 ≠ 0 := by simp [starobinsky2ParamWitness]
    have h1sqne : starobinsky2ParamWitness 1 * starobinsky2ParamWitness 1 ≠ 0 := by
      simp [starobinsky2ParamWitness]
    fin_cases i
    · refine hasFDerivAt_comp_eq (((h0.mul h0).mul (h1.mul h1)).const_mul (1 / 24 : ℝ))
        (fun y => by simp [starobinsky2ParamObsMap]; ring) (fun v => by
          simp [ratJacobianCLM, starobinsky2ParamJacobian, starobinsky2ParamWitness, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]; ring)
    · have hInv := (hasFDerivAt_inv h1ne).comp starobinsky2ParamWitness h1
      refine hasFDerivAt_comp_eq
        ((hasFDerivAt_const (1 : ℝ) starobinsky2ParamWitness).sub (hInv.const_mul (2 : ℝ)))
        (fun y => by simp [starobinsky2ParamObsMap, starobinskyNs, div_eq_mul_inv]) (fun v => by
          simp [ratJacobianCLM, starobinsky2ParamJacobian, starobinsky2ParamWitness, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]; ring)
    · have hInv := (hasFDerivAt_inv h1sqne).comp starobinsky2ParamWitness (h1.mul h1)
      refine hasFDerivAt_comp_eq (hInv.const_mul (12 : ℝ))
        (fun y => by simp [starobinsky2ParamObsMap, starobinskyR, div_eq_mul_inv, sq]) (fun v => by
          simp [ratJacobianCLM, starobinsky2ParamJacobian, starobinsky2ParamWitness, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]; ring)
  have hrk : Matrix.rank starobinsky2ParamJacobian = 2 := by
    refine rank_eq_cols_of_left_inv' starobinsky2ParamJacobian
      !![12 / 3025, -(55 / 2), 0; 0, 3025 / 2, 0] ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [starobinsky2ParamJacobian, Matrix.mul_apply, Fin.sum_univ_three]; try norm_num)
  have hRel : ∀ p : Fin 2 → ℝ, p 1 ≠ 0 →
      starobinsky2ParamObsMap p 2 = 3 * (1 - starobinsky2ParamObsMap p 1) ^ 2 := by
    intro p hp
    simp only [starobinsky2ParamObsMap, starobinskyNs, starobinskyR, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hp]; ring
  exact ⟨hfd, hrk, by simp [sectorJacobianPredCount, hrk], hRel⟩

/-- **Starobinsky `R²` Spectral-Index Tension with `P-ACT-LB` (`arXiv:2503.14452`):**
The plateau prediction `r = 3 (1 - n_s)²` (`futurePredictionsOn 2 1 = 1`, Jacobian prediction count `+1`)
is unaffected, while `P-ACT-LB` (`n_s = 0.9743 ± 0.0034`, `2σ` window `[0.9675, 0.9811]`) puts every
standard-reheating realization `2 < N_e ≤ 60` (`N_e ∈ [50, 60]`) below `29 / 30 < 0.9675` (`> 2σ`
below `0.9743`, and `N_e = 55` gives `53 / 55 < 0.9641`, `> 3σ` below `0.9743`). Entering `0.9675`
forces `800 / 13 ≤ N_e` (`≈ 61.54`), and matching central `0.9743` forces `20000 / 257 ≤ N_e`
(`≈ 77.82`, straining standard reheating); `N_e = 78` witnesses `[0.9675, 0.9811]`. -/
theorem starobinsky_act_dr6_ns_tension :
    (starobinskyObsMap starobinskyWitness 1 = 53 / 55 ∧
      starobinskyObsMap starobinskyWitness 1 < 9743 / 10000 - 3 * (34 / 10000) ∧
      starobinskyObsMap starobinskyWitness 1 < 9675 / 10000) ∧
    (∀ p : Fin 2 → ℝ, 2 < p 1 → p 1 ≤ 60 →
      starobinsky2ParamObsMap p 1 ≤ 29 / 30 ∧
      starobinsky2ParamObsMap p 1 < 9675 / 10000 ∧
      starobinsky2ParamObsMap p 2 = 3 * (1 - starobinsky2ParamObsMap p 1) ^ 2) ∧
    (∀ p : Fin 2 → ℝ, 0 < p 1 → (9675 / 10000 : ℝ) ≤ starobinsky2ParamObsMap p 1 →
      (800 / 13 : ℝ) ≤ p 1) ∧
    (∀ p : Fin 2 → ℝ, 0 < p 1 → (9743 / 10000 : ℝ) ≤ starobinsky2ParamObsMap p 1 →
      (20000 / 257 : ℝ) ≤ p 1) ∧
    ((9675 / 10000 : ℝ) ≤ starobinsky2ParamObsMap ![1, 78] 1 ∧
      starobinsky2ParamObsMap ![1, 78] 1 ≤ 9811 / 10000) := by
  refine ⟨⟨by simp [starobinskyObsMap, starobinskyNs]; norm_num,
      by simp [starobinskyObsMap, starobinskyNs]; norm_num,
      by simp [starobinskyObsMap, starobinskyNs]; norm_num⟩,
    fun p hlo hhi => ?_, fun p hpos h2s => ?_, fun p hpos hcen => ?_,
    ⟨by simp [starobinsky2ParamObsMap, starobinskyNs]; norm_num,
      by simp [starobinsky2ParamObsMap, starobinskyNs]; norm_num⟩⟩
  · have hdiv : (1 / 30 : ℝ) ≤ 2 / p 1 := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hns : starobinsky2ParamObsMap p 1 ≤ 29 / 30 := by
      simp [starobinsky2ParamObsMap, starobinskyNs]; linarith
    exact ⟨hns, by linarith, starobinsky_twoParam_jacobian_predCount.2.2.2 p (by linarith)⟩
  · have h1 : (9675 / 10000 : ℝ) ≤ 1 - 2 / p 1 := by
      simpa [starobinsky2ParamObsMap, starobinskyNs] using h2s
    have h2 : 2 / p 1 ≤ 325 / 10000 := by linarith
    rw [div_le_iff₀ hpos] at h2; linarith
  · have h1 : (9743 / 10000 : ℝ) ≤ 1 - 2 / p 1 := by
      simpa [starobinsky2ParamObsMap, starobinskyNs] using hcen
    have h2 : 2 / p 1 ≤ 257 / 10000 := by linarith
    rw [div_le_iff₀ hpos] at h2; linarith

/-- Bare SM minimally coupled quartic `λ φ⁴` inflation map at fixed `N_e = 55`:
`λ_norm ↦ (λ_norm · 55³ / 24, 1 - 3/55, 16/55)`. -/
noncomputable def quarticInflationObsMap (p : Fin 1 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * (55 : ℝ) ^ 3 / 24, slowRollNs (monomialEps 4 55) (monomialEta 4 55),
    slowRollR (monomialEps 4 55)]

/-- Exact `3 × 1` rational Jacobian of `quarticInflationObsMap`. -/
def quarticInflationJacobian : Matrix (Fin 3) (Fin 1) ℚ := !![166375 / 24; 0; 0]

/-- **Bare SM Quartic `λ φ⁴` Inflation: `+2` Jacobian Prediction Count, Yet Falsified by `pactlb2025`.**
Has `Matrix.rank = 1`, `sectorJacobianPredCount = +2`, yet every point violates `pactlb2025.rMax95`
by `> 7×` (`r = 16/55`) and fails `n_s` at `> 3σ` via
`bare_sm_quartic_higgs_inflation_excluded_by_pactlb2025`. -/
theorem quartic_inflation_jacobian_predCount_and_falsification :
    (∀ p : Fin 1 → ℝ,
      HasFDerivAt quarticInflationObsMap (ratJacobianCLM quarticInflationJacobian) p) ∧
    Matrix.rank quarticInflationJacobian = 1 ∧
    sectorJacobianPredCount quarticInflationJacobian = 2 ∧
    (∀ p : Fin 1 → ℝ,
      quarticInflationObsMap p 2 = 16 / 55 ∧
      7 * pactlb2025.rMax95 < quarticInflationObsMap p 2 ∧
      pactlb2025.rMax95 < quarticInflationObsMap p 2 ∧
      quarticInflationObsMap p 1 < pactlb2025.nsCentral - 3 * pactlb2025.nsSigma) := by
  have hfd : ∀ p : Fin 1 → ℝ,
      HasFDerivAt quarticInflationObsMap (ratJacobianCLM quarticInflationJacobian) p := by
    intro p
    refine hasFDerivAt_pi_ratCLM fun i => ?_
    fin_cases i
    · refine hasFDerivAt_comp_eq ((projFD (0 : Fin 1) p).const_mul (166375 / 24 : ℝ))
        (fun y => by simp [quarticInflationObsMap]; ring) (fun v => by
          simp [ratJacobianCLM, quarticInflationJacobian, Matrix.mulVec, dotProduct])
    · refine hasFDerivAt_comp_eq (hasFDerivAt_const _ p) (fun _ => rfl) (fun v => by
        simp [ratJacobianCLM, quarticInflationJacobian, Matrix.mulVec, dotProduct])
    · refine hasFDerivAt_comp_eq (hasFDerivAt_const _ p) (fun _ => rfl) (fun v => by
        simp [ratJacobianCLM, quarticInflationJacobian, Matrix.mulVec, dotProduct])
  have hrk : Matrix.rank quarticInflationJacobian = 1 := by
    refine rank_eq_cols_of_left_inv' quarticInflationJacobian !![24 / 166375, 0, 0] ?_
    ext i j; fin_cases i; fin_cases j
    simp [quarticInflationJacobian, Matrix.mul_apply, Fin.sum_univ_three]
  have hEx := bare_sm_quartic_higgs_inflation_excluded_by_pactlb2025 55 (by norm_num) (by norm_num)
  refine ⟨hfd, hrk, by simp [sectorJacobianPredCount, hrk], fun p => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [quarticInflationObsMap, slowRollR, monomialEps]; norm_num
  · simpa [quarticInflationObsMap] using hEx.1.2.2.1
  · simpa [quarticInflationObsMap] using hEx.1.2.2.2.1
  · simpa [quarticInflationObsMap] using hEx.1.2.2.2.2

/-! ### 2. QCD Axion / Peccei–Quinn Sector vs. Unconstrained ALP -/

/-- Exact KSVZ (`E/N = 0`) QCD-axion observable map in `f_a = 10¹² GeV` units
`(10¹² GeV / f_a, θ_i) ↦ (m_a [μeV], g_{aγγ} [10⁻¹⁵ GeV⁻¹], Ω_a h², θ̄_QCD)` under leading `n = 1`
misalignment scaling. **Tier-3 assumptions:** fixes discrete `E/N = 0`
and leading `n = 1` scaling, AND counts `θ̄_QCD = 0` as a `+1` prediction via the **Tier-3 Strong-CP
naturalness assumption** (see `pqAxion_without_strongCP_naturalness_predCount_eq_one` for the `+1`
prediction count without Strong-CP naturalness). -/
noncomputable def pqAxionObsMap (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![(57 / 10 : ℝ) * p 0, (223 / 100 : ℝ) * p 0, (3 / 25 : ℝ) * (p 1) ^ 2 * (p 0)⁻¹, 0]

/-- Canonical QCD-axion witness `(1/f_a, θ_i) = (1, 1)` (`f_a = 10¹² GeV`, `θ_i = 1`). -/
def pqAxionWitness : Fin 2 → ℝ := ![1, 1]

/-- Exact `4 × 2` rational Jacobian of `pqAxionObsMap` at `![1, 1]`. -/
def pqAxionJacobian : Matrix (Fin 4) (Fin 2) ℚ :=
  !![57 / 10, 0; 223 / 100, 0; -(3 / 25), 6 / 25; 0, 0]

/-- Pure laboratory `(m_a, g_{aγγ})` KSVZ QCD-axion map (`1/f_a ↦ (m_a, g_{aγγ})`), omitting
`θ̄_QCD = 0` (no Tier-3 Strong-CP naturalness assumption). -/
noncomputable def pqAxionBandObsMap (p : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![(57 / 10 : ℝ) * p 0, (223 / 100 : ℝ) * p 0]

def pqAxionBandJacobian : Matrix (Fin 2) (Fin 1) ℚ := !![57 / 10; 223 / 100]

/-- Three-observable KSVZ map `1/f_a ↦ (m_a, g_{aγγ}, θ̄_QCD)` appending `θ̄_QCD = 0` under the
**Tier-3 Strong-CP naturalness assumption**. -/
noncomputable def pqAxionBandWithStrongCPObsMap (p : Fin 1 → ℝ) : Fin 3 → ℝ :=
  ![(57 / 10 : ℝ) * p 0, (223 / 100 : ℝ) * p 0, 0]

def pqAxionBandWithStrongCPJacobian : Matrix (Fin 3) (Fin 1) ℚ := !![57 / 10; 223 / 100; 0]

/-- **QCD Axion Without vs. With Tier-3 Strong-CP Naturalness:**
On `(m_a, g_{aγγ})` alone (no Strong-CP naturalness assumption), `HasFDerivAt`, `Matrix.rank = 1`,
and `sectorJacobianPredCount = 2 - 1 = +1`. Appending `θ̄_QCD = 0` under the **Tier-3 Strong-CP
naturalness assumption** raises the prediction count to `3 - 1 = +2`. -/
theorem pqAxion_without_strongCP_naturalness_predCount_eq_one :
    (∀ p : Fin 1 → ℝ, HasFDerivAt pqAxionBandObsMap (ratJacobianCLM pqAxionBandJacobian) p) ∧
    Matrix.rank pqAxionBandJacobian = 1 ∧ sectorJacobianPredCount pqAxionBandJacobian = 1 ∧
    (∀ p : Fin 1 → ℝ, HasFDerivAt pqAxionBandWithStrongCPObsMap
      (ratJacobianCLM pqAxionBandWithStrongCPJacobian) p) ∧
    Matrix.rank pqAxionBandWithStrongCPJacobian = 1 ∧
    sectorJacobianPredCount pqAxionBandWithStrongCPJacobian = 2 := by
  have hEq2 : pqAxionBandObsMap = fun y => ratJacobianCLM pqAxionBandJacobian y := by
    funext y; ext i; fin_cases i <;> simp [pqAxionBandObsMap, ratJacobianCLM, pqAxionBandJacobian, Matrix.mulVec, dotProduct]
  have hEq3 : pqAxionBandWithStrongCPObsMap = fun y => ratJacobianCLM pqAxionBandWithStrongCPJacobian y := by
    funext y; ext i; fin_cases i <;> simp [pqAxionBandWithStrongCPObsMap, ratJacobianCLM, pqAxionBandWithStrongCPJacobian, Matrix.mulVec, dotProduct]
  have hrk2 : Matrix.rank pqAxionBandJacobian = 1 := rank_eq_cols_of_left_inv' pqAxionBandJacobian !![10 / 57, 0]
    (by ext i j; fin_cases i; fin_cases j; simp [pqAxionBandJacobian, Matrix.mul_apply, Fin.sum_univ_two])
  have hrk3 : Matrix.rank pqAxionBandWithStrongCPJacobian = 1 :=
    rank_eq_cols_of_left_inv' pqAxionBandWithStrongCPJacobian !![10 / 57, 0, 0]
      (by ext i j; fin_cases i; fin_cases j; simp [pqAxionBandWithStrongCPJacobian, Matrix.mul_apply, Fin.sum_univ_three])
  exact ⟨fun p => by rw [hEq2]; exact (ratJacobianCLM _).hasFDerivAt, hrk2, by simp [sectorJacobianPredCount, hrk2],
    fun p => by rw [hEq3]; exact (ratJacobianCLM _).hasFDerivAt, hrk3, by simp [sectorJacobianPredCount, hrk3]⟩

/-- **QCD Axion / Peccei–Quinn Sector: `+2` Jacobian Prediction Count (with Tier-3 Strong-CP Naturalness).**
Proves `HasFDerivAt`, `Matrix.rank = 2`, `sectorJacobianPredCount = +2 > 0` (counting `θ̄_QCD = 0`
as `+1` under the **Tier-3 Strong-CP naturalness assumption**; without
Strong-CP naturalness, the `(m_a, g_{aγγ})` band alone gives `+1` via
`pqAxion_without_strongCP_naturalness_predCount_eq_one`), exact KSVZ band
`(223/100) m_a = (57/10) g_{aγγ}`, Planck-matching `Ω_a h² = 0.12`, and `|θ̄_QCD| < 10⁻¹⁰`. -/
theorem pqAxion_jacobian_predCount_and_predictions :
    HasFDerivAt pqAxionObsMap (ratJacobianCLM pqAxionJacobian) pqAxionWitness ∧
    Matrix.rank pqAxionJacobian = 2 ∧
    sectorJacobianPredCount pqAxionJacobian = 2 ∧
    (∀ p : Fin 2 → ℝ, pqAxionObsMap p 3 = 0) ∧
    (∀ p : Fin 2 → ℝ, (223 / 100 : ℝ) * pqAxionObsMap p 0 = (57 / 10 : ℝ) * pqAxionObsMap p 1) ∧
    pqAxionObsMap pqAxionWitness 2 = 12 / 100 ∧
    |pqAxionObsMap pqAxionWitness 3| < 1 / (10 ^ 10 : ℝ) := by
  have hfd : HasFDerivAt pqAxionObsMap (ratJacobianCLM pqAxionJacobian) pqAxionWitness := by
    refine hasFDerivAt_pi_ratCLM fun i => ?_
    have h0 := projFD (0 : Fin 2) pqAxionWitness
    have h1 := projFD (1 : Fin 2) pqAxionWitness
    have h0ne : pqAxionWitness 0 ≠ 0 := by simp [pqAxionWitness]
    fin_cases i
    · refine hasFDerivAt_comp_eq (h0.const_mul (57 / 10 : ℝ)) (fun _ => rfl) (fun v => by
        simp [ratJacobianCLM, pqAxionJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    · refine hasFDerivAt_comp_eq (h0.const_mul (223 / 100 : ℝ)) (fun _ => rfl) (fun v => by
        simp [ratJacobianCLM, pqAxionJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    · have hInv := (hasFDerivAt_inv h0ne).comp pqAxionWitness h0
      refine hasFDerivAt_comp_eq (((h1.mul h1).mul hInv).const_mul (3 / 25 : ℝ))
        (fun y => by simp [pqAxionObsMap]; ring) (fun v => by
          simp [ratJacobianCLM, pqAxionJacobian, pqAxionWitness, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]; ring)
    · refine hasFDerivAt_comp_eq (hasFDerivAt_const (0 : ℝ) pqAxionWitness) (fun _ => rfl)
        (fun v => by
          simp [ratJacobianCLM, pqAxionJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hrk : Matrix.rank pqAxionJacobian = 2 := by
    refine rank_eq_cols_of_left_inv' pqAxionJacobian !![10 / 57, 0, 0, 0; 5 / 57, 0, 25 / 6, 0] ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pqAxionJacobian, Matrix.mul_apply, Fin.sum_univ_four]; try norm_num)
  exact ⟨hfd, hrk, by simp [sectorJacobianPredCount, hrk],
    fun p => by simp [pqAxionObsMap],
    fun p => by simp [pqAxionObsMap]; ring,
    by simp [pqAxionObsMap, pqAxionWitness]; norm_num,
    by simp [pqAxionObsMap]⟩

/-- Unconstrained ALP observable map: `(m_a, g_{aγγ}, Ω_a h², θ̄)` are four independent parameters. -/
def alpObsMap (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0, p 1, p 2, p 3]

/-- Exact `4 × 4` identity Jacobian of `alpObsMap`. -/
def alpJacobian : Matrix (Fin 4) (Fin 4) ℚ := 1

/-- **Unconstrained ALP Contrast:** `det = 1 ≠ 0`, `Matrix.rank = 4`, `sectorJacobianPredCount = 0`. -/
theorem alp_unconstrained_jacobian_rank_four :
    (∀ p : Fin 4 → ℝ, HasFDerivAt alpObsMap (ratJacobianCLM alpJacobian) p) ∧
    alpJacobian.det = 1 ∧
    alpJacobian.det ≠ 0 ∧
    Matrix.rank alpJacobian = 4 ∧
    sectorJacobianPredCount alpJacobian = 0 := by
  have hfd : ∀ p : Fin 4 → ℝ, HasFDerivAt alpObsMap (ratJacobianCLM alpJacobian) p := by
    intro p
    have hfun : alpObsMap = fun y => ratJacobianCLM alpJacobian y := by
      funext y; ext i; fin_cases i <;> simp [alpObsMap, ratJacobianCLM, alpJacobian]
    rw [hfun]
    exact (ratJacobianCLM alpJacobian).hasFDerivAt
  have hdet : alpJacobian.det = 1 := by simp [alpJacobian]
  have hdetNe : alpJacobian.det ≠ 0 := by rw [hdet]; norm_num
  have hrk : Matrix.rank alpJacobian = 4 := rank_eq_card_of_det_ne_zero' _ hdetNe
  exact ⟨hfd, hdet, hdetNe, hrk, by simp [sectorJacobianPredCount, hrk]⟩

/-! ### 3. Scalar-Singlet WIMP Higgs-Portal Dark Matter -/

/-- Heavy-singlet (`m_S ≫ m_h`) Higgs-portal WIMP scaling map
`(m_S, λ_{HS}) ↦ (Ω_DM h², σ_SI) = (m_S² / λ_{HS}², λ_{HS}² / m_S²)` in normalized units. -/
noncomputable def singletDMHeavyObsMap (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p 0) ^ 2 / (p 1) ^ 2, (p 1) ^ 2 / (p 0) ^ 2]

/-- Resonant / direct-mass scalar-singlet WIMP map `(m_S, λ_{HS}) ↦ (m_S, σ_SI)`. -/
noncomputable def singletDMResonantObsMap (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0, (p 1) ^ 2 / (p 0) ^ 2]

/-- Unit-normalized scalar-singlet WIMP witness `(m_S, λ_{HS}) = (1, 1)`. -/
def singletDMWitness : Fin 2 → ℝ := ![1, 1]

/-- Exact singular `2 × 2` Jacobian of `singletDMHeavyObsMap` at `(1, 1)` (`det = 0`, `rank = 1`). -/
def singletDMHeavyJacobian : Matrix (Fin 2) (Fin 2) ℚ := !![2, -2; -2, 2]

/-- Exact nonsingular `2 × 2` Jacobian of `singletDMResonantObsMap` at `(1, 1)` (`det = 2`). -/
def singletDMResonantJacobian : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; -2, 2]

/-- **Scalar-Singlet WIMP Portal Dark Matter: Heavy-Limit Degeneracy (`+1`) vs. Resonant (`0`).**
1. Heavy-singlet limit (`m_S ≫ m_h`): `det = 0`, `Matrix.rank = 1`, `predCount = +1`, and exact
   inverse correlation `Ω_DM · σ_SI = 1` (pressured by LZ/XENONnT away from `m_S ≈ m_h/2`).
2. Resonant / direct-mass `(m_S, σ_SI)`: `det = 2 ≠ 0`, `Matrix.rank = 2`, `predCount = 0`. -/
theorem singletDM_heavy_vs_resonant_jacobian :
    (HasFDerivAt singletDMHeavyObsMap (ratJacobianCLM singletDMHeavyJacobian) singletDMWitness ∧
      singletDMHeavyJacobian.det = 0 ∧
      Matrix.rank singletDMHeavyJacobian = 1 ∧
      sectorJacobianPredCount singletDMHeavyJacobian = 1 ∧
      (∀ p : Fin 2 → ℝ, p 0 ≠ 0 → p 1 ≠ 0 →
        singletDMHeavyObsMap p 0 * singletDMHeavyObsMap p 1 = 1)) ∧
    (HasFDerivAt singletDMResonantObsMap (ratJacobianCLM singletDMResonantJacobian)
        singletDMWitness ∧
      singletDMResonantJacobian.det = 2 ∧
      singletDMResonantJacobian.det ≠ 0 ∧
      Matrix.rank singletDMResonantJacobian = 2 ∧
      sectorJacobianPredCount singletDMResonantJacobian = 0) := by
  have h0 := projFD (0 : Fin 2) singletDMWitness
  have h1 := projFD (1 : Fin 2) singletDMWitness
  have h0sqne : singletDMWitness 0 * singletDMWitness 0 ≠ 0 := by simp [singletDMWitness]
  have h1sqne : singletDMWitness 1 * singletDMWitness 1 ≠ 0 := by simp [singletDMWitness]
  have hInv0 := (hasFDerivAt_inv h0sqne).comp singletDMWitness (h0.mul h0)
  have hInv1 := (hasFDerivAt_inv h1sqne).comp singletDMWitness (h1.mul h1)
  have hHeavyFD : HasFDerivAt singletDMHeavyObsMap (ratJacobianCLM singletDMHeavyJacobian)
      singletDMWitness := by
    refine hasFDerivAt_pi_ratCLM fun i => ?_
    fin_cases i
    · refine hasFDerivAt_comp_eq ((h0.mul h0).mul hInv1)
        (fun y => by simp [singletDMHeavyObsMap, div_eq_mul_inv, sq]) (fun v => by
          simp [ratJacobianCLM, singletDMHeavyJacobian, singletDMWitness, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]; ring)
    · refine hasFDerivAt_comp_eq ((h1.mul h1).mul hInv0)
        (fun y => by simp [singletDMHeavyObsMap, div_eq_mul_inv, sq]) (fun v => by
          simp [ratJacobianCLM, singletDMHeavyJacobian, singletDMWitness, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]; ring)
  have hHeavyDet : singletDMHeavyJacobian.det = 0 := by
    rw [Matrix.det_fin_two]; simp [singletDMHeavyJacobian]
  have hHeavyRk : Matrix.rank singletDMHeavyJacobian = 1 := by
    refine rank_eq_one_of_factor' singletDMHeavyJacobian !![1; -1] !![2, -2] !![1 / 2, 0] !![1; 0]
      ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [singletDMHeavyJacobian, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j
      simp [singletDMHeavyJacobian, Matrix.mul_apply, Fin.sum_univ_two]
  have hInvRel : ∀ p : Fin 2 → ℝ, p 0 ≠ 0 → p 1 ≠ 0 →
      singletDMHeavyObsMap p 0 * singletDMHeavyObsMap p 1 = 1 := by
    intro p hp0 hp1
    simp only [singletDMHeavyObsMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hp0, hp1]
  have hResFD : HasFDerivAt singletDMResonantObsMap (ratJacobianCLM singletDMResonantJacobian)
      singletDMWitness := by
    refine hasFDerivAt_pi_ratCLM fun i => ?_
    fin_cases i
    · refine hasFDerivAt_comp_eq h0 (fun _ => rfl) (fun v => by
        simp [ratJacobianCLM, singletDMResonantJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    · refine hasFDerivAt_comp_eq ((h1.mul h1).mul hInv0)
        (fun y => by simp [singletDMResonantObsMap, div_eq_mul_inv, sq]) (fun v => by
          simp [ratJacobianCLM, singletDMResonantJacobian, singletDMWitness, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]; ring)
  have hResDet : singletDMResonantJacobian.det = 2 := by
    rw [Matrix.det_fin_two]; simp [singletDMResonantJacobian]
  have hResDetNe : singletDMResonantJacobian.det ≠ 0 := by rw [hResDet]; norm_num
  have hResRk : Matrix.rank singletDMResonantJacobian = 2 :=
    rank_eq_card_of_det_ne_zero' _ hResDetNe
  exact ⟨⟨hHeavyFD, hHeavyDet, hHeavyRk, by simp [sectorJacobianPredCount, hHeavyRk], hInvRel⟩,
    ⟨hResFD, hResDet, hResDetNe, hResRk, by simp [sectorJacobianPredCount, hResRk]⟩⟩

/-! ### 4. Master Cosmology & Strong-CP Jacobian Predictivity Atlas -/

/-- **Master Cosmology & Strong-CP Exact Jacobian Predictivity Atlas:**
Shows under the unbiased Jacobian-rank metric that Starobinsky `R + α R²` inflation
(`+2` at `N_e = 55`, `+1` with free `N_e`, clearing `pactlb2025.rMax95`) and the KSVZ QCD axion
(`+1` on `(m_a, g_{aγγ})` without Strong-CP naturalness; `+2` when `θ̄_QCD = 0` is included under
the **Tier-3 Strong-CP naturalness assumption**, with `Ω_a h² = 0.12`)
are data-compatible BSM sectors with strictly positive Jacobian predictivity, contrasted against
CMB-falsified quartic `λ φ⁴` (`+2`), unconstrained ALPs (`0`), heavy-limit WIMP portal (`+1`), and
resonant WIMP (`0`). -/
theorem cosmo_and_axion_jacobian_atlas :
    (Matrix.rank starobinskyJacobian = 1 ∧ sectorJacobianPredCount starobinskyJacobian = 2 ∧
      starobinskyObsMap starobinskyWitness 2 < pactlb2025.rMax95 ∧
      Matrix.rank starobinsky2ParamJacobian = 2 ∧ sectorJacobianPredCount starobinsky2ParamJacobian = 1) ∧
    (Matrix.rank quarticInflationJacobian = 1 ∧ sectorJacobianPredCount quarticInflationJacobian = 2 ∧
      (∀ p : Fin 1 → ℝ, pactlb2025.rMax95 < quarticInflationObsMap p 2)) ∧
    (Matrix.rank pqAxionBandJacobian = 1 ∧ sectorJacobianPredCount pqAxionBandJacobian = 1 ∧
      Matrix.rank pqAxionJacobian = 2 ∧ sectorJacobianPredCount pqAxionJacobian = 2 ∧
      pqAxionObsMap pqAxionWitness 2 = 12 / 100 ∧ pqAxionObsMap pqAxionWitness 3 = 0 ∧
      Matrix.rank alpJacobian = 4 ∧ sectorJacobianPredCount alpJacobian = 0) ∧
    (Matrix.rank singletDMHeavyJacobian = 1 ∧ sectorJacobianPredCount singletDMHeavyJacobian = 1 ∧
      Matrix.rank singletDMResonantJacobian = 2 ∧ sectorJacobianPredCount singletDMResonantJacobian = 0) := by
  have hStar := starobinsky_jacobian_predCount_and_data; have hStar2 := starobinsky_twoParam_jacobian_predCount
  have hQuar := quartic_inflation_jacobian_predCount_and_falsification; have hBand := pqAxion_without_strongCP_naturalness_predCount_eq_one
  have hPQ := pqAxion_jacobian_predCount_and_predictions; have hALP := alp_unconstrained_jacobian_rank_four
  have hDM := singletDM_heavy_vs_resonant_jacobian
  exact ⟨⟨hStar.2.1, hStar.2.2.1, hStar.2.2.2.2.1, hStar2.2.1, hStar2.2.2.1⟩,
    ⟨hQuar.2.1, hQuar.2.2.1, fun p => (hQuar.2.2.2 p).2.2.1⟩,
    ⟨hBand.2.1, hBand.2.2.1, hPQ.2.1, hPQ.2.2.1, hPQ.2.2.2.2.2.1, hPQ.2.2.2.1 pqAxionWitness, hALP.2.2.2.1, hALP.2.2.2.2⟩,
    ⟨hDM.1.2.2.1, hDM.1.2.2.2.1, hDM.2.2.2.2.1, hDM.2.2.2.2.2⟩⟩

end EverythingIsALie.Gauge.Predictivity