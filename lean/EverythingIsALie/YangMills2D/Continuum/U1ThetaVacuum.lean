/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Topology.DiracEta.GaussianPoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Exact 2D `U(1)` Heat-Kernel `θ`-Vacuum, Instanton Poisson Sum, and Spontaneous CP Breaking at `θ = π`

This module develops the exact non-perturbative `θ`-vacuum physics of two-dimensional `U(1)`
heat-kernel (Villain) gauge theory from first principles:

1. The `θ`-angle partition function `Z_θ(A) = ∑_{n : ℤ} exp(-(A/2)(n + θ/(2π))²)` on a closed
   surface of area `A > 0`: summability, strict positivity, exact `2π`-periodicity, and exact
   CP / charge-conjugation symmetry `Z_{-θ}(A) = Z_θ(A)` and `Z_{π + δ}(A) = Z_{π - δ}(A)`.
2. Exact instanton Poisson summation formula (`u1ThetaZ_instanton_expansion`) expressing `Z_θ(A)`
   as the exact topological-sector instanton sum
   `√(2π / A) ∑_{m : ℤ} exp(-2π² m² / A + i m θ)`.
3. Exact infinite-area vacuum energy density `E₀(θ) = min_{n : ℤ} (1/2)(n + θ/(2π))²` and the
   exact thermodynamic limit `-(log Z_θ(A)) / A → E₀(θ)` as `A → ∞` for every `θ : ℝ`.
4. Exact first-order phase transition and spontaneous CP breaking at `θ = π`
   (`u1Theta_cp_breaking_at_pi`): exact 2-fold vacuum degeneracy (`n = 0` and `n = -1`), smooth
   parabolic branch on `(-π, π)`, exact left derivative `+1 / (4π)` and right derivative
   `-1 / (4π)` at `θ = π`, and non-differentiability `¬ DifferentiableAt ℝ u1VacEnergy Real.pi`.
5. Exact `θ`-dependent probe Wilson loop expectation and string tension `σ_q(θ) = q²/2 + q θ/(2π)`
   on `(-π, π)`, proving strict positivity of `σ₁(θ)` and `σ_{-1}(θ)` on `(-π, π)` and exact
   string-tension vanishing `lim_{θ → π⁻} σ_{-1}(θ) = 0` at the level-crossing point `θ = π`.
-/

namespace EverythingIsALie.YangMills2D.U1ThetaVacuum

open scoped Real BigOperators
open Filter _root_.Topology EverythingIsALie.Topology.VanDerBlij

noncomputable section

/-! ### 1. Heat-Kernel `θ`-Vacuum Partition Function and Exact Symmetries -/

/-- The 2D `U(1)` heat-kernel / Villain partition function on a closed surface of area `A` at angle `θ`. -/
def u1ThetaZ (A θ : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-(A / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2)

lemma summable_u1ThetaZ {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(A / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2)) := by
  have hs : 0 < A / (2 * Real.pi) := by positivity
  refine (summable_shifted_exp_neg_sq hs (θ / (2 * Real.pi))).congr fun n => ?_
  congr 1; field_simp [Real.pi_ne_zero]

theorem u1ThetaZ_pos {A : ℝ} (hA : 0 < A) (θ : ℝ) : 0 < u1ThetaZ A θ := by
  have h0 : 0 < Real.exp (-(A / 2) * (((0 : ℤ) : ℝ) + θ / (2 * Real.pi)) ^ 2) := Real.exp_pos _
  exact lt_of_lt_of_le h0 <| (summable_u1ThetaZ hA θ).le_tsum 0 fun _ _ => (Real.exp_pos _).le

/-- Exact `2π`-periodicity `Z_{θ + 2π}(A) = Z_θ(A)`. -/
theorem u1ThetaZ_periodic (A θ : ℝ) : u1ThetaZ A (θ + 2 * Real.pi) = u1ThetaZ A θ := by
  unfold u1ThetaZ
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  congr 2
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  field_simp [h2pi]; ring

/-- Exact CP / charge-conjugation symmetry `Z_{-θ}(A) = Z_θ(A)`. -/
theorem u1ThetaZ_neg (A θ : ℝ) : u1ThetaZ A (-θ) = u1ThetaZ A θ := by
  unfold u1ThetaZ
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  congr 1
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

/-- Exact CP reflection symmetry `Z_{π + δ}(A) = Z_{π - δ}(A)` around `θ = π`. -/
theorem u1ThetaZ_cp_at_pi (A δ : ℝ) : u1ThetaZ A (Real.pi + δ) = u1ThetaZ A (Real.pi - δ) := by
  rw [← u1ThetaZ_neg, ← u1ThetaZ_periodic]
  congr 1; ring

/-! ### 2. Exact Instanton Poisson Summation Expansion -/

/-- **Exact Instanton Poisson Summation Formula** for the 2D `U(1)` heat-kernel partition function:
`Z_θ(A) = √(2π / A) ∑_{m : ℤ} exp(-2π² m² / A + i m θ)` for every `A > 0` and `θ : ℝ`. -/
theorem u1ThetaZ_instanton_expansion {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    (u1ThetaZ A θ : ℂ) =
      (Real.sqrt (2 * Real.pi / A) : ℂ) *
        ∑' m : ℤ, Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (A : ℂ)) +
          Complex.I * (m : ℂ) * (θ : ℂ)) := by
  have ha_pos : 0 < 2 * Real.pi / A := by positivity
  have ha : 0 < ((2 * Real.pi / A : ℝ) : ℂ).re := by simpa using ha_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi / A) := Real.sqrt_pos.mpr ha_pos
  have hsqrt_ne : (Real.sqrt (2 * Real.pi / A) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
  have hcpow : ((2 * Real.pi / A : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi / A) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ha_pos.le, Real.sqrt_eq_rpow]
  have hq := Complex.tsum_exp_neg_quadratic ha (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))
  rw [hcpow] at hq
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hRHS : (∑' n : ℤ, Complex.exp (-Real.pi / ((2 * Real.pi / A : ℝ) : ℂ) *
      ((n : ℂ) + Complex.I * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))) ^ 2)) = (u1ThetaZ A θ : ℂ) := by
    rw [u1ThetaZ, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]
    congr 1
    have hI : Complex.I * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) = ((θ / (2 * Real.pi) : ℝ) : ℂ) := by
      calc Complex.I * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * ((θ / (2 * Real.pi) : ℝ) : ℂ) := by ring
        _ = ((θ / (2 * Real.pi) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI]
    push_cast
    field_simp [hpiC, hAC]
  have hLHS : (∑' m : ℤ, Complex.exp (-Real.pi * ((2 * Real.pi / A : ℝ) : ℂ) * (m : ℂ) ^ 2 +
      2 * Real.pi * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) * (m : ℂ))) =
      ∑' m : ℤ, Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (A : ℂ)) +
        Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m => ?_
    congr 1
    simp only [Equiv.neg_apply, Int.cast_neg]
    push_cast
    field_simp [hpiC, hAC]
  rw [hLHS, hRHS] at hq
  calc (u1ThetaZ A θ : ℂ)
      = (Real.sqrt (2 * Real.pi / A) : ℂ) *
          (1 / (Real.sqrt (2 * Real.pi / A) : ℂ) * (u1ThetaZ A θ : ℂ)) := by
        field_simp [hsqrt_ne]
    _ = (Real.sqrt (2 * Real.pi / A) : ℂ) *
          ∑' m : ℤ, Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (A : ℂ)) +
            Complex.I * (m : ℂ) * (θ : ℂ)) := by
        rw [← hq]

/-! ### 3. Exact Infinite-Area Vacuum Energy Density `E₀(θ)` and Thermodynamic Limit -/

/-- Distance from a real number `x` to the nearest integer `round x`. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Exact infinite-area vacuum energy density `E₀(θ) = (1 / 2) dist(θ / (2π), ℤ)²`. -/
def u1VacEnergy (θ : ℝ) : ℝ := (1 / 2) * (distToInt (θ / (2 * Real.pi))) ^ 2

private lemma one_le_abs_intCast {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  exact_mod_cast h1

private lemma distToInt_le_abs_add (x : ℝ) (n : ℤ) : distToInt x ≤ |(n : ℝ) + x| := by
  unfold distToInt
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  by_cases h : -n = round x
  · rw [← h]; push_cast; rw [sub_neg_eq_add, add_comm]
  · have hge1 : (1 : ℝ) ≤ |((round x - (-n) : ℤ) : ℝ)| :=
      one_le_abs_intCast (sub_ne_zero.mpr (Ne.symm h))
    have htri : |((round x - (-n) : ℤ) : ℝ)| ≤ |(n : ℝ) + x| + |x - (round x : ℝ)| := by
      have hdecomp : ((round x - (-n) : ℤ) : ℝ) = ((n : ℝ) + x) + (-(x - (round x : ℝ))) := by
        push_cast; ring
      rw [hdecomp]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

theorem u1VacEnergy_le_sector (θ : ℝ) (n : ℤ) :
    u1VacEnergy θ ≤ (1 / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 := by
  unfold u1VacEnergy
  have h := distToInt_le_abs_add (θ / (2 * Real.pi)) n
  have hnn : 0 ≤ distToInt (θ / (2 * Real.pi)) := abs_nonneg _
  have hsq : (distToInt (θ / (2 * Real.pi))) ^ 2 ≤ ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 := by
    rw [← sq_abs ((n : ℝ) + θ / (2 * Real.pi))]
    exact sq_le_sq' (by linarith) h
  linarith

theorem exists_sector_eq_u1VacEnergy (θ : ℝ) :
    ∃ n : ℤ, (1 / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 = u1VacEnergy θ := by
  refine ⟨-round (θ / (2 * Real.pi)), ?_⟩
  unfold u1VacEnergy distToInt
  rw [Int.cast_neg, sq_abs]
  ring

theorem u1VacEnergy_eq_sInf (θ : ℝ) :
    u1VacEnergy θ = sInf { E : ℝ | ∃ n : ℤ, E = (1 / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 } := by
  have hleast : IsLeast { E : ℝ | ∃ n : ℤ, E = (1 / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 } (u1VacEnergy θ) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn⟩ := exists_sector_eq_u1VacEnergy θ
      exact ⟨n, hn.symm⟩
    · rintro E ⟨n, rfl⟩
      exact u1VacEnergy_le_sector θ n
  exact hleast.csInf_eq.symm

theorem u1VacEnergy_periodic (θ : ℝ) : u1VacEnergy (θ + 2 * Real.pi) = u1VacEnergy θ := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := exists_sector_eq_u1VacEnergy θ
    have h := u1VacEnergy_le_sector (θ + 2 * Real.pi) (n - 1)
    rw [show ((n - 1 : ℤ) : ℝ) + (θ + 2 * Real.pi) / (2 * Real.pi) = (n : ℝ) + θ / (2 * Real.pi) by
      push_cast; field_simp [h2pi]; ring] at h
    linarith
  · obtain ⟨n, hn⟩ := exists_sector_eq_u1VacEnergy (θ + 2 * Real.pi)
    have h := u1VacEnergy_le_sector θ (n + 1)
    rw [show ((n + 1 : ℤ) : ℝ) + θ / (2 * Real.pi) = (n : ℝ) + (θ + 2 * Real.pi) / (2 * Real.pi) by
      push_cast; field_simp [h2pi]; ring] at h
    linarith

theorem u1VacEnergy_neg (θ : ℝ) : u1VacEnergy (-θ) = u1VacEnergy θ := by
  have hle : ∀ t : ℝ, u1VacEnergy (-t) ≤ u1VacEnergy t := fun t => by
    obtain ⟨n, hn⟩ := exists_sector_eq_u1VacEnergy t
    have h := u1VacEnergy_le_sector (-t) (-n)
    rw [show (((-n : ℤ) : ℝ) + -t / (2 * Real.pi)) ^ 2 = ((n : ℝ) + t / (2 * Real.pi)) ^ 2 by
      push_cast; ring] at h
    linarith
  exact le_antisymm (hle θ) (by simpa using hle (-θ))

/-- Explicit parabolic formula `E₀(θ) = θ² / (8π²)` on `[-π, π]`. -/
theorem u1VacEnergy_eq_on_Icc {θ : ℝ} (hlo : -Real.pi ≤ θ) (hhi : θ ≤ Real.pi) :
    u1VacEnergy θ = θ ^ 2 / (8 * Real.pi ^ 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hle : u1VacEnergy θ ≤ θ ^ 2 / (8 * Real.pi ^ 2) := by
    have h0 := u1VacEnergy_le_sector θ 0
    have hsimp : (1 / 2) * (((0 : ℤ) : ℝ) + θ / (2 * Real.pi)) ^ 2 = θ ^ 2 / (8 * Real.pi ^ 2) := by
      simp; ring
    linarith
  have hge : θ ^ 2 / (8 * Real.pi ^ 2) ≤ u1VacEnergy θ := by
    obtain ⟨n, hn⟩ := exists_sector_eq_u1VacEnergy θ
    rw [← hn]
    have habs : |θ / (2 * Real.pi)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos h2pi, div_le_iff₀ h2pi, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hdist : |θ / (2 * Real.pi)| ≤ |(n : ℝ) + θ / (2 * Real.pi)| := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_intCast hn0
        have htri : |(n : ℝ)| ≤ |(n : ℝ) + θ / (2 * Real.pi)| + |θ / (2 * Real.pi)| := by
          have hdec : (n : ℝ) = ((n : ℝ) + θ / (2 * Real.pi)) + (-(θ / (2 * Real.pi))) := by ring
          conv_lhs => rw [hdec]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
        linarith
    have hsq : (θ / (2 * Real.pi)) ^ 2 ≤ ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 := by
      rw [← sq_abs (θ / (2 * Real.pi)), ← sq_abs ((n : ℝ) + θ / (2 * Real.pi))]
      exact sq_le_sq' (by linarith [abs_nonneg (θ / (2 * Real.pi))]) hdist
    have hrew : θ ^ 2 / (8 * Real.pi ^ 2) = (1 / 2) * (θ / (2 * Real.pi)) ^ 2 := by ring
    linarith
  exact le_antisymm hle hge

/-- Explicit shifted parabolic formula `E₀(θ) = (θ - 2π)² / (8π²)` on `[π, 3π]`. -/
theorem u1VacEnergy_eq_on_Icc_pi {θ : ℝ} (hlo : Real.pi ≤ θ) (hhi : θ ≤ 3 * Real.pi) :
    u1VacEnergy θ = (θ - 2 * Real.pi) ^ 2 / (8 * Real.pi ^ 2) := by
  have hper : u1VacEnergy θ = u1VacEnergy (θ - 2 * Real.pi) := by
    rw [← u1VacEnergy_periodic (θ - 2 * Real.pi), sub_add_cancel]
  rw [hper]
  exact u1VacEnergy_eq_on_Icc (by linarith) (by linarith)

/-- Exact thermodynamic free-energy limit `-(log Z_θ(A)) / A → E₀(θ)` as `A → ∞` for EVERY `θ : ℝ`. -/
theorem tendsto_u1Theta_freeEnergy (θ : ℝ) :
    Tendsto (fun A : ℝ => -(Real.log (u1ThetaZ A θ)) / A) atTop (nhds (u1VacEnergy θ)) := by
  let E₀ : ℝ := u1VacEnergy θ
  obtain ⟨n₀, hn₀⟩ := exists_sector_eq_u1VacEnergy θ
  let C : ℝ := Real.exp E₀ * u1ThetaZ 1 θ
  have hC_pos : 0 < C := mul_pos (Real.exp_pos _) (u1ThetaZ_pos zero_lt_one θ)
  have hlow_lim : Tendsto (fun A : ℝ => E₀ - Real.log C / A) atTop (nhds E₀) := by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := E₀)).sub ((tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun A hA => ?_⟩
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
    have hZ_le : u1ThetaZ A θ ≤ Real.exp (-A * E₀) * C := by
      have hterm : ∀ n : ℤ,
          Real.exp (-(A / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2) ≤
            (Real.exp (-A * E₀) * Real.exp E₀) *
              Real.exp (-(1 / 2 : ℝ) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2) := fun n => by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hEn := u1VacEnergy_le_sector θ n
        nlinarith
      calc u1ThetaZ A θ
          ≤ ∑' n : ℤ, (Real.exp (-A * E₀) * Real.exp E₀) *
              Real.exp (-(1 / 2 : ℝ) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2) :=
            (summable_u1ThetaZ hA_pos θ).tsum_le_tsum hterm
              ((summable_u1ThetaZ zero_lt_one θ).mul_left _)
        _ = Real.exp (-A * E₀) * C := by
            rw [tsum_mul_left, mul_assoc]; rfl
    have hlog : Real.log (u1ThetaZ A θ) ≤ -A * E₀ + Real.log C := by
      calc Real.log (u1ThetaZ A θ)
          ≤ Real.log (Real.exp (-A * E₀) * C) :=
            Real.log_le_log (u1ThetaZ_pos hA_pos θ) hZ_le
        _ = -A * E₀ + Real.log C := by
            rw [Real.log_mul (Real.exp_pos _).ne' hC_pos.ne', Real.log_exp]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hA_pos]
    linarith
  · refine eventually_atTop.mpr ⟨1, fun A hA => ?_⟩
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
    have hZ_ge : Real.exp (-A * E₀) ≤ u1ThetaZ A θ := by
      have hterm := (summable_u1ThetaZ hA_pos θ).le_tsum n₀ fun _ _ => (Real.exp_pos _).le
      have heq : -(A / 2) * ((n₀ : ℝ) + θ / (2 * Real.pi)) ^ 2 = -A * E₀ := by
        dsimp only [E₀]; rw [← hn₀]; ring
      rwa [heq] at hterm
    have hlog : -A * E₀ ≤ Real.log (u1ThetaZ A θ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ_ge
    rw [div_le_iff₀ hA_pos]
    linarith

/-! ### 4. First-Order Phase Transition and Spontaneous CP Breaking at `θ = π` -/

/-- On `(-π, π)`, `n = 0` is the unique minimizing electric-flux sector. -/
theorem u1VacEnergy_unique_min_Ioo {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi) (n : ℤ) :
    (1 / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 = u1VacEnergy θ ↔ n = 0 := by
  rw [u1VacEnergy_eq_on_Icc hlo.le hhi.le]
  constructor
  · intro h
    by_contra hn
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have habs_lt : |θ / (2 * Real.pi)| < 1 / 2 := by
      rw [abs_div, abs_of_pos h2pi, div_lt_iff₀ h2pi, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_intCast hn
    have htri : |(n : ℝ)| ≤ |(n : ℝ) + θ / (2 * Real.pi)| + |θ / (2 * Real.pi)| := by
      have hdec : (n : ℝ) = ((n : ℝ) + θ / (2 * Real.pi)) + (-(θ / (2 * Real.pi))) := by ring
      conv_lhs => rw [hdec]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hstrict : |θ / (2 * Real.pi)| < |(n : ℝ) + θ / (2 * Real.pi)| := by linarith
    have hsq : (θ / (2 * Real.pi)) ^ 2 < ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 := by
      rw [← sq_abs (θ / (2 * Real.pi)), ← sq_abs ((n : ℝ) + θ / (2 * Real.pi))]
      exact sq_lt_sq' (by linarith [abs_nonneg (θ / (2 * Real.pi))]) hstrict
    have hrew : θ ^ 2 / (8 * Real.pi ^ 2) = (1 / 2) * (θ / (2 * Real.pi)) ^ 2 := by ring
    linarith
  · rintro rfl; simp; ring

/-- Smoothness and exact electric-field order parameter `dE₀/dθ = θ / (4π²)` on `(-π, π)`. -/
theorem hasDerivAt_u1VacEnergy_Ioo {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    HasDerivAt u1VacEnergy (θ / (4 * Real.pi ^ 2)) θ := by
  have hderiv_poly : HasDerivAt (fun t : ℝ => t ^ 2 / (8 * Real.pi ^ 2)) (θ / (4 * Real.pi ^ 2)) θ := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
    rw [show θ / (4 * Real.pi ^ 2) = (2 * θ) / (8 * Real.pi ^ 2) by ring]
    exact hsq.div_const (8 * Real.pi ^ 2)
  refine hderiv_poly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hlo hhi] with t ht
  exact u1VacEnergy_eq_on_Icc ht.1.le ht.2.le

theorem u1VacEnergy_pi : u1VacEnergy Real.pi = 1 / 8 := by
  rw [u1VacEnergy_eq_on_Icc (by linarith [Real.pi_pos]) le_rfl]
  field_simp [Real.pi_ne_zero]

/-- Exact 2-fold vacuum degeneracy at `θ = π`: both `n = 0` and `n = -1` (and no other `n : ℤ`)
achieve the minimum energy density `E₀(π) = 1 / 8`. -/
theorem u1VacEnergy_degeneracy_at_pi (n : ℤ) :
    (1 / 2) * ((n : ℝ) + Real.pi / (2 * Real.pi)) ^ 2 = u1VacEnergy Real.pi ↔ n = 0 ∨ n = -1 := by
  rw [u1VacEnergy_pi, show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]]
  constructor
  · intro h
    have hmul : (2 * (n : ℝ) + 1) ^ 2 = 1 := by linarith
    have hsq : (2 * n + 1 : ℤ) ^ 2 = 1 := by exact_mod_cast hmul
    have hor : (2 * n + 1 : ℤ) = 1 ∨ (2 * n + 1 : ℤ) = -1 := sq_eq_one_iff.mp hsq
    omega
  · rintro (rfl | rfl) <;> norm_num

/-- Exact left derivative `E₀'₋(π) = +1 / (4π)` at `θ = π`. -/
theorem hasDerivWithinAt_u1VacEnergy_pi_left :
    HasDerivWithinAt u1VacEnergy (1 / (4 * Real.pi)) (Set.Iic Real.pi) Real.pi := by
  have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 / (8 * Real.pi ^ 2)) (1 / (4 * Real.pi)) Real.pi := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * Real.pi) Real.pi := by simpa using hasDerivAt_pow 2 Real.pi
    rw [show 1 / (4 * Real.pi) = (2 * Real.pi) / (8 * Real.pi ^ 2) by field_simp [Real.pi_ne_zero]; ring]
    exact hsq.div_const (8 * Real.pi ^ 2)
  refine hpoly.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
  have hmem : Set.Icc (-Real.pi) Real.pi ∈ nhdsWithin Real.pi (Set.Iic Real.pi) := by
    have hopen : Set.Ioi (-Real.pi) ∈ nhds Real.pi := Ioi_mem_nhds (by linarith [Real.pi_pos])
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with t ht1 ht2
    exact ⟨ht1.le, ht2⟩
  filter_upwards [hmem] with t ht
  exact u1VacEnergy_eq_on_Icc ht.1 ht.2

/-- Exact right derivative `E₀'₊(π) = -1 / (4π)` at `θ = π`. -/
theorem hasDerivWithinAt_u1VacEnergy_pi_right :
    HasDerivWithinAt u1VacEnergy (-(1 / (4 * Real.pi))) (Set.Ici Real.pi) Real.pi := by
  have hpoly : HasDerivAt (fun t : ℝ => (t - 2 * Real.pi) ^ 2 / (8 * Real.pi ^ 2))
      (-(1 / (4 * Real.pi))) Real.pi := by
    have hsub : HasDerivAt (fun t : ℝ => t - 2 * Real.pi) 1 Real.pi := (hasDerivAt_id Real.pi).sub_const _
    have hsq : HasDerivAt (fun t : ℝ => (t - 2 * Real.pi) ^ 2) (2 * (Real.pi - 2 * Real.pi)) Real.pi := by
      have hm := hsub.mul hsub
      have hfun : ((fun t : ℝ => t - 2 * Real.pi) * (fun t : ℝ => t - 2 * Real.pi)) =
          fun t : ℝ => (t - 2 * Real.pi) ^ 2 := funext fun t => (sq (t - 2 * Real.pi)).symm
      rw [hfun] at hm
      rw [show (2 * (Real.pi - 2 * Real.pi) : ℝ) = 1 * (Real.pi - 2 * Real.pi) + (Real.pi - 2 * Real.pi) * 1 by ring]
      exact hm
    rw [show -(1 / (4 * Real.pi)) = (2 * (Real.pi - 2 * Real.pi)) / (8 * Real.pi ^ 2) by
      field_simp [Real.pi_ne_zero]; ring]
    exact hsq.div_const (8 * Real.pi ^ 2)
  refine hpoly.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
  have hmem : Set.Icc Real.pi (3 * Real.pi) ∈ nhdsWithin Real.pi (Set.Ici Real.pi) := by
    have hopen : Set.Iio (3 * Real.pi) ∈ nhds Real.pi := Iio_mem_nhds (by linarith [Real.pi_pos])
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with t ht1 ht2
    exact ⟨ht1, ht2.le⟩
  filter_upwards [hmem] with t ht
  exact u1VacEnergy_eq_on_Icc_pi ht.1 ht.2

/-- Exact non-differentiability (first-order cusp) of `E₀(θ)` at `θ = π`. -/
theorem not_differentiableAt_u1VacEnergy_pi : ¬ DifferentiableAt ℝ u1VacEnergy Real.pi := by
  intro hdiff
  have hdL : deriv u1VacEnergy Real.pi = 1 / (4 * Real.pi) :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic Real.pi)).symm.trans
      (hasDerivWithinAt_u1VacEnergy_pi_left.derivWithin (uniqueDiffWithinAt_Iic Real.pi))
  have hdR : deriv u1VacEnergy Real.pi = -(1 / (4 * Real.pi)) :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici Real.pi)).symm.trans
      (hasDerivWithinAt_u1VacEnergy_pi_right.derivWithin (uniqueDiffWithinAt_Ici Real.pi))
  have hpos : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  linarith

/-- **Exact First-Order Phase Transition and Spontaneous CP Breaking at `θ = π`:**
exact 2-fold vacuum degeneracy (`n = 0, -1`), opposite nonzero left/right electric-field order
parameters `±1 / (4π)` with discontinuous jump `-1 / (2π)`, and non-differentiability at `θ = π`. -/
theorem u1Theta_cp_breaking_at_pi :
    u1VacEnergy Real.pi = 1 / 8 ∧
    (∀ n : ℤ, (1 / 2) * ((n : ℝ) + Real.pi / (2 * Real.pi)) ^ 2 = u1VacEnergy Real.pi ↔ n = 0 ∨ n = -1) ∧
    HasDerivWithinAt u1VacEnergy (1 / (4 * Real.pi)) (Set.Iic Real.pi) Real.pi ∧
    HasDerivWithinAt u1VacEnergy (-(1 / (4 * Real.pi))) (Set.Ici Real.pi) Real.pi ∧
    (-(1 / (4 * Real.pi)) - 1 / (4 * Real.pi) = -(1 / (2 * Real.pi))) ∧
    ¬ DifferentiableAt ℝ u1VacEnergy Real.pi :=
  ⟨u1VacEnergy_pi, u1VacEnergy_degeneracy_at_pi, hasDerivWithinAt_u1VacEnergy_pi_left,
    hasDerivWithinAt_u1VacEnergy_pi_right, by ring, not_differentiableAt_u1VacEnergy_pi⟩

/-! ### 5. Exact `θ`-Dependent Probe String Tension and Tension Vanishing at `θ = π` -/

/-- Exact charge-`q` Wilson loop expectation in the 2D `U(1)` `θ`-vacuum with interior area `A₁`
and exterior area `A₂`. -/
def u1ThetaWilsonLoop (q : ℤ) (A₁ A₂ θ : ℝ) : ℝ :=
  (∑' n : ℤ,
    Real.exp (-(A₁ / 2) * ((n : ℝ) + (q : ℝ) + θ / (2 * Real.pi)) ^ 2) *
      Real.exp (-(A₂ / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2)) /
    u1ThetaZ (A₁ + A₂) θ

/-- Exact `θ`-dependent probe string tension `σ_q(θ) = q² / 2 + q θ / (2π)` on `(-π, π)`. -/
def u1ThetaStringTension (q : ℤ) (θ : ℝ) : ℝ :=
  (q : ℝ) ^ 2 / 2 + (q : ℝ) * θ / (2 * Real.pi)

lemma u1ThetaStringTension_eq_energy_gap (q : ℤ) (θ : ℝ) :
    u1ThetaStringTension q θ =
      (1 / 2) * (((q : ℝ) + θ / (2 * Real.pi)) ^ 2 - (θ / (2 * Real.pi)) ^ 2) := by
  unfold u1ThetaStringTension; ring

/-- Exact infinite-plane limit `A₂ → ∞` of the `θ`-vacuum charge-`q` Wilson loop for `θ ∈ (-π, π)`
and `A₁ > 0`. -/
theorem tendsto_u1ThetaWilsonLoop_plane (q : ℤ) {A₁ : ℝ} (hA₁ : 0 < A₁)
    {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    Tendsto (fun A₂ : ℝ => u1ThetaWilsonLoop q A₁ A₂ θ) atTop
      (nhds (Real.exp (-(A₁ / 2) * (((q : ℝ) + θ / (2 * Real.pi)) ^ 2 - (θ / (2 * Real.pi)) ^ 2)))) := by
  let E : ℤ → ℝ := fun k => (1 / 2) * ((k : ℝ) + θ / (2 * Real.pi)) ^ 2
  have hE0_eq : E 0 = u1VacEnergy θ := by
    exact (u1VacEnergy_unique_min_Ioo hlo hhi 0).mpr rfl
  have hE_ge : ∀ n : ℤ, E 0 ≤ E n := fun n => hE0_eq ▸ u1VacEnergy_le_sector θ n
  have hE_gt : ∀ {n : ℤ}, n ≠ 0 → E 0 < E n := fun hn => by
    refine lt_of_le_of_ne (hE_ge _) fun heq => hn ?_
    exact (u1VacEnergy_unique_min_Ioo hlo hhi _).mp (heq.symm.trans hE0_eq)
  have hsum_base : Summable (fun n : ℤ => Real.exp (-(E n - E 0))) := by
    refine ((summable_u1ThetaZ zero_lt_one θ).mul_left (Real.exp (E 0))).congr fun n => ?_
    rw [← Real.exp_add]; congr 1; simp only [E]; ring
  have hnum_lim : Tendsto
      (fun A₂ : ℝ => ∑' n : ℤ, Real.exp (-A₁ * (E (n + q) - E 0)) * Real.exp (-A₂ * (E n - E 0)))
      atTop (nhds (Real.exp (-A₁ * (E q - E 0)))) := by
    have htarget : Real.exp (-A₁ * (E q - E 0)) =
        ∑' n : ℤ, if n = 0 then Real.exp (-A₁ * (E q - E 0)) else 0 := by rw [tsum_ite_eq]
    rw [htarget]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℤ => Real.exp (A₁ * E 0) * Real.exp (-(E n - E 0)))
      (hsum_base.mul_left _) (fun n => ?_) ?_
    · by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ite_false]
        have hgap : 0 < E n - E 0 := sub_pos.mpr (hE_gt hn)
        have hexp0 : Tendsto (fun A₂ : ℝ => Real.exp (-A₂ * (E n - E 0))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp <|
            (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const hgap
        simpa [mul_zero] using hexp0.const_mul (Real.exp (-A₁ * (E (n + q) - E 0)))
    · refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ n => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      have h1 : Real.exp (-A₁ * (E (n + q) - E 0)) ≤ Real.exp (A₁ * E 0) :=
        Real.exp_le_exp.mpr (by
          have hEnq : 0 ≤ E (n + q) := mul_nonneg (by norm_num) (sq_nonneg _)
          nlinarith)
      have h2 : Real.exp (-A₂ * (E n - E 0)) ≤ Real.exp (-(E n - E 0)) :=
        Real.exp_le_exp.mpr (by nlinarith [hE_ge n])
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  have hden_lim : Tendsto
      (fun A₂ : ℝ => ∑' n : ℤ, Real.exp (-(A₁ + A₂) * (E n - E 0))) atTop (nhds (1 : ℝ)) := by
    have htarget : (1 : ℝ) = ∑' n : ℤ, if n = 0 then (1 : ℝ) else 0 := by rw [tsum_ite_eq]
    rw [htarget]
    refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℤ => Real.exp (-(E n - E 0)))
      hsum_base (fun n => ?_) ?_
    · by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ite_false]
        have hgap : 0 < E n - E 0 := sub_pos.mpr (hE_gt hn)
        have hadd : Tendsto (fun A₂ : ℝ => -(A₁ + A₂) * (E n - E 0)) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ A₁ tendsto_id)).atBot_mul_const hgap
        exact Real.tendsto_exp_atBot.comp hadd
    · refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ n => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [hE_ge n])
  have hquot : Tendsto
      (fun A₂ : ℝ =>
        (∑' n : ℤ, Real.exp (-A₁ * (E (n + q) - E 0)) * Real.exp (-A₂ * (E n - E 0))) /
          (∑' n : ℤ, Real.exp (-(A₁ + A₂) * (E n - E 0))))
      atTop (nhds (Real.exp (-A₁ * (E q - E 0)))) := by
    have hdiv := hnum_lim.div hden_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have htarget_eq : Real.exp (-A₁ * (E q - E 0)) =
      Real.exp (-(A₁ / 2) * (((q : ℝ) + θ / (2 * Real.pi)) ^ 2 - (θ / (2 * Real.pi)) ^ 2)) := by
    congr 1; simp only [E, Int.cast_zero, zero_add]; ring
  rw [htarget_eq] at hquot
  refine hquot.congr' ?_
  refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ => ?_⟩
  dsimp only
  unfold u1ThetaWilsonLoop u1ThetaZ
  have hscale : Real.exp ((A₁ + A₂) * E 0) ≠ 0 := (Real.exp_pos _).ne'
  have hnum_eq : (∑' n : ℤ, Real.exp (-A₁ * (E (n + q) - E 0)) * Real.exp (-A₂ * (E n - E 0))) =
      Real.exp ((A₁ + A₂) * E 0) *
        ∑' n : ℤ, Real.exp (-(A₁ / 2) * ((n : ℝ) + (q : ℝ) + θ / (2 * Real.pi)) ^ 2) *
          Real.exp (-(A₂ / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [E, Int.cast_add]; ring
  have hden_eq : (∑' n : ℤ, Real.exp (-(A₁ + A₂) * (E n - E 0))) =
      Real.exp ((A₁ + A₂) * E 0) *
        ∑' n : ℤ, Real.exp (-((A₁ + A₂) / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Real.exp_add]
    congr 1; simp only [E]; ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hscale]

theorem tendsto_u1ThetaWilsonLoop_area_law (q : ℤ) {A₁ : ℝ} (hA₁ : 0 < A₁)
    {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    Tendsto (fun A₂ : ℝ => u1ThetaWilsonLoop q A₁ A₂ θ) atTop
      (nhds (Real.exp (-u1ThetaStringTension q θ * A₁))) := by
  have heq : -u1ThetaStringTension q θ * A₁ =
      -(A₁ / 2) * (((q : ℝ) + θ / (2 * Real.pi)) ^ 2 - (θ / (2 * Real.pi)) ^ 2) := by
    rw [u1ThetaStringTension_eq_energy_gap]; ring
  rw [heq]
  exact tendsto_u1ThetaWilsonLoop_plane q hA₁ hlo hhi

/-- **Exact `θ`-Dependent String Tension and Tension Vanishing at `θ = π`:**
on `(-π, π)`, both `σ₁(θ)` and `σ_{-1}(θ)` are strictly positive (`σ₁(0) = 1/2`), while
`σ_{-1}(θ) = 1/2 - θ / (2π) → 0` as `θ → π⁻`, reflecting exact level crossing between `n = 0` and `n = -1`. -/
theorem u1Theta_string_tension_vanishing :
    u1ThetaStringTension 1 0 = 1 / 2 ∧
    (∀ θ : ℝ, -Real.pi < θ → θ < Real.pi → 0 < u1ThetaStringTension 1 θ) ∧
    (∀ θ : ℝ, -Real.pi < θ → θ < Real.pi → 0 < u1ThetaStringTension (-1) θ) ∧
    Tendsto (u1ThetaStringTension (-1)) (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds 0) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨by norm_num [u1ThetaStringTension], ?_, ?_, ?_⟩
  · intro θ hlo _
    unfold u1ThetaStringTension
    have hdiv : -(1 / 2 : ℝ) < θ / (2 * Real.pi) := by rw [lt_div_iff₀ h2pi]; linarith
    have heq : ((1 : ℤ) : ℝ) ^ 2 / 2 + ((1 : ℤ) : ℝ) * θ / (2 * Real.pi) = 1 / 2 + θ / (2 * Real.pi) := by
      push_cast; ring
    linarith
  · intro θ _ hhi
    unfold u1ThetaStringTension
    have hdiv : θ / (2 * Real.pi) < 1 / 2 := by rw [div_lt_iff₀ h2pi]; linarith
    have heq : ((-1 : ℤ) : ℝ) ^ 2 / 2 + ((-1 : ℤ) : ℝ) * θ / (2 * Real.pi) = 1 / 2 - θ / (2 * Real.pi) := by
      push_cast; ring
    linarith
  · have hcont : Continuous (u1ThetaStringTension (-1)) := by
      unfold u1ThetaStringTension; fun_prop
    have hval : u1ThetaStringTension (-1) Real.pi = 0 := by
      unfold u1ThetaStringTension; push_cast; field_simp [Real.pi_ne_zero]; ring
    exact hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Master summary theorem for the exact 2D `U(1)` heat-kernel `θ`-vacuum, instanton Poisson sum,
thermodynamic free energy, spontaneous CP breaking at `θ = π`, and string-tension vanishing. -/
theorem yang_mills_2d_u1_theta_vacuum_master :
    (∀ A θ : ℝ, 0 < A → 0 < u1ThetaZ A θ) ∧
    (∀ A θ : ℝ, u1ThetaZ A (θ + 2 * Real.pi) = u1ThetaZ A θ ∧ u1ThetaZ A (-θ) = u1ThetaZ A θ) ∧
    (∀ A θ : ℝ, 0 < A →
      (u1ThetaZ A θ : ℂ) = (Real.sqrt (2 * Real.pi / A) : ℂ) *
        ∑' m : ℤ, Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (A : ℂ)) +
          Complex.I * (m : ℂ) * (θ : ℂ))) ∧
    (∀ θ : ℝ, Tendsto (fun A : ℝ => -(Real.log (u1ThetaZ A θ)) / A) atTop (nhds (u1VacEnergy θ))) ∧
    (u1VacEnergy Real.pi = 1 / 8 ∧
      HasDerivWithinAt u1VacEnergy (1 / (4 * Real.pi)) (Set.Iic Real.pi) Real.pi ∧
      HasDerivWithinAt u1VacEnergy (-(1 / (4 * Real.pi))) (Set.Ici Real.pi) Real.pi ∧
      ¬ DifferentiableAt ℝ u1VacEnergy Real.pi) ∧
    (∀ (q : ℤ) (A₁ θ : ℝ), 0 < A₁ → -Real.pi < θ → θ < Real.pi →
      Tendsto (fun A₂ : ℝ => u1ThetaWilsonLoop q A₁ A₂ θ) atTop
        (nhds (Real.exp (-u1ThetaStringTension q θ * A₁)))) ∧
    Tendsto (u1ThetaStringTension (-1)) (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds 0) :=
  ⟨fun _ _ hA => u1ThetaZ_pos hA _,
    fun A θ => ⟨u1ThetaZ_periodic A θ, u1ThetaZ_neg A θ⟩,
    fun _ _ hA => u1ThetaZ_instanton_expansion hA _,
    tendsto_u1Theta_freeEnergy,
    ⟨u1VacEnergy_pi, hasDerivWithinAt_u1VacEnergy_pi_left, hasDerivWithinAt_u1VacEnergy_pi_right,
      not_differentiableAt_u1VacEnergy_pi⟩,
    fun q _ _ hA₁ hlo hhi => tendsto_u1ThetaWilsonLoop_area_law q hA₁ hlo hhi,
    u1Theta_string_tension_vanishing.2.2.2⟩

end

end EverythingIsALie.YangMills2D.U1ThetaVacuum
