/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.HarmonicHypotAsymp
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.SchwingerThetaVacuumMaster

/-!
# Exact Infinite-Volume Limit of the 2D Schwinger (`QED₂`) Chiral Condensate

Starts directly from the derived finite-volume Sachs–Wipf formula `chiralCondDensity_eq_sachs_wipf`
on `T²(L₁, L₂)` (`m_f = 0`) and proves the exact infinite-volume chiral and scalar condensate
limits as the torus scales `(s L₁, s L₂)` with `s → ∞` (order of limits: **fermion mass `m_f = 0`
taken first, then volume `s → ∞`**):

1. **Exact Finite-Volume Kronecker Cancellation (`two_mul_sq_mul_oscPointVar_decomp`,
   `chiralCondDensity_eq_exact_cancellation`):**
   reduces the 2D oscillating-mode variance sum `2 e² K(L₁, L₂, e)` via 1D lattice partial
   fractions and `neg_two_mul_log_dedekindEtaRect`, showing that at EVERY finite volume
   `(L₁, L₂)`:
   - the missing `k = (0, 0)` mode in `K` produces `+2π² / (e² L₁ L₂)`, canceling the classical
     Maxwell instanton action `exp(-2π² / (e² L₁ L₂))` identically;
   - the `k₁ ≠ 0` massless exponential terms produce `-2 log η(i L₂ / L₁)`, canceling
     `η(i L₂ / L₁)²` identically.
2. **Exact Infinite-Volume Condensate Limits (`tendsto_oscPointVar_sub_log_atTop`,
   `tendsto_chiralCondDensity_atTop`, `tendsto_qed2ChiralCondPlus_atTop`,
   `tendsto_qed2ChiralCondMinus_atTop`, `tendsto_qed2ScalarCondensate_atTop`):**
   for EVERY fixed aspect ratio `L₁, L₂ > 0` and EVERY coupling `e ≠ 0`, proves:
   - `chiralCondDensity (s L₁) (s L₂) e → m_γ e^γ / (4π)` (strictly independent of `L₂ / L₁`);
   - `⟨ψ̄_L ψ_R⟩_θ(s L₁, s L₂) → e^{iθ} m_γ e^γ / (4π)`;
   - `⟨ψ̄_R ψ_L⟩_θ(s L₁, s L₂) → e^{-iθ} m_γ e^γ / (4π)`;
   - `⟨ψ̄ ψ⟩_θ(s L₁, s L₂) = ⟨ψ̄_L ψ_R⟩_θ + ⟨ψ̄_R ψ_L⟩_θ → (m_γ e^γ / (2π)) cos θ`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

open scoped Real BigOperators
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Infinite-Volume Chiral Condensate Constant `m_γ e^γ / (4π)` -/

/-- Exact infinite-volume massless 2D Schwinger chiral condensate amplitude per chirality:
`C_∞(e) = m_γ e^γ / (4π)`, where `m_γ = |e| / √π` and `γ = Real.eulerMascheroniConstant`. -/
def infiniteVolumeChiralCondensate (e : ℝ) : ℝ :=
  schwingerMass e * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi)

theorem infiniteVolumeChiralCondensate_pos {e : ℝ} (he : e ≠ 0) :
    0 < infiniteVolumeChiralCondensate e := by
  unfold infiniteVolumeChiralCondensate
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  positivity

theorem infiniteVolumeChiralCondensate_neg (e : ℝ) :
    infiniteVolumeChiralCondensate (-e) = infiniteVolumeChiralCondensate e := by
  unfold infiniteVolumeChiralCondensate schwingerMass
  simp

private lemma schwingerMass_sq (e : ℝ) : schwingerMass e ^ 2 = e ^ 2 / Real.pi := by
  unfold schwingerMass
  rw [div_pow, sq_abs, Real.sq_sqrt Real.pi_pos.le]

/-! ### 2. Exact Finite-Volume Kronecker Decomposition of `2 e² K(L₁, L₂, e)` -/

/-- **Exact Finite-Volume Kronecker Decomposition of `2 e² K(L₁, L₂, e)`:**
for every `L₁, L₂ > 0` and `e ≠ 0`, setting `ρ = L₂ / L₁` and `μ = L₁ m_γ / (2π)`,
`2 e² K(L₁, L₂, e) = -2 log η(iρ) + F(μ) - (1/(2μ)) coth(π ρ μ) + 2π²/(e² L₁ L₂) - expCothTail ρ μ`.
Notice that the `+2π²/(e² L₁ L₂)` term from the absent `k = (0, 0)` mode cancels the classical
Maxwell instanton action `-2π²/(e² L₁ L₂)` identically at every finite volume. -/
theorem two_mul_sq_mul_oscPointVar_decomp {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) :
    let ρ : ℝ := L₂ / L₁
    let μ : ℝ := L₁ * schwingerMass e / (2 * Real.pi)
    2 * e ^ 2 * oscPointVar L₁ L₂ e =
      -2 * Real.log (dedekindEtaRect ρ) +
        harmonicSubHypot μ -
        (1 / (2 * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
          (1 - Real.exp (-2 * Real.pi * ρ * μ))) +
        2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) -
        expCothTail ρ μ := by
  intro ρ μ
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hmsq : schwingerMass e ^ 2 = e ^ 2 / Real.pi := schwingerMass_sq e
  -- Step 1: Rewrite `2 e² oscPointVar` as `(ρ / (2π)) ∑'_{k ≠ 0} (1/(k₂² + (ρ k₁)²) - 1/(k₂² + ρ²(k₁² + μ²)))`.
  let f : ℤ × ℤ → ℝ := fun k =>
    if k = (0, 0) then 0
    else ((k.2 : ℝ) ^ 2 + (ρ * (k.1 : ℝ)) ^ 2)⁻¹ -
      ((k.2 : ℝ) ^ 2 + ρ ^ 2 * ((k.1 : ℝ) ^ 2 + μ ^ 2))⁻¹
  have hterm_eq : ∀ k : ℤ × ℤ,
      (2 * e ^ 2 / (L₁ * L₂)) * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) = (ρ / (2 * Real.pi)) * f k := fun k => by
    rw [schwingerHodgeVarRect_coe]
    dsimp only [f]
    split_ifs with hk
    · ring
    · have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
      have hq_pos : 0 < (k.2 : ℝ) ^ 2 + (ρ * (k.1 : ℝ)) ^ 2 := by
        rcases hne with h1 | h2
        · have : 0 < (ρ * (k.1 : ℝ)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hρ.ne' (Int.cast_ne_zero.mpr h1))
          linarith [sq_nonneg (k.2 : ℝ)]
        · have : 0 < (k.2 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h2)
          linarith [sq_nonneg (ρ * (k.1 : ℝ))]
      have hqm_pos : 0 < (k.2 : ℝ) ^ 2 + ρ ^ 2 * ((k.1 : ℝ) ^ 2 + μ ^ 2) := by positivity
      have hlam_eq : lapEigRect L₁ L₂ k =
          (4 * Real.pi ^ 2 / L₂ ^ 2) * ((k.2 : ℝ) ^ 2 + (ρ * (k.1 : ℝ)) ^ 2) := by
        unfold lapEigRect; dsimp [ρ]; field_simp [hL₁.ne', hL₂.ne']; ring
      have hlam_m_eq : lapEigRect L₁ L₂ k + schwingerMass e ^ 2 =
          (4 * Real.pi ^ 2 / L₂ ^ 2) * ((k.2 : ℝ) ^ 2 + ρ ^ 2 * ((k.1 : ℝ) ^ 2 + μ ^ 2)) := by
        rw [hlam_eq]
        have hmu_sq : (4 * Real.pi ^ 2 / L₂ ^ 2) * (ρ ^ 2 * μ ^ 2) = schwingerMass e ^ 2 := by
          dsimp [ρ, μ]; field_simp [hL₁.ne', hL₂.ne', Real.pi_ne_zero]; ring
        linarith
      rw [hlam_m_eq, hlam_eq]
      set q : ℝ := (k.2 : ℝ) ^ 2 + (ρ * (k.1 : ℝ)) ^ 2
      set qm : ℝ := (k.2 : ℝ) ^ 2 + ρ ^ 2 * ((k.1 : ℝ) ^ 2 + μ ^ 2)
      have hqm_eq : qm = q + ρ ^ 2 * μ ^ 2 := by dsimp [q, qm]; ring
      have he2 : e ^ 2 = Real.pi * schwingerMass e ^ 2 := by
        rw [hmsq]; field_simp [Real.pi_ne_zero]
      have hmu_sq2 : schwingerMass e ^ 2 = (4 * Real.pi ^ 2 / L₁ ^ 2) * μ ^ 2 := by
        dsimp [μ]; field_simp [hL₁.ne', Real.pi_ne_zero]; ring
      have hL2_eq : L₂ = ρ * L₁ := by dsimp [ρ]; field_simp [hL₁.ne']
      rw [he2, hmu_sq2, hL2_eq]
      change 2 * (Real.pi * (4 * Real.pi ^ 2 / L₁ ^ 2 * μ ^ 2)) / (L₁ * (ρ * L₁)) *
          (4 * Real.pi ^ 2 / (ρ * L₁) ^ 2 * q * (4 * Real.pi ^ 2 / (ρ * L₁) ^ 2 * qm))⁻¹ =
        ρ / (2 * Real.pi) * (q⁻¹ - qm⁻¹)
      field_simp [hL₁.ne', hρ.ne', Real.pi_ne_zero, hq_pos.ne', hqm_pos.ne']
      rw [hqm_eq]; ring
  have hf_sum : Summable f := by
    have h1 := (summable_schwingerHodgeVarRect hL₁ hL₂ e).mul_left (2 * e ^ 2 / (L₁ * L₂))
    have h2 : Summable (fun k : ℤ × ℤ => (ρ / (2 * Real.pi)) * f k) := h1.congr hterm_eq
    have hcoeff : ρ / (2 * Real.pi) ≠ 0 := by positivity
    exact (h2.mul_left (ρ / (2 * Real.pi))⁻¹).congr fun k => inv_mul_cancel_left₀ hcoeff (f k)
  have hosc_eq : 2 * e ^ 2 * oscPointVar L₁ L₂ e = (ρ / (2 * Real.pi)) * ∑' k : ℤ × ℤ, f k := by
    unfold oscPointVar
    rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show 2 * e ^ 2 * (1 / (L₁ * L₂)) = 2 * e ^ 2 / (L₁ * L₂) by ring]
    exact hterm_eq k
  rw [hosc_eq, hf_sum.tsum_prod]
  -- Step 2: Evaluate inner `k₂`-sums for `k₁ = 0` and `k₁ ≠ 0`.
  have hinner_zero : (∑' k₂ : ℤ, f (0, k₂)) =
      Real.pi ^ 2 / 3 -
        ((Real.pi / (ρ * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * (ρ * μ)) /
          (1 - Real.exp (-2 * Real.pi * (ρ * μ)))) - ((ρ * μ) ^ 2)⁻¹) := by
    have hrew : (fun k₂ : ℤ => f (0, k₂)) =
        fun k₂ : ℤ => (if k₂ = 0 then (0 : ℝ) else ((k₂ : ℝ) ^ 2)⁻¹) -
          (if k₂ = 0 then (0 : ℝ) else ((k₂ : ℝ) ^ 2 + (ρ * μ) ^ 2)⁻¹) := funext fun k₂ => by
      dsimp [f]
      by_cases h2 : k₂ = 0
      · subst h2; simp
      · have hne : ((0 : ℤ), k₂) ≠ (0, 0) := fun h => h2 (congrArg Prod.snd h)
        rw [if_neg hne, if_neg h2, if_neg h2]
        congr 1
        · simp
        · simp; ring_nf
    have hs1 : Summable (fun k₂ : ℤ => if k₂ = 0 then (0 : ℝ) else ((k₂ : ℝ) ^ 2)⁻¹) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
      exact ⟨hnat.congr fun n => by by_cases hn : n = 0 <;> simp [hn],
        hnat.congr fun n => by by_cases hn : n = 0 <;> simp [hn]⟩
    have hs2_all : Summable (fun k₂ : ℤ => ((k₂ : ℝ) ^ 2 + (ρ * μ) ^ 2)⁻¹) :=
      summable_inv_int_sq_add_sq (mul_pos hρ hμ)
    have hs2 : Summable (fun k₂ : ℤ => if k₂ = 0 then (0 : ℝ) else ((k₂ : ℝ) ^ 2 + (ρ * μ) ^ 2)⁻¹) :=
      Summable.of_nonneg_of_le (fun k₂ => by split_ifs <;> positivity)
        (fun k₂ => by
          by_cases hk : k₂ = 0
          · rw [if_pos hk]; positivity
          · rw [if_neg hk]) hs2_all
    have hsub0 : (∑' k₂ : ℤ, if k₂ = 0 then (0 : ℝ) else ((k₂ : ℝ) ^ 2 + (ρ * μ) ^ 2)⁻¹) =
        (∑' k₂ : ℤ, ((k₂ : ℝ) ^ 2 + (ρ * μ) ^ 2)⁻¹) - ((ρ * μ) ^ 2)⁻¹ := by
      have hadd := hs2.tsum_add (summable_of_ne_finset_zero (s := {(0 : ℤ)})
        (f := fun k₂ : ℤ => if k₂ = 0 then ((ρ * μ) ^ 2)⁻¹ else 0) (fun k₂ hk₂ => if_neg (by simpa using hk₂)))
      have hsum_eq : (fun k₂ : ℤ => (if k₂ = 0 then (0 : ℝ) else ((k₂ : ℝ) ^ 2 + (ρ * μ) ^ 2)⁻¹) +
          (if k₂ = 0 then ((ρ * μ) ^ 2)⁻¹ else 0)) = fun k₂ : ℤ => ((k₂ : ℝ) ^ 2 + (ρ * μ) ^ 2)⁻¹ :=
        funext fun k₂ => by by_cases hk : k₂ = 0 <;> simp [hk]
      rw [hsum_eq, tsum_eq_single (0 : ℤ) (fun k₂ hk₂ => if_neg hk₂), if_pos rfl] at hadd
      linarith
    rw [hrew, hs1.tsum_sub hs2, tsum_inv_int_sq_ne_zero, hsub0,
      tsum_inv_int_sq_add_sq (mul_pos hρ hμ)]
  have hinner_pos : ∀ k : ℕ, (∑' k₂ : ℤ, f (((k + 1 : ℕ) : ℤ), k₂)) =
      (Real.pi / (ρ * ((k + 1 : ℕ) : ℝ))) *
        (1 + 2 * Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) /
          (1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)))) -
      (Real.pi / (ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))) *
        (1 + 2 * Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) /
          (1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)))) := fun k => by
    set c1 : ℝ := ρ * ((k + 1 : ℕ) : ℝ)
    set c2 : ℝ := ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)
    have hc1 : 0 < c1 := by dsimp [c1]; positivity
    have hc2 : 0 < c2 := by dsimp [c2]; positivity
    have hrew : (fun k₂ : ℤ => f (((k + 1 : ℕ) : ℤ), k₂)) =
        fun k₂ : ℤ => ((k₂ : ℝ) ^ 2 + c1 ^ 2)⁻¹ - ((k₂ : ℝ) ^ 2 + c2 ^ 2)⁻¹ := funext fun k₂ => by
      have hne : ((k : ℤ) + 1, k₂) ≠ (0, 0) := by
        intro h; have := congrArg Prod.fst h; omega
      have hc2sq : c2 ^ 2 = ρ ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) := by
        dsimp [c2]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp [f]; rw [if_neg hne, hc2sq]
      dsimp [c1]; push_cast; rfl
    rw [hrew, (summable_inv_int_sq_add_sq hc1).tsum_sub (summable_inv_int_sq_add_sq hc2),
      tsum_inv_int_sq_add_sq hc1, tsum_inv_int_sq_add_sq hc2]
    dsimp [c1, c2]; ring_nf
  -- Step 3: Split outer sum over `k₁ : ℤ` into `k₁ = 0` and `±(k + 1)`.
  have houter_sum : Summable (fun k₁ : ℤ => ∑' k₂ : ℤ, f (k₁, k₂)) :=
    (hf_sum.hasSum.prod_fiberwise fun k₁ => (hf_sum.prod_factor k₁).hasSum).summable
  have heven_outer : ∀ k₁ : ℤ, (∑' k₂ : ℤ, f (-k₁, k₂)) = ∑' k₂ : ℤ, f (k₁, k₂) := fun k₁ =>
    tsum_congr fun k₂ => by
      dsimp [f]
      have h0 : (-k₁, k₂) = (0, 0) ↔ (k₁, k₂) = (0, 0) := by
        simp [Prod.mk.injEq]
      simp only [h0, Int.cast_neg, mul_neg, neg_sq]
  rw [tsum_int_eq_zero_add_tsum_pnat houter_sum]
  have hp1 : (∑' n : ℕ+, ∑' k₂ : ℤ, f (((n : ℕ) : ℤ), k₂)) =
      ∑' k : ℕ, ∑' k₂ : ℤ, f (((k + 1 : ℕ) : ℤ), k₂) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    exact tsum_congr fun k => by simp [Equiv.pnatEquivNat]
  have hp2 : (∑' n : ℕ+, ∑' k₂ : ℤ, f (-((n : ℕ) : ℤ), k₂)) =
      ∑' k : ℕ, ∑' k₂ : ℤ, f (((k + 1 : ℕ) : ℤ), k₂) := by
    simp_rw [heven_outer]; exact hp1
  rw [hp1, hp2, hinner_zero]
  simp_rw [hinner_pos]
  -- Step 4: Multiply through by `ρ / (2π)` and combine the three `ℕ`-sums.
  have hmul_outer : (ρ / (2 * Real.pi)) *
      (2 * ∑' k : ℕ,
        ((Real.pi / (ρ * ((k + 1 : ℕ) : ℝ))) *
          (1 + 2 * Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) /
            (1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)))) -
        (Real.pi / (ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))) *
          (1 + 2 * Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) /
            (1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)))))) =
      harmonicSubHypot μ +
        (∑' k : ℕ, 2 * Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ))))) -
        expCothTail ρ μ := by
    rw [← mul_assoc, ← tsum_mul_left]
    have hpt : ∀ k : ℕ,
        (ρ / (2 * Real.pi) * 2) *
          ((Real.pi / (ρ * ((k + 1 : ℕ) : ℝ))) *
            (1 + 2 * Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) /
              (1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)))) -
          (Real.pi / (ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))) *
            (1 + 2 * Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) /
              (1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))))) =
        (1 / ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) +
        (2 * Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ))))) -
        (2 * Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) /
          (Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) *
            (1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))))) := fun k => by
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hr_ne : Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hρ.ne', Real.pi_ne_zero, hk_ne, hr_ne]
      ring
    simp_rw [hpt]
    rw [((summable_harmonicSubHypot μ).add (summable_eta_log_series hρ)).tsum_sub
        (summable_expCothTail (μ := μ) hρ),
      (summable_harmonicSubHypot μ).tsum_add (summable_eta_log_series hρ)]
    rfl
  have hzero_term : (ρ / (2 * Real.pi)) *
      (Real.pi ^ 2 / 3 -
        ((Real.pi / (ρ * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * (ρ * μ)) /
          (1 - Real.exp (-2 * Real.pi * (ρ * μ)))) - ((ρ * μ) ^ 2)⁻¹)) =
      Real.pi * ρ / 6 -
        (1 / (2 * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
          (1 - Real.exp (-2 * Real.pi * ρ * μ))) +
        2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) := by
    have hact_eq : (ρ / (2 * Real.pi)) * ((ρ * μ) ^ 2)⁻¹ = 2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) := by
      dsimp [ρ, μ]
      have he2 : e ^ 2 = Real.pi * schwingerMass e ^ 2 := by
        rw [hmsq]; field_simp [Real.pi_ne_zero]
      rw [he2]
      field_simp [hL₁.ne', hL₂.ne', Real.pi_ne_zero, hm.ne']
    have hexp_eq : -2 * Real.pi * (ρ * μ) = -2 * Real.pi * ρ * μ := by ring
    rw [hexp_eq]
    have hsplit : (ρ / (2 * Real.pi)) *
        (Real.pi ^ 2 / 3 -
          ((Real.pi / (ρ * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
            (1 - Real.exp (-2 * Real.pi * ρ * μ))) - ((ρ * μ) ^ 2)⁻¹)) =
        (ρ / (2 * Real.pi)) * (Real.pi ^ 2 / 3) -
          (ρ / (2 * Real.pi)) * ((Real.pi / (ρ * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
            (1 - Real.exp (-2 * Real.pi * ρ * μ)))) +
          (ρ / (2 * Real.pi)) * ((ρ * μ) ^ 2)⁻¹ := by ring
    rw [hsplit, hact_eq]
    congr 1; congr 1
    · field_simp [Real.pi_ne_zero]; ring
    · field_simp [hρ.ne', hμ.ne', Real.pi_ne_zero]
  rw [mul_add, mul_add, add_assoc, ← mul_add, ← two_mul, hzero_term, hmul_outer,
    neg_two_mul_log_dedekindEtaRect hρ]
  ring

/-- **Exact Finite-Volume Cancellation Formula for `chiralCondDensity`:**
for EVERY `L₁, L₂ > 0` and `e ≠ 0`, BOTH the classical instanton action `exp(-2π²/(e² L₁ L₂))`
and the Dedekind eta factor `η(i L₂ / L₁)²` cancel identically, leaving
`chiralCondDensity L₁ L₂ e = (m_γ / (2π)) exp(F(μ) - log μ - (1/(2μ)) coth(π ρ μ) - expCothTail ρ μ)`. -/
theorem chiralCondDensity_eq_exact_cancellation {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) :
    let ρ : ℝ := L₂ / L₁
    let μ : ℝ := L₁ * schwingerMass e / (2 * Real.pi)
    chiralCondDensity L₁ L₂ e =
      (schwingerMass e / (2 * Real.pi)) *
        Real.exp (harmonicSubHypot μ - Real.log μ -
          (1 / (2 * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
            (1 - Real.exp (-2 * Real.pi * ρ * μ))) -
          expCothTail ρ μ) := by
  intro ρ μ
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hη : 0 < dedekindEtaRect ρ := dedekindEtaRect_pos hρ
  rw [chiralCondDensity_eq_sachs_wipf hL₁ hL₂ e, two_mul_sq_mul_oscPointVar_decomp hL₁ hL₂ he]
  have hact_cancel : Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
      Real.exp (2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  have heta_cancel : dedekindEtaRect ρ ^ 2 * Real.exp (-2 * Real.log (dedekindEtaRect ρ)) = 1 := by
    rw [show -2 * Real.log (dedekindEtaRect ρ) = -(2 * Real.log (dedekindEtaRect ρ)) by ring,
      Real.exp_neg, show (2 : ℝ) * Real.log (dedekindEtaRect ρ) = Real.log (dedekindEtaRect ρ ^ 2) by
        rw [Real.log_pow]; norm_num,
      Real.exp_log (sq_pos_of_pos hη), mul_inv_cancel₀ (sq_pos_of_pos hη).ne']
  have hmu_div : μ / L₁ = schwingerMass e / (2 * Real.pi) := by
    dsimp [μ]; field_simp [hL₁.ne', Real.pi_ne_zero]
  set E : ℝ := harmonicSubHypot μ - Real.log μ -
    (1 / (2 * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
      (1 - Real.exp (-2 * Real.pi * ρ * μ))) -
    expCothTail ρ μ
  have hexp_split :
      -2 * Real.log (dedekindEtaRect ρ) + harmonicSubHypot μ -
        (1 / (2 * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
          (1 - Real.exp (-2 * Real.pi * ρ * μ))) +
        2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) - expCothTail ρ μ =
      (-2 * Real.log (dedekindEtaRect ρ)) + (2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) +
        Real.log μ + E := by
    dsimp [E]; ring
  rw [hexp_split, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hμ]
  calc Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) * (dedekindEtaRect ρ ^ 2 / L₁) *
        (Real.exp (-2 * Real.log (dedekindEtaRect ρ)) * Real.exp (2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
          μ * Real.exp E)
      = (Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) * Real.exp (2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)))) *
        (dedekindEtaRect ρ ^ 2 * Real.exp (-2 * Real.log (dedekindEtaRect ρ))) *
        (μ / L₁) * Real.exp E := by ring
    _ = (schwingerMass e / (2 * Real.pi)) * Real.exp E := by
        rw [hact_cancel, heta_cancel, hmu_div]; ring

/-! ### 3. Exact Infinite-Volume Chiral & Scalar Condensate Limits (`m_f = 0` first, then `s → ∞`) -/

private lemma tendsto_coth_div_two_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun μ : ℝ =>
      (1 / (2 * μ)) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
        (1 - Real.exp (-2 * Real.pi * ρ * μ)))) atTop (nhds 0) := by
  have hpiρ : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ
  have hexp : Tendsto (fun μ : ℝ => Real.exp (-2 * Real.pi * ρ * μ)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  have hfac : Tendsto (fun μ : ℝ => 1 + 2 * Real.exp (-2 * Real.pi * ρ * μ) /
      (1 - Real.exp (-2 * Real.pi * ρ * μ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun μ : ℝ => 1 - Real.exp (-2 * Real.pi * ρ * μ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    have hq : Tendsto (fun μ : ℝ => 2 * Real.exp (-2 * Real.pi * ρ * μ) /
        (1 - Real.exp (-2 * Real.pi * ρ * μ))) atTop (nhds 0) := by
      have h := (hexp.const_mul 2).div h1 one_ne_zero
      rw [mul_zero, zero_div] at h
      exact h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hq
  have hinv : Tendsto (fun μ : ℝ => 1 / (2 * μ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos tendsto_id)
  simpa using hinv.mul hfac

/-- **Exact Log-Asymptotic of `2 e² K(s L₁, s L₂, e) - log(s L₁)`:**
for every `L₁, L₂ > 0` and `e ≠ 0`,
`2 e² K(s L₁, s L₂, e) - log(s L₁) → log(m_γ / (4π)) + γ - 2 log η(i L₂ / L₁)` as `s → ∞`. -/
theorem tendsto_oscPointVar_sub_log_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) :
    Tendsto (fun s : ℝ => 2 * e ^ 2 * oscPointVar (s * L₁) (s * L₂) e - Real.log (s * L₁))
      atTop (nhds (Real.log (schwingerMass e / (4 * Real.pi)) +
        Real.eulerMascheroniConstant - 2 * Real.log (dedekindEtaRect (L₂ / L₁)))) := by
  set ρ : ℝ := L₂ / L₁
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  set c : ℝ := L₁ * schwingerMass e / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hmu_top : Tendsto (fun s : ℝ => s * c) atTop atTop :=
    Tendsto.atTop_mul_const hc tendsto_id
  have hrew : ∀ᶠ s : ℝ in atTop,
      2 * e ^ 2 * oscPointVar (s * L₁) (s * L₂) e - Real.log (s * L₁) =
        -2 * Real.log (dedekindEtaRect ρ) +
          (harmonicSubHypot (s * c) - Real.log (s * c)) +
          Real.log (schwingerMass e / (2 * Real.pi)) -
          (1 / (2 * (s * c))) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * (s * c)) /
            (1 - Real.exp (-2 * Real.pi * ρ * (s * c)))) +
          2 * Real.pi ^ 2 / (e ^ 2 * ((s * L₁) * (s * L₂))) -
          expCothTail ρ (s * c) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hdecomp := two_mul_sq_mul_oscPointVar_decomp (mul_pos hs hL₁) (mul_pos hs hL₂) he
    have hρ_eq : (s * L₂) / (s * L₁) = ρ := by dsimp [ρ]; field_simp [hs.ne', hL₁.ne']
    have hμ_eq : (s * L₁) * schwingerMass e / (2 * Real.pi) = s * c := by dsimp [c]; ring
    rw [hρ_eq, hμ_eq] at hdecomp
    rw [hdecomp]
    have hlog_eq : Real.log (s * c) - Real.log (s * L₁) = Real.log (schwingerMass e / (2 * Real.pi)) := by
      rw [← Real.log_div (mul_pos hs hc).ne' (mul_pos hs hL₁).ne']
      congr 1; dsimp [c]; field_simp [hs.ne', hL₁.ne', Real.pi_ne_zero]
    linarith
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have h1 : Tendsto (fun s : ℝ => harmonicSubHypot (s * c) - Real.log (s * c)) atTop
      (nhds (Real.eulerMascheroniConstant - Real.log 2)) :=
    tendsto_harmonicSubHypot_sub_log.comp hmu_top
  have h2 : Tendsto (fun s : ℝ => (1 / (2 * (s * c))) *
      (1 + 2 * Real.exp (-2 * Real.pi * ρ * (s * c)) /
        (1 - Real.exp (-2 * Real.pi * ρ * (s * c))))) atTop (nhds 0) :=
    (tendsto_coth_div_two_zero hρ).comp hmu_top
  have h3 : Tendsto (fun s : ℝ => 2 * Real.pi ^ 2 / (e ^ 2 * ((s * L₁) * (s * L₂)))) atTop (nhds 0) := by
    have hden : Tendsto (fun s : ℝ => e ^ 2 * ((s * L₁) * (s * L₂))) atTop atTop := by
      have heq : (fun s : ℝ => e ^ 2 * ((s * L₁) * (s * L₂))) = fun s => (e ^ 2 * L₁ * L₂) * s ^ 2 :=
        funext fun s => by ring
      rw [heq]
      exact Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    exact tendsto_const_nhds.div_atTop hden
  have h4 : Tendsto (fun s : ℝ => expCothTail ρ (s * c)) atTop (nhds 0) :=
    (tendsto_expCothTail_zero hρ).comp hmu_top
  have hlim := (((((tendsto_const_nhds (x := -2 * Real.log (dedekindEtaRect ρ))).add h1).add
    (tendsto_const_nhds (x := Real.log (schwingerMass e / (2 * Real.pi))))).sub h2).add h3).sub h4
  have hval : -2 * Real.log (dedekindEtaRect ρ) + (Real.eulerMascheroniConstant - Real.log 2) +
      Real.log (schwingerMass e / (2 * Real.pi)) - 0 + 0 - 0 =
      Real.log (schwingerMass e / (4 * Real.pi)) + Real.eulerMascheroniConstant -
        2 * Real.log (dedekindEtaRect ρ) := by
    have hlog4 : Real.log (schwingerMass e / (4 * Real.pi)) =
        Real.log (schwingerMass e / (2 * Real.pi)) - Real.log 2 := by
      rw [← Real.log_div (by positivity) two_ne_zero]
      congr 1; ring
    linarith
  rwa [hval] at hlim

/-- **Exact Infinite-Volume Limit of the Finite-Volume Sachs–Wipf Chiral Condensate (`m_γ e^γ / (4π)`):**
for every fixed aspect ratio `L₁, L₂ > 0` and every coupling `e ≠ 0` (with `m_f = 0` taken first,
then volume scaling `s → ∞`),
`chiralCondDensity (s L₁) (s L₂) e → schwingerMass e * exp γ / (4π)`,
strictly independent of the aspect ratio `L₂ / L₁`. -/
theorem tendsto_chiralCondDensity_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) :
    Tendsto (fun s : ℝ => chiralCondDensity (s * L₁) (s * L₂) e)
      atTop (nhds (infiniteVolumeChiralCondensate e)) := by
  set ρ : ℝ := L₂ / L₁
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  set c : ℝ := L₁ * schwingerMass e / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hmu_top : Tendsto (fun s : ℝ => s * c) atTop atTop :=
    Tendsto.atTop_mul_const hc tendsto_id
  have hrew : ∀ᶠ s : ℝ in atTop,
      chiralCondDensity (s * L₁) (s * L₂) e =
        (schwingerMass e / (2 * Real.pi)) *
          Real.exp (harmonicSubHypot (s * c) - Real.log (s * c) -
            (1 / (2 * (s * c))) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * (s * c)) /
              (1 - Real.exp (-2 * Real.pi * ρ * (s * c)))) -
            expCothTail ρ (s * c)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hcan := chiralCondDensity_eq_exact_cancellation (mul_pos hs hL₁) (mul_pos hs hL₂) he
    have hρ_eq : (s * L₂) / (s * L₁) = ρ := by dsimp [ρ]; field_simp [hs.ne', hL₁.ne']
    have hμ_eq : (s * L₁) * schwingerMass e / (2 * Real.pi) = s * c := by dsimp [c]; ring
    simpa [hρ_eq, hμ_eq] using hcan
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hexp_arg : Tendsto (fun s : ℝ =>
      harmonicSubHypot (s * c) - Real.log (s * c) -
        (1 / (2 * (s * c))) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * (s * c)) /
          (1 - Real.exp (-2 * Real.pi * ρ * (s * c)))) -
        expCothTail ρ (s * c)) atTop (nhds (Real.eulerMascheroniConstant - Real.log 2)) := by
    have h1 := tendsto_harmonicSubHypot_sub_log.comp hmu_top
    have h2 := (tendsto_coth_div_two_zero hρ).comp hmu_top
    have h3 := (tendsto_expCothTail_zero hρ).comp hmu_top
    simpa using (h1.sub h2).sub h3
  have hexp_lim : Tendsto (fun s : ℝ =>
      (schwingerMass e / (2 * Real.pi)) *
        Real.exp (harmonicSubHypot (s * c) - Real.log (s * c) -
          (1 / (2 * (s * c))) * (1 + 2 * Real.exp (-2 * Real.pi * ρ * (s * c)) /
            (1 - Real.exp (-2 * Real.pi * ρ * (s * c)))) -
          expCothTail ρ (s * c))) atTop
      (nhds ((schwingerMass e / (2 * Real.pi)) * Real.exp (Real.eulerMascheroniConstant - Real.log 2))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).const_mul (schwingerMass e / (2 * Real.pi))
  have hval : (schwingerMass e / (2 * Real.pi)) * Real.exp (Real.eulerMascheroniConstant - Real.log 2) =
      infiniteVolumeChiralCondensate e := by
    unfold infiniteVolumeChiralCondensate
    rw [Real.exp_sub, Real.exp_log two_pos]
    ring
  rwa [hval] at hexp_lim

/-- **Exact Infinite-Volume Limit of `⟨ψ̄_L ψ_R⟩_θ` (`m_f = 0` first, then `s → ∞`):**
`qed2ChiralCondPlus (s L₁) (s L₂) e θ → e^{iθ} (m_γ e^γ / (4π))`. -/
theorem tendsto_qed2ChiralCondPlus_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * L₁) (s * L₂) e θ)
      atTop (nhds (Complex.exp (Complex.I * (θ : ℂ)) *
        ((schwingerMass e * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi) : ℝ) : ℂ))) := by
  have hrew : ∀ᶠ s : ℝ in atTop,
      qed2ChiralCondPlus (s * L₁) (s * L₂) e θ =
        Complex.exp (Complex.I * (θ : ℂ)) * (chiralCondDensity (s * L₁) (s * L₂) e : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (massless_qed2_chiral_condensate_theta (mul_pos hs hL₁) (mul_pos hs hL₂) e θ
      (fun _ _ => 0) (fun _ _ => 0) (0, 0) (0, 0)).2.2.1
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hreal := tendsto_chiralCondDensity_atTop hL₁ hL₂ he
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul _

/-- **Exact Infinite-Volume Limit of `⟨ψ̄_R ψ_L⟩_θ` (`m_f = 0` first, then `s → ∞`):**
`qed2ChiralCondMinus (s L₁) (s L₂) e θ → e^{-iθ} (m_γ e^γ / (4π))`. -/
theorem tendsto_qed2ChiralCondMinus_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    Tendsto (fun s : ℝ => qed2ChiralCondMinus (s * L₁) (s * L₂) e θ)
      atTop (nhds (Complex.exp (-(Complex.I * (θ : ℂ))) *
        ((schwingerMass e * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi) : ℝ) : ℂ))) := by
  have hrew : ∀ᶠ s : ℝ in atTop,
      qed2ChiralCondMinus (s * L₁) (s * L₂) e θ =
        Complex.exp (-(Complex.I * (θ : ℂ))) * (chiralCondDensity (s * L₁) (s * L₂) e : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (massless_qed2_chiral_condensate_theta (mul_pos hs hL₁) (mul_pos hs hL₂) e θ
      (fun _ _ => 0) (fun _ _ => 0) (0, 0) (0, 0)).2.2.2.1
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hreal := tendsto_chiralCondDensity_atTop hL₁ hL₂ he
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul _

/-- **Exact Infinite-Volume Limit of the Scalar Condensate `⟨ψ̄ ψ⟩_θ = ⟨ψ̄_L ψ_R⟩_θ + ⟨ψ̄_R ψ_L⟩_θ`:**
with `m_f = 0` taken first and volume scaling `s → ∞`,
`qed2ChiralCondPlus (s L₁) (s L₂) e θ + qed2ChiralCondMinus (s L₁) (s L₂) e θ → (m_γ e^γ / (2π)) cos θ`. -/
theorem tendsto_qed2ScalarCondensate_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * L₁) (s * L₂) e θ +
        qed2ChiralCondMinus (s * L₁) (s * L₂) e θ)
      atTop (nhds (((schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi) *
        Real.cos θ : ℝ) : ℂ))) := by
  have hrew : ∀ᶠ s : ℝ in atTop,
      qed2ChiralCondPlus (s * L₁) (s * L₂) e θ + qed2ChiralCondMinus (s * L₁) (s * L₂) e θ =
        ((2 * Real.cos θ * chiralCondDensity (s * L₁) (s * L₂) e : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (massless_qed2_chiral_condensate_theta (mul_pos hs hL₁) (mul_pos hs hL₂) e θ
      (fun _ _ => 0) (fun _ _ => 0) (0, 0) (0, 0)).2.2.2.2.1
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hreal : Tendsto (fun s : ℝ => 2 * Real.cos θ * chiralCondDensity (s * L₁) (s * L₂) e)
      atTop (nhds (schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi) * Real.cos θ)) := by
    have h1 := (tendsto_chiralCondDensity_atTop hL₁ hL₂ he).const_mul (2 * Real.cos θ)
    have hval : 2 * Real.cos θ * infiniteVolumeChiralCondensate e =
        schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi) * Real.cos θ := by
      unfold infiniteVolumeChiralCondensate; ring
    rwa [hval] at h1
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal

/-- **Exact Infinite-Volume Limit of the `θ`-Independent Opposite-Chirality Product:**
`⟨ψ̄_L ψ_R⟩_θ ⟨ψ̄_R ψ_L⟩_θ → (m_γ e^γ / (4π))²`. -/
theorem tendsto_qed2ChiralCond_mul_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * L₁) (s * L₂) e θ *
        qed2ChiralCondMinus (s * L₁) (s * L₂) e θ)
      atTop (nhds (((infiniteVolumeChiralCondensate e ^ 2 : ℝ) : ℂ))) := by
  have hrew : ∀ᶠ s : ℝ in atTop,
      qed2ChiralCondPlus (s * L₁) (s * L₂) e θ * qed2ChiralCondMinus (s * L₁) (s * L₂) e θ =
        ((chiralCondDensity (s * L₁) (s * L₂) e ^ 2 : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (massless_qed2_chiral_condensate_theta (mul_pos hs hL₁) (mul_pos hs hL₂) e θ
      (fun _ _ => 0) (fun _ _ => 0) (0, 0) (0, 0)).2.2.2.2.2.2.2.1
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hsq := (tendsto_chiralCondDensity_atTop hL₁ hL₂ he).pow 2
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp hsq

end

end SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
