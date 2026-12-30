/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftDualEnergy4D
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftLargeBetaCoulomb
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1SharpCoulombMaster

/-!
# Infinite-Volume Centered-Box Bounds, Dual Coulomb Limit & Dirac Quantization Product

Passes the finite-box 4D `U(1)` Villain 't Hooft loop bounds on free-boundary centered boxes
`Λ_{2n+1} = [-n, n]⁴` (dual to cold-BC closed integer 2-forms) to the infinite-volume limit
`n → ∞`:

1. **Centered-Box Infinite-Volume `liminf` / `limsup` (`u1BulkThooftLiminf`, `u1BulkThooftLimsup`):**
   - Exact periodicities `α ↦ α + 1`, `α ↦ 1 - α`, and reduction to `distToInt α`.
   - Universal all-`β` lower bound `exp(-2π² ‖α‖² β E_dual(S)) ≤ u1BulkThooftLiminf ≤ Limsup ≤ 1`.
   - Small-`β` (`0 < β ≤ 1 / 70`) lower perimeter monopole-screening bound
     `exp(-smallBetaPerimeterCoeff β * |coboundary2Z4Supp S|) ≤ u1BulkThooftLiminf ≤ Limsup ≤ 1`,
     implying `lim_{β → 0⁺} u1BulkThooftLiminf β α S = 1` (and same for `Limsup`).
   - Large-`β` (`β ≥ 170`, strictly nontrivial `< 1` for `β ≥ 186`) subcritical two-sided dual
     Coulomb bound under `distToInt α * √(surfaceNormSqZ4 S) ≤ 1 / 8000`.
2. **Fixed-Loop `β → ∞` Dual Coulomb Asymptotic & Dirac Quantization Product (`β → ∞` after `n → ∞`):**
   For fixed `S` (`0 < dualCoulombEnergy4D S`), fixed `J : ClosedCurrentZ4` (`0 < coulombEnergy4D J`),
   and fixed small fractional flux `0 < distToInt α` with `distToInt α * √(surfaceNormSqZ4 S) ≤ 1 / 8000`:
   - `-log (u1BulkThooftLiminf β α S) / (2π² ‖α‖² β dualCoulombEnergy4D S) → 1` (and `Limsup → 1`),
   - `√(electricCouplingSq β J * magneticCouplingSqLiminf β α S) → 2π * distToInt α` (and `Limsup`).

## Scope Notes

- `u1BulkThooftLiminf` and `u1BulkThooftLimsup` are centered-box `liminf`/`limsup` bounds; uniqueness
  of the infinite-volume limit at large `β` is not claimed.
- At small `β` (`0 < β ≤ 1 / 70`), only the lower perimeter bound and `≤ 1` are proved (no nontrivial
  `< 1` upper bound). Both small `β` and large `β` obey perimeter-type bounds; what distinguishes the
  regimes is the decay-rate scaling (`C(β) → 0` as `β → 0⁺` vs. `2π² ‖α‖² β E_dual` at large `β`).
- At large `β`, the general-surface condition `distToInt α * ‖S‖₂ ≤ 1 / 8000` covers small fractional
  fluxes and bounded surfaces (excluding `α = 1/2, 1/3` and capping `‖S‖₂`), and the `β → ∞` limit
  is taken for a **fixed** loop after infinite volume. No claim is made for intermediate `β`
  (`1 / 70 < β < 170`) or for an exact Coulomb law or massless photon at finite `β`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. Centered-Box Infinite-Volume `liminf` / `limsup` Bounds & Symmetries -/

section InfiniteVolumeThooft

/-- Free-boundary centered-box 't Hooft loop expectation on `Λ_{2n+1} = [-n, n]⁴`. -/
def u1ThooftCenteredBox (n : ℕ) (β α : ℝ) (S : Current2Z4) : ℝ :=
  u1ThooftExpect (isoL (2 * n + 1)) β α (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S))

/-- Infinite-volume centered-box `liminf` of `⟨V_{α, S}⟩_{Λ_{2n+1}, β}`. -/
def u1BulkThooftLiminf (β α : ℝ) (S : Current2Z4) : ℝ :=
  Filter.liminf (fun n : ℕ => u1ThooftCenteredBox n β α S) atTop

/-- Infinite-volume centered-box `limsup` of `⟨V_{α, S}⟩_{Λ_{2n+1}, β}`. -/
def u1BulkThooftLimsup (β α : ℝ) (S : Current2Z4) : ℝ :=
  Filter.limsup (fun n : ℕ => u1ThooftCenteredBox n β α S) atTop

private lemma u1ThooftCenteredBox_bounded {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : Current2Z4) :
    Filter.IsBoundedUnder (· ≥ ·) atTop (fun n => u1ThooftCenteredBox n β α S) ∧
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n => u1ThooftCenteredBox n β α S) :=
  ⟨⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ => (u1ThooftExpect_pos _ hβ α _).le)⟩,
   ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ => u1ThooftExpect_le_one _ hβ α _)⟩⟩

lemma u1BulkThooftLiminf_add_one (β α : ℝ) (S : Current2Z4) :
    u1BulkThooftLiminf β (α + 1) S = u1BulkThooftLiminf β α S := by
  unfold u1BulkThooftLiminf u1ThooftCenteredBox
  simp_rw [u1ThooftExpect_add_one _ β α]

lemma u1BulkThooftLimsup_add_one (β α : ℝ) (S : Current2Z4) :
    u1BulkThooftLimsup β (α + 1) S = u1BulkThooftLimsup β α S := by
  unfold u1BulkThooftLimsup u1ThooftCenteredBox
  simp_rw [u1ThooftExpect_add_one _ β α]

lemma u1BulkThooftLiminf_one_sub {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : Current2Z4) :
    u1BulkThooftLiminf β (1 - α) S = u1BulkThooftLiminf β α S := by
  unfold u1BulkThooftLiminf u1ThooftCenteredBox
  simp_rw [u1ThooftExpect_one_sub_alpha _ hβ α]

lemma u1BulkThooftLimsup_one_sub {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : Current2Z4) :
    u1BulkThooftLimsup β (1 - α) S = u1BulkThooftLimsup β α S := by
  unfold u1BulkThooftLimsup u1ThooftCenteredBox
  simp_rw [u1ThooftExpect_one_sub_alpha _ hβ α]

lemma u1BulkThooftLiminf_distToInt {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : Current2Z4) :
    u1BulkThooftLiminf β (distToInt α) S = u1BulkThooftLiminf β α S := by
  unfold u1BulkThooftLiminf u1ThooftCenteredBox
  simp_rw [u1ThooftExpect_distToInt _ hβ α]

lemma u1BulkThooftLimsup_distToInt {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : Current2Z4) :
    u1BulkThooftLimsup β (distToInt α) S = u1BulkThooftLimsup β α S := by
  unfold u1BulkThooftLimsup u1ThooftCenteredBox
  simp_rw [u1ThooftExpect_distToInt _ hβ α]

/-- **Universal All-`β` Infinite-Volume Lower Bound (`∀ β > 0`):**
`exp(-2π² ‖α‖² β E_dual(S)) ≤ u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ≤ 1`. -/
theorem u1BulkThooft_universal_bounds {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : Current2Z4) :
    Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S) ≤
      u1BulkThooftLiminf β α S ∧
    u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ∧
    u1BulkThooftLimsup β α S ≤ 1 := by
  obtain ⟨hBge, hBle⟩ := u1ThooftCenteredBox_bounded hβ α S
  have hLimLo : Tendsto (fun n : ℕ =>
      Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β *
        boxDualCoulombEnergy (isoL (2 * n + 1)) (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S))))
      atTop (𝓝 (Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_boxDualCoulombEnergy_centeredBox S).const_mul _)
  have hLo : Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S) ≤
      u1BulkThooftLiminf β α S := by
    rw [← hLimLo.liminf_eq]
    exact Filter.liminf_le_liminf
      (Filter.Eventually.of_forall fun n => u1ThooftExpect_ge_exp_neg_distToInt_dualCoulomb _ hβ α _)
      hLimLo.isBoundedUnder_ge hBle.isCoboundedUnder_ge
  have hHi : u1BulkThooftLimsup β α S ≤ 1 :=
    Filter.limsup_le_of_le hBge.isCoboundedUnder_le
      (Filter.Eventually.of_forall fun n => u1ThooftExpect_le_one _ hβ α _)
  exact ⟨hLo, Filter.liminf_le_limsup hBle hBge, hHi⟩

/-- **Small-`β` Infinite-Volume Monopole-Screening Lower Perimeter Bound (`0 < β ≤ 1 / 70`):**
`exp(-smallBetaPerimeterCoeff β * |coboundary2Z4Supp S|) ≤ u1BulkThooftLiminf β α S ≤ Limsup ≤ 1`.
Note: only the lower perimeter bound and `≤ 1` are proved at small `β`. -/
theorem u1BulkThooft_smallBeta_perimeter_bound {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 70)
    (α : ℝ) (S : Current2Z4) :
    Real.exp (-(smallBetaPerimeterCoeff β * ((coboundary2Z4Supp S).card : ℝ))) ≤
      u1BulkThooftLiminf β α S ∧
    u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ∧
    u1BulkThooftLimsup β α S ≤ 1 := by
  obtain ⟨hBge, hBle⟩ := u1ThooftCenteredBox_bounded hβ0 α S
  have hLo : Real.exp (-(smallBetaPerimeterCoeff β * ((coboundary2Z4Supp S).card : ℝ))) ≤
      u1BulkThooftLiminf β α S := by
    refine Filter.le_liminf_of_le hBle.isCoboundedUnder_ge ?_
    filter_upwards [surfaceStrictInBox_eventually_centeredBox S] with n hIn
    rw [← (card_suppBd2_restrictSurface_eq hIn).1]
    exact (u1ThooftExpect_smallBeta_perimeter_bound _ hβ0 hβ α _).1
  exact ⟨hLo, Filter.liminf_le_limsup hBle hBge, (u1BulkThooft_universal_bounds hβ0 α S).2.2⟩

/-- **Total Small-`β` Magnetic Screening (`β → 0⁺`):**
For every fixed `α : ℝ` and `S : Current2Z4`, both `u1BulkThooftLiminf β α S → 1` and
`u1BulkThooftLimsup β α S → 1` as `β → 0⁺`. -/
theorem tendsto_u1BulkThooft_smallBeta_one (α : ℝ) (S : Current2Z4) :
    Tendsto (fun β : ℝ => u1BulkThooftLiminf β α S) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun β : ℝ => u1BulkThooftLimsup β α S) (𝓝[>] 0) (𝓝 1) := by
  have hLoLim : Tendsto (fun β : ℝ => Real.exp (-(smallBetaPerimeterCoeff β * ((coboundary2Z4Supp S).card : ℝ))))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun β : ℝ => -(smallBetaPerimeterCoeff β * ((coboundary2Z4Supp S).card : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_smallBetaPerimeterCoeff_zero.mul_const ((coboundary2Z4Supp S).card : ℝ)).neg
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  have hEv : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β ∧ β ≤ 1 / 70 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 70)] with β hβ
    exact ⟨hβ.1, hβ.2.le⟩
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hLoLim tendsto_const_nhds
      (by filter_upwards [hEv] with β hβ; exact (u1BulkThooft_smallBeta_perimeter_bound hβ.1 hβ.2 α S).1)
      (by filter_upwards [hEv] with β hβ
          have h := u1BulkThooft_smallBeta_perimeter_bound hβ.1 hβ.2 α S
          exact h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLoLim tendsto_const_nhds
      (by filter_upwards [hEv] with β hβ
          have h := u1BulkThooft_smallBeta_perimeter_bound hβ.1 hβ.2 α S
          exact h.1.trans h.2.1)
      (by filter_upwards [hEv] with β hβ; exact (u1BulkThooft_smallBeta_perimeter_bound hβ.1 hβ.2 α S).2.2)⟩

/-- **Large-`β` (`β ≥ 170`) Subcritical Infinite-Volume Two-Sided Dual Coulomb Bound:**
Under `distToInt α * √(surfaceNormSqZ4 S) ≤ 1 / 8000` (small fractional flux and bounded surface),
both `u1BulkThooftLiminf` and `u1BulkThooftLimsup` lie in the sharp two-sided dual Coulomb interval
`[exp(-2π² ‖α‖² β E_dual(S)), exp(-(2π² ‖α‖² β - thooftMonopoleCoeff β ‖α‖) E_dual(S))]`
(which is strictly nontrivial `< 1` for `β ≥ 186` whenever `distToInt α ≠ 0` and `E_dual(S) > 0`). -/
theorem u1BulkThooft_largeBeta_two_sided {β : ℝ} (hβ : 170 ≤ β) (α : ℝ) (S : Current2Z4)
    (hNorm : distToInt α * Real.sqrt (surfaceNormSqZ4 S) ≤ 1 / 8000) :
    Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S) ≤
      u1BulkThooftLiminf β α S ∧
    u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ∧
    u1BulkThooftLimsup β α S ≤
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        dualCoulombEnergy4D S) := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨hLo, hMid, _⟩ := u1BulkThooft_universal_bounds hβ0 α S
  obtain ⟨hBge, _⟩ := u1ThooftCenteredBox_bounded hβ0 α S
  have hLimHi : Tendsto (fun n : ℕ =>
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        boxDualCoulombEnergy (isoL (2 * n + 1)) (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S))))
      atTop (𝓝 (Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        dualCoulombEnergy4D S))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_boxDualCoulombEnergy_centeredBox S).const_mul _)
  have hHi : u1BulkThooftLimsup β α S ≤
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        dualCoulombEnergy4D S) := by
    rw [← hLimHi.limsup_eq]
    refine Filter.limsup_le_limsup ?_ hBge.isCoboundedUnder_le hLimHi.isBoundedUnder_le
    filter_upwards [surfaceStrictInBox_eventually_centeredBox S, eventually_ge_atTop 1] with n hIn hn1
    have : NeZero (2 * n + 1) := ⟨by omega⟩
    have hNormBox : distToInt α * Real.sqrt (bDot ℝ
        (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S))
        (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S))) ≤ 1 / 8000 := by
      rwa [bDot_restrictSurface_eq_surfaceNormSqZ4 hIn]
    exact (u1ThooftExpect_largeBeta_two_sided_int (N := 2 * n + 1) (by omega) hβ α _ hNormBox).2
  exact ⟨hLo, hMid, hHi⟩

/-- **Nontrivial (`< 1`) Large-`β` (`β ≥ 186`) Infinite-Volume Upper Bound:**
For `β ≥ 186` and `distToInt α * √(surfaceNormSqZ4 S) ≤ 1 / 8000`,
`u1BulkThooftLimsup β α S ≤ exp(-π² ‖α‖² β dualCoulombEnergy4D S)`. -/
theorem u1BulkThooft_largeBeta_nontrivial_upper {β : ℝ} (hβ : 186 ≤ β) (α : ℝ) (S : Current2Z4)
    (hNorm : distToInt α * Real.sqrt (surfaceNormSqZ4 S) ≤ 1 / 8000) :
    u1BulkThooftLimsup β α S ≤
      Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S) := by
  refine (u1BulkThooft_largeBeta_two_sided (by linarith) α S hNorm).2.2.trans (Real.exp_le_exp.mpr ?_)
  have hHalf := thooftMonopoleCoeff_le_half_main hβ (distToInt α)
  have hE0 := dualCoulombEnergy4D_nonneg S
  nlinarith

/-- **Fixed-Loop `β → ∞` Dual Coulomb Asymptotic (after infinite volume):**
For fixed `S : Current2Z4` with `0 < dualCoulombEnergy4D S` and fixed `α : ℝ` with
`0 < distToInt α` and `distToInt α * √(surfaceNormSqZ4 S) ≤ 1 / 8000`:
`-log (u1BulkThooftLiminf β α S) / (2π² ‖α‖² β dualCoulombEnergy4D S) → 1` (and same for `Limsup`). -/
theorem u1BulkThooft_asymptotic_dual_coulomb (α : ℝ) (S : Current2Z4)
    (hE : 0 < dualCoulombEnergy4D S) (hα : 0 < distToInt α)
    (hNorm : distToInt α * Real.sqrt (surfaceNormSqZ4 S) ≤ 1 / 8000) :
    Tendsto (fun β : ℝ =>
        -Real.log (u1BulkThooftLiminf β α S) /
          (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S)) atTop (𝓝 1) ∧
    Tendsto (fun β : ℝ =>
        -Real.log (u1BulkThooftLimsup β α S) /
          (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S)) atTop (𝓝 1) := by
  have hLoLim : Tendsto (fun β : ℝ =>
      1 - (thooftMonopoleCoeff β (distToInt α) / β) / (2 * Real.pi ^ 2 * (distToInt α) ^ 2)) atTop (𝓝 1) := by
    have h0 := (tendsto_thooftMonopoleCoeff_div_beta_zero (distToInt α)).div_const
      (2 * Real.pi ^ 2 * (distToInt α) ^ 2)
    simpa using tendsto_const_nhds.sub h0
  have hBnd : ∀ (V : ℝ → ℝ),
      (∀ β, 170 ≤ β →
        Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S) ≤ V β ∧
        V β ≤ Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
          dualCoulombEnergy4D S)) →
      Tendsto (fun β : ℝ =>
        -Real.log (V β) / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S)) atTop (𝓝 1) := by
    intro V hV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLoLim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (170 : ℝ)] with β hβ
      have hβ0 : 0 < β := by linarith
      obtain ⟨hLo, hHi⟩ := hV β hβ
      have hVPos : 0 < V β := lt_of_lt_of_le (Real.exp_pos _) hLo
      have hLogHi := Real.log_le_log hVPos hHi
      rw [Real.log_exp] at hLogHi
      have hDen : 0 < 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S := by positivity
      rw [le_div_iff₀ hDen]
      have hEq : (1 - thooftMonopoleCoeff β (distToInt α) / β / (2 * Real.pi ^ 2 * (distToInt α) ^ 2)) *
          (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S) =
          (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * dualCoulombEnergy4D S := by
        field_simp [hβ0.ne', Real.pi_ne_zero, hα.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (170 : ℝ)] with β hβ
      have hβ0 : 0 < β := by linarith
      obtain ⟨hLo, _⟩ := hV β hβ
      have hLogLo := Real.log_le_log (Real.exp_pos _) hLo
      rw [Real.log_exp] at hLogLo
      have hDen : 0 < 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S := by positivity
      rw [div_le_iff₀ hDen]; linarith
  exact ⟨hBnd _ (fun β hβ => let h := u1BulkThooft_largeBeta_two_sided hβ α S hNorm; ⟨h.1, h.2.1.trans h.2.2⟩),
    hBnd _ (fun β hβ => let h := u1BulkThooft_largeBeta_two_sided hβ α S hNorm; ⟨h.1.trans h.2.1, h.2.2⟩)⟩

/-! ### 2. Effective Electric & Magnetic Couplings and Dirac Quantization Product -/

/-- Effective squared electric coupling `e_eff²(β; J) = -2 log ⟨W_J⟩_∞ / E_Coul(J)` (asymptotic `1 / β`). -/
def electricCouplingSq (β : ℝ) (J : ClosedCurrentZ4) : ℝ :=
  -2 * Real.log (u1BulkWilson β J) / coulombEnergy4D J

/-- Effective squared magnetic coupling (`liminf` branch) `g_eff²(β; α, S) = -2 log ⟨V⟩_liminf / E_dual(S)`. -/
def magneticCouplingSqLiminf (β α : ℝ) (S : Current2Z4) : ℝ :=
  -2 * Real.log (u1BulkThooftLiminf β α S) / dualCoulombEnergy4D S

/-- Effective squared magnetic coupling (`limsup` branch) `g_eff²(β; α, S) = -2 log ⟨V⟩_limsup / E_dual(S)`. -/
def magneticCouplingSqLimsup (β α : ℝ) (S : Current2Z4) : ℝ :=
  -2 * Real.log (u1BulkThooftLimsup β α S) / dualCoulombEnergy4D S

/-- **Exact Fixed-Loop `β → ∞` Dirac Quantization Product (`e_eff · g_eff → 2π · distToInt α`):**
Combining the electric Wilson free-photon limit (`u1BulkWilson_asymptotic_coulomb_law`) with the
magnetic 't Hooft dual Coulomb limit (`u1BulkThooft_asymptotic_dual_coulomb`), for fixed `J`, `S`,
and small `0 < distToInt α` (`distToInt α * √(surfaceNormSqZ4 S) ≤ 1 / 8000`):
`e_eff²(β; J) * g_eff²(β; α, S) → (2π · distToInt α)²` and
`√(e_eff²(β; J) * g_eff²(β; α, S)) → 2π · distToInt α` as `β → ∞` (on both `liminf` and `limsup`). -/
theorem u1_dirac_quantization_product (J : ClosedCurrentZ4) (hEJ : 0 < coulombEnergy4D J)
    (α : ℝ) (S : Current2Z4) (hES : 0 < dualCoulombEnergy4D S) (hα : 0 < distToInt α)
    (hNorm : distToInt α * Real.sqrt (surfaceNormSqZ4 S) ≤ 1 / 8000) :
    Tendsto (fun β : ℝ => electricCouplingSq β J * magneticCouplingSqLiminf β α S)
      atTop (𝓝 ((2 * Real.pi * distToInt α) ^ 2)) ∧
    Tendsto (fun β : ℝ => Real.sqrt (electricCouplingSq β J * magneticCouplingSqLiminf β α S))
      atTop (𝓝 (2 * Real.pi * distToInt α)) ∧
    Tendsto (fun β : ℝ => electricCouplingSq β J * magneticCouplingSqLimsup β α S)
      atTop (𝓝 ((2 * Real.pi * distToInt α) ^ 2)) ∧
    Tendsto (fun β : ℝ => Real.sqrt (electricCouplingSq β J * magneticCouplingSqLimsup β α S))
      atTop (𝓝 (2 * Real.pi * distToInt α)) := by
  have hW : Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β J) / coulombEnergy4D J) atTop (𝓝 1) := by
    simpa [div_self hEJ.ne'] using (u1BulkWilson_asymptotic_coulomb_law J).div_const (coulombEnergy4D J)
  obtain ⟨hVInf, hVSup⟩ := u1BulkThooft_asymptotic_dual_coulomb α S hES hα hNorm
  have hProd : ∀ (gSq : ℝ → ℝ) (V : ℝ → ℝ),
      (∀ β, gSq β = -2 * Real.log (V β) / dualCoulombEnergy4D S) →
      Tendsto (fun β : ℝ => -Real.log (V β) / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S))
        atTop (𝓝 1) →
      Tendsto (fun β : ℝ => electricCouplingSq β J * gSq β) atTop (𝓝 ((2 * Real.pi * distToInt α) ^ 2)) ∧
      Tendsto (fun β : ℝ => Real.sqrt (electricCouplingSq β J * gSq β)) atTop (𝓝 (2 * Real.pi * distToInt α)) := by
    intro gSq V hg hV
    have hSqLim : Tendsto (fun β : ℝ =>
        ((-2 * β * Real.log (u1BulkWilson β J) / coulombEnergy4D J) *
         (-Real.log (V β) / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D S))) *
        (2 * Real.pi * distToInt α) ^ 2) atTop (𝓝 ((2 * Real.pi * distToInt α) ^ 2)) := by
      simpa using ((hW.mul hV).mul_const ((2 * Real.pi * distToInt α) ^ 2))
    have hEq : Tendsto (fun β : ℝ => electricCouplingSq β J * gSq β) atTop (𝓝 ((2 * Real.pi * distToInt α) ^ 2)) := by
      refine hSqLim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      rw [hg β]; unfold electricCouplingSq
      field_simp [hβ.ne', hEJ.ne', hES.ne', Real.pi_ne_zero, hα.ne']
    have hSqrt : Tendsto (fun β : ℝ => Real.sqrt (electricCouplingSq β J * gSq β)) atTop
        (𝓝 (2 * Real.pi * distToInt α)) := by
      have hC := (Real.continuous_sqrt.tendsto ((2 * Real.pi * distToInt α) ^ 2)).comp hEq
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * distToInt α)] at hC
    exact ⟨hEq, hSqrt⟩
  obtain ⟨h1, h2⟩ := hProd _ _ (fun _ => rfl) hVInf
  obtain ⟨h3, h4⟩ := hProd _ _ (fun _ => rfl) hVSup
  exact ⟨h1, h2, h3, h4⟩

end InfiniteVolumeThooft

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
