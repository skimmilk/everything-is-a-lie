/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.SmallBetaUpperPerimeter
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.U1ThooftLargeLoopCoulomb

/-!
# 4D `U(1)` Villain 't Hooft Loops: Two-Sided Small-`β` Perimeter Law & Arbitrary-Size Large-`β` Rectangular Loops

Master reference module assembling both regimes for 4D `U(1)` Villain 't Hooft disorder loops:

1. **Genuine Two-Sided Small-`β` Perimeter Law (`u1Thooft_smallBeta_two_sided_perimeter_master`):**
   For every `0 < β ≤ 1 / 70`, every non-integer `α` (`0 < distToInt α`), and every finitely
   supported integer 2-current `S : Current2Z4` with unit boundary charges `|d₂ S| = 1` on
   `coboundary2Z4Supp S` (including every `dualRectSurfaceZ4 R T` with `R, T ≥ 1` and
   `singlePlaqSurfaceZ4`), both finite-box and infinite-volume expectations satisfy an explicit
   two-sided perimeter law:
   `exp(-smallBetaPerimeterCoeff β * |Γ*|) ≤ u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ≤ exp(-smallBetaUpperPerimeterCoeff β α * |Γ*|)`
   with `smallBetaUpperPerimeterCoeff β α = exp(-3 / β) * (1 - cos(2π α)) / (38 * (3 + 4 √β)) > 0`
   (and `smallBetaUpperPerimeterCoeff β α ≥ 4 * exp(-3 / β) * (distToInt α)² / (19 * (3 + 4 √β))`).
2. **Large-`β` Two-Sided Perimeter / Dual-Coulomb-Energy Law at Every Rectangular Loop Size
   (`u1Thooft_largeBeta_rectLoop_master`):**
   For fixed small fractional flux `0 < distToInt α ≤ rectLoopAlphaMax` (`= 1 / 231168000`) and
   EVERY `R ≥ 1`, `T ≥ 1` (no surface-area cap), ALL constants in both finite-box (`N ≥ 2`) and
   infinite-volume (`n → ∞`) two-sided dual-Coulomb-energy bounds at `β ≥ 186` are strictly
   independent of `N`, `R`, and `T`:
   - `exp(-2π² ‖α‖² β E_dual(Σ_{R, T})) ≤ u1BulkThooftLiminf β α Σ_{R, T} ≤ u1BulkThooftLimsup β α Σ_{R, T} ≤ exp(-(2π² ‖α‖² β - D(β, ‖α‖)) E_dual(Σ_{R, T})) ≤ exp(-π² ‖α‖² β E_dual(Σ_{R, T})) ≤ exp(-(π² ‖α‖² β / 12) (R + T))`.
3. **Static Magnetic Potential & `1 / R` Coulomb Interaction (`u1Thooft_static_magnetic_potential_master`):**
   Taking `n → ∞` first and `T → ∞` second at every fixed separation `R ≥ 1`:
   - Finite-`β` bounds at `β ≥ 170` in terms of `staticPotential3D R = 2 (green3D 0 - green3D R)`.
   - Exact `β → ∞` limit (`n → ∞`, then `T → ∞`, then `β → ∞`) at every fixed `R ≥ 1`:
     `V_mag(β, α, R) / (2π² ‖α‖² β) → staticPotential3D R`, with
     `(2 / 51840) / R ≤ 2 * green3D 0 - staticPotential3D R ≤ 102 / R`.
   - Explicit finite-`β` resolution window where `1 / R` dipole attraction strictly exceeds the
     finite-`β` monopole error, with window size diverging to `∞` as `β → ∞`.
4. **Non-Vacuous Witnesses:**
   - `u1Thooft_smallBeta_rect_witness`: `dualRectSurfaceZ4 100 100` (perimeter `400`) at
     `β = 1 / 70`, `α = 1 / 2`.
   - `u1Thooft_largeBeta_large_rect_witness`: `dualRectSurfaceZ4 1000000 1000000` at `β = 186`,
     `α = rectLoopAlphaMax`, explicitly verifying `1 / 8000 < distToInt α * √(surfaceNormSqZ4 S)`
     (strictly beyond the area-capped Sobolev bound) together with strictly nontrivial `< 1` decay.

## Scope

- The small-`β` upper perimeter bound holds for EVERY `β > 0` and EVERY non-integer `α` (including
  `α = 1 / 2`) for surfaces with unit boundary charges (or any integer charges with `α · (d₂ S)_c ∉ ℤ`).
- The arbitrary-size rectangular large-`β` two-sided dual-Coulomb-energy bounds remove the
  surface-area cap at fixed small fractional flux `0 < distToInt α ≤ rectLoopAlphaMax`. Extending
  arbitrary-size rectangular bounds all the way up to `distToInt α = 1 / 2` remains open.
- At fixed finite `β`, the upper and lower large-`β` bounds have distinct coefficients
  (`2π² ‖α‖² β - D(β, ‖α‖)` vs. `2π² ‖α‖² β`), so the fixed discrepancy `D(β, ‖α‖) · 2 G_{3D}(0) > 0`
  overwhelms the `1 / R` term once `R` is large enough; accordingly, the `1 / R` static magnetic
  Coulomb law is proved in the `β → ∞` limit at every fixed `R ≥ 1` (order `n → ∞`, then `T → ∞`,
  then `β → ∞`) and inside the explicit `β`-dependent resolution window, not as `R → ∞` at fixed
  finite `β`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-! ### 1. Headline Master Theorems -/

/-- **Master Theorem A: Genuine Two-Sided Small-`β` Perimeter Law (`0 < β ≤ 1 / 70`):**
For every `0 < β ≤ 1 / 70`, every non-integer `α` (`0 < distToInt α`), and every `S : Current2Z4`
with unit boundary charges `∀ c ∈ coboundary2Z4Supp S, |coboundary2Z4 S c| = 1`:
1. `0 < smallBetaUpperPerimeterCoeff β α`, with explicit quadratic lower bound in `distToInt α`;
2. `exp(-smallBetaPerimeterCoeff β * |Γ*|) ≤ u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ≤ exp(-smallBetaUpperPerimeterCoeff β α * |Γ*|)`
   (strictly `< 1` whenever `Γ* = coboundary2Z4Supp S` is nonempty). -/
theorem u1Thooft_smallBeta_two_sided_perimeter_master {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 70)
    {α : ℝ} (hα : 0 < distToInt α) (S : Current2Z4)
    (hUnit : ∀ c ∈ coboundary2Z4Supp S, |coboundary2Z4 S c| = 1) :
    0 < smallBetaUpperPerimeterCoeff β α ∧
    (4 * Real.exp (-3 / β) * (distToInt α) ^ 2) / (19 * (3 + 4 * Real.sqrt β)) ≤
      smallBetaUpperPerimeterCoeff β α ∧
    Real.exp (-(smallBetaPerimeterCoeff β * ((coboundary2Z4Supp S).card : ℝ))) ≤
      u1BulkThooftLiminf β α S ∧
    u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ∧
    u1BulkThooftLimsup β α S ≤
      Real.exp (-(smallBetaUpperPerimeterCoeff β α * ((coboundary2Z4Supp S).card : ℝ))) := by
  have hTS := u1BulkThooft_smallBeta_two_sided_perimeter hβ0 hβ α S hUnit
  have hQ : (4 * Real.exp (-3 / β) * (distToInt α) ^ 2) / (19 * (3 + 4 * Real.sqrt β)) =
      Real.exp (-3 / β) * (8 * (distToInt α) ^ 2) / (38 * (3 + 4 * Real.sqrt β)) := by
    have hDen : 3 + 4 * Real.sqrt β ≠ 0 := by positivity
    field_simp [hDen]; ring
  exact ⟨smallBetaUpperPerimeterCoeff_pos hβ0 hα,
    hQ.symm ▸ smallBetaUpperPerimeterCoeff_ge_distToInt_sq hβ0 α,
    hTS.1, hTS.2.1, hTS.2.2⟩

/-- **Master Theorem B1: Large-`β` Two-Sided Perimeter / Dual-Coulomb-Energy Law at Every Rectangular Loop Size:**
For EVERY `R ≥ 1`, `T ≥ 1` (no area cap), EVERY `β ≥ 186`, and EVERY fixed small fractional flux
`0 < distToInt α ≤ rectLoopAlphaMax`:
1. Sharp two-sided dual-Coulomb-energy bounds in infinite volume (all constants independent of `N, R, T`):
   `exp(-2π² ‖α‖² β E_dual) ≤ u1BulkThooftLiminf ≤ u1BulkThooftLimsup ≤ exp(-(2π² ‖α‖² β - D(β, ‖α‖)) E_dual)`;
2. Strictly nontrivial (`< 1`) dual-Coulomb and perimeter decay:
   `u1BulkThooftLimsup ≤ exp(-π² ‖α‖² β E_dual) ≤ exp(-(π² ‖α‖² β / 12) (R + T)) < 1`. -/
theorem u1Thooft_largeBeta_rectLoop_master {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    {β : ℝ} (hβ : 186 ≤ β) {α : ℝ} (hα0 : 0 < distToInt α) (hαMax : distToInt α ≤ rectLoopAlphaMax) :
    Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ≤
      u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T) ∧
    u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T) ≤
      u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ∧
    u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ≤
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ∧
    u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ≤
      Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ∧
    Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ≤
      Real.exp (-(Real.pi ^ 2 * (distToInt α) ^ 2 * β / 12) * ((R : ℝ) + (T : ℝ))) ∧
    Real.exp (-(Real.pi ^ 2 * (distToInt α) ^ 2 * β / 12) * ((R : ℝ) + (T : ℝ))) < 1 := by
  have hTS := u1BulkThooft_largeBeta_rectLoop_two_sided hR hT (by linarith : 170 ≤ β) hαMax
  have hNT := u1BulkThooft_largeBeta_rectLoop_nontrivial_upper hR hT hβ hαMax
  have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβPos : 0 < β := by linarith
  have hLt1 : Real.exp (-(Real.pi ^ 2 * (distToInt α) ^ 2 * β / 12) * ((R : ℝ) + (T : ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [show 0 < Real.pi ^ 2 * (distToInt α) ^ 2 * β / 12 by positivity])
  exact ⟨hTS.1, hTS.2.1, hTS.2.2, hNT.1, hNT.2, hLt1⟩

/-- **Master Theorem B2: Static Magnetic Potential & `1 / R` Coulomb Law (`n → ∞`, then `T → ∞`, then `β → ∞`):**
For EVERY fixed small fractional flux `0 < distToInt α ≤ rectLoopAlphaMax` and EVERY fixed separation `R ≥ 1`:
1. Exact `β → ∞` static magnetic potential limit on both `liminf` and `limsup` branches:
   `V_mag(β, α, R) / (2π² ‖α‖² β) → staticPotential3D R = 2 (green3D 0 - green3D R)`;
2. Explicit two-sided `1 / R` Coulomb interaction:
   `(2 / 51840) / R ≤ 2 * green3D 0 - staticPotential3D R ≤ 102 / R`;
3. For all sufficiently large finite `β`, `R` lies strictly inside the finite-`β` resolution window
   where `magPotentialLimsup β α R < (2π² ‖α‖² β - D(β, ‖α‖)) * (2 * green3D 0)` and
   `∀ᶠ R' in atTop, magPotentialLimsup β α R < magPotentialLiminf β α R'`. -/
theorem u1Thooft_static_magnetic_potential_master {α : ℝ} (hα0 : 0 < distToInt α)
    (hαMax : distToInt α ≤ rectLoopAlphaMax) {R : ℕ} (hR : 1 ≤ R) :
    Tendsto (fun β : ℝ => magPotentialLiminf β α R / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β))
      atTop (𝓝 (staticPotential3D R)) ∧
    Tendsto (fun β : ℝ => magPotentialLimsup β α R / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β))
      atTop (𝓝 (staticPotential3D R)) ∧
    (2 / 51840 : ℝ) / (R : ℝ) ≤ 2 * green3D 0 - staticPotential3D R ∧
    2 * green3D 0 - staticPotential3D R ≤ 102 / (R : ℝ) ∧
    ∀ᶠ β : ℝ in atTop,
      magPotentialLimsup β α R <
        (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * (2 * green3D 0) ∧
      ∀ᶠ R' : ℕ in atTop, magPotentialLimsup β α R < magPotentialLiminf β α R' := by
  obtain ⟨hL1, hL2, hC1, hC2⟩ := tendsto_magPotential_div_beta hα0 hαMax hR
  refine ⟨hL1, hL2, hC1, hC2, ?_⟩
  filter_upwards [eventually_ge_atTop (186 : ℝ), magPotential_coulomb_window_unbounded hα0 hR] with β hβ hWin
  exact magPotential_finiteBeta_coulomb_window hβ hα0 hαMax hR hWin

/-! ### 2. Non-Vacuous Concrete Witnesses -/

/-- Non-vacuous witness of the genuine two-sided small-`β` perimeter law on a `100 × 100`
rectangular dual loop (exact perimeter `400`) at `β = 1 / 70` and `α = 1 / 2`. -/
theorem u1Thooft_smallBeta_rect_witness :
    (coboundary2Z4Supp (dualRectSurfaceZ4 100 100)).card = 400 ∧
    0 < smallBetaUpperPerimeterCoeff (1 / 70) (1 / 2) ∧
    Real.exp (-(smallBetaPerimeterCoeff (1 / 70) * 400)) ≤
      u1BulkThooftLiminf (1 / 70) (1 / 2) (dualRectSurfaceZ4 100 100) ∧
    u1BulkThooftLimsup (1 / 70) (1 / 2) (dualRectSurfaceZ4 100 100) ≤
      Real.exp (-(smallBetaUpperPerimeterCoeff (1 / 70) (1 / 2) * 400)) ∧
    Real.exp (-(smallBetaUpperPerimeterCoeff (1 / 70) (1 / 2) * 400)) < 1 := by
  have hCard : (coboundary2Z4Supp (dualRectSurfaceZ4 100 100)).card = 400 := by
    rw [card_coboundary2Z4Supp_dualRectSurfaceZ4 (by omega) (by omega)]
  have hα : 0 < distToInt (1 / 2 : ℝ) := by
    rw [distToInt_eq_self_of_nonneg_of_le_half (by norm_num) (by norm_num)]; norm_num
  have hM := u1Thooft_smallBeta_two_sided_perimeter_master (by norm_num : (0 : ℝ) < 1 / 70) le_rfl
    hα (dualRectSurfaceZ4 100 100) (dualRectSurfaceZ4_unit_coboundary (by omega) (by omega))
  rw [hCard] at hM
  refine ⟨hCard, hM.1, by simpa using hM.2.2.1, by simpa using hM.2.2.2.2,
    Real.exp_lt_one_iff.mpr (by linarith [hM.1])⟩

/-- Non-vacuous witness of the arbitrary-size large-`β` rectangular loop theorem on a
`10⁶ × 10⁶` loop at `β = 186` and `α = rectLoopAlphaMax`, explicitly demonstrating both:
1. `1 / 8000 < distToInt rectLoopAlphaMax * √(surfaceNormSqZ4 (dualRectSurfaceZ4 1000000 1000000))`
   (strictly outside the area-capped Sobolev regime);
2. Strictly nontrivial (`< 1`) infinite-volume two-sided dual-Coulomb and perimeter decay. -/
theorem u1Thooft_largeBeta_large_rect_witness :
    (1 / 8000 : ℝ) < distToInt rectLoopAlphaMax *
      Real.sqrt (surfaceNormSqZ4 (dualRectSurfaceZ4 1000000 1000000)) ∧
    Real.exp (-2 * Real.pi ^ 2 * (distToInt rectLoopAlphaMax) ^ 2 * 186 *
        dualCoulombEnergy4D (dualRectSurfaceZ4 1000000 1000000)) ≤
      u1BulkThooftLiminf 186 rectLoopAlphaMax (dualRectSurfaceZ4 1000000 1000000) ∧
    u1BulkThooftLimsup 186 rectLoopAlphaMax (dualRectSurfaceZ4 1000000 1000000) ≤
      Real.exp (-(Real.pi ^ 2 * (distToInt rectLoopAlphaMax) ^ 2 * 186 / 12) * 2000000) ∧
    Real.exp (-(Real.pi ^ 2 * (distToInt rectLoopAlphaMax) ^ 2 * 186 / 12) * 2000000) < 1 := by
  have hDist : distToInt rectLoopAlphaMax = rectLoopAlphaMax :=
    distToInt_eq_self_of_nonneg_of_le_half rectLoopAlphaMax_pos.le
      (by unfold rectLoopAlphaMax rectGreenConst; norm_num)
  have hα0 : 0 < distToInt rectLoopAlphaMax := by rw [hDist]; exact rectLoopAlphaMax_pos
  have hαMax : distToInt rectLoopAlphaMax ≤ rectLoopAlphaMax := hDist.le
  have hBeyond : (1 / 8000 : ℝ) < distToInt rectLoopAlphaMax *
      Real.sqrt (surfaceNormSqZ4 (dualRectSurfaceZ4 1000000 1000000)) := by
    rw [hDist, surfaceNormSqZ4_dualRectSurfaceZ4,
      show ((1000000 : ℕ) : ℝ) * ((1000000 : ℕ) : ℝ) = (1000000 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    unfold rectLoopAlphaMax rectGreenConst; norm_num
  have hM := u1Thooft_largeBeta_rectLoop_master (R := 1000000) (T := 1000000)
    (by omega) (by omega) le_rfl hα0 hαMax
  have hSum : ((1000000 : ℕ) : ℝ) + ((1000000 : ℕ) : ℝ) = 2000000 := by norm_num
  rw [hSum] at hM
  exact ⟨hBeyond, hM.1, hM.2.2.2.1.trans hM.2.2.2.2.1, hM.2.2.2.2.2⟩

/-- Non-vacuous witness of the `β → ∞` static magnetic `1 / R` Coulomb potential at `R = 10`
and `α = rectLoopAlphaMax`. -/
theorem u1Thooft_static_potential_witness :
    0 < staticPotential3D 10 ∧
    (2 / 51840 : ℝ) / 10 ≤ 2 * green3D 0 - staticPotential3D 10 ∧
    2 * green3D 0 - staticPotential3D 10 ≤ 102 / 10 ∧
    Tendsto (fun β : ℝ => magPotentialLiminf β rectLoopAlphaMax 10 /
        (2 * Real.pi ^ 2 * (distToInt rectLoopAlphaMax) ^ 2 * β))
      atTop (𝓝 (staticPotential3D 10)) := by
  have hDist : distToInt rectLoopAlphaMax = rectLoopAlphaMax :=
    distToInt_eq_self_of_nonneg_of_le_half rectLoopAlphaMax_pos.le
      (by unfold rectLoopAlphaMax rectGreenConst; norm_num)
  have hM := u1Thooft_static_magnetic_potential_master (α := rectLoopAlphaMax)
    (by rw [hDist]; exact rectLoopAlphaMax_pos) hDist.le (R := 10) (by omega)
  exact ⟨staticPotential3D_pos (by omega), by simpa using hM.2.2.1, by simpa using hM.2.2.2.1, hM.1⟩

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
