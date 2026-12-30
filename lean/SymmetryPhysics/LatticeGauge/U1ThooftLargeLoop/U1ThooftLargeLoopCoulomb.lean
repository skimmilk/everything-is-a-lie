/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.RectDualEnergyLimit
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftInfiniteVolume

/-!
# Large-`β` Arbitrary-Size Rectangular 't Hooft Loops & Static Magnetic Potential

Combines the universal `(N, R, T)`-independent Green's function `ℓ^∞` bound
(`RectLoopGreenBound.abs_op3Inv_dualRectSurface_le_const`) with the cube-wise large-`β` upper bound
(`U1ThooftLargeBetaCoulomb.u1ThooftExpect_largeBeta_coulomb_upper_bound`), the exact `T → ∞`
Fejér-kernel static-potential limit (`RectDualEnergyLimit.tendsto_dualCoulombEnergy4D_dualRectSurface_div_T`),
and the two-sided 3D `1 / R` Coulomb decay (`Green3DCoulomb.green3D_two_sided_coulomb`) to establish:

1. **Two-Sided Perimeter / Dual-Coulomb-Energy Law at Every Rectangular Loop Size (`R, T ≥ 1`):**
   At fixed small fractional flux `0 < distToInt α ≤ rectLoopAlphaMax := 1 / (1000 * rectGreenConst)`
   and `β ≥ 170` (strictly `< 1` for `β ≥ 186`), ALL constants in both finite-box (`N ≥ 2`) and
   infinite-volume (`n → ∞`) two-sided dual-Coulomb-energy bounds are strictly independent of
   `N`, `R`, and `T` (removing the surface-area cap `distToInt α * ‖S‖₂ ≤ 1 / 8000`):
   `exp(-2π² ‖α‖² β E_dual(Σ_{R, T})) ≤ u1BulkThooftLiminf β α Σ_{R, T} ≤ Limsup ≤ exp(-(2π² ‖α‖² β - D(β, ‖α‖)) E_dual(Σ_{R, T}))`.
2. **Static Magnetic Potential (`n → ∞`, then `T → ∞` at fixed `R ≥ 1`):**
   - Finite-`β` bounds (`magPotential_largeBeta_bounds`):
     `(2π² ‖α‖² β - D(β, ‖α‖)) V_{3D}(R) ≤ V_mag^{inf}(β, α, R) ≤ V_mag^{sup}(β, α, R) ≤ 2π² ‖α‖² β V_{3D}(R)`.
   - Exact `β → ∞` static `1 / R` magnetic Coulomb potential (`tendsto_magPotential_div_beta`):
     for every fixed `R ≥ 1` (taking `n → ∞`, then `T → ∞`, then `β → ∞`),
     `V_mag(β, α, R) / (2π² ‖α‖² β) → V_{3D}(R) = 2 (G_{3D}(0) - G_{3D}(R))` with
     `(2 / 51840) / R ≤ 2 G_{3D}(0) - V_{3D}(R) ≤ 102 / R`.
   - Finite-`β` `1 / R` resolution window (`magPotential_finiteBeta_coulomb_window`,
     `magPotential_coulomb_window_unbounded`): at fixed finite `β ≥ 186`, the dipole attraction
     `4π² ‖α‖² β G_{3D}(R)` strictly exceeds the constant monopole error `D(β, ‖α‖) · 2 G_{3D}(0)`
     for all `1 ≤ R` in an explicit `β`-dependent window that diverges to `∞` as `β → ∞`.

## Scope

- The arbitrary-size rectangular loop bounds hold for fixed small fractional flux
  `0 < distToInt α ≤ rectLoopAlphaMax` (`= 1 / 231168000`). Extending to arbitrary loop sizes all
  the way up to `distToInt α = 1 / 2` remains open.
- At fixed finite `β`, the upper and lower bounds have distinct coefficients (`2π² ‖α‖² β - D(β, ‖α‖)`
  versus `2π² ‖α‖² β`), so the fixed discrepancy `D(β, ‖α‖) · 2 G_{3D}(0) > 0` overwhelms the `1 / R`
  term once `R` is sufficiently large; accordingly, the `1 / R` static magnetic Coulomb potential is
  stated strictly in the `β → ∞` limit at fixed `R` (order `n → ∞`, then `T → ∞`, then `β → ∞`) or
  inside the explicit `β`-dependent resolution window, not as `R → ∞` at fixed finite `β`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-! ### 1. Universal Flux Cap & Arbitrary-Size Rectangular Loop Bounds -/

/-- Universal `(N, R, T)`-independent fractional-flux threshold `α₀ = 1 / (1000 * rectGreenConst)`
guaranteeing cube-wise subcriticality for EVERY rectangular dual loop `dualRectSurfaceZ4 R T`
of arbitrary side lengths `R, T ≥ 1`. -/
def rectLoopAlphaMax : ℝ := 1 / (1000 * rectGreenConst)

lemma rectLoopAlphaMax_pos : 0 < rectLoopAlphaMax := by
  unfold rectLoopAlphaMax rectGreenConst; norm_num

/-- Explicit lower perimeter bound on `dualCoulombEnergy4D (dualRectSurfaceZ4 R T)`:
`(1 / 12) * (R + T) ≤ dualCoulombEnergy4D (dualRectSurfaceZ4 R T)` for every `R, T ≥ 1`. -/
lemma dualCoulombEnergy4D_dualRectSurface_ge_perim {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    (1 / 12 : ℝ) * ((R : ℝ) + (T : ℝ)) ≤ dualCoulombEnergy4D (dualRectSurfaceZ4 R T) := by
  have hGe := dualCoulombEnergy4D_ge_inv24_coboundary (dualRectSurfaceZ4 R T)
  have hSum : ∑ c ∈ coboundary2Z4Supp (dualRectSurfaceZ4 R T),
      (coboundary2Z4 (dualRectSurfaceZ4 R T) c : ℝ) ^ 2 = 2 * ((R : ℝ) + (T : ℝ)) := by
    have hEach : ∀ c ∈ coboundary2Z4Supp (dualRectSurfaceZ4 R T),
        (coboundary2Z4 (dualRectSurfaceZ4 R T) c : ℝ) ^ 2 = 1 := fun c hc => by
      have hUnit : |(coboundary2Z4 (dualRectSurfaceZ4 R T) c : ℝ)| = 1 := by
        exact_mod_cast dualRectSurfaceZ4_unit_coboundary hR hT c hc
      rw [← sq_abs, hUnit, one_pow]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_coboundary2Z4Supp_dualRectSurfaceZ4 hR hT]
    push_cast; ring
  rw [hSum] at hGe; linarith

lemma dualCoulombEnergy4D_dualRectSurface_pos {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    0 < dualCoulombEnergy4D (dualRectSurfaceZ4 R T) :=
  dualCoulombEnergy4D_pos_of_nonempty _ (coboundary2Z4Supp_dualRectSurfaceZ4_nonempty hR hT)

/-- **Finite-Box Two-Sided Dual-Coulomb-Energy Law for Arbitrary-Size Rectangular Loops (`N ≥ 2`):**
For EVERY `R ≥ 1`, `T ≥ 1` (no area cap), EVERY `lo : SiteZ4`, EVERY `N ≥ 2`, EVERY `β ≥ 170`, and
EVERY `α : ℝ` with `distToInt α ≤ rectLoopAlphaMax`:
`exp(-2π² ‖α‖² β E_dual^{Λ_N}) ≤ ⟨V_{α, Σ_{R, T}}⟩_{Λ_N, β} ≤ exp(-(2π² ‖α‖² β - thooftMonopoleCoeff β ‖α‖) E_dual^{Λ_N})`,
with ALL constants strictly independent of `N`, `R`, and `T`. -/
theorem u1ThooftExpect_largeBeta_rectLoop_two_sided {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (lo : SiteZ4) {N : ℕ} [NeZero N] (hN : 2 ≤ N) {β : ℝ} (hβ : 170 ≤ β) {α : ℝ}
    (hα : distToInt α ≤ rectLoopAlphaMax) :
    let f := intToReal2 (restrictSurfaceToBox lo (isoL N) (dualRectSurfaceZ4 R T))
    Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * boxDualCoulombEnergy (isoL N) f) ≤
      u1ThooftExpect (isoL N) β α f ∧
    u1ThooftExpect (isoL N) β α f ≤
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        boxDualCoulombEnergy (isoL N) f) := by
  intro f
  have hβ0 : 0 < β := by linarith
  have hSub : ∀ c : BoxCell (isoL N) 3,
      |distToInt α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000 := fun c => by
    rw [abs_of_nonneg (distToInt_nonneg α)]
    calc distToInt α * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c|
        ≤ rectLoopAlphaMax * rectGreenConst :=
          mul_le_mul hα (abs_op3Inv_dualRectSurface_le_const hR hT lo hN c)
            (abs_nonneg _) rectLoopAlphaMax_pos.le
      _ = 1 / 1000 := by
          unfold rectLoopAlphaMax; field_simp [rectGreenConst_pos.ne']
  rw [← u1ThooftExpect_distToInt (isoL N) hβ0 α (restrictSurfaceToBox lo (isoL N) (dualRectSurfaceZ4 R T))]
  exact ⟨u1ThooftExpect_ge_exp_neg_dualCoulomb (isoL N) hβ0 (distToInt α) f,
    u1ThooftExpect_largeBeta_coulomb_upper_bound hN hβ (distToInt α) f hSub⟩

/-- **Finite-Box Strictly Nontrivial (`< 1`) Large-`β` (`β ≥ 186`) Bound for Arbitrary-Size Rectangles.** -/
theorem u1ThooftExpect_largeBeta_rectLoop_nontrivial_upper {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (lo : SiteZ4) {N : ℕ} [NeZero N] (hN : 2 ≤ N) {β : ℝ} (hβ : 186 ≤ β) {α : ℝ}
    (hα : distToInt α ≤ rectLoopAlphaMax) :
    let f := intToReal2 (restrictSurfaceToBox lo (isoL N) (dualRectSurfaceZ4 R T))
    u1ThooftExpect (isoL N) β α f ≤
      Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * boxDualCoulombEnergy (isoL N) f) := by
  intro f
  refine (u1ThooftExpect_largeBeta_rectLoop_two_sided hR hT lo hN (by linarith) hα).2.trans
    (Real.exp_le_exp.mpr ?_)
  have hHalf := thooftMonopoleCoeff_le_half_main hβ (distToInt α)
  have hE0 := boxDualCoulombEnergy_nonneg (isoL N) f
  nlinarith

/-- **Infinite-Volume Two-Sided Dual-Coulomb-Energy Law at Every Rectangular Loop Size (`R, T ≥ 1`):**
For EVERY `R ≥ 1`, `T ≥ 1` (no area cap), EVERY `β ≥ 170`, and EVERY `α : ℝ` with
`distToInt α ≤ rectLoopAlphaMax`:
`exp(-2π² ‖α‖² β E_dual(Σ_{R, T})) ≤ u1BulkThooftLiminf β α Σ_{R, T} ≤ u1BulkThooftLimsup β α Σ_{R, T} ≤ exp(-(2π² ‖α‖² β - thooftMonopoleCoeff β ‖α‖) E_dual(Σ_{R, T}))`,
with ALL constants strictly independent of `N`, `R`, and `T`. -/
theorem u1BulkThooft_largeBeta_rectLoop_two_sided {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    {β : ℝ} (hβ : 170 ≤ β) {α : ℝ} (hα : distToInt α ≤ rectLoopAlphaMax) :
    Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ≤
      u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T) ∧
    u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T) ≤
      u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ∧
    u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ≤
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨hLo, hMid, _⟩ := u1BulkThooft_universal_bounds hβ0 α (dualRectSurfaceZ4 R T)
  have hBge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n => u1ThooftCenteredBox n β α (dualRectSurfaceZ4 R T)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ => (u1ThooftExpect_pos _ hβ0 α _).le)⟩
  have hLimHi : Tendsto (fun n : ℕ =>
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        boxDualCoulombEnergy (isoL (2 * n + 1))
          (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) (dualRectSurfaceZ4 R T)))))
      atTop (𝓝 (Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        dualCoulombEnergy4D (dualRectSurfaceZ4 R T)))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_boxDualCoulombEnergy_centeredBox _).const_mul _)
  have hHi : u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ≤
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) := by
    rw [← hLimHi.limsup_eq]
    refine Filter.limsup_le_limsup ?_ hBge.isCoboundedUnder_le hLimHi.isBoundedUnder_le
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : NeZero (2 * n + 1) := ⟨by omega⟩
    exact (u1ThooftExpect_largeBeta_rectLoop_two_sided hR hT (centeredBoxLo n) (by omega) hβ hα).2
  exact ⟨hLo, hMid, hHi⟩

/-- **Infinite-Volume Strictly Nontrivial (`< 1`) Large-`β` (`β ≥ 186`) Dual-Coulomb & Perimeter Decay
at Every Rectangular Loop Size (`R, T ≥ 1`):**
For EVERY `R ≥ 1`, `T ≥ 1`, `β ≥ 186`, and `distToInt α ≤ rectLoopAlphaMax`:
`u1BulkThooftLimsup β α Σ_{R, T} ≤ exp(-π² ‖α‖² β E_dual(Σ_{R, T})) ≤ exp(-(π² ‖α‖² β / 12) (R + T))`. -/
theorem u1BulkThooft_largeBeta_rectLoop_nontrivial_upper {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    {β : ℝ} (hβ : 186 ≤ β) {α : ℝ} (hα : distToInt α ≤ rectLoopAlphaMax) :
    u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ≤
      Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ∧
    Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ≤
      Real.exp (-(Real.pi ^ 2 * (distToInt α) ^ 2 * β / 12) * ((R : ℝ) + (T : ℝ))) := by
  have h1 : u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) ≤
      Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) := by
    refine (u1BulkThooft_largeBeta_rectLoop_two_sided hR hT (by linarith) hα).2.2.trans (Real.exp_le_exp.mpr ?_)
    have hHalf := thooftMonopoleCoeff_le_half_main hβ (distToInt α)
    have hE0 := dualCoulombEnergy4D_nonneg (dualRectSurfaceZ4 R T)
    nlinarith
  have h2 : Real.exp (-Real.pi ^ 2 * (distToInt α) ^ 2 * β * dualCoulombEnergy4D (dualRectSurfaceZ4 R T)) ≤
      Real.exp (-(Real.pi ^ 2 * (distToInt α) ^ 2 * β / 12) * ((R : ℝ) + (T : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hPer := dualCoulombEnergy4D_dualRectSurface_ge_perim hR hT
    have hPos : 0 ≤ Real.pi ^ 2 * (distToInt α) ^ 2 * β := by positivity
    nlinarith
  exact ⟨h1, h2⟩

/-! ### 2. Infinite-Volume Static Magnetic Potential (`n → ∞`, then `T → ∞`) & `1 / R` Coulomb Law -/

/-- Lower infinite-volume static magnetic potential branch `V_mag^{inf}(β, α, R)` obtained by taking
infinite volume `n → ∞` first and then temporal extent `T → ∞` at fixed separation `R`. -/
def magPotentialLiminf (β α : ℝ) (R : ℕ) : ℝ :=
  Filter.liminf (fun T : ℕ => -Real.log (u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T)) / (T : ℝ)) atTop

/-- Upper infinite-volume static magnetic potential branch `V_mag^{sup}(β, α, R)` obtained by taking
infinite volume `n → ∞` first and then temporal extent `T → ∞` at fixed separation `R`. -/
def magPotentialLimsup (β α : ℝ) (R : ℕ) : ℝ :=
  Filter.limsup (fun T : ℕ => -Real.log (u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T)) / (T : ℝ)) atTop

/-- **Finite-`β` Two-Sided Static Magnetic Potential Bounds (`∀ β ≥ 170`, `∀ R ≥ 1`):**
Taking `n → ∞` first and then `T → ∞` at fixed `R ≥ 1`:
`(2π² ‖α‖² β - thooftMonopoleCoeff β ‖α‖) * staticPotential3D R ≤ magPotentialLiminf β α R ≤ magPotentialLimsup β α R ≤ 2π² ‖α‖² β * staticPotential3D R`. -/
theorem magPotential_largeBeta_bounds {β : ℝ} (hβ : 170 ≤ β) {α : ℝ}
    (hα : distToInt α ≤ rectLoopAlphaMax) {R : ℕ} (hR : 1 ≤ R) :
    (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * staticPotential3D R ≤
      magPotentialLiminf β α R ∧
    magPotentialLiminf β α R ≤ magPotentialLimsup β α R ∧
    magPotentialLimsup β α R ≤ 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * staticPotential3D R := by
  have hβ0 : 0 < β := by linarith
  have hLimE := tendsto_dualCoulombEnergy4D_dualRectSurface_div_T R
  have hLimLo : Tendsto (fun T : ℕ =>
      (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        (dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / (T : ℝ)))
      atTop (𝓝 ((2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        staticPotential3D R)) :=
    hLimE.const_mul _
  have hLimHi : Tendsto (fun T : ℕ =>
      (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β) *
        (dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / (T : ℝ)))
      atTop (𝓝 (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * staticPotential3D R)) :=
    hLimE.const_mul _
  have hPt : ∀ T : ℕ, 1 ≤ T →
      (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
          (dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / (T : ℝ)) ≤
        -Real.log (u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T)) / (T : ℝ) ∧
      -Real.log (u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T)) / (T : ℝ) ≤
        -Real.log (u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T)) / (T : ℝ) ∧
      -Real.log (u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T)) / (T : ℝ) ≤
        (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β) *
          (dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / (T : ℝ)) := fun T hT => by
    have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hLo, hMid, hHi⟩ := u1BulkThooft_largeBeta_rectLoop_two_sided hR hT hβ hα
    have hInfPos : 0 < u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T) :=
      lt_of_lt_of_le (Real.exp_pos _) hLo
    have hSupPos : 0 < u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T) :=
      lt_of_lt_of_le hInfPos hMid
    have hLogLo := Real.log_le_log (Real.exp_pos _) hLo; rw [Real.log_exp] at hLogLo
    have hLogMid := Real.log_le_log hInfPos hMid
    have hLogHi := Real.log_le_log hSupPos hHi; rw [Real.log_exp] at hLogHi
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hTPos.le
    · exact div_le_div_of_nonneg_right (by linarith) hTPos.le
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hTPos.le
  have hBddSupLe : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℕ => -Real.log (u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T)) / (T : ℝ)) := by
    obtain ⟨M, hM⟩ := hLimHi.isBoundedUnder_le
    refine ⟨M, Filter.eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1, Filter.eventually_map.mp hM] with T hT hTM
    have h := hPt T hT; exact (h.2.1.trans h.2.2).trans hTM
  have hBddInfGe : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun T : ℕ => -Real.log (u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T)) / (T : ℝ)) := by
    obtain ⟨m, hm⟩ := hLimLo.isBoundedUnder_ge
    refine ⟨m, Filter.eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1, Filter.eventually_map.mp hm] with T hT hTm
    have h := hPt T hT; exact hTm.trans (h.1.trans h.2.1)
  have hBddSupGe : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun T : ℕ => -Real.log (u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T)) / (T : ℝ)) := by
    obtain ⟨m, hm⟩ := hLimLo.isBoundedUnder_ge
    refine ⟨m, Filter.eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1, Filter.eventually_map.mp hm] with T hT hTm
    exact hTm.trans (hPt T hT).1
  have hBddInfLe : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℕ => -Real.log (u1BulkThooftLiminf β α (dualRectSurfaceZ4 R T)) / (T : ℝ)) := by
    obtain ⟨M, hM⟩ := hLimHi.isBoundedUnder_le
    refine ⟨M, Filter.eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1, Filter.eventually_map.mp hM] with T hT hTM
    exact (hPt T hT).2.2.trans hTM
  have h1 : (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * staticPotential3D R ≤
      magPotentialLiminf β α R := by
    rw [← hLimLo.liminf_eq]
    exact Filter.liminf_le_liminf (by filter_upwards [eventually_ge_atTop 1] with T hT; exact (hPt T hT).1)
      hLimLo.isBoundedUnder_ge hBddSupLe.isCoboundedUnder_ge
  have h2 : magPotentialLiminf β α R ≤ magPotentialLimsup β α R := by
    calc magPotentialLiminf β α R
        ≤ Filter.limsup (fun T : ℕ => -Real.log (u1BulkThooftLimsup β α (dualRectSurfaceZ4 R T)) / (T : ℝ)) atTop :=
          Filter.liminf_le_limsup hBddSupLe hBddSupGe
      _ ≤ magPotentialLimsup β α R :=
          Filter.limsup_le_limsup (by filter_upwards [eventually_ge_atTop 1] with T hT; exact (hPt T hT).2.1)
            hBddSupGe.isCoboundedUnder_le hBddInfLe
  have h3 : magPotentialLimsup β α R ≤ 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * staticPotential3D R := by
    rw [← hLimHi.limsup_eq]
    exact Filter.limsup_le_limsup (by filter_upwards [eventually_ge_atTop 1] with T hT; exact (hPt T hT).2.2)
      hBddInfGe.isCoboundedUnder_le hLimHi.isBoundedUnder_le
  exact ⟨h1, h2, h3⟩

/-- **Exact `β → ∞` Static Magnetic `1 / R` Coulomb Potential at Every Fixed `R ≥ 1`:**
In the limit order `n → ∞` (infinite volume), then `T → ∞` (static potential), then `β → ∞`,
for every fixed `0 < distToInt α ≤ rectLoopAlphaMax` and every fixed `R ≥ 1`:
`V_mag(β, α, R) / (2π² ‖α‖² β) → staticPotential3D R = 2 (green3D 0 - green3D R)`
on both `liminf` and `limsup`, with explicit two-sided `1 / R` Coulomb interaction:
`(2 / 51840) / R ≤ 2 * green3D 0 - staticPotential3D R ≤ 102 / R`. -/
theorem tendsto_magPotential_div_beta {α : ℝ} (hα0 : 0 < distToInt α)
    (hαMax : distToInt α ≤ rectLoopAlphaMax) {R : ℕ} (hR : 1 ≤ R) :
    Tendsto (fun β : ℝ => magPotentialLiminf β α R / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β))
      atTop (𝓝 (staticPotential3D R)) ∧
    Tendsto (fun β : ℝ => magPotentialLimsup β α R / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β))
      atTop (𝓝 (staticPotential3D R)) ∧
    (2 / 51840 : ℝ) / (R : ℝ) ≤ 2 * green3D 0 - staticPotential3D R ∧
    2 * green3D 0 - staticPotential3D R ≤ 102 / (R : ℝ) := by
  have hLoLim : Tendsto (fun β : ℝ =>
      (1 - (thooftMonopoleCoeff β (distToInt α) / β) / (2 * Real.pi ^ 2 * (distToInt α) ^ 2)) *
        staticPotential3D R) atTop (𝓝 (staticPotential3D R)) := by
    have h0 := (tendsto_thooftMonopoleCoeff_div_beta_zero (distToInt α)).div_const
      (2 * Real.pi ^ 2 * (distToInt α) ^ 2)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (staticPotential3D R)
  have hSqueeze : ∀ (V : ℝ → ℝ),
      (∀ β, 170 ≤ β →
        (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * staticPotential3D R ≤ V β ∧
        V β ≤ 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * staticPotential3D R) →
      Tendsto (fun β : ℝ => V β / (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β)) atTop (𝓝 (staticPotential3D R)) := by
    intro V hV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLoLim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (170 : ℝ)] with β hβ
      have hβ0 : 0 < β := by linarith
      have hDen : 0 < 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β := by positivity
      rw [le_div_iff₀ hDen]
      have hEq : (1 - thooftMonopoleCoeff β (distToInt α) / β / (2 * Real.pi ^ 2 * (distToInt α) ^ 2)) *
          staticPotential3D R * (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β) =
          (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * staticPotential3D R := by
        field_simp [hβ0.ne', Real.pi_ne_zero, hα0.ne']
      linarith [(hV β hβ).1]
    · filter_upwards [eventually_ge_atTop (170 : ℝ)] with β hβ
      have hβ0 : 0 < β := by linarith
      have hDen : 0 < 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β := by positivity
      rw [div_le_iff₀ hDen]; linarith [(hV β hβ).2]
  have hC := green3D_two_sided_coulomb hR
  have hDiff : 2 * green3D 0 - staticPotential3D R = 2 * green3D R := by unfold staticPotential3D; ring
  have hLo2 : (2 / 51840 : ℝ) / (R : ℝ) = 2 * ((1 / 51840 : ℝ) / (R : ℝ)) := by ring
  have hHi2 : 102 / (R : ℝ) = 2 * (51 / (R : ℝ)) := by ring
  refine ⟨hSqueeze _ (fun β hβ => let h := magPotential_largeBeta_bounds hβ hαMax hR; ⟨h.1, h.2.1.trans h.2.2⟩),
    hSqueeze _ (fun β hβ => let h := magPotential_largeBeta_bounds hβ hαMax hR; ⟨h.1.trans h.2.1, h.2.2⟩),
    by rw [hDiff, hLo2]; linarith [hC.1], by rw [hDiff, hHi2]; linarith [hC.2]⟩

/-- **Finite-`β` `1 / R` Dipole Resolution Window:**
At fixed `β ≥ 186` and `0 < distToInt α ≤ rectLoopAlphaMax`, whenever `R ≥ 1` lies inside the
explicit `β`-dependent window where the `1 / R` dipole attraction exceeds the finite-`β` monopole
error (`thooftMonopoleCoeff β ‖α‖ * (5 / 2) < (4π² ‖α‖² β / 51840) / R`):
1. `magPotentialLimsup β α R < (2π² ‖α‖² β - thooftMonopoleCoeff β ‖α‖) * (2 * green3D 0)`
   (strictly below the asymptotic self-energy lower bound);
2. `∀ᶠ R' : ℕ in atTop, magPotentialLimsup β α R < magPotentialLiminf β α R'`
   (strict attractive separation between `R` and arbitrarily large `R'`). -/
theorem magPotential_finiteBeta_coulomb_window {β : ℝ} (hβ : 186 ≤ β) {α : ℝ}
    (hα0 : 0 < distToInt α) (hαMax : distToInt α ≤ rectLoopAlphaMax) {R : ℕ} (hR : 1 ≤ R)
    (hWin : thooftMonopoleCoeff β (distToInt α) * (5 / 2 : ℝ) <
      (4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β / 51840) / (R : ℝ)) :
    magPotentialLimsup β α R <
      (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * (2 * green3D 0) ∧
    ∀ᶠ R' : ℕ in atTop, magPotentialLimsup β α R < magPotentialLiminf β α R' := by
  have hβ0 : 0 < β := by linarith
  have hBnd := magPotential_largeBeta_bounds (by linarith : 170 ≤ β) hαMax hR
  have hGR := green3D_ge_const_div hR
  have hG0Le := green3D_zero_le
  have hGap : magPotentialLimsup β α R <
      (2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) * (2 * green3D 0) := by
    have hV : 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * staticPotential3D R =
        2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * (2 * green3D 0) -
          4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * green3D R := by
      unfold staticPotential3D; ring
    have hDip : (4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β / 51840) / (R : ℝ) ≤
        4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * green3D R := by
      rw [show (4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β / 51840) / (R : ℝ) =
        4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * ((1 / 51840 : ℝ) / (R : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hGR (by positivity)
    have hErr : thooftMonopoleCoeff β (distToInt α) * (2 * green3D 0) <
        (4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β / 51840) / (R : ℝ) := by
      rcases le_or_gt 0 (thooftMonopoleCoeff β (distToInt α)) with hD | hD
      · exact (mul_le_mul_of_nonneg_left (by linarith) hD).trans_lt hWin
      · have hNeg : thooftMonopoleCoeff β (distToInt α) * (2 * green3D 0) < 0 :=
          mul_neg_of_neg_of_pos hD (by linarith [green3D_zero_pos])
        have hPos : 0 < (4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β / 51840) / (R : ℝ) := by positivity
        linarith
    linarith [hBnd.2.2]
  refine ⟨hGap, ?_⟩
  set cEff : ℝ := 2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)
  have hcPos : 0 < cEff := by
    have hHalf := thooftMonopoleCoeff_le_half_main hβ (distToInt α)
    have hMain : 0 < Real.pi ^ 2 * (distToInt α) ^ 2 * β := by positivity
    dsimp [cEff]; linarith
  have hLimPot : Tendsto (fun R' : ℕ => cEff * staticPotential3D R') atTop (𝓝 (cEff * (2 * green3D 0))) := by
    have hG0Lim : Tendsto (fun R' : ℕ => green3D R') atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun R' : ℕ => (51 : ℝ) / (R' : ℝ)) atTop (𝓝 0)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with R' hR'
        exact le_trans (by positivity) (green3D_ge_const_div hR')
      · filter_upwards [eventually_ge_atTop 1] with R' hR'
        exact green3D_le_const_div hR'
    have hStat : Tendsto (fun R' : ℕ => staticPotential3D R') atTop (𝓝 (2 * green3D 0)) := by
      simpa [staticPotential3D] using (tendsto_const_nhds.sub hG0Lim).const_mul 2
    exact hStat.const_mul cEff
  filter_upwards [hLimPot.eventually (Ioi_mem_nhds hGap), eventually_ge_atTop 1] with R' hR'Gt hR'1
  exact lt_of_lt_of_le hR'Gt (magPotential_largeBeta_bounds (by linarith : 170 ≤ β) hαMax hR'1).1

/-- **Divergence of the Finite-`β` Resolution Window as `β → ∞`:**
For every fixed `R ≥ 1` and fixed `0 < distToInt α ≤ rectLoopAlphaMax`, the finite-`β` resolution
window condition holds for all sufficiently large `β`. -/
theorem magPotential_coulomb_window_unbounded {α : ℝ} (hα0 : 0 < distToInt α) {R : ℕ} (hR : 1 ≤ R) :
    ∀ᶠ β : ℝ in atTop,
      thooftMonopoleCoeff β (distToInt α) * (5 / 2 : ℝ) <
        (4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β / 51840) / (R : ℝ) := by
  have hLim : Tendsto (fun β : ℝ => (thooftMonopoleCoeff β (distToInt α) / β) * (5 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_thooftMonopoleCoeff_div_beta_zero (distToInt α)).mul_const (5 / 2 : ℝ)
  have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hThreshPos : 0 < (4 * Real.pi ^ 2 * (distToInt α) ^ 2 / 51840) / (R : ℝ) := by positivity
  filter_upwards [hLim.eventually (Iio_mem_nhds hThreshPos), eventually_gt_atTop (0 : ℝ)] with β hβLt hβ0
  have hMul := mul_lt_mul_of_pos_right hβLt hβ0
  have hL : thooftMonopoleCoeff β (distToInt α) / β * (5 / 2) * β =
      thooftMonopoleCoeff β (distToInt α) * (5 / 2) := by field_simp [hβ0.ne']
  have hR' : 4 * Real.pi ^ 2 * (distToInt α) ^ 2 / 51840 / (R : ℝ) * β =
      (4 * Real.pi ^ 2 * (distToInt α) ^ 2 * β / 51840) / (R : ℝ) := by ring
  linarith

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
