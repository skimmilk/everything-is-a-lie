/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopoleFactorization
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DFoldingSpinWave
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopolePolymerGas

/-!
# Volume-Uniform Finite-Box Large-`β` Perimeter Law & Vanishing String Tension on `Λ_N`

Assembles the exact spin-wave × monopole factorization (`MonopoleFactorization.lean`), the
16-fold method-of-images spin-wave perimeter bound (`Box4DFoldingSpinWave.lean`), the Gaussian
operator split + 2-term AM-GM transfer (`MonopoleGaussianSplit.lean`), and the Kotecký–Preiss
monopole log-Hessian lower bound (`MonopolePolymerGas.lean`) on the free-boundary 4D box
`Λ_N = [0, N - 1]^4` (`N ≥ 2`, `H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`, contrasting with periodic `T⁴(N)`)
to prove:

1. `boxVillain_coulomb_lower_bound`: for universal `β ≥ 170` (independent of `N, q, S`) and EVERY
   integer spanning surface `S ∈ ℤ^{C²(Λ_N)}` (interior or boundary),
   `Real.exp (-((1 / (2 * β) + 1) * q² * ‖B_J‖₂²)) ≤ (boxVillainWilsonExpect (isoL N) β q (d₁* S)).re`.
2. `boxVillain_rect_perimeter_law`: volume-uniform finite-box perimeter law for every `β ≥ 170`,
   every `q : ℤ`, every box size `N ≥ 2`, and every corner/boundary rectangular `R × T` Wilson
   loop `boxRectLoopCurrent N R T` at transverse coordinates `x₁ = x₂ = 0` (`1 ≤ R, T < N`):
   `Real.exp (-((1 / (2 * β) + 1) * q² * 108 * (2 R + 2 T))) ≤ (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤ 1`.
3. `boxVillain_rect_vanishing_string_tension`: for every `β ≥ 170`, every `q : ℤ`, and every
   box-size sequence `N : ℕ → ℕ` with `∀ R, R + 1 ≤ N R`, the finite-box square-loop string tension
   `-(log Re⟨W_{q, R×R}⟩_{Λ_{N R}}) / R²` converges to `0` as `R → ∞`.

Scope note: these are volume-uniform finite-box bounds on `Λ_N`; the infinite-volume limit,
existence of a critical threshold `β_c`, and existence of a massless photon are not proved here.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

section CoulombPerimeterLaw

/-- Universal upper bound `(boxVillainWilsonExpect L β q J).re ≤ 1` for every `β > 0`. -/
lemma boxVillainWilsonExpect_re_le_one (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (q : ℤ) (J : BCochain ℤ L 1) :
    (boxVillainWilsonExpect L β q J).re ≤ 1 := by
  have hContVil : Continuous (boxVillainWeight L β) := by
    have hV1 : Continuous (villainWeightU1 β) := by
      have hC : Continuous (fun u : U1 => (villainWeightU1 β u : ℂ)) := by
        have hEq : (fun u : U1 => (villainWeightU1 β u : ℂ)) = fun u =>
            (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) * ∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m u :=
          funext fun u => villainWeightU1_poisson_expansion hβ u
        rw [hEq]
        refine continuous_const.mul (continuous_tsum (fun m => continuous_const.mul (continuous_u1Char m))
          (summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * β))) fun m u => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
        exact le_of_eq (by congr 1; ring)
      exact Complex.continuous_re.comp hC
    exact continuous_finsetProd _ fun p _ => hV1.comp (continuous_boxPlaqAngle L p)
  have hIntVil : Integrable (boxVillainWeight L β) (μBox4D L) :=
    hContVil.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZpos : 0 < boxVillainZ L β := boxVillainZ_pos L hβ
  have hNorm : ‖boxVillainWilsonExpect L β q J‖ ≤ 1 := by
    unfold boxVillainWilsonExpect
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le, div_le_one hZpos]
    calc ‖∫ A : BoxConfig4D L, boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)‖
        ≤ ∫ A : BoxConfig4D L, ‖boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ)‖ ∂(μBox4D L) :=
          norm_integral_le_integral_norm _
      _ = ∫ A : BoxConfig4D L, boxVillainWeight L β A ∂(μBox4D L) :=
          integral_congr_ae (Filter.Eventually.of_forall fun A => by
            dsimp only; rw [norm_mul, norm_boxWilsonLoop, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (boxVillainWeight_pos L hβ A).le])
      _ = boxVillainZ L β := rfl
  exact (Complex.re_le_norm _).trans hNorm

/-- **General Large-`β` Finite-Box Lower Bound on `Λ_N`:**
For every box size `N ≥ 2`, universal coupling `β ≥ 170`, integer charge `q : ℤ`, and integer
spanning surface `S ∈ ℤ^{C²(Λ_N)}` (interior or boundary),
`Real.exp (-((1 / (2 * β) + 1) * q² * ‖B_J‖₂²)) ≤ (boxVillainWilsonExpect (isoL N) β q (d₁* S)).re`. -/
theorem boxVillain_coulomb_lower_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (q : ℤ) (S : BCochain ℤ (isoL N) 2) :
    Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 *
      bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
        (spinWaveField2 (isoL N) (fun p => (S p : ℝ))))) ≤
      (boxVillainWilsonExpect (isoL N) β q (bdAdj ℤ (isoL N) 1 S)).re := by
  have hβPos : 0 < β := by linarith
  have hFac := congrArg Complex.re (boxVillainWilsonExpect_eq_spinWave_mul_monopole (isoL N) hβPos q S)
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at hFac
  rw [hFac]
  let B := spinWaveField2 (isoL N) (fun p => (S p : ℝ))
  have hMon : Real.exp (-((q : ℝ) ^ 2 * bDot ℝ B B)) ≤ monopoleExpect (isoL N) β q S :=
    monopoleExpect_ge_of_pointwise_log_bound (isoL N) hβPos q S
      (monopoleGasF_pointwise_log_lower_bound hN hβ q S)
  calc Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * bDot ℝ B B))
      = Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * bDot ℝ B B) * Real.exp (-((q : ℝ) ^ 2 * bDot ℝ B B)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * bDot ℝ B B) * monopoleExpect (isoL N) β q S :=
          mul_le_mul_of_nonneg_left hMon (Real.exp_pos _).le

/-- **Volume-Uniform Finite-Box Large-`β` Perimeter Law on `Λ_N`:**
For every universal `β ≥ 170`, every charge `q : ℤ`, every box size `N ≥ 2`, and every
corner/boundary rectangular `R × T` Wilson loop `boxRectLoopCurrent N R T` at `x₁ = x₂ = 0`
(`1 ≤ R, T < N`),
`Real.exp (-((1 / (2 * β) + 1) * q² * 108 * (2 R + 2 T))) ≤ (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤ 1`. -/
theorem boxVillain_rect_perimeter_law {β : ℝ} (hβ : 170 ≤ β) (q : ℤ)
    (N R T : ℕ) (hN : 2 ≤ N) (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N) :
    Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
      (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ∧
    (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤ 1 := by
  have : NeZero N := ⟨by omega⟩
  have hβPos : 0 < β := by linarith
  refine ⟨?_, boxVillainWilsonExpect_re_le_one (isoL N) hβPos q (boxRectLoopCurrent N R T)⟩
  let S := boxRectSurface N R T
  have hB : bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
      (spinWaveField2 (isoL N) (fun p => (S p : ℝ))) ≤ 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
    let SR : BCochain ℝ (isoL N) 2 := fun p => (S p : ℝ)
    let rhs : Free1 (isoL N) := ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ (isoL N) 1 SR e),
      fun e he => by simp [he]⟩
    let A := (symmPosDefInv (freeOp1_isSymmetric (isoL N)) (fun _ h => freeOp1_posDef (isoL N) h) rhs).1.ofLp
    have hEqB : spinWaveField2 (isoL N) SR = bd ℝ (isoL N) 1 A := rfl
    have hSolve : bdAdj ℝ (isoL N) 1 (bd ℝ (isoL N) 1 A) = (fun e => (boxRectLoopCurrent N R T e : ℝ)) := by
      rw [← hEqB, bdAdj_spinWaveField2 (isoL N) SR]
      ext e; simp only [boxRectLoopCurrent, S, SR, bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hEqB]; exact boxSpinWaveEnergy_rect_le N R T hN hR hRN hT hTN hSolve
  have hLo := boxVillain_coulomb_lower_bound hN hβ q S
  refine le_trans (Real.exp_le_exp.mpr ?_) hLo
  have hCoeff : 0 ≤ (1 / (2 * β) + 1) * (q : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Vanishing Finite-Box String Tension at Large `β ≥ 170`:**
For every `β ≥ 170`, every integer charge `q : ℤ`, and EVERY box-size sequence `N : ℕ → ℕ`
satisfying `∀ R, R + 1 ≤ N R`, the finite-box square-loop string tension
`-(log Re⟨W_{q, R×R}⟩_{Λ_{N R}}) / R²` for the corner/boundary `R × R` loop at `x₁ = x₂ = 0`
converges to `0` as `R → ∞`. -/
theorem boxVillain_rect_vanishing_string_tension {β : ℝ} (hβ : 170 ≤ β) (q : ℤ)
    (N : ℕ → ℕ) (hN : ∀ R : ℕ, R + 1 ≤ N R) :
    Filter.Tendsto
      (fun R : ℕ => -(Real.log (boxVillainWilsonExpect (isoL (N R)) β q (boxRectLoopCurrent (N R) R R)).re) /
        ((R : ℝ) * (R : ℝ)))
      Filter.atTop (nhds 0) := by
  let C : ℝ := (1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * 4
  have hUpper : Filter.Tendsto (fun R : ℕ => C / (R : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hNR := hN R
    obtain ⟨hLo, hHi⟩ := boxVillain_rect_perimeter_law hβ q (N R) R R (by omega) hR (by omega) hR (by omega)
    have hPos : 0 < (boxVillainWilsonExpect (isoL (N R)) β q (boxRectLoopCurrent (N R) R R)).re :=
      lt_of_lt_of_le (Real.exp_pos _) hLo
    have hLogLe : Real.log (boxVillainWilsonExpect (isoL (N R)) β q (boxRectLoopCurrent (N R) R R)).re ≤ 0 :=
      Real.log_nonpos hPos.le hHi
    exact div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg R))
  · filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hNR := hN R
    obtain ⟨hLo, _⟩ := boxVillain_rect_perimeter_law hβ q (N R) R R (by omega) hR (by omega) hR (by omega)
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hLogGe : -((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (R : ℝ))) ≤
        Real.log (boxVillainWilsonExpect (isoL (N R)) β q (boxRectLoopCurrent (N R) R R)).re := by
      have := Real.log_le_log (Real.exp_pos _) hLo
      rwa [Real.log_exp] at this
    have hNegLe : -(Real.log (boxVillainWilsonExpect (isoL (N R)) β q (boxRectLoopCurrent (N R) R R)).re) ≤
        C * (R : ℝ) := by
      dsimp only [C]; linarith
    calc -(Real.log (boxVillainWilsonExpect (isoL (N R)) β q (boxRectLoopCurrent (N R) R R)).re) / ((R : ℝ) * (R : ℝ))
        ≤ (C * (R : ℝ)) / ((R : ℝ) * (R : ℝ)) := div_le_div_of_nonneg_right hNegLe (by positivity)
      _ = C / (R : ℝ) := by field_simp [hRpos.ne']

end CoulombPerimeterLaw

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
