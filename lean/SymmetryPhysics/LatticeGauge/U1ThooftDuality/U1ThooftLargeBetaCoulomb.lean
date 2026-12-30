/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftShiftedGas
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftComplexPolymer
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftGreenSobolev
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1SharpMonopoleDecay

/-!
# Large-`β` (`β ≥ 170`) Subcritical Monopole Upper Bound & Two-Sided Dual Coulomb Law on `Λ_N`

Combines the shifted local monopole gas (`U1ThooftShiftedGas.lean`), the complex Kotecký–Preiss
log-norm upper bound (`U1ThooftComplexPolymer.lean`), the box-size-uniform 4D Sobolev bound
(`U1ThooftGreenSobolev.lean`), and the exponentially decaying monopole curvature estimate
(`U1SharpMonopoleDecay.sum_exp_mul_polyCurv_le_sharp`) to prove the volume-uniform large-`β` upper
bound on the free-boundary 4D `U(1)` Villain 't Hooft loop:

1. `monopoleCoshExpect_le_exp_sharp`:
   For EVERY `N ≥ 2`, `β ≥ 170`, `α : ℝ`, and `f : BCochain ℝ (isoL N) 2` satisfying the cube-wise
   subcriticality condition `∀ c, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000`:
   `monopoleCoshExpect (isoL N) β α f ≤ exp(thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f)`.
2. `u1ThooftExpect_largeBeta_coulomb_upper_bound`, `u1ThooftExpect_largeBeta_nontrivial_upper_bound`,
   `u1ThooftExpect_largeBeta_two_sided_of_norm`, and `u1ThooftExpect_largeBeta_two_sided_int`:
   - For `β ≥ 170`, `⟨V_{α, f}⟩ ≤ exp(-(2π² α² β - thooftMonopoleCoeff β α) E_dual(f))`.
   - For `β ≥ 186`, `thooftMonopoleCoeff β α ≤ π² α² β`, so the upper bound is strictly nontrivial
     (`⟨V_{α, f}⟩ ≤ exp(-π² α² β E_dual(f)) < 1` whenever `α ≠ 0` and `E_dual(f) > 0`; for
     `170 ≤ β < 180` the bound is valid but the right-hand side can exceed `1`).
   - **Scope of the norm condition:** The box-size-uniform sufficient condition
     `distToInt α * ‖S‖₂ ≤ 1 / 8000` (from `abs_op3Inv_bd2_le_norm`) applies to small fractional
     flux `distToInt α` and bounded surface `L²` norm `‖S‖₂` (it excludes `α = 1/2, 1/3` and caps
     `‖S‖₂ ≤ (8000 * distToInt α)⁻¹`). Extending the upper bound to arbitrary loop sizes at fixed
     `α` or to the full subcritical range `0 < distToInt α ≤ 1/2` remains open.
-/

open scoped Real ENNReal BigOperators Topology
open MeasureTheory Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

section LargeBetaUpperBound

/-- Pointwise shifted-monopole-gas bound `(monopoleGasShift ... 1 φ).re ≤ monopoleGasF ... φ * exp(D E_dual)`. -/
private lemma monopoleGasShift_pointwise_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) {β : ℝ} (hβ : 170 ≤ β)
    (α : ℝ) (f : BCochain ℝ (isoL N) 2)
    (hSub : ∀ c : BoxCell (isoL N) 3, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000)
    (φ : W3 (isoL N)) :
    (monopoleGasShift N (monopoleAlpha β)
        ((4 * Real.pi ^ 2 * β * α) • op3Inv (isoL N) (bd2ToW3 (isoL N) f)) 1 φ).re ≤
      monopoleGasF (isoL N) (monopoleAlpha β) φ *
        Real.exp (thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f) := by
  have hβ0 : 0 < β := by linarith
  set α₀ : ℝ := monopoleAlpha β
  set α' : ℝ := (9 / 10 : ℝ) * α₀
  have hα'62 : 62 ≤ α' := sixtyTwo_le_nineTenths_monopoleAlpha hβ
  have hα'Pos : 0 < α' := by linarith
  have hα₀Pos : 0 < α₀ := monopoleAlpha_pos hβ0
  set h : W3 (isoL N) := (4 * Real.pi ^ 2 * β * α) • op3Inv (isoL N) (bd2ToW3 (isoL N) f)
  set B : BCochain ℝ (isoL N) 2 := (2 * Real.pi * β * α) • boxTransverseProj (isoL N) f
  have hDom := subcritical_dom hβ0 α f hSub
  have hDom' : ∀ (t : ℝ), |t| ≤ 1 → ∀ ρ : K3 N,
      -α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + t * inner ℝ (intToW3 ρ) h ≤
        -α' * inner ℝ (intToW3 ρ) (intToW3 ρ) := fun t ht ρ => hDom t ht ρ
  have hDom1 : ∀ ρ : K3 N, -α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + 1 * inner ℝ (intToW3 ρ) h ≤
      -α' * inner ℝ (intToW3 ρ) (intToW3 ρ) := fun ρ => hDom' 1 (by norm_num) ρ
  let E (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))
  let q (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := bDot ℝ (fun c => (ρ.1 c : ℝ)) h.1.ofLp
  let θ (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := 2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp
  have hqEq : ∀ (γ : Polymer3 N) (ρ : Supp3 γ),
      q γ ρ = 2 * Real.pi * ((1 : ℤ) : ℝ) *
        bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B := fun γ ρ => by
    have hBd := bd_localSpanningSurface hN γ ρ.2.1 (fun c hne => (ρ.2.2 c).mp hne)
    have hInn := inner_intToW3_op3Inv_bd2_eq_bDot_transverse (isoL N) f ⟨ρ.1, ρ.2.1⟩
      (localSpanningSurface hN γ ρ.1) hBd
    dsimp only [q]
    have hSmul : h.1.ofLp = (4 * Real.pi ^ 2 * β * α) • (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp := rfl
    have hInn' : bDot ℝ (fun c => (ρ.1 c : ℝ)) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp =
        inner ℝ (intToW3 ⟨ρ.1, ρ.2.1⟩) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)) :=
      (inner_w3_eq_bDot (intToW3 ⟨ρ.1, ρ.2.1⟩) (op3Inv (isoL N) (bd2ToW3 (isoL N) f))).symm
    rw [hSmul, bDot_smul_right, hInn', hInn,
      show B = (2 * Real.pi * β * α) • boxTransverseProj (isoL N) f from rfl, bDot_smul_right]
    push_cast; ring
  let u (γ : Polymer3 N) : ℝ := ∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ)
  let v (γ : Polymer3 N) : ℝ := polyCurv hN α' 1 B γ
  let z (t : ℝ) (γ : Polymer3 N) : ℂ := monopoleShiftAct N α₀ h φ t γ
  let z' (t : ℝ) (γ : Polymer3 N) : ℂ :=
    ∑' ρ : Supp3 γ, ((Real.exp (-α₀ * E γ ρ + t * q γ ρ) * q γ ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ))
  let z'' (t : ℝ) (γ : Polymer3 N) : ℂ :=
    ∑' ρ : Supp3 γ, ((Real.exp (-α₀ * E γ ρ + t * q γ ρ) * (q γ ρ) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ))
  have hSumU : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α' * E γ ρ)) := fun γ => summable_supp3_weight hα'Pos γ
  have hSumV : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2) := fun γ => by
    simpa only [hqEq γ] using summable_polyCurv hN (by linarith) 1 B γ
  have hSumQ : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α' * E γ ρ) * |q γ ρ|) := fun γ =>
    ((hSumU γ).add (hSumV γ)).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
      have h1 : |q γ ρ| ≤ 1 + (q γ ρ) ^ 2 := by nlinarith [sq_nonneg (|q γ ρ| - 1), sq_abs (q γ ρ)]
      nlinarith [(Real.exp_pos (-α' * E γ ρ)).le]
  have hDomS : ∀ (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ∀ (γ : Polymer3 N) (ρ : Supp3 γ),
      Real.exp (-α₀ * E γ ρ + t * q γ ρ) ≤ Real.exp (-α' * E γ ρ) := fun t ht γ ρ => by
    have h1 := hDom' t (abs_le.mpr ht) ⟨ρ.1, ρ.2.1⟩
    rw [inner_w3_eq_bDot, inner_w3_eq_bDot] at h1
    exact Real.exp_le_exp.mpr h1
  set α'' : ℝ := (4 / 5 : ℝ) * α₀
  have hα''3 : 3 ≤ α'' := by
    have : α' = (9 / 10 : ℝ) * α₀ := rfl
    have : α'' = (4 / 5 : ℝ) * α₀ := rfl
    linarith
  have hα''Pos : 0 < α'' := by linarith
  have hDomBall : ∀ (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ∀ (y : ℝ), |y - t| ≤ 1 →
      ∀ (γ : Polymer3 N) (ρ : Supp3 γ),
      Real.exp (-α₀ * E γ ρ + y * q γ ρ) ≤ Real.exp (-α'' * E γ ρ) := fun t ht y hy γ ρ => by
    have hy2 : |y| ≤ 2 := by
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have := abs_add_le (y - t) t; simp only [sub_add_cancel] at this; linarith
    have h1 := hDom' 1 (by norm_num) ⟨ρ.1, ρ.2.1⟩
    have h2 := hDom' (-1) (by norm_num) ⟨ρ.1, ρ.2.1⟩
    rw [inner_w3_eq_bDot, inner_w3_eq_bDot] at h1 h2
    have hα'Eq : α' = (9 / 10 : ℝ) * α₀ := rfl
    have hα''Eq : α'' = (4 / 5 : ℝ) * α₀ := rfl
    rw [hα'Eq] at h1 h2
    have h1' : -α₀ * E γ ρ + q γ ρ ≤ -((9 / 10 : ℝ) * α₀) * E γ ρ := by
      rw [one_mul] at h1; exact h1
    have h2' : -α₀ * E γ ρ - q γ ρ ≤ -((9 / 10 : ℝ) * α₀) * E γ ρ := by
      rw [neg_one_mul, ← sub_eq_add_neg] at h2; exact h2
    have hAbsQ : |q γ ρ| ≤ (1 / 10 : ℝ) * α₀ * E γ ρ := by
      rw [abs_le]; exact ⟨by linarith [h2'], by linarith [h1']⟩
    have hyQ : y * q γ ρ ≤ 2 * ((1 / 10 : ℝ) * α₀ * E γ ρ) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hy2 hAbsQ (abs_nonneg _) (by norm_num))
    rw [hα''Eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hz1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ : Polymer3 N, HasDerivAt (fun s => z s γ) (z' t γ) t := fun t ht γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun s => (Real.exp (-α₀ * E γ ρ + s * q γ ρ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ)))
          (((Real.exp (-α₀ * E γ ρ + y * q γ ρ) * q γ ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ))) y := fun ρ y => by
      have hR : HasDerivAt (fun s => Real.exp (-α₀ * E γ ρ + s * q γ ρ))
          (Real.exp (-α₀ * E γ ρ + y * q γ ρ) * q γ ρ) y :=
        ((((hasDerivAt_id y).mul_const (q γ ρ)).const_add _).congr_deriv (by ring)).exp
      exact (hR.ofReal_comp.mul_const _)
    have hSumB : Summable (fun ρ : Supp3 γ => Real.exp (-α'' * E γ ρ) * |q γ ρ|) := by
      have hV'' : Summable (fun ρ : Supp3 γ => Real.exp (-α'' * E γ ρ) * (q γ ρ) ^ 2) :=
        (summable_polyCurv hN hα''3 1 B γ).congr fun ρ => by rw [← hqEq γ ρ]
      refine ((summable_supp3_weight hα''Pos γ).add hV'').of_nonneg_of_le
        (fun _ => by positivity) fun ρ => by
          have h1 : |q γ ρ| ≤ 1 + (q γ ρ) ^ 2 := by nlinarith [sq_nonneg (|q γ ρ| - 1), sq_abs (q γ ρ)]
          nlinarith [(Real.exp_pos (-α'' * E γ ρ)).le]
    have hS0 : Summable (fun ρ : Supp3 γ => (Real.exp (-α₀ * E γ ρ + t * q γ ρ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ))) :=
      Summable.of_norm ((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) fun ρ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hDomS t ht γ ρ)
    have hEqZ : (fun s => z s γ) = fun s => ∑' ρ : Supp3 γ,
        (Real.exp (-α₀ * E γ ρ + s * q γ ρ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ)) := funext fun s =>
      tsum_congr fun ρ => by dsimp only [z, monopoleShiftAct, E, q, θ]; congr 2; push_cast; ring
    rw [hEqZ]
    exact hasDerivAt_tsum_local_complex hSumB (fun ρ y _ => hD ρ y)
      (fun ρ y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_right (hDomBall t ht y hy γ ρ) (abs_nonneg _))
      hS0
  have hz2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ : Polymer3 N, HasDerivAt (fun s => z' s γ) (z'' t γ) t := fun t ht γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun s => ((Real.exp (-α₀ * E γ ρ + s * q γ ρ) * q γ ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ)))
          (((Real.exp (-α₀ * E γ ρ + y * q γ ρ) * (q γ ρ) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ))) y := fun ρ y => by
      have hR : HasDerivAt (fun s => Real.exp (-α₀ * E γ ρ + s * q γ ρ) * q γ ρ)
          (Real.exp (-α₀ * E γ ρ + y * q γ ρ) * (q γ ρ) ^ 2) y := by
        have hL : HasDerivAt (fun s => -α₀ * E γ ρ + s * q γ ρ) (q γ ρ) y :=
          (((hasDerivAt_id y).mul_const (q γ ρ)).const_add _).congr_deriv (by ring)
        exact (hL.exp.mul_const (q γ ρ)).congr_deriv (by ring)
      exact (hR.ofReal_comp.mul_const _)
    have hSumB : Summable (fun ρ : Supp3 γ => Real.exp (-α'' * E γ ρ) * (q γ ρ) ^ 2) := by
      simpa only [hqEq γ] using summable_polyCurv hN hα''3 1 B γ
    have hS0 : Summable (fun ρ : Supp3 γ => ((Real.exp (-α₀ * E γ ρ + t * q γ ρ) * q γ ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ γ ρ : ℂ))) :=
      Summable.of_norm ((hSumQ γ).of_nonneg_of_le (fun _ => norm_nonneg _) fun ρ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_right (hDomS t ht γ ρ) (abs_nonneg _))
    exact hasDerivAt_tsum_local_complex hSumB (fun ρ y _ => hD ρ y)
      (fun ρ y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (sq_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_right (hDomBall t ht y hy γ ρ) (sq_nonneg _))
      hS0
  have hb0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ : Polymer3 N, ‖z t γ‖ ≤ u γ := fun t ht γ => by
    have hNorm : ∀ ρ : Supp3 γ, ‖(Real.exp (-α₀ * E γ ρ + t * q γ ρ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp : ℂ))‖ ≤
        Real.exp (-α' * E γ ρ) := fun ρ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show 2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp : ℂ) =
          ((2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hDomS t ht γ ρ
    exact (norm_tsum_le_tsum_norm ((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
      (((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumU γ))
  have hb2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ : Polymer3 N, ‖z'' t γ‖ ≤ v γ := fun t ht γ => by
    have hNorm : ∀ ρ : Supp3 γ, ‖((Real.exp (-α₀ * E γ ρ + t * q γ ρ) * (q γ ρ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ γ ρ : ℂ))‖ ≤ Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2 := fun ρ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right (hDomS t ht γ ρ) (sq_nonneg _)
    have hvEq : v γ = ∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2 := by
      unfold v polyCurv; exact tsum_congr fun ρ => by rw [hqEq γ ρ]
    rw [hvEq]
    exact (norm_tsum_le_tsum_norm ((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
      (((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumV γ))
  have hb1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ : Polymer3 N, ‖z' t γ‖ ≤ Real.sqrt (u γ * v γ) := fun t ht γ => by
    have hNorm : ∀ ρ : Supp3 γ, ‖((Real.exp (-α₀ * E γ ρ + t * q γ ρ) * q γ ρ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ γ ρ : ℂ))‖ ≤ Real.exp (-α' * E γ ρ) * |q γ ρ| := fun ρ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right (hDomS t ht γ ρ) (abs_nonneg _)
    have h1 : ‖z' t γ‖ ≤ ∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ| :=
      (norm_tsum_le_tsum_norm ((hSumQ γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
        (((hSumQ γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumQ γ))
    have hvEq : v γ = ∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2 := by
      unfold v polyCurv; exact tsum_congr fun ρ => by rw [hqEq γ ρ]
    have hCS : ∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ| ≤ Real.sqrt (u γ * v γ) := by
      have hSq : (∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ|) ^ 2 ≤ u γ * v γ := by
        by_cases hu0 : u γ = 0
        · have hAll : ∀ ρ : Supp3 γ, Real.exp (-α' * E γ ρ) = 0 := fun ρ =>
            le_antisymm (by
              rw [← hu0]
              exact (hSumU γ).le_tsum ρ (fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le
          have : IsEmpty (Supp3 γ) := ⟨fun ρ => (Real.exp_pos _).ne' (hAll ρ)⟩
          simp [hu0]
        · have huPos : 0 < u γ := lt_of_le_of_ne (tsum_nonneg fun _ => (Real.exp_pos _).le) (Ne.symm hu0)
          by_cases hv0 : v γ = 0
          · have hAll : ∀ ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2 = 0 := fun ρ =>
              le_antisymm (by
                rw [← hv0, hvEq]
                exact (hSumV γ).le_tsum ρ (fun _ _ => by positivity)) (by positivity)
            have hAllQ : ∀ ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ| = 0 := fun ρ => by
              rcases mul_eq_zero.mp (hAll ρ) with hE | hq2
              · exact absurd hE (Real.exp_pos _).ne'
              · rw [sq_eq_zero_iff.mp hq2, abs_zero, mul_zero]
            have hZero : (∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ|) = 0 := by
              rw [tsum_congr hAllQ, tsum_zero]
            rw [hZero, hv0]; norm_num
          · have hvPos : 0 < v γ := lt_of_le_of_ne (by rw [hvEq]; exact tsum_nonneg fun _ => by positivity) (Ne.symm hv0)
            set c : ℝ := Real.sqrt (v γ / u γ)
            have hcPos : 0 < c := Real.sqrt_pos.mpr (div_pos hvPos huPos)
            have hAMGM : ∀ ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ| ≤
                (c / 2) * Real.exp (-α' * E γ ρ) + (1 / (2 * c)) * (Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2) := fun ρ => by
              have hSq1 : 0 ≤ (Real.sqrt c - |q γ ρ| / Real.sqrt c) ^ 2 := sq_nonneg _
              have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hcPos).ne'
              have hExp1 : (Real.sqrt c - |q γ ρ| / Real.sqrt c) ^ 2 = c - 2 * |q γ ρ| + (q γ ρ) ^ 2 / c := by
                rw [sub_sq, div_pow, sq_abs, Real.sq_sqrt hcPos.le]; field_simp [hsc]
              rw [hExp1] at hSq1
              have hQle : |q γ ρ| ≤ c / 2 + (q γ ρ) ^ 2 / (2 * c) := by
                have h2c : (q γ ρ) ^ 2 / c = 2 * ((q γ ρ) ^ 2 / (2 * c)) := by ring
                linarith
              have hMul := mul_le_mul_of_nonneg_left hQle (Real.exp_pos (-α' * E γ ρ)).le
              linarith [show Real.exp (-α' * E γ ρ) * (c / 2 + (q γ ρ) ^ 2 / (2 * c)) =
                (c / 2) * Real.exp (-α' * E γ ρ) + (1 / (2 * c)) * (Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2) by ring]
            have hSumLe : ∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ| ≤
                (c / 2) * u γ + (1 / (2 * c)) * v γ := by
              have hR : Summable (fun ρ : Supp3 γ => (c / 2) * Real.exp (-α' * E γ ρ) +
                  (1 / (2 * c)) * (Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2)) :=
                ((hSumU γ).mul_left _).add ((hSumV γ).mul_left _)
              calc _ ≤ ∑' ρ : Supp3 γ, ((c / 2) * Real.exp (-α' * E γ ρ) +
                      (1 / (2 * c)) * (Real.exp (-α' * E γ ρ) * (q γ ρ) ^ 2)) :=
                    (hSumQ γ).tsum_le_tsum hAMGM hR
                _ = (c / 2) * u γ + (1 / (2 * c)) * v γ := by
                    rw [((hSumU γ).mul_left _).tsum_add ((hSumV γ).mul_left _), tsum_mul_left, tsum_mul_left, ← hvEq]
            have hRhsEq : (c / 2) * u γ + (1 / (2 * c)) * v γ = Real.sqrt (u γ * v γ) := by
              have hcSq : c ^ 2 = v γ / u γ := Real.sq_sqrt (div_nonneg hvPos.le huPos.le)
              have h1' : ((c / 2) * u γ + (1 / (2 * c)) * v γ) ^ 2 = u γ * v γ := by
                have hNum : (c / 2) * u γ + (1 / (2 * c)) * v γ = (c ^ 2 * u γ + v γ) / (2 * c) := by
                  field_simp [hcPos.ne']
                rw [hNum, hcSq, div_mul_cancel₀ _ huPos.ne', div_pow, mul_pow, hcSq]
                field_simp [huPos.ne', hvPos.ne']; norm_num
              rw [← Real.sqrt_sq (by positivity : 0 ≤ (c / 2) * u γ + (1 / (2 * c)) * v γ), h1']
            rw [hRhsEq] at hSumLe
            have hNonneg : 0 ≤ ∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ| := tsum_nonneg fun _ => by positivity
            calc (∑' ρ : Supp3 γ, Real.exp (-α' * E γ ρ) * |q γ ρ|) ^ 2 ≤ (Real.sqrt (u γ * v γ)) ^ 2 :=
                  pow_le_pow_left₀ hNonneg hSumLe 2
              _ = u γ * v γ := Real.sq_sqrt (mul_nonneg huPos.le hvPos.le)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)
        (by rw [hvEq]; exact tsum_nonneg fun _ => by positivity))]; exact hSq) (Real.sqrt_nonneg _)
    exact h1.trans hCS
  have hKP2 : KoteckyPreissCond (@incompat3 N) (fun γ => ((2 * u γ : ℝ) : ℂ))
      (fun γ => (γ.1.card : ℝ)) Finset.univ := koteckyPreiss_monopole (by linarith : 26 ≤ α')
  have hLogB := even_log_norm_polymerZ_upper_bound (incompat3_refl hN) (fun _ _ h => incompat3_symm h)
    (fun γ _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
    (fun γ _ => tsum_nonneg fun _ => by positivity)
    hKP2 (fun t _ γ _ => monopoleShiftAct_neg_t N α₀ h φ t γ)
    (fun t ht γ _ => hz1 t ht γ) (fun t ht γ _ => hz2 t ht γ)
    (fun t ht γ _ => hb0 t ht γ) (fun t ht γ _ => hb1 t ht γ) (fun t ht γ _ => hb2 t ht γ)
  have hZ1 : polymerZ incompat3 (z 1) Finset.univ = monopoleGasShift N α₀ h 1 φ :=
    (monopoleGasShift_eq_polymerZ hN hα'Pos hDom1 φ).symm
  have hZ0 : polymerZ incompat3 (z 0) Finset.univ = (monopoleGasF (isoL N) α₀ φ : ℂ) := by
    have hDom0 : ∀ ρ : K3 N, -α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + 0 * inner ℝ (intToW3 ρ) h ≤
        -α' * inner ℝ (intToW3 ρ) (intToW3 ρ) := fun ρ => hDom' 0 (by norm_num) ρ
    rw [← monopoleGasShift_eq_polymerZ hN hα'Pos hDom0 φ]
    have hRe0 : (monopoleGasShift N α₀ h 0 φ).re = monopoleGasF (isoL N) α₀ φ := by
      have hSumC : Summable (fun ρ : K3 N => (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) +
          0 * inner ℝ (intToW3 ρ) h) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ))) :=
        Summable.of_norm ((summable_monopoleGasF_weight (isoL N) hα₀Pos).congr fun ρ => by
          rw [zero_mul, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
              ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one])
      unfold monopoleGasShift monopoleGasF; rw [Complex.re_tsum hSumC]
      refine tsum_congr fun ρ => by
        rw [zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
            ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
    have hIm0 : (monopoleGasShift N α₀ h 0 φ).im = 0 := by
      have hEqNeg : monopoleGasShift N α₀ h 0 φ = star (monopoleGasShift N α₀ h 0 φ) := by
        rw [monopoleGasShift_eq_polymerZ hN hα'Pos hDom0 φ]
        unfold polymerZ; rw [star_sum]; refine Finset.sum_congr rfl fun Γ _ => ?_
        rw [star_prod]; refine Finset.prod_congr rfl fun γ _ => ?_
        simpa using monopoleShiftAct_neg_t N α₀ h φ 0 γ
      have hI := congrArg Complex.im hEqNeg
      simp only [Complex.star_def, Complex.conj_im] at hI; linarith
    exact Complex.ext (by rw [hRe0, Complex.ofReal_re]) (by rw [hIm0, Complex.ofReal_im])
  have hCurv := sum_exp_mul_polyCurv_le_sharp hN hα'62 1 B
  have hBB : bDot ℝ B B = 4 * Real.pi ^ 2 * β ^ 2 * α ^ 2 * boxDualCoulombEnergy (isoL N) f := by
    dsimp only [B]; rw [bDot_smul_left, bDot_smul_right, boxDualCoulombEnergy_eq_bDot_transverse]; ring
  rw [hBB, Int.cast_one, one_pow, mul_one] at hCurv
  have hCoeffEq : (4 / 3 : ℝ) * Real.exp (60 - α') * (4 * Real.pi ^ 2 * β ^ 2 * α ^ 2 * boxDualCoulombEnergy (isoL N) f) =
      thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f := by
    unfold thooftMonopoleCoeff; dsimp only [α', α₀]; ring
  rw [hCoeffEq] at hCurv
  have hFPos : 0 < monopoleGasF (isoL N) α₀ φ := monopoleGasF_pos (isoL N) hα₀Pos φ
  rw [hZ1, hZ0, Complex.norm_real, Real.norm_of_nonneg hFPos.le] at hLogB
  have hLogLe : Real.log ‖monopoleGasShift N α₀ h 1 φ‖ ≤
      Real.log (monopoleGasF (isoL N) α₀ φ) + thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f := by
    have hLe : Real.log ‖monopoleGasShift N α₀ h 1 φ‖ - Real.log (monopoleGasF (isoL N) α₀ φ) ≤
        thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f := hLogB.trans hCurv
    linarith
  have hNormLe : ‖monopoleGasShift N α₀ h 1 φ‖ ≤
      monopoleGasF (isoL N) α₀ φ * Real.exp (thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f) := by
    by_cases h0 : monopoleGasShift N α₀ h 1 φ = 0
    · rw [h0, norm_zero]; positivity
    · have hPos : 0 < ‖monopoleGasShift N α₀ h 1 φ‖ := norm_pos_iff.mpr h0
      have hExp := Real.exp_le_exp.mpr hLogLe
      rwa [Real.exp_log hPos, Real.exp_add, Real.exp_log hFPos] at hExp
  exact (Complex.re_le_norm _).trans hNormLe

/-- **Subcritical Large-`β` Monopole-Cosh Upper Bound (`β ≥ 170`):**
For EVERY `N ≥ 2`, `β ≥ 170`, `α : ℝ`, and `f : BCochain ℝ (isoL N) 2` satisfying
`∀ c, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000`:
`monopoleCoshExpect (isoL N) β α f ≤ Real.exp (thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f)`. -/
theorem monopoleCoshExpect_le_exp_sharp {N : ℕ} [NeZero N] (hN : 2 ≤ N) {β : ℝ} (hβ : 170 ≤ β)
    (α : ℝ) (f : BCochain ℝ (isoL N) 2)
    (hSub : ∀ c : BoxCell (isoL N) 3, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000) :
    monopoleCoshExpect (isoL N) β α f ≤
      Real.exp (thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f) := by
  have hβ0 : 0 < β := by linarith
  set α₀ : ℝ := monopoleAlpha β
  set α' : ℝ := (9 / 10 : ℝ) * α₀
  have hα'62 : 62 ≤ α' := sixtyTwo_le_nineTenths_monopoleAlpha hβ
  have hα'Pos : 0 < α' := by linarith
  have hα₀Pos : 0 < α₀ := monopoleAlpha_pos hβ0
  set h : W3 (isoL N) := (4 * Real.pi ^ 2 * β * α) • op3Inv (isoL N) (bd2ToW3 (isoL N) f)
  have hDom := subcritical_dom hβ0 α f hSub
  have hDom1 : ∀ ρ : K3 N, -α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h ≤
      -α' * inner ℝ (intToW3 ρ) (intToW3 ρ) := fun ρ => by
    have h1 := hDom 1 (by norm_num) ρ
    rwa [one_mul] at h1
  obtain ⟨hIntG, hPosG, _⟩ := gauss3_integrable_and_cos_ratio (isoL N) hβ0
  let B' : ℝ := ∑' ρ : K3 N, Real.exp (-α' * inner ℝ (intToW3 ρ) (intToW3 ρ))
  have hIntShift : Integrable (fun φ : W3 (isoL N) => gauss3Density (isoL N) hβ0 φ *
      (monopoleGasShift N α₀ h 1 φ).re) volume := by
    have hCont : Continuous (fun φ : W3 (isoL N) => (monopoleGasShift N α₀ h 1 φ).re) := by
      have hC : Continuous (fun φ : W3 (isoL N) => monopoleGasShift N α₀ h 1 φ) := by
        refine continuous_tsum (fun ρ => continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
          (summable_monopoleGasF_weight (isoL N) hα'Pos) fun ρ φ => ?_
        rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
            ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.exp_le_exp.mpr (hDom1 ρ)
      exact Complex.continuous_re.comp hC
    refine (hIntG.const_mul B').mono
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner (monopolePrecOp (isoL N) hβ0).continuous_of_finiteDimensional))).mul hCont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ => ?_)
    have hAbs : |(monopoleGasShift N α₀ h 1 φ).re| ≤ B' := by
      have hNorm : ∀ ρ : K3 N, ‖(Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + 1 * inner ℝ (intToW3 ρ) h) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ))‖ ≤
          Real.exp (-α' * inner ℝ (intToW3 ρ) (intToW3 ρ)) := fun ρ => by
        rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
            ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.exp_le_exp.mpr (hDom1 ρ)
      exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm
        ((summable_monopoleGasF_weight (isoL N) hα'Pos).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
        (((summable_monopoleGasF_weight (isoL N) hα'Pos).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum
          hNorm (summable_monopoleGasF_weight (isoL N) hα'Pos)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss3Density_pos (isoL N) hβ0 φ),
      Real.norm_of_nonneg (mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) (gauss3Density_pos (isoL N) hβ0 φ).le),
      mul_comm B']
    exact mul_le_mul_of_nonneg_left hAbs (gauss3Density_pos (isoL N) hβ0 φ).le
  have hInt0 : Integrable (fun φ : W3 (isoL N) => gauss3Density (isoL N) hβ0 φ * monopoleGasF (isoL N) α₀ φ) volume := by
    let B₀ : ℝ := ∑' ρ : K3 N, Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ))
    refine (hIntG.const_mul B₀).mono
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner (monopolePrecOp (isoL N) hβ0).continuous_of_finiteDimensional))).mul
        (monopoleGasF_continuous (isoL N) hα₀Pos)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss3Density_pos (isoL N) hβ0 φ),
      Real.norm_of_nonneg (mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) (gauss3Density_pos (isoL N) hβ0 φ).le),
      mul_comm B₀]
    exact mul_le_mul_of_nonneg_left (abs_monopoleGasF_le (isoL N) hα₀Pos φ) (gauss3Density_pos (isoL N) hβ0 φ).le
  have hAvg1 := gauss3_avg_monopoleGasShift hβ0 h hDom1
  have hAvg0 := gauss3_avg_monopoleGasShift hβ0 (0 : W3 (isoL N)) (fun ρ => by
    have h0 : 0 ≤ inner ℝ (intToW3 ρ) (intToW3 ρ) := real_inner_self_nonneg (x := intToW3 ρ)
    have hα0 : 0 < monopoleAlpha β := hα₀Pos
    rw [inner_zero_right, add_zero]; nlinarith)
  have hZeroEq : ∀ φ : W3 (isoL N), (monopoleGasShift N (monopoleAlpha β) 0 1 φ).re = monopoleGasF (isoL N) α₀ φ := fun φ => by
    have hSumC : Summable (fun ρ : K3 N => (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) +
        1 * inner ℝ (intToW3 ρ) 0) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ))) :=
      Summable.of_norm ((summable_monopoleGasF_weight (isoL N) hα₀Pos).congr fun ρ => by
        rw [inner_zero_right, mul_zero, add_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le,
          show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
            ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
    unfold monopoleGasShift monopoleGasF; rw [Complex.re_tsum hSumC]
    refine tsum_congr fun ρ => by
      rw [inner_zero_right, mul_zero, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
          ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
  simp_rw [hZeroEq, inner_zero_right, Real.exp_zero, mul_one] at hAvg0
  have hCoshEq : monopoleCoshExpect (isoL N) β α f =
      (∑' ρ : K3 N, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
        Real.exp (inner ℝ (intToW3 ρ) h)) / monopoleZ (isoL N) β := by
    have hSymm : (∑' ρ : K3 N, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.exp (inner ℝ (intToW3 ρ) h)) =
        ∑' ρ : K3 N, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.exp (-inner ℝ (intToW3 ρ) h) := by
      let negK3 : K3 N ≃ K3 N :=
        ⟨fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩, fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩,
         fun ρ => Subtype.ext (neg_neg _), fun ρ => Subtype.ext (neg_neg _)⟩
      conv_lhs => rw [← negK3.tsum_eq]
      refine tsum_congr fun ρ => ?_
      have hW : intToW3 (negK3 ρ) = -intToW3 ρ := Subtype.ext (by ext c; simp [negK3, intToW3])
      rw [hW, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_left]
    have hPairEq : ∀ ρ : K3 N, inner ℝ (intToW3 ρ) h =
        4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)) := fun ρ => by
      dsimp only [h]; rw [inner_w3_eq_bDot, inner_w3_eq_bDot]; exact bDot_smul_right ℝ _ _ _
    have hSumCosh : Summable (fun ρ : K3 N =>
        Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.cosh (inner ℝ (intToW3 ρ) h)) :=
      (summable_monopole_cosh (isoL N) hβ0 f (2 * Real.pi * α)).congr fun ρ => by rw [hPairEq ρ]; congr 2; ring
    have hSumP : Summable (fun ρ : K3 N =>
        Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.exp (inner ℝ (intToW3 ρ) h)) :=
      (hSumCosh.mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
        rw [Real.cosh_eq]; nlinarith [(Real.exp_pos (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ)))).le,
          (Real.exp_pos (-inner ℝ (intToW3 ρ) h)).le]
    have hSumN : Summable (fun ρ : K3 N =>
        Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.exp (-inner ℝ (intToW3 ρ) h)) :=
      (hSumCosh.mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
        rw [Real.cosh_eq]; nlinarith [(Real.exp_pos (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ)))).le,
          (Real.exp_pos (inner ℝ (intToW3 ρ) h)).le]
    unfold monopoleCoshExpect; congr 1
    have hCoshSplit : (∑' ρ : K3 N, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.cosh (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)))) =
        ∑' ρ : K3 N, (1 / 2 : ℝ) * (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.exp (inner ℝ (intToW3 ρ) h) +
          Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
          Real.exp (-inner ℝ (intToW3 ρ) h)) :=
      tsum_congr fun ρ => by rw [← hPairEq ρ, Real.cosh_eq]; ring
    rw [hCoshSplit, tsum_mul_left, hSumP.tsum_add hSumN, hSymm]; ring
  have hZ0Eq : (∫ φ : W3 (isoL N), gauss3Density (isoL N) hβ0 φ * monopoleGasF (isoL N) α₀ φ) /
      (∫ φ : W3 (isoL N), gauss3Density (isoL N) hβ0 φ) = monopoleZ (isoL N) β := hAvg0
  rw [hCoshEq, ← hAvg1, ← hZ0Eq, div_div_div_cancel_right₀ hPosG.ne']
  have hDenPos : 0 < ∫ φ : W3 (isoL N), gauss3Density (isoL N) hβ0 φ * monopoleGasF (isoL N) α₀ φ := by
    rw [div_eq_iff hPosG.ne'] at hZ0Eq; rw [hZ0Eq]; exact mul_pos (monopoleZ_pos (isoL N) hβ0) hPosG
  rw [div_le_iff₀ hDenPos, ← integral_const_mul]
  exact integral_mono hIntShift (hInt0.const_mul _) fun φ => by
    rw [mul_left_comm, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (monopoleGasShift_pointwise_le hN hβ α f hSub φ)
      (gauss3Density_pos (isoL N) hβ0 φ).le

/-- **Large-`β` (`β ≥ 170`) Subcritical Upper Bound for Free-BC 4D `U(1)` Villain 't Hooft Loops:**
Under `∀ c, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000`,
`⟨V_{α, f}⟩_{Λ_N, β} ≤ exp(-(2π² α² β - thooftMonopoleCoeff β α) * E_dual(d₂ f))`. -/
theorem u1ThooftExpect_largeBeta_coulomb_upper_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (α : ℝ) (f : BCochain ℝ (isoL N) 2)
    (hSub : ∀ c : BoxCell (isoL N) 3, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000) :
    u1ThooftExpect (isoL N) β α f ≤
      Real.exp (-(2 * Real.pi ^ 2 * α ^ 2 * β - thooftMonopoleCoeff β α) *
        boxDualCoulombEnergy (isoL N) f) := by
  have hβ0 : 0 < β := by linarith
  rw [u1ThooftExpect_eq_hodge_monopole (isoL N) hβ0 α f]
  calc Real.exp (-2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy (isoL N) f) *
        monopoleCoshExpect (isoL N) β α f
      ≤ Real.exp (-2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy (isoL N) f) *
        Real.exp (thooftMonopoleCoeff β α * boxDualCoulombEnergy (isoL N) f) :=
        mul_le_mul_of_nonneg_left (monopoleCoshExpect_le_exp_sharp hN hβ α f hSub) (Real.exp_pos _).le
    _ = Real.exp (-(2 * Real.pi ^ 2 * α ^ 2 * β - thooftMonopoleCoeff β α) *
        boxDualCoulombEnergy (isoL N) f) := by rw [← Real.exp_add]; congr 1; ring

/-- **Nontrivial (`< 1`) Large-`β` (`β ≥ 186`) Upper Bound:**
For `β ≥ 186`, `thooftMonopoleCoeff β α ≤ π² α² β`, giving the strictly nontrivial decay bound
`⟨V_{α, f}⟩_{Λ_N, β} ≤ exp(-π² α² β * E_dual(d₂ f))` under the cube-wise subcriticality condition. -/
theorem u1ThooftExpect_largeBeta_nontrivial_upper_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 186 ≤ β) (α : ℝ) (f : BCochain ℝ (isoL N) 2)
    (hSub : ∀ c : BoxCell (isoL N) 3, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000) :
    u1ThooftExpect (isoL N) β α f ≤
      Real.exp (-Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy (isoL N) f) := by
  refine (u1ThooftExpect_largeBeta_coulomb_upper_bound hN (by linarith) α f hSub).trans
    (Real.exp_le_exp.mpr ?_)
  have hHalf := thooftMonopoleCoeff_le_half_main hβ α
  have hE0 := boxDualCoulombEnergy_nonneg (isoL N) f
  nlinarith

/-- **Box-Size-Uniform Two-Sided Large-`β` Dual Coulomb Bound via `‖f‖₂`:**
Whenever `|α| * √(bDot ℝ f f) ≤ 1 / 8000` (small fractional flux and bounded surface `L²` norm),
the uniform 4D Sobolev bound (`abs_op3Inv_bd2_le_norm`) guarantees subcriticality at every `N ≥ 2`
and every `β ≥ 170` (with a strictly nontrivial `< 1` upper bound for `β ≥ 186`). -/
theorem u1ThooftExpect_largeBeta_two_sided_of_norm {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (α : ℝ) (f : BCochain ℝ (isoL N) 2)
    (hNorm : |α| * Real.sqrt (bDot ℝ f f) ≤ 1 / 8000) :
    Real.exp (-2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy (isoL N) f) ≤
      u1ThooftExpect (isoL N) β α f ∧
    u1ThooftExpect (isoL N) β α f ≤
      Real.exp (-(2 * Real.pi ^ 2 * α ^ 2 * β - thooftMonopoleCoeff β α) *
        boxDualCoulombEnergy (isoL N) f) := by
  have hSub : ∀ c : BoxCell (isoL N) 3, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000 := fun c => by
    calc |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c|
        ≤ |α| * (8 * Real.sqrt (bDot ℝ f f)) :=
          mul_le_mul_of_nonneg_left (abs_op3Inv_bd2_le_norm hN f c) (abs_nonneg _)
      _ = 8 * (|α| * Real.sqrt (bDot ℝ f f)) := by ring
      _ ≤ 1 / 1000 := by linarith
  exact ⟨u1ThooftExpect_ge_exp_neg_dualCoulomb (isoL N) (by linarith) α f,
    u1ThooftExpect_largeBeta_coulomb_upper_bound hN hβ α f hSub⟩

/-- **Periodic Two-Sided Large-`β` Dual Coulomb Bound for Integer Surfaces `S : BCochain ℤ (isoL N) 2`:**
Using `distToInt α = |α - round α| ∈ [0, 1/2]`, whenever `distToInt α * ‖S‖₂ ≤ 1 / 8000`:
`exp(-2π² ‖α‖² β E_dual(S)) ≤ ⟨V_{α, S}⟩_{Λ_N, β} ≤ exp(-(2π² ‖α‖² β - thooftMonopoleCoeff β ‖α‖) E_dual(S))`. -/
theorem u1ThooftExpect_largeBeta_two_sided_int {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (α : ℝ) (S : BCochain ℤ (isoL N) 2)
    (hNorm : distToInt α * Real.sqrt (bDot ℝ (intToReal2 S) (intToReal2 S)) ≤ 1 / 8000) :
    Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * boxDualCoulombEnergy (isoL N) (intToReal2 S)) ≤
      u1ThooftExpect (isoL N) β α (intToReal2 S) ∧
    u1ThooftExpect (isoL N) β α (intToReal2 S) ≤
      Real.exp (-(2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β - thooftMonopoleCoeff β (distToInt α)) *
        boxDualCoulombEnergy (isoL N) (intToReal2 S)) := by
  rw [← u1ThooftExpect_distToInt (isoL N) (by linarith) α S]
  exact u1ThooftExpect_largeBeta_two_sided_of_norm hN hβ (distToInt α) (intToReal2 S)
    (by rwa [abs_of_nonneg (distToInt_nonneg α)])

end LargeBetaUpperBound

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
