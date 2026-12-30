/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.HodgeFluxSpace
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Continuum Chiral Dirac Zero Modes in Constant-Curvature Flux Sectors `Q ∈ ℤ` on `T²`

Constructs the exact `|Q|` smooth, magnetic-periodic chiral zero-mode wavefunctions of the
continuum 2D Euclidean Dirac operator `diracOp2E e (fluxGaugeField e Q)` on the unit torus
`T² = [0, 1]²` in Landau gauge `A_flux(e, Q) = (0, (2π Q / e) x₀)`:

1. **Explicit Landau Zero-Mode Wavefunctions (`landauZeroMode`, `landauZeroModeSpinor`):**
   For `Q > 0` (chirality `+1`, upper component) and `Q < 0` (chirality `-1`, lower component),
   defines `ψ_{Q, j}(x) = ∑'_{n ∈ ℤ} exp(-π |Q| (x₀ + n + j/|Q|)² - 2π i sign(Q) (|Q| n + j) x₁)`
   for `j ∈ Fin |Q|`.
2. **Exact Magnetic `T²` Periodicity (`landauZeroMode_periodic_x1`, `landauZeroMode_magnetic_x0`):**
   Proves exact periodicity `ψ_{Q, j}(x₀, x₁ + 1) = ψ_{Q, j}(x₀, x₁)` and exact `U(1)` bundle
   cocycle periodicity `ψ_{Q, j}(x₀ + 1, x₁) = fluxTransitionCocycle Q x₁ * ψ_{Q, j}(x₀, x₁)`.
3. **Exact Continuum Gauged Dirac Equation (`diracOp2E_landauZeroModeSpinor`):**
   Proves term-by-term Fréchet differentiability via `hasFDerivAt_tsum_of_isPreconnected` and
   verifies `diracOp2E e (fluxGaugeField e Q) (landauZeroModeSpinor Q j) x = 0` everywhere on
   `ℝ²`, with chirality `γ₅ ψ = sign(Q) ψ`.
4. **Exact `L²([0, 1]²)` Orthogonality & Linear Independence (`landauZeroMode_inner_L2`):**
   Computes `∫₀¹ ∫₀¹ conj(ψ_{Q, j}(x₀, x₁)) ψ_{Q, l}(x₀, x₁) dx₁ dx₀ = δ_{j, l} / √(2 |Q|)`,
   establishing that the `|Q|` chiral zero modes are pairwise orthogonal and nonzero in `L²(T²)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Explicit Landau Zero-Mode Series & Magnetic `T²` Boundary Conditions -/

/-- Sign `±1` of a nonzero flux `Q ∈ ℤ`: `+1` for `Q > 0`, `-1` for `Q < 0`. -/
def fluxSign (Q : ℤ) : ℝ := if 0 < Q then 1 else -1

theorem fluxSign_mul_natAbs (Q : ℤ) :
    fluxSign Q * (Q.natAbs : ℝ) = (Q : ℝ) := by
  unfold fluxSign
  split_ifs with hpos
  · rw [one_mul]; have hz : (Q.natAbs : ℤ) = Q := by omega
    rw [← Int.cast_natCast, hz]
  · rw [neg_one_mul]; have hz : (Q.natAbs : ℤ) = -Q := by omega
    have hr : (Q.natAbs : ℝ) = -(Q : ℝ) := by rw [← Int.cast_natCast, hz]; push_cast; rfl
    linarith

/-- Single `n`-th Gaussian-Fourier term of the `j`-th lowest Landau level zero mode on `T²`. -/
def landauZeroTerm (Q : ℤ) (j : Fin Q.natAbs) (n : ℤ) (x : Fin 2 → ℝ) : ℂ :=
  ((Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x 0 + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) * x 1 : ℝ) : ℂ))

/-- Scalar wavefunction `ψ_{Q, j}(x)` of the `j`-th chiral Dirac zero mode in flux sector `Q ≠ 0`. -/
def landauZeroMode (Q : ℤ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) : ℂ :=
  ∑' n : ℤ, landauZeroTerm Q j n x

/-- Two-component Dirac spinor wavefunction of the `j`-th chiral zero mode:
upper chirality (`+1`) for `Q > 0`, lower chirality (`-1`) for `Q < 0`. -/
def landauZeroModeSpinor (Q : ℤ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  if 0 < Q then ![landauZeroMode Q j x, 0] else ![0, landauZeroMode Q j x]

theorem norm_landauZeroTerm (Q : ℤ) (j : Fin Q.natAbs) (n : ℤ) (x : Fin 2 → ℝ) :
    ‖landauZeroTerm Q j n x‖ =
      Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x 0 + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2) := by
  unfold landauZeroTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show -Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) * x 1 : ℝ) : ℂ) =
      ((-(2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) * x 1) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem summable_landauZeroTerm {Q : ℤ} (hQ : Q ≠ 0) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    Summable (fun n : ℤ => landauZeroTerm Q j n x) := by
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  refine Summable.of_norm ?_
  simp_rw [norm_landauZeroTerm]
  refine (summable_exp_neg_sub_sq (t := (4 * Real.pi * (Q.natAbs : ℝ))⁻¹) (by positivity)
    (-(x 0 + (j.1 : ℝ) / (Q.natAbs : ℝ)))).congr fun n => ?_
  congr 1; field_simp [Real.pi_ne_zero, hq.ne']; ring

/-- Exact `x₁`-periodicity `ψ_{Q, j}(x + e₁) = ψ_{Q, j}(x)`. -/
theorem landauZeroMode_periodic_x1 (Q : ℤ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    landauZeroMode Q j (x + eBasis2D 1) = landauZeroMode Q j x := by
  unfold landauZeroMode
  refine tsum_congr fun n => ?_
  unfold landauZeroTerm
  have hx0 : (x + eBasis2D 1) 0 = x 0 := by simp [eBasis2D]
  have hx1 : (x + eBasis2D 1) 1 = x 1 + 1 := by simp [eBasis2D]
  rw [hx0, hx1]; congr 1
  let m : ℤ := -(if 0 < Q then (1 : ℤ) else -1) * ((Q.natAbs : ℤ) * n + (j.1 : ℤ))
  have hsplit : -Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) * (x 1 + 1) : ℝ) : ℂ) =
      -Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) * x 1 : ℝ) : ℂ) +
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [m, fluxSign]
    split_ifs <;> simp only [Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_natCast,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat] <;> ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Exact Magnetic `x₀`-Periodicity on `T²`:**
`ψ_{Q, j}(x + e₀) = fluxTransitionCocycle Q (x 1) * ψ_{Q, j}(x)`. -/
theorem landauZeroMode_magnetic_x0 (Q : ℤ) (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    landauZeroMode Q j (x + eBasis2D 0) = fluxTransitionCocycle (Q : ℝ) (x 1) * landauZeroMode Q j x := by
  unfold landauZeroMode
  rw [← tsum_mul_left]
  let e : ℤ ≃ ℤ := Equiv.addRight (-1 : ℤ)
  rw [← e.tsum_eq]
  refine tsum_congr fun n => ?_
  have he : ((e n : ℤ) : ℝ) = (n : ℝ) - 1 := by simp [e, sub_eq_add_neg]
  have hx0 : (x + eBasis2D 0) 0 = x 0 + 1 := by simp [eBasis2D]
  have hx1 : (x + eBasis2D 0) 1 = x 1 := by simp [eBasis2D]
  unfold landauZeroTerm fluxTransitionCocycle
  rw [hx0, hx1, he, show x 0 + 1 + ((n : ℝ) - 1) + (j.1 : ℝ) / (Q.natAbs : ℝ) =
    x 0 + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ) by ring, mul_left_comm, ← Complex.exp_add]
  congr 2
  have hfq : ((fluxSign Q : ℝ) : ℂ) * ((Q.natAbs : ℝ) : ℂ) = (Q : ℂ) := by
    rw [← Complex.ofReal_mul, fluxSign_mul_natAbs Q]; push_cast; rfl
  push_cast at hfq ⊢
  linear_combination (2 * (Real.pi : ℂ) * Complex.I * (x 1 : ℂ)) * hfq

/-! ### 2. Exact Continuum Gauged Dirac Equation `D_A ψ_{Q, j} = 0` & Chirality -/

private lemma hasFDerivAt_landauZeroTerm (Q : ℤ) (j : Fin Q.natAbs) (n : ℤ) (x : Fin 2 → ℝ) :
    let q : ℝ := (Q.natAbs : ℝ)
    let L0 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    let L1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    let c0 : ℂ := ((-2 * Real.pi * q * (x 0 + (n : ℝ) + (j.1 : ℝ) / q) : ℝ) : ℂ)
    let c1 : ℂ := -Complex.I * ((2 * Real.pi * fluxSign Q * (q * (n : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)
    HasFDerivAt (landauZeroTerm Q j n) (landauZeroTerm Q j n x • (c0 • L0 + c1 • L1)) x := by
  intro q L0 L1 c0 c1
  have hrew : landauZeroTerm Q j n = fun y : Fin 2 → ℝ =>
      Complex.exp (((-Real.pi * q * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) ^ 2 : ℝ) : ℂ) +
        (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (n : ℝ) + (j.1 : ℝ)) * y 1 : ℝ) : ℂ))) := by
    funext y; unfold landauZeroTerm; rw [Complex.exp_add, ← Complex.ofReal_exp]
  rw [hrew]
  have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ => ((-Real.pi * q * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) ^ 2 : ℝ) : ℂ))
      (c0 • L0) x := by
    have hbase : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 + (n : ℝ) + (j.1 : ℝ) / q)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := x)
      simpa using (hp.add_const (n : ℝ)).add_const ((j.1 : ℝ) / q)
    have hsq : HasFDerivAt (fun y : Fin 2 → ℝ => -Real.pi * q * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) ^ 2)
        ((-2 * Real.pi * q * (x 0 + (n : ℝ) + (j.1 : ℝ) / q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
      ((hbase.pow 2).const_mul (-Real.pi * q)).congr_fderiv (by ext v; simp; ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp x hsq).congr_fderiv (by ext v; simp [c0, L0])
  have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ =>
      -Complex.I * ((2 * Real.pi * fluxSign Q * (q * (n : ℝ) + (j.1 : ℝ)) * y 1 : ℝ) : ℂ))
      (c1 • L1) x := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt (x := x)
    exact ((Complex.ofRealCLM.hasFDerivAt.comp x hp).const_mul c1).congr_fderiv (by ext v; simp [L1])
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        dsimp only [Function.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply, c1]
        push_cast; ring)
  exact ((hd0.add hd1).cexp).congr_fderiv (by congr 1)

private lemma hasFDerivAt_and_summable_landauZeroMode {Q : ℤ} (hQ : Q ≠ 0) (j : Fin Q.natAbs)
    (x : Fin 2 → ℝ) :
    let q : ℝ := (Q.natAbs : ℝ)
    let L0 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    let L1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    let f' : ℤ → (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℂ := fun n y =>
      landauZeroTerm Q j n y •
        ((((-2 * Real.pi * q * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) : ℝ) : ℂ)) • L0 +
          (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (n : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)) • L1)
    HasFDerivAt (landauZeroMode Q j) (∑' n : ℤ, f' n x) x ∧ Summable (fun n : ℤ => f' n x) := by
  intro q L0 L1 f'
  have hq : 0 < q := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  let R : ℝ := |x 0| + 2
  have hL0_le : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [L0] using norm_le_pi_norm v 0
  have hL1_le : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [L1] using norm_le_pi_norm v 1
  let K : ℝ := 4 * Real.pi * q * (R + 2)
  let u : ℤ → ℝ := fun n =>
    K * ((1 : ℝ) + |(n : ℝ)|) * Real.exp (-(Real.pi * q / 2) * (n : ℝ) ^ 2 + Real.pi * q * (R + 1) ^ 2)
  have hu : Summable u := by
    have hpoly : ∀ n : ℤ, (1 : ℝ) + |(n : ℝ)| ≤ Real.exp (Real.pi * q / 4 * (n : ℝ) ^ 2 + 4 / (Real.pi * q)) := by
      intro n
      refine (by linarith [Real.add_one_le_exp |(n : ℝ)|] : (1 : ℝ) + |(n : ℝ)| ≤ Real.exp |(n : ℝ)|).trans
        (Real.exp_le_exp.mpr ?_)
      have hsr : Real.sqrt (Real.pi * q / 4) ^ 2 = Real.pi * q / 4 := Real.sq_sqrt (by positivity)
      have hsr_ne : Real.sqrt (Real.pi * q / 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hinv : ((Real.sqrt (Real.pi * q / 4))⁻¹) ^ 2 = 4 / (Real.pi * q) := by
        rw [inv_pow, hsr]; field_simp [Real.pi_ne_zero, hq.ne']
      have hmul : 2 * (Real.sqrt (Real.pi * q / 4) * |(n : ℝ)|) * (Real.sqrt (Real.pi * q / 4))⁻¹ = 2 * |(n : ℝ)| := by
        field_simp [hsr_ne]
      have h2 : 2 * |(n : ℝ)| ≤ Real.pi * q / 4 * |(n : ℝ)| ^ 2 + 4 / (Real.pi * q) := by
        have hsq := sq_nonneg (Real.sqrt (Real.pi * q / 4) * |(n : ℝ)| - (Real.sqrt (Real.pi * q / 4))⁻¹)
        nlinarith [hsr, hinv, hmul]
      rw [sq_abs] at h2; linarith [abs_nonneg (n : ℝ)]
    refine Summable.of_nonneg_of_le (fun _ => by dsimp [u, K, R]; positivity) (fun n => ?_)
      ((summable_exp_neg_sub_sq (t := (Real.pi * q)⁻¹) (by positivity) 0).mul_left
        (K * Real.exp (4 / (Real.pi * q) + Real.pi * q * (R + 1) ^ 2)))
    calc u n ≤ K * Real.exp (Real.pi * q / 4 * (n : ℝ) ^ 2 + 4 / (Real.pi * q)) *
            Real.exp (-(Real.pi * q / 2) * (n : ℝ) ^ 2 + Real.pi * q * (R + 1) ^ 2) := by
          dsimp [u]; gcongr; exact hpoly n
      _ = K * Real.exp (4 / (Real.pi * q) + Real.pi * q * (R + 1) ^ 2) *
            Real.exp (-((n : ℝ) - 0) ^ 2 / (4 * (Real.pi * q)⁻¹)) := by
          rw [mul_assoc K, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
          congr 2; field_simp [Real.pi_ne_zero, hq.ne']; ring
  have hbd : ∀ (n : ℤ) (y : Fin 2 → ℝ), y ∈ Metric.ball x 1 → ‖f' n y‖ ≤ u n := fun n y hy => by
    have hy0 : |y 0| ≤ R := by
      have hd : dist y x < 1 := Metric.mem_ball.mp hy
      have h0 : |y 0 - x 0| ≤ dist y x := by
        simpa [Real.dist_eq, dist_eq_norm] using norm_le_pi_norm (y - x) 0
      have htri := abs_add_le (y 0 - x 0) (x 0)
      rw [sub_add_cancel] at htri; dsimp [R]; linarith
    have hj_le1 : (j.1 : ℝ) / q ≤ 1 := (div_le_one hq).mpr (by dsimp [q]; exact_mod_cast j.2.le)
    have hshift : |y 0 + (j.1 : ℝ) / q| ≤ R + 1 :=
      (abs_add_le (y 0) ((j.1 : ℝ) / q)).trans (by rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq.le)]; linarith)
    have hquad : (n : ℝ) ^ 2 / 2 - (R + 1) ^ 2 ≤ (y 0 + (n : ℝ) + (j.1 : ℝ) / q) ^ 2 := by
      have h1 : (n : ℝ) ^ 2 ≤ 2 * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) ^ 2 + 2 * (y 0 + (j.1 : ℝ) / q) ^ 2 := by
        nlinarith [sq_nonneg ((n : ℝ) + 2 * (y 0 + (j.1 : ℝ) / q))]
      have h2 : (y 0 + (j.1 : ℝ) / q) ^ 2 ≤ (R + 1) ^ 2 := by
        rw [← sq_abs (y 0 + (j.1 : ℝ) / q)]; nlinarith [abs_nonneg (y 0 + (j.1 : ℝ) / q)]
      linarith
    have hpq : 0 < Real.pi * q := mul_pos Real.pi_pos hq
    have hexp_le : ‖landauZeroTerm Q j n y‖ ≤
        Real.exp (-(Real.pi * q / 2) * (n : ℝ) ^ 2 + Real.pi * q * (R + 1) ^ 2) := by
      rw [norm_landauZeroTerm]
      change Real.exp (-Real.pi * q * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) ^ 2) ≤ _
      exact Real.exp_le_exp.mpr (by nlinarith [hpq])
    have hc0_le : ‖(((-2 * Real.pi * q * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) : ℝ) : ℂ))‖ ≤
        2 * Real.pi * q * (R + 1 + |(n : ℝ)|) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_neg (show -2 * Real.pi * q < 0 by linarith)]
      have htri : |y 0 + (n : ℝ) + (j.1 : ℝ) / q| ≤ R + 1 + |(n : ℝ)| := by
        rw [show y 0 + (n : ℝ) + (j.1 : ℝ) / q = (y 0 + (j.1 : ℝ) / q) + (n : ℝ) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      nlinarith [hpq]
    have hc1_le : ‖-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (n : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)‖ ≤
        2 * Real.pi * q * (|(n : ℝ)| + 1) := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        show |fluxSign Q| = 1 by unfold fluxSign; split_ifs <;> simp, mul_one]
      have htri : |q * (n : ℝ) + (j.1 : ℝ)| ≤ q * (|(n : ℝ)| + 1) := by
        refine (abs_add_le _ _).trans ?_
        have hj_abs : |(j.1 : ℝ)| = (j.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, abs_of_pos hq, hj_abs]
        have hjq : (j.1 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast j.2.le
        linarith
      nlinarith [Real.pi_pos, hq]
    have hsum_op : ‖(((-2 * Real.pi * q * (y 0 + (n : ℝ) + (j.1 : ℝ) / q) : ℝ) : ℂ)) • L0 +
        (-Complex.I * ((2 * Real.pi * fluxSign Q * (q * (n : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)) • L1‖ ≤
        K * (1 + |(n : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 := (mul_le_mul hc0_le hL0_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have h2 := (mul_le_mul hc1_le hL1_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hRnn : 0 ≤ R := by dsimp [R]; positivity
      have hlin : (R + 1 + |(n : ℝ)|) + (|(n : ℝ)| + 1) ≤ 2 * (R + 2) * (1 + |(n : ℝ)|) := by
        nlinarith [abs_nonneg (n : ℝ), hRnn]
      have hprod : 2 * Real.pi * q * (R + 1 + |(n : ℝ)|) + 2 * Real.pi * q * (|(n : ℝ)| + 1) ≤
          4 * Real.pi * q * (R + 2) * (1 + |(n : ℝ)|) := by nlinarith [hpq, hlin]
      dsimp only [K]; linarith
    dsimp only [f']; rw [norm_smul]
    calc ‖landauZeroTerm Q j n y‖ * ‖_‖
        ≤ Real.exp (-(Real.pi * q / 2) * (n : ℝ) ^ 2 + Real.pi * q * (R + 1) ^ 2) * (K * (1 + |(n : ℝ)|)) :=
          mul_le_mul hexp_le hsum_op (norm_nonneg _) (Real.exp_pos _).le
      _ = u n := by dsimp [u]; ring
  exact ⟨hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball x 1).isPreconnected
      (fun n y _ => hasFDerivAt_landauZeroTerm Q j n y) hbd (Metric.mem_ball_self zero_lt_one)
      (summable_landauZeroTerm hQ j x) (Metric.mem_ball_self zero_lt_one),
    Summable.of_norm_bounded hu fun n => hbd n x (Metric.mem_ball_self zero_lt_one)⟩

/-- **Exact Continuum Dirac Zero-Mode Theorem on `T²`:**
for every `e ≠ 0`, `Q ≠ 0`, and `j ∈ Fin |Q|`, the explicit spinor `landauZeroModeSpinor Q j`
has exact chirality `γ₅ ψ = sign(Q) ψ` and satisfies `diracOp2E e (fluxGaugeField e Q) ψ x = 0`
everywhere on `ℝ²`. -/
theorem diracOp2E_landauZeroModeSpinor {e : ℝ} (he : e ≠ 0) {Q : ℤ} (hQ : Q ≠ 0)
    (j : Fin Q.natAbs) (x : Fin 2 → ℝ) :
    γ52E.mulVec (landauZeroModeSpinor Q j x) = ((fluxSign Q : ℝ) : ℂ) • landauZeroModeSpinor Q j x ∧
    diracOp2E e (fluxGaugeField e Q) (landauZeroModeSpinor Q j) x = 0 := by
  constructor
  · unfold landauZeroModeSpinor fluxSign
    rw [γ52E_eq]
    split_ifs <;> (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · have hq_ne : (Q.natAbs : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)).ne'
    obtain ⟨hfd, hsum_f'⟩ := hasFDerivAt_and_summable_landauZeroMode hQ j x
    have hpd0 : pderiv2D 0 (landauZeroMode Q j) x =
        ∑' n : ℤ, landauZeroTerm Q j n x *
          (((-2 * Real.pi * (Q.natAbs : ℝ) * (x 0 + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) : ℝ) : ℂ)) := by
      unfold pderiv2D; rw [hfd.fderiv]
      change (ContinuousLinearMap.apply ℝ ℂ (eBasis2D 0)) (∑' n : ℤ, _) = _
      rw [(ContinuousLinearMap.apply ℝ ℂ (eBasis2D 0)).map_tsum hsum_f']
      refine tsum_congr fun n => ?_; simp [eBasis2D]
    have hpd1 : pderiv2D 1 (landauZeroMode Q j) x =
        ∑' n : ℤ, landauZeroTerm Q j n x *
          (-Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ)) := by
      unfold pderiv2D; rw [hfd.fderiv]
      change (ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)) (∑' n : ℤ, _) = _
      rw [(ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)).map_tsum hsum_f']
      refine tsum_congr fun n => ?_; simp [eBasis2D]
    have hsum0 : Summable (fun n : ℤ => landauZeroTerm Q j n x *
        (((-2 * Real.pi * (Q.natAbs : ℝ) * (x 0 + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) : ℝ) : ℂ))) :=
      ((ContinuousLinearMap.apply ℝ ℂ (eBasis2D 0)).summable hsum_f').congr fun n => by simp [eBasis2D]
    have hsum1 : Summable (fun n : ℤ => landauZeroTerm Q j n x *
        (-Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) : ℝ) : ℂ))) :=
      ((ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)).summable hsum_f').congr fun n => by simp [eBasis2D]
    have hscalar_pde : pderiv2D 0 (landauZeroMode Q j) x +
        ((fluxSign Q : ℝ) : ℂ) * Complex.I * pderiv2D 1 (landauZeroMode Q j) x +
        ((2 * Real.pi * (Q.natAbs : ℝ) * x 0 : ℝ) : ℂ) * landauZeroMode Q j x = 0 := by
      rw [hpd0, hpd1, landauZeroMode, ← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add hsum0 (hsum1.mul_left _),
        ← Summable.tsum_add (hsum0.add (hsum1.mul_left _)) ((summable_landauZeroTerm hQ j x).mul_left _)]
      refine (tsum_congr fun n => ?_).trans tsum_zero
      have hfs2 : ((fluxSign Q : ℝ) : ℂ) ^ 2 = 1 := by unfold fluxSign; split_ifs <;> norm_num
      have hqneC : ((Q.natAbs : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq_ne
      have hmid : ((fluxSign Q : ℝ) : ℂ) * Complex.I *
            (-Complex.I * (2 * (Real.pi : ℂ) * ((fluxSign Q : ℝ) : ℂ) * ((Q.natAbs : ℂ) * (n : ℂ) + (j.1 : ℂ)))) =
          2 * (Real.pi : ℂ) * ((Q.natAbs : ℂ) * (n : ℂ) + (j.1 : ℂ)) := by
        linear_combination -(2 * (Real.pi : ℂ) * ((Q.natAbs : ℂ) * (n : ℂ) + (j.1 : ℂ))) *
          (((fluxSign Q : ℝ) : ℂ) ^ 2 * Complex.I_mul_I) +
          (2 * (Real.pi : ℂ) * ((Q.natAbs : ℂ) * (n : ℂ) + (j.1 : ℂ))) * hfs2
      have hmul_c : (-2 * (Real.pi : ℂ) * ((Q.natAbs : ℂ) * (x 0 + (n : ℂ) + (j.1 : ℂ) / (Q.natAbs : ℂ)))) +
          ((fluxSign Q : ℝ) : ℂ) * Complex.I *
            (-Complex.I * (2 * (Real.pi : ℂ) * ((fluxSign Q : ℝ) : ℂ) * ((Q.natAbs : ℂ) * (n : ℂ) + (j.1 : ℂ)))) +
          2 * (Real.pi : ℂ) * (Q.natAbs : ℂ) * (x 0 : ℂ) = 0 := by
        rw [hmid]; field_simp [hqneC]; ring
      push_cast; linear_combination landauZeroTerm Q j n x * hmul_c
    have hcomp_deriv : ∀ (f : (Fin 2 → ℝ) → ℂ) (hf : DifferentiableAt ℝ f x) (μ : Fin 2),
        pderiv2D μ (fun y => ![f y, (0 : ℂ)]) x = ![pderiv2D μ f x, 0] ∧
        pderiv2D μ (fun y => ![(0 : ℂ), f y]) x = ![0, pderiv2D μ f x] := fun f hf μ => by
      have h1 : HasFDerivAt (fun y => ![f y, (0 : ℂ)])
          (ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then fderiv ℝ f x else 0) x := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i
        · simpa using hf.hasFDerivAt
        · simpa using hasFDerivAt_const (0 : ℂ) x
      have h2 : HasFDerivAt (fun y => ![(0 : ℂ), f y])
          (ContinuousLinearMap.pi fun i : Fin 2 => if i = 1 then fderiv ℝ f x else 0) x := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i
        · simpa using hasFDerivAt_const (0 : ℂ) x
        · simpa using hf.hasFDerivAt
      constructor <;> (ext i; fin_cases i <;> simp [pderiv2D, h1.fderiv, h2.fderiv])
    have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
    have hfq := fluxSign_mul_natAbs Q
    unfold diracOp2E landauZeroModeSpinor
    split_ifs with hpos
    · have hfs1 : fluxSign Q = 1 := if_pos hpos
      have hQeq : (Q : ℝ) = (Q.natAbs : ℝ) := by rw [← hfq, hfs1, one_mul]
      ext i; fin_cases i
      · simp [Fin.sum_univ_two, γ2E, fluxGaugeField, (hcomp_deriv _ hfd.differentiableAt 0).1,
          (hcomp_deriv _ hfd.differentiableAt 1).1]
      · simp only [Fin.sum_univ_two, Pi.add_apply, Matrix.mulVec, dotProduct, γ2E, fluxGaugeField,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (hcomp_deriv _ hfd.differentiableAt 0).1,
          (hcomp_deriv _ hfd.differentiableAt 1).1, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, add_zero,
          Pi.zero_apply, hQeq]
        rw [hfs1] at hscalar_pde; push_cast at hscalar_pde ⊢
        field_simp [heC]
        linear_combination hscalar_pde -
          2 * (Real.pi : ℂ) * (Q.natAbs : ℂ) * (x 0 : ℂ) * landauZeroMode Q j x * Complex.I_mul_I
    · have hfs1 : fluxSign Q = -1 := if_neg hpos
      have hQeq : (Q : ℝ) = -(Q.natAbs : ℝ) := by rw [← hfq, hfs1, neg_one_mul]
      ext i; fin_cases i
      · simp only [Fin.sum_univ_two, Pi.add_apply, Matrix.mulVec, dotProduct, γ2E, fluxGaugeField,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (hcomp_deriv _ hfd.differentiableAt 0).2,
          (hcomp_deriv _ hfd.differentiableAt 1).2, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, zero_add,
          Pi.zero_apply, hQeq]
        rw [hfs1] at hscalar_pde; push_cast at hscalar_pde ⊢
        field_simp [heC]
        linear_combination hscalar_pde -
          2 * (Real.pi : ℂ) * (Q.natAbs : ℂ) * (x 0 : ℂ) * landauZeroMode Q j x * Complex.I_mul_I
      · simp [Fin.sum_univ_two, γ2E, fluxGaugeField, (hcomp_deriv _ hfd.differentiableAt 0).2,
          (hcomp_deriv _ hfd.differentiableAt 1).2]

/-! ### 3. Exact `L²([0, 1]²)` Orthogonality & Normalization of the `|Q|` Chiral Zero Modes -/

private lemma integral_cexp_int_freq (k : ℤ) :
    ∫ x₁ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x₁ : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have hc_ne : 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ x₁ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x₁ : ℂ))) x₁ := fun x₁ _ => by
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) x₁ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x₁)).const_mul (2 * Real.pi * Complex.I * (k : ℂ)))
      exact (h1.cexp.const_mul (2 * Real.pi * Complex.I * (k : ℂ))⁻¹).congr_deriv (by field_simp [hc_ne])
    have hint : IntervalIntegrable (fun x₁ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x₁ : ℂ)))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, mul_comm (2 * Real.pi * Complex.I), Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1]; simp

private lemma continuous_landauZeroTerm_x1 (Q : ℤ) (j : Fin Q.natAbs) (n : ℤ) (x₀ : ℝ) :
    Continuous (fun x₁ : ℝ => landauZeroTerm Q j n ![x₀, x₁]) := by
  have hrew : (fun x₁ : ℝ => landauZeroTerm Q j n ![x₀, x₁]) =
      fun x₁ => ((Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * fluxSign Q * ((Q.natAbs : ℝ) * (n : ℝ) + (j.1 : ℝ)) * x₁ : ℝ) : ℂ)) :=
    funext fun _ => rfl
  rw [hrew]; fun_prop

/-- **Exact `L²(T²)` Orthogonality & Norm of the `|Q|` Chiral Zero Modes:**
`∫₀¹ ∫₀¹ conj(ψ_{Q, j}(x₀, x₁)) ψ_{Q, l}(x₀, x₁) dx₁ dx₀ = δ_{j, l} / √(2 |Q|)`. -/
theorem landauZeroMode_inner_L2 {Q : ℤ} (hQ : Q ≠ 0) (j l : Fin Q.natAbs) :
    ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
        conj (landauZeroMode Q j ![x₀, x₁]) * landauZeroMode Q l ![x₀, x₁] =
      if j = l then (((Real.sqrt (2 * (Q.natAbs : ℝ)))⁻¹ : ℝ) : ℂ) else 0 := by
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  have hinner : ∀ x₀ : ℝ,
      ∫ x₁ in (0 : ℝ)..1, conj (landauZeroMode Q j ![x₀, x₁]) * landauZeroMode Q l ![x₀, x₁] =
        if j = l then
          (((∑' n : ℤ, Real.exp (-2 * Real.pi * (Q.natAbs : ℝ) *
            (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)) : ℝ) : ℂ)
        else 0 := by
    intro x₀
    let a : ℤ → ℝ := fun n => Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)
    let b : ℤ → ℝ := fun m => Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x₀ + (m : ℝ) + (l.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)
    have ha_sum : Summable a := by
      simpa [a, norm_landauZeroTerm] using (summable_landauZeroTerm hQ j ![x₀, 0]).norm
    have hb_sum : Summable b := by
      simpa [b, norm_landauZeroTerm] using (summable_landauZeroTerm hQ l ![x₀, 0]).norm
    have hprod_sum : Summable (fun p : ℤ × ℤ => a p.1 * b p.2) := ha_sum.mul_of_nonneg hb_sum
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    have hexpand : ∀ x₁ : ℝ, conj (landauZeroMode Q j ![x₀, x₁]) * landauZeroMode Q l ![x₀, x₁] =
        ∑' p : ℤ × ℤ, conj (landauZeroTerm Q j p.1 ![x₀, x₁]) * landauZeroTerm Q l p.2 ![x₀, x₁] := fun x₁ => by
      unfold landauZeroMode; rw [Complex.conj_tsum]
      exact tsum_mul_tsum_of_summable_norm ((summable_landauZeroTerm hQ j ![x₀, x₁]).norm.congr fun n =>
        (Complex.norm_conj _).symm) (summable_landauZeroTerm hQ l ![x₀, x₁]).norm
    simp_rw [hexpand]
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_tsum (f := fun (p : ℤ × ℤ) (x₁ : ℝ) =>
        conj (landauZeroTerm Q j p.1 ![x₀, x₁]) * landauZeroTerm Q l p.2 ![x₀, x₁])
        (fun p => ((Complex.continuous_conj.comp (continuous_landauZeroTerm_x1 Q j p.1 x₀)).mul
          (continuous_landauZeroTerm_x1 Q l p.2 x₀)).aestronglyMeasurable)
        (by
          have hpt : ∀ p : ℤ × ℤ, (∫⁻ x₁ in Set.Ioc (0 : ℝ) 1,
              ‖conj (landauZeroTerm Q j p.1 ![x₀, x₁]) * landauZeroTerm Q l p.2 ![x₀, x₁]‖ₑ) =
              ENNReal.ofReal (a p.1 * b p.2) := fun p => by
            have hconst : ∀ x₁ : ℝ, ‖conj (landauZeroTerm Q j p.1 ![x₀, x₁]) * landauZeroTerm Q l p.2 ![x₀, x₁]‖ₑ =
                ENNReal.ofReal (a p.1 * b p.2) := fun x₁ => by
              rw [← ofReal_norm, norm_mul, Complex.norm_conj, norm_landauZeroTerm, norm_landauZeroTerm]; rfl
            simp_rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
          simp_rw [hpt]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hprod_sum]
          exact ENNReal.ofReal_ne_top)]
    have hterm : ∀ p : ℤ × ℤ,
        (∫ x₁ in Set.Ioc (0 : ℝ) 1, conj (landauZeroTerm Q j p.1 ![x₀, x₁]) * landauZeroTerm Q l p.2 ![x₀, x₁]) =
        if p.1 = p.2 ∧ j = l then ((a p.1 * b p.2 : ℝ) : ℂ) else 0 := fun p => by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      let k : ℤ := (if 0 < Q then 1 else -1) * (((Q.natAbs : ℤ) * p.1 + (j.1 : ℤ)) - ((Q.natAbs : ℤ) * p.2 + (l.1 : ℤ)))
      have hrew : (fun x₁ : ℝ => conj (landauZeroTerm Q j p.1 ![x₀, x₁]) * landauZeroTerm Q l p.2 ![x₀, x₁]) =
          fun x₁ : ℝ => ((a p.1 * b p.2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x₁ : ℂ)) := funext fun x₁ => by
        unfold landauZeroTerm
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg]
        rw [mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_mul]
        congr 2; dsimp only [k, fluxSign]
        split_ifs <;> simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg,
          Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg,
          Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat] <;> ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_cexp_int_freq k]
      have hk_iff : k = 0 ↔ p.1 = p.2 ∧ j = l := by
        dsimp only [k]
        have hsign_ne : (if 0 < Q then (1 : ℤ) else -1) ≠ 0 := by split_ifs <;> norm_num
        rw [mul_eq_zero, or_iff_right hsign_ne, sub_eq_zero]
        constructor
        · intro heq
          have hj_lt : (j.1 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast j.2
          have hl_lt : (l.1 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast l.2
          have hq_pos : (0 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hQ
          have h1 : (Q.natAbs : ℤ) * (p.1 - p.2) = (l.1 : ℤ) - (j.1 : ℤ) := by linarith
          have hp : p.1 = p.2 := by
            by_contra hne
            have habs : (Q.natAbs : ℤ) ≤ |(Q.natAbs : ℤ) * (p.1 - p.2)| := by
              rw [abs_mul, abs_of_pos hq_pos]
              nlinarith [Int.one_le_abs (sub_ne_zero.mpr hne)]
            rw [h1] at habs
            have hlt : |(l.1 : ℤ) - (j.1 : ℤ)| < (Q.natAbs : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
            omega
          exact ⟨hp, Fin.ext (by rw [hp] at heq; omega)⟩
        · rintro ⟨hp, hjl⟩; rw [hp, hjl]
      by_cases h : p.1 = p.2 ∧ j = l
      · rw [if_pos (hk_iff.mpr h), if_pos h, mul_one]
      · rw [if_neg (mt hk_iff.mp h), if_neg h, mul_zero]
    simp_rw [hterm]
    by_cases hjl : j = l
    · subst hjl; rw [if_pos rfl]
      have hdiag : (∑' p : ℤ × ℤ, if p.1 = p.2 ∧ j = j then ((a p.1 * b p.2 : ℝ) : ℂ) else 0) =
          ∑' n : ℤ, ((a n * a n : ℝ) : ℂ) := by
        rw [(Summable.of_norm (hprod_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).tsum_prod'
          (fun n => summable_of_ne_finset_zero (s := {n}) fun m hm =>
            if_neg fun h => hm (Finset.mem_singleton.mpr h.1.symm))]
        refine tsum_congr fun n => ?_
        rw [tsum_eq_single n (fun m hm => if_neg fun h => hm h.1.symm), if_pos ⟨rfl, rfl⟩]
      rw [hdiag, Complex.ofReal_tsum]
      exact tsum_congr fun n => by dsimp only [a]; rw [← Real.exp_add]; congr 2; ring
    · rw [if_neg hjl]
      exact (tsum_congr fun p => if_neg fun h => hjl h.2).trans tsum_zero
  simp_rw [hinner]
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte]; rw [intervalIntegral.integral_ofReal]
    congr 1; rw [intervalIntegral.integral_of_le zero_le_one]
    have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ =>
        Set.Ioc ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ))
          ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ) + 1)) := by
      intro n m hnm; dsimp only [Function.onFun]; rw [Set.disjoint_iff]; rintro u ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩⟩
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith
    have hunion : (⋃ n : ℤ, Set.Ioc ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ))
        ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ) + 1)) = Set.univ := by
      ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
      let c := (j.1 : ℝ) / (Q.natAbs : ℝ)
      exact ⟨⌈u - c⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one (u - c)],
        by push_cast; linarith [Int.le_ceil (u - c)]⟩
    have hint_all : Integrable (fun u : ℝ => Real.exp (-(2 * Real.pi * (Q.natAbs : ℝ)) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hshiftR : ∀ n : ℤ,
        (∫ x₀ in Set.Ioc (0 : ℝ) 1,
          Real.exp (-2 * Real.pi * (Q.natAbs : ℝ) * (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)) =
        ∫ u in Set.Ioc ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ) + 1),
          Real.exp (-(2 * Real.pi * (Q.natAbs : ℝ)) * u ^ 2) := fun n => by
      let c : ℝ := (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)
      have h1 := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ => Real.exp (-(2 * Real.pi * (Q.natAbs : ℝ)) * u ^ 2)) (a := (0 : ℝ)) (b := 1) c
      rw [zero_add, add_comm (1 : ℝ) c] at h1
      rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1), ← h1]
      exact intervalIntegral.integral_congr fun x₀ _ => by dsimp only [c]; congr 1; ring
    have htsum_eq : ∫ x₀ in Set.Ioc (0 : ℝ) 1, (∑' n : ℤ,
          Real.exp (-2 * Real.pi * (Q.natAbs : ℝ) * (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)) =
        ∑' n : ℤ, ∫ x₀ in Set.Ioc (0 : ℝ) 1,
          Real.exp (-2 * Real.pi * (Q.natAbs : ℝ) * (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2) := by
      refine integral_tsum (fun n => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
      have hshift : ∀ n : ℤ,
          (∫⁻ x₀ in Set.Ioc (0 : ℝ) 1, ‖Real.exp (-2 * Real.pi * (Q.natAbs : ℝ) *
              (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)‖ₑ) =
          ∫⁻ u in Set.Ioc ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ((n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ) + 1),
            ENNReal.ofReal (Real.exp (-(2 * Real.pi * (Q.natAbs : ℝ)) * u ^ 2)) := fun n => by
        have hL : (∫⁻ x₀ in Set.Ioc (0 : ℝ) 1, ‖Real.exp (-2 * Real.pi * (Q.natAbs : ℝ) *
              (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)‖ₑ) =
            ENNReal.ofReal (∫ x₀ in Set.Ioc (0 : ℝ) 1, Real.exp (-2 * Real.pi * (Q.natAbs : ℝ) *
                (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2)) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
          exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ => by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [hL, hshiftR n, ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      simp_rw [hshift]
      rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, hunion, Measure.restrict_univ]
      exact (lt_of_eq_of_lt (lintegral_congr fun u => by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]) hint_all.hasFiniteIntegral).ne
    rw [htsum_eq]
    simp_rw [hshiftR]
    rw [← integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rw [hunion]; exact hint_all.integrableOn),
      hunion, Measure.restrict_univ, integral_gaussian,
      show Real.pi / (2 * Real.pi * (Q.natAbs : ℝ)) = (2 * (Q.natAbs : ℝ))⁻¹ by
        field_simp [Real.pi_ne_zero, hq.ne'], Real.sqrt_inv]
  · simp only [hjl, ↓reduceIte, intervalIntegral.integral_zero]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
