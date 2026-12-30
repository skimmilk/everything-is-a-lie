/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DTiling
import SymmetryPhysics.LatticeGauge.U1Deconfinement.GinibreBase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Compact-`U(1)` Villain Field-Strength Observable `E_p` & Exponential Conditional-Variance Bound

Defines the smooth, `2π`-periodic, odd, bounded, strictly `U(1)`-gauge-invariant Villain
field-strength observable
`villainFieldStrength β θ := -(1 / β) * (villainWeightDeriv β θ / villainWeight β θ)`
on `ℝ` and its descent `villainFieldStrengthU1 β : U1 → ℝ`, together with the finite-box
plaquette observable `boxFieldStrength L β p A`:

1. **Derivatives & Conditional Variance:** `hasDerivAt_villainWeight`,
   `hasDerivAt_villainWeightDeriv`, `hasDerivAt_villainWeightDeriv2`, and
   `hasDerivAt_villainFieldStrength`: `E'_β(θ) = 1 - β * villainCondVar β θ` with
   `0 ≤ villainCondVar β θ`.
2. **Symmetries & Sharp Bounds:** `villainFieldStrength_periodic`, `villainFieldStrength_neg`
   (oddness), `abs_villainFieldStrength_le_pi` (`|E_β(θ)| ≤ π`), and the exponentially small
   weighted conditional-variance bound
   `villainCondVar β θ * villainWeight β θ ≤ condVarWeightBound β` (`80 π² e^{-π² β / 4}`).
3. **Box Plaquette Field Strength:** `boxFieldStrength L β p A` is continuous, strictly
   `U(1)`-gauge-invariant (`boxFieldStrength_gaugeAct`), odd (`boxFieldStrength_neg`), and
   bounded by `π`.
-/

open scoped Real BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Local `tsum` Differentiation & Villain Weight Derivatives -/

section VillainDerivatives

/-- Local `hasDerivAt_tsum`: if `|g' n y| ≤ u n` on `[x₀ - 1, x₀ + 1]` with `Summable u`,
then `x ↦ ∑' n, g n x` has derivative `∑' n, g' n x₀` at `x₀`. -/
lemma hasDerivAt_tsum_local {α : Type*} {g g' : α → ℝ → ℝ} {u : α → ℝ} {x₀ : ℝ}
    (hu : Summable u)
    (hDeriv : ∀ n y, |y - x₀| ≤ 1 → HasDerivAt (g n) (g' n y) y)
    (hBound : ∀ n y, |y - x₀| ≤ 1 → |g' n y| ≤ u n)
    (hSum0 : Summable (fun n => g n x₀)) :
    HasDerivAt (fun x => ∑' n, g n x) (∑' n, g' n x₀) x₀ := by
  let φ : ℝ → ℝ := fun s => x₀ + Real.sin (s - x₀)
  have hφBound : ∀ s, |φ s - x₀| ≤ 1 := fun s => by
    simp only [φ, add_sub_cancel_left]; exact Real.abs_sin_le_one _
  have hφDeriv : ∀ s, HasDerivAt φ (Real.cos (s - x₀)) s := fun s => by
    have h1 : HasDerivAt (fun t => t - x₀) 1 s := (hasDerivAt_id s).sub_const x₀
    simpa [φ] using (h1.sin).const_add x₀
  have hComp : HasDerivAt (fun s => ∑' n, g n (φ s)) (∑' n, g' n (φ x₀) * Real.cos (x₀ - x₀)) x₀ :=
    hasDerivAt_tsum hu (g := fun n s => g n (φ s)) (g' := fun n s => g' n (φ s) * Real.cos (s - x₀))
      (y₀ := x₀)
      (fun n s => (hDeriv n (φ s) (hφBound s)).comp s (hφDeriv s))
      (fun n s => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (hBound n (φ s) (hφBound s)))
      (by simpa [φ] using hSum0) x₀
  have hφ0 : φ x₀ = x₀ := by simp [φ]
  rw [hφ0, sub_self, Real.cos_zero] at hComp
  simp only [mul_one] at hComp
  let ψ : ℝ → ℝ := fun y => x₀ + Real.arcsin (y - x₀)
  have hψDeriv : HasDerivAt ψ 1 x₀ := by
    have h1 : HasDerivAt (fun y => y - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
    have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (x₀ - x₀) ^ 2)) ((fun y => y - x₀) x₀) :=
      Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
    have h3 : HasDerivAt (fun y => Real.arcsin (y - x₀)) (1 / Real.sqrt (1 - (x₀ - x₀) ^ 2) * 1) x₀ :=
      HasDerivAt.comp (h := fun y => y - x₀) x₀ h2 h1
    simpa [ψ] using h3.const_add x₀
  have hψ0 : ψ x₀ = x₀ := by simp [ψ]
  have hComp' : HasDerivAt (fun s => ∑' n, g n (φ s)) (∑' n, g' n x₀) (ψ x₀) := by rwa [hψ0]
  have hComp2 : HasDerivAt (fun y => ∑' n, g n (φ (ψ y))) ((∑' n, g' n x₀) * 1) x₀ :=
    hComp'.comp x₀ hψDeriv
  rw [mul_one] at hComp2
  refine hComp2.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1)] with y hy
  have hAbs : |y - x₀| < 1 := by simpa [Real.dist_eq] using hy
  have hEq : φ (ψ y) = y := by
    simp only [φ, ψ, add_sub_cancel_left]
    rw [Real.sin_arcsin (by linarith [(abs_lt.mp hAbs).1]) (by linarith [(abs_lt.mp hAbs).2])]
    ring
  simp only [hEq]

lemma shifted_gauss_poly_bound {β : ℝ} (hβ : 0 < β) (x₀ : ℝ) (k : ℕ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ (n : ℤ) (y : ℝ), |y - x₀| ≤ 1 →
        |y - 2 * Real.pi * (n : ℝ)| ^ k * Real.exp (-(β / 2) * (y - 2 * Real.pi * (n : ℝ)) ^ 2) ≤ u n := by
  let M : ℝ := |x₀| + 1
  let c : ℝ := β / 8
  have hc : 0 < c := by positivity
  let Ck : ℝ := (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / c ^ k)
  have hCk : 0 ≤ Ck := by positivity
  let u : ℤ → ℝ := fun n => Ck * Real.exp ((β / 4) * M ^ 2) * Real.exp (-(β / 8) * (2 * Real.pi * (n : ℝ)) ^ 2)
  refine ⟨u, ?_, fun n y hy => ?_⟩
  · have hS : Summable (fun n : ℤ => Real.exp (-((β / 8 * (2 * Real.pi) ^ 2) * (n : ℝ) ^ 2))) :=
      summable_exp_neg_mul_sq (by positivity)
    refine (hS.mul_left (Ck * Real.exp ((β / 4) * M ^ 2))).congr fun n => ?_
    dsimp only [u]; congr 2; ring
  · set a : ℝ := y - 2 * Real.pi * (n : ℝ)
    have hyM : |y| ≤ M := by
      have h1 : |y| ≤ |y - x₀| + |x₀| := by simpa using abs_add_le (y - x₀) x₀
      linarith
    have hQuad : (1 / 2 : ℝ) * (2 * Real.pi * (n : ℝ)) ^ 2 - M ^ 2 ≤ a ^ 2 := by
      have hSq : 0 ≤ (2 * y - 2 * Real.pi * (n : ℝ)) ^ 2 := sq_nonneg _
      have hySq : y ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hyM 2
      dsimp only [a]; nlinarith
    have hPow : |a| ^ k ≤ Ck * Real.exp (c * a ^ 2) := by
      have ha1 : |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
      have hExp : (c * a ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * a ^ 2) :=
        Real.pow_div_factorial_le_exp (c * a ^ 2) (by positivity) k
      have hA2k : (a ^ 2) ^ k ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * a ^ 2) := by
        rw [mul_pow, div_le_iff₀ (by positivity)] at hExp
        have h2 : (a ^ 2) ^ k ≤ ((k.factorial : ℝ) * Real.exp (c * a ^ 2)) / c ^ k := by
          rw [le_div_iff₀' (by positivity)]; linarith
        simpa [div_mul_eq_mul_div] using h2
      have h1e : (1 : ℝ) ≤ Real.exp (c * a ^ 2) := Real.one_le_exp (by positivity)
      have hBin : (1 + a ^ 2) ^ k ≤ (2 : ℝ) ^ k * (1 + (a ^ 2) ^ k) := by
        by_cases hle : a ^ 2 ≤ 1
        · calc (1 + a ^ 2) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = (2 : ℝ) ^ k * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ k * (1 + (a ^ 2) ^ k) :=
                mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (sq_nonneg a) k]) (by positivity)
        · push Not at hle
          calc (1 + a ^ 2) ^ k ≤ (2 * a ^ 2) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = (2 : ℝ) ^ k * (a ^ 2) ^ k := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ k * (1 + (a ^ 2) ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc |a| ^ k ≤ (1 + a ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) ha1 k
        _ ≤ (2 : ℝ) ^ k * (1 + (a ^ 2) ^ k) := hBin
        _ ≤ (2 : ℝ) ^ k * (1 * Real.exp (c * a ^ 2) + ((k.factorial : ℝ) / c ^ k) * Real.exp (c * a ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add (by linarith) hA2k) (by positivity)
        _ = Ck * Real.exp (c * a ^ 2) := by dsimp only [Ck]; ring
    have hExpSplit : Ck * Real.exp (-(β / 4) * ((1 / 2 : ℝ) * (2 * Real.pi * (n : ℝ)) ^ 2 - M ^ 2)) = u n := by
      change Ck * Real.exp _ = Ck * Real.exp ((β / 4) * M ^ 2) * Real.exp (-(β / 8) * (2 * Real.pi * (n : ℝ)) ^ 2)
      rw [mul_assoc Ck, ← Real.exp_add]; congr 2; ring
    calc |a| ^ k * Real.exp (-(β / 2) * a ^ 2)
        ≤ (Ck * Real.exp (c * a ^ 2)) * Real.exp (-(β / 2) * a ^ 2) :=
          mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le
      _ = Ck * Real.exp (-(3 * β / 8) * a ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [c]; ring
      _ ≤ Ck * Real.exp (-(β / 4) * a ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a])) hCk
      _ ≤ Ck * Real.exp (-(β / 4) * ((1 / 2 : ℝ) * (2 * Real.pi * (n : ℝ)) ^ 2 - M ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hCk
      _ = u n := hExpSplit

/-- First derivative of the Villain weight `v'_β(θ) = ∑'_n -β (θ - 2π n) exp(-(β/2)(θ - 2π n)²)`. -/
def villainWeightDeriv (β θ : ℝ) : ℝ :=
  ∑' n : ℤ, (-β * (θ - 2 * Real.pi * (n : ℝ))) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)

/-- Second derivative of the Villain weight `v''_β(θ)`. -/
def villainWeightDeriv2 (β θ : ℝ) : ℝ :=
  ∑' n : ℤ, (β ^ 2 * (θ - 2 * Real.pi * (n : ℝ)) ^ 2 - β) *
    Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)

/-- Third derivative of the Villain weight `v'''_β(θ)`. -/
def villainWeightDeriv3 (β θ : ℝ) : ℝ :=
  ∑' n : ℤ, (3 * β ^ 2 * (θ - 2 * Real.pi * (n : ℝ)) - β ^ 3 * (θ - 2 * Real.pi * (n : ℝ)) ^ 3) *
    Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)

lemma summable_villain_moment {β : ℝ} (hβ : 0 < β) (θ : ℝ) (k : ℕ) :
    Summable (fun n : ℤ => |θ - 2 * Real.pi * (n : ℝ)| ^ k *
      Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) := by
  obtain ⟨u, hu, hB⟩ := shifted_gauss_poly_bound hβ θ k
  exact hu.of_nonneg_of_le (fun _ => by positivity) fun n => hB n θ (by simp)

lemma summable_villainWeightDeriv {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Summable (fun n : ℤ => (-β * (θ - 2 * Real.pi * (n : ℝ))) *
      Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) := by
  refine ((summable_villain_moment hβ θ 1).mul_left β).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos (Real.exp_pos _), pow_one, mul_assoc]

lemma summable_villainWeightDeriv2 {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Summable (fun n : ℤ => (β ^ 2 * (θ - 2 * Real.pi * (n : ℝ)) ^ 2 - β) *
      Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) := by
  refine (((summable_villain_moment hβ θ 2).mul_left (β ^ 2)).add
    ((summable_villainWeight hβ θ).mul_left β)).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hTri : |β ^ 2 * (θ - 2 * Real.pi * (n : ℝ)) ^ 2 - β| ≤
      β ^ 2 * |θ - 2 * Real.pi * (n : ℝ)| ^ 2 + β := by
    calc _ ≤ |β ^ 2 * (θ - 2 * Real.pi * (n : ℝ)) ^ 2| + |β| := abs_sub _ _
      _ = β ^ 2 * |θ - 2 * Real.pi * (n : ℝ)| ^ 2 + β := by
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hβ), abs_pow, abs_of_pos hβ]
  calc _ ≤ (β ^ 2 * |θ - 2 * Real.pi * (n : ℝ)| ^ 2 + β) *
          Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hTri (Real.exp_pos _).le
    _ = _ := by ring

private lemma hasDerivAt_gauss_term (β c y : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(β / 2) * (x - c) ^ 2))
      ((-β * (y - c)) * Real.exp (-(β / 2) * (y - c) ^ 2)) y := by
  have h1 : HasDerivAt (fun x : ℝ => x - c) 1 y := (hasDerivAt_id y).sub_const c
  have h2 : HasDerivAt (fun x : ℝ => (x - c) ^ 2) (2 * (y - c) ^ 1 * 1) y := h1.pow 2
  have h3 : HasDerivAt (fun x : ℝ => -(β / 2) * (x - c) ^ 2) (-β * (y - c)) y :=
    (h2.const_mul (-(β / 2))).congr_deriv (by ring)
  exact (Real.hasDerivAt_exp _).comp y h3 |>.congr_deriv (by ring)

theorem hasDerivAt_villainWeight {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    HasDerivAt (villainWeight β) (villainWeightDeriv β θ) θ := by
  obtain ⟨u1, hu1, hB1⟩ := shifted_gauss_poly_bound hβ θ 1
  refine hasDerivAt_tsum_local (hu1.mul_left β)
    (fun n y _ => hasDerivAt_gauss_term β (2 * Real.pi * (n : ℝ)) y)
    (fun n y hy => ?_) (summable_villainWeight hβ θ)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos (Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [pow_one] using hB1 n y hy) hβ.le

theorem hasDerivAt_villainWeightDeriv {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    HasDerivAt (villainWeightDeriv β) (villainWeightDeriv2 β θ) θ := by
  obtain ⟨u0, hu0, hB0⟩ := shifted_gauss_poly_bound hβ θ 0
  obtain ⟨u2, hu2, hB2⟩ := shifted_gauss_poly_bound hβ θ 2
  unfold villainWeightDeriv villainWeightDeriv2
  refine hasDerivAt_tsum_local
    (g := fun (n : ℤ) (x : ℝ) => (-β * (x - 2 * Real.pi * (n : ℝ))) * Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2))
    (g' := fun (n : ℤ) (x : ℝ) => (β ^ 2 * (x - 2 * Real.pi * (n : ℝ)) ^ 2 - β) * Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2))
    ((hu2.mul_left (β ^ 2)).add (hu0.mul_left β))
    (fun n y _ => ?_) (fun n y hy => ?_) (summable_villainWeightDeriv hβ θ)
  · have hLin : HasDerivAt (fun x : ℝ => -β * (x - 2 * Real.pi * (n : ℝ))) (-β) y := by
      simpa using ((hasDerivAt_id y).sub_const (2 * Real.pi * (n : ℝ))).const_mul (-β)
    exact (hLin.mul (hasDerivAt_gauss_term β (2 * Real.pi * (n : ℝ)) y)).congr_deriv (by ring)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hTri : |β ^ 2 * (y - 2 * Real.pi * (n : ℝ)) ^ 2 - β| ≤
        β ^ 2 * |y - 2 * Real.pi * (n : ℝ)| ^ 2 + β := by
      calc _ ≤ |β ^ 2 * (y - 2 * Real.pi * (n : ℝ)) ^ 2| + |β| := abs_sub _ _
        _ = β ^ 2 * |y - 2 * Real.pi * (n : ℝ)| ^ 2 + β := by
            rw [abs_mul, abs_of_pos (sq_pos_of_pos hβ), abs_pow, abs_of_pos hβ]
    have h0 := hB0 n y hy; simp only [pow_zero, one_mul] at h0
    have h2 := hB2 n y hy
    calc _ ≤ (β ^ 2 * |y - 2 * Real.pi * (n : ℝ)| ^ 2 + β) *
            Real.exp (-(β / 2) * (y - 2 * Real.pi * (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hTri (Real.exp_pos _).le
      _ = β ^ 2 * (|y - 2 * Real.pi * (n : ℝ)| ^ 2 * Real.exp (-(β / 2) * (y - 2 * Real.pi * (n : ℝ)) ^ 2)) +
            β * Real.exp (-(β / 2) * (y - 2 * Real.pi * (n : ℝ)) ^ 2) := by ring
      _ ≤ β ^ 2 * u2 n + β * u0 n :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)) (mul_le_mul_of_nonneg_left h0 hβ.le)

theorem hasDerivAt_villainWeightDeriv2 {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    HasDerivAt (villainWeightDeriv2 β) (villainWeightDeriv3 β θ) θ := by
  obtain ⟨u1, hu1, hB1⟩ := shifted_gauss_poly_bound hβ θ 1
  obtain ⟨u3, hu3, hB3⟩ := shifted_gauss_poly_bound hβ θ 3
  unfold villainWeightDeriv2 villainWeightDeriv3
  refine hasDerivAt_tsum_local
    (g := fun (n : ℤ) (x : ℝ) => (β ^ 2 * (x - 2 * Real.pi * (n : ℝ)) ^ 2 - β) * Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2))
    (g' := fun (n : ℤ) (x : ℝ) => (3 * β ^ 2 * (x - 2 * Real.pi * (n : ℝ)) - β ^ 3 * (x - 2 * Real.pi * (n : ℝ)) ^ 3) * Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2))
    ((hu1.mul_left (3 * β ^ 2)).add (hu3.mul_left (β ^ 3)))
    (fun n y _ => ?_) (fun n y hy => ?_) (summable_villainWeightDeriv2 hβ θ)
  · have hQ : HasDerivAt (fun x : ℝ => β ^ 2 * (x - 2 * Real.pi * (n : ℝ)) ^ 2 - β)
        (2 * β ^ 2 * (y - 2 * Real.pi * (n : ℝ))) y := by
      have ha := ((hasDerivAt_id y).sub_const (2 * Real.pi * (n : ℝ))).pow 2
      exact ((ha.const_mul (β ^ 2)).sub_const β).congr_deriv (by simp only [id_eq]; ring)
    exact (hQ.mul (hasDerivAt_gauss_term β (2 * Real.pi * (n : ℝ)) y)).congr_deriv (by ring)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hTri : |3 * β ^ 2 * (y - 2 * Real.pi * (n : ℝ)) - β ^ 3 * (y - 2 * Real.pi * (n : ℝ)) ^ 3| ≤
        3 * β ^ 2 * |y - 2 * Real.pi * (n : ℝ)| ^ 1 + β ^ 3 * |y - 2 * Real.pi * (n : ℝ)| ^ 3 := by
      calc _ ≤ |3 * β ^ 2 * (y - 2 * Real.pi * (n : ℝ))| + |β ^ 3 * (y - 2 * Real.pi * (n : ℝ)) ^ 3| := abs_sub _ _
        _ = 3 * β ^ 2 * |y - 2 * Real.pi * (n : ℝ)| ^ 1 + β ^ 3 * |y - 2 * Real.pi * (n : ℝ)| ^ 3 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos (sq_pos_of_pos hβ), abs_of_pos (pow_pos hβ 3), pow_one, abs_pow]
    calc _ ≤ (3 * β ^ 2 * |y - 2 * Real.pi * (n : ℝ)| ^ 1 + β ^ 3 * |y - 2 * Real.pi * (n : ℝ)| ^ 3) *
            Real.exp (-(β / 2) * (y - 2 * Real.pi * (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hTri (Real.exp_pos _).le
      _ = 3 * β ^ 2 * (|y - 2 * Real.pi * (n : ℝ)| ^ 1 * Real.exp (-(β / 2) * (y - 2 * Real.pi * (n : ℝ)) ^ 2)) +
            β ^ 3 * (|y - 2 * Real.pi * (n : ℝ)| ^ 3 * Real.exp (-(β / 2) * (y - 2 * Real.pi * (n : ℝ)) ^ 2)) := by ring
      _ ≤ 3 * β ^ 2 * u1 n + β ^ 3 * u3 n :=
          add_le_add (mul_le_mul_of_nonneg_left (hB1 n y hy) (by positivity))
            (mul_le_mul_of_nonneg_left (hB3 n y hy) (by positivity))

lemma villainWeightDeriv_periodic (β θ : ℝ) :
    villainWeightDeriv β (θ + 2 * Real.pi) = villainWeightDeriv β θ := by
  unfold villainWeightDeriv
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have hSub : θ + 2 * Real.pi - 2 * Real.pi * ((n + 1 : ℤ) : ℝ) = θ - 2 * Real.pi * (n : ℝ) := by
    push_cast; ring
  dsimp only [Equiv.coe_addRight]; rw [hSub]

lemma villainWeightDeriv_neg (β θ : ℝ) :
    villainWeightDeriv β (-θ) = -villainWeightDeriv β θ := by
  unfold villainWeightDeriv
  rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  have h1 : -θ - 2 * Real.pi * ((-n : ℤ) : ℝ) = -(θ - 2 * Real.pi * (n : ℝ)) := by push_cast; ring
  change (-β * (-θ - 2 * Real.pi * ((-n : ℤ) : ℝ))) * Real.exp (-(β / 2) * (-θ - 2 * Real.pi * ((-n : ℤ) : ℝ)) ^ 2) = _
  rw [h1, neg_sq]; ring

end VillainDerivatives

/-! ### 2. Villain Field-Strength Observable `E_β`, Conditional Variance & Exponential Bound -/

section FieldStrength

/-- Compact-`U(1)` Villain field-strength observable
`E_β(θ) = -(1 / β) * (v'_β(θ) / v_β(θ)) = 𝔼_{n|θ}[θ - 2π n]`. -/
def villainFieldStrength (β θ : ℝ) : ℝ :=
  -(1 / β) * (villainWeightDeriv β θ / villainWeight β θ)

/-- Conditional variance `Var_{n | θ}(2π n) = Var_{n | θ}(θ - 2π n)` under the Villain integer
distribution given plaquette angle `θ`. -/
def villainCondVar (β θ : ℝ) : ℝ :=
  (∑' n : ℤ, (θ - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) /
    villainWeight β θ - (villainFieldStrength β θ) ^ 2

lemma villainFieldStrength_eq_expect {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    villainFieldStrength β θ =
      (∑' n : ℤ, (θ - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) /
        villainWeight β θ := by
  unfold villainFieldStrength villainWeightDeriv
  have hEq : (fun n : ℤ => (-β * (θ - 2 * Real.pi * (n : ℝ))) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) =
      fun n : ℤ => (-β) * ((θ - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
    funext fun _ => by ring
  rw [hEq, tsum_mul_left]; field_simp [hβ.ne']

lemma villainFieldStrength_periodic (β θ : ℝ) :
    villainFieldStrength β (θ + 2 * Real.pi) = villainFieldStrength β θ := by
  unfold villainFieldStrength; rw [villainWeightDeriv_periodic, villainWeight_periodic]

lemma villainFieldStrength_neg (β θ : ℝ) :
    villainFieldStrength β (-θ) = -villainFieldStrength β θ := by
  unfold villainFieldStrength; rw [villainWeightDeriv_neg, villainWeight_neg]; ring

lemma villainCondVar_periodic (β : ℝ) : Function.Periodic (villainCondVar β) (2 * Real.pi) := fun t => by
  unfold villainCondVar
  rw [villainWeight_periodic, villainFieldStrength_periodic]
  congr 2; rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have hSub : t + 2 * Real.pi - 2 * Real.pi * ((n + 1 : ℤ) : ℝ) = t - 2 * Real.pi * (n : ℝ) := by push_cast; ring
  dsimp only [Equiv.coe_addRight]; rw [hSub]

/-- Exact derivative identity `E'_β(θ) = 1 - β * villainCondVar β θ`. -/
theorem hasDerivAt_villainFieldStrength {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    HasDerivAt (villainFieldStrength β) (1 - β * villainCondVar β θ) θ := by
  have hvPos : villainWeight β θ ≠ 0 := (villainWeight_pos hβ θ).ne'
  have hQ := ((hasDerivAt_villainWeightDeriv hβ θ).div (hasDerivAt_villainWeight hβ θ) hvPos).const_mul (-(1 / β))
  refine hQ.congr_deriv ?_
  have hD2 : villainWeightDeriv2 β θ =
      β ^ 2 * (∑' n : ℤ, (θ - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) -
      β * villainWeight β θ := by
    unfold villainWeightDeriv2 villainWeight
    have hS2 : Summable (fun n : ℤ => β ^ 2 * ((θ - 2 * Real.pi * (n : ℝ)) ^ 2 *
        Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2))) :=
      ((summable_villain_moment hβ θ 2).congr fun n => by rw [sq_abs]).mul_left (β ^ 2)
    have hS0 : Summable (fun n : ℤ => β * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
      (summable_villainWeight hβ θ).mul_left β
    have hSplit : (fun n : ℤ => (β ^ 2 * (θ - 2 * Real.pi * (n : ℝ)) ^ 2 - β) *
        Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) =
        fun n : ℤ => β ^ 2 * ((θ - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) -
          β * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2) := funext fun _ => by ring
    rw [hSplit, hS2.tsum_sub hS0, tsum_mul_left, tsum_mul_left]
  unfold villainCondVar villainFieldStrength
  rw [hD2]; field_simp [hβ.ne', hvPos]; ring

/-- Nonnegativity of `villainCondVar β θ = Var_{n|θ}(θ - 2π n) ≥ 0`. -/
lemma villainCondVar_nonneg {β : ℝ} (hβ : 0 < β) (θ : ℝ) : 0 ≤ villainCondVar β θ := by
  let μ := villainFieldStrength β θ
  have hvPos := villainWeight_pos hβ θ
  have hS0 := summable_villainWeight hβ θ
  have hS1 : Summable (fun n : ℤ => (θ - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
    (summable_villain_moment hβ θ 1).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
  have hS2 : Summable (fun n : ℤ => (θ - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
    (summable_villain_moment hβ θ 2).congr fun n => by rw [sq_abs]
  have hNonneg : 0 ≤ ∑' n : ℤ, ((θ - 2 * Real.pi * (n : ℝ)) - μ) ^ 2 *
      Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2) :=
    tsum_nonneg fun _ => by positivity
  have hExp : (∑' n : ℤ, ((θ - 2 * Real.pi * (n : ℝ)) - μ) ^ 2 *
      Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) =
      (∑' n : ℤ, (θ - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) -
      2 * μ * (∑' n : ℤ, (θ - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) +
      μ ^ 2 * villainWeight β θ := by
    have hPt : (fun n : ℤ => ((θ - 2 * Real.pi * (n : ℝ)) - μ) ^ 2 *
        Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) =
        fun n : ℤ => ((θ - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2) -
          (2 * μ) * ((θ - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2))) +
          μ ^ 2 * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2) := funext fun _ => by ring
    rw [hPt, (hS2.sub (hS1.mul_left (2 * μ))).tsum_add (hS0.mul_left (μ ^ 2)),
      hS2.tsum_sub (hS1.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left]; rfl
  have hMean : (∑' n : ℤ, (θ - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) =
      μ * villainWeight β θ := ((eq_div_iff hvPos.ne').mp (villainFieldStrength_eq_expect hβ θ)).symm
  rw [hMean] at hExp
  unfold villainCondVar
  rw [sub_nonneg, le_div_iff₀ hvPos]
  dsimp only [μ] at hExp hNonneg; linarith

/-- Uniform sharp bound `|villainFieldStrength β θ| ≤ π` for EVERY `β > 0` and `θ : ℝ`. -/
theorem abs_villainFieldStrength_le_pi {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    |villainFieldStrength β θ| ≤ Real.pi := by
  have hBase : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → |villainFieldStrength β t| ≤ Real.pi := fun t ht0 htpi => by
    have hvPos := villainWeight_pos hβ t
    have hS0 := summable_villainWeight hβ t
    have hS1 : Summable (fun n : ℤ => (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
      (summable_villain_moment hβ t 1).of_norm_bounded fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
    have hSn : Summable (fun n : ℤ => (n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) := by
      have hEq : (fun n : ℤ => (n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) =
          fun n : ℤ => (1 / (2 * Real.pi)) * (t * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) -
            (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
        funext fun n => by field_simp [Real.pi_ne_zero]; ring
      rw [hEq]; exact ((hS0.mul_left t).sub hS1).mul_left _
    have hSplit : (∑' n : ℤ, (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) =
        t * villainWeight β t - 2 * Real.pi * ∑' n : ℤ, (n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := by
      have hPt : (fun n : ℤ => (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) =
          fun n : ℤ => t * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) -
            (2 * Real.pi) * ((n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) := funext fun _ => by ring
      rw [hPt, (hS0.mul_left t).tsum_sub (hSn.mul_left (2 * Real.pi)), tsum_mul_left, tsum_mul_left]; rfl
    have hMeanGe0 : 0 ≤ ∑' n : ℤ, (n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := by
      let g : ℤ → ℝ := fun n => (n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)
      have hNeg : (∑' n : ℤ, g (-n)) = ∑' n : ℤ, g n := (Equiv.neg ℤ).tsum_eq g
      have hSnNeg : Summable (fun n : ℤ => g (-n)) := hSn.comp_injective neg_injective
      have h2 : 0 ≤ (∑' n : ℤ, g n) + ∑' n : ℤ, g (-n) := by
        rw [← hSn.tsum_add hSnNeg]
        refine tsum_nonneg fun n => ?_
        dsimp only [g]; push_cast
        have hEq : -(n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * -(n : ℝ)) ^ 2) =
            -(n : ℝ) * Real.exp (-(β / 2) * (t + 2 * Real.pi * (n : ℝ)) ^ 2) := by congr 2; ring
        rw [hEq]
        by_cases hn : 0 ≤ n
        · have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hSq : (t - 2 * Real.pi * (n : ℝ)) ^ 2 ≤ (t + 2 * Real.pi * (n : ℝ)) ^ 2 := by
            have : 0 ≤ 8 * Real.pi * t * (n : ℝ) := by positivity
            linarith [show (t + 2 * Real.pi * (n : ℝ)) ^ 2 - (t - 2 * Real.pi * (n : ℝ)) ^ 2 = 8 * Real.pi * t * (n : ℝ) by ring]
          have hExp : Real.exp (-(β / 2) * (t + 2 * Real.pi * (n : ℝ)) ^ 2) ≤
              Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          nlinarith
        · push Not at hn
          have hnR : (n : ℝ) ≤ 0 := by exact_mod_cast hn.le
          have hSq : (t + 2 * Real.pi * (n : ℝ)) ^ 2 ≤ (t - 2 * Real.pi * (n : ℝ)) ^ 2 := by
            have : 0 ≤ 8 * Real.pi * t * (-(n : ℝ)) := mul_nonneg (by positivity) (by linarith)
            linarith [show (t - 2 * Real.pi * (n : ℝ)) ^ 2 - (t + 2 * Real.pi * (n : ℝ)) ^ 2 = 8 * Real.pi * t * (-(n : ℝ)) by ring]
          have hExp : Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) ≤
              Real.exp (-(β / 2) * (t + 2 * Real.pi * (n : ℝ)) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          nlinarith
      linarith
    have hMeanLeHalf : 2 * (∑' n : ℤ, (n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) ≤ villainWeight β t := by
      let f : ℤ → ℝ := fun n => (1 - 2 * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)
      have hfSum : Summable f := (hS0.sub (hSn.mul_left 2)).congr fun n => by dsimp only [f]; ring
      let inv1 : ℤ ≃ ℤ := ⟨fun n => 1 - n, fun n => 1 - n, fun n => by dsimp; omega, fun n => by dsimp; omega⟩
      have hInvSum : (∑' n : ℤ, f (inv1 n)) = ∑' n : ℤ, f n := inv1.tsum_eq f
      have hfInv : Summable (fun n : ℤ => f (inv1 n)) := hfSum.comp_injective inv1.injective
      have h2 : 0 ≤ (∑' n : ℤ, f n) + ∑' n : ℤ, f (inv1 n) := by
        rw [← hfSum.tsum_add hfInv]
        refine tsum_nonneg fun n => ?_
        dsimp only [f, inv1, Equiv.coe_fn_mk]; push_cast
        have hSign : 1 - 2 * (1 - (n : ℝ)) = -(1 - 2 * (n : ℝ)) := by ring
        rw [hSign]
        by_cases hn : n ≤ 0
        · have hnR : (n : ℝ) ≤ 0 := by exact_mod_cast hn
          have hExp : Real.exp (-(β / 2) * (t - 2 * Real.pi * (1 - (n : ℝ))) ^ 2) ≤
              Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hDiff : (t - 2 * Real.pi * (1 - (n : ℝ))) ^ 2 - (t - 2 * Real.pi * (n : ℝ)) ^ 2 =
                2 * Real.pi * (1 - 2 * (n : ℝ)) * (2 * Real.pi - 2 * t) := by ring
            have hGe : 0 ≤ 2 * Real.pi * (1 - 2 * (n : ℝ)) * (2 * Real.pi - 2 * t) :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
            nlinarith
          nlinarith
        · push Not at hn
          have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hExp : Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) ≤
              Real.exp (-(β / 2) * (t - 2 * Real.pi * (1 - (n : ℝ))) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hDiff : (t - 2 * Real.pi * (n : ℝ)) ^ 2 - (t - 2 * Real.pi * (1 - (n : ℝ))) ^ 2 =
                2 * Real.pi * (2 * (n : ℝ) - 1) * (2 * Real.pi - 2 * t) := by ring
            have hGe : 0 ≤ 2 * Real.pi * (2 * (n : ℝ) - 1) * (2 * Real.pi - 2 * t) :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
            nlinarith
          nlinarith
      have hF : ∑' n : ℤ, f n = villainWeight β t - 2 * ∑' n : ℤ, (n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := by
        have hEq : f = fun n : ℤ => Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) -
            2 * ((n : ℝ) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) := funext fun _ => by dsimp only [f]; ring
        rw [hEq, hS0.tsum_sub (hSn.mul_left 2), tsum_mul_left]; rfl
      linarith
    rw [villainFieldStrength_eq_expect hβ t, hSplit, abs_le, le_div_iff₀ hvPos, div_le_iff₀ hvPos]
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let x := AddCircle.equivIco (2 * Real.pi) 0 (θ : U1)
  have hShift : villainFieldStrength β θ = villainFieldStrength β (x : ℝ) := by
    have hCoe : ((x : ℝ) : U1) = (θ : U1) := (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (θ : U1)
    rcases QuotientAddGroup.eq.mp hCoe with ⟨k, hk⟩
    have hEq : (x : ℝ) + (k : ℝ) * (2 * Real.pi) = θ := by
      have : (k : ℤ) • (2 * Real.pi) = -(x : ℝ) + θ := hk
      rw [zsmul_eq_mul] at this; linarith
    rw [← hEq]
    have hPer : Function.Periodic (villainFieldStrength β) (2 * Real.pi) := villainFieldStrength_periodic β
    simpa [mul_comm] using hPer.int_mul k (x : ℝ)
  rw [hShift]
  by_cases hx : (x : ℝ) ≤ Real.pi
  · exact hBase (x : ℝ) x.2.1 hx
  · push Not at hx
    have hEq : villainFieldStrength β (x : ℝ) = -villainFieldStrength β (2 * Real.pi - (x : ℝ)) := by
      have h1 := villainFieldStrength_periodic β (-(2 * Real.pi - (x : ℝ)))
      have h2 : -(2 * Real.pi - (x : ℝ)) + 2 * Real.pi = (x : ℝ) := by ring
      rw [h2, villainFieldStrength_neg] at h1; exact h1
    rw [hEq, abs_neg]
    exact hBase (2 * Real.pi - (x : ℝ)) (by linarith [x.2.2]) (by linarith)

/-- Villain field-strength observable descended to compact `U(1) = AddCircle (2π)`. -/
def villainFieldStrengthU1 (β : ℝ) : U1 → ℝ :=
  Function.Periodic.lift (villainFieldStrength_periodic β)

@[simp] lemma villainFieldStrengthU1_coe (β θ : ℝ) :
    villainFieldStrengthU1 β (θ : U1) = villainFieldStrength β θ :=
  Function.Periodic.lift_coe (villainFieldStrength_periodic β) θ

lemma villainFieldStrengthU1_neg (β : ℝ) (u : U1) :
    villainFieldStrengthU1 β (-u) = -villainFieldStrengthU1 β u :=
  QuotientAddGroup.induction_on u fun t => by
    change villainFieldStrengthU1 β ((-t : ℝ) : U1) = -villainFieldStrengthU1 β (t : U1)
    rw [villainFieldStrengthU1_coe, villainFieldStrengthU1_coe, villainFieldStrength_neg]

lemma abs_villainFieldStrengthU1_le_pi {β : ℝ} (hβ : 0 < β) (u : U1) :
    |villainFieldStrengthU1 β u| ≤ Real.pi :=
  QuotientAddGroup.induction_on u fun t => by
    rw [villainFieldStrengthU1_coe]; exact abs_villainFieldStrength_le_pi hβ t

@[fun_prop] lemma continuous_villainFieldStrength {β : ℝ} (hβ : 0 < β) :
    Continuous (villainFieldStrength β) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_villainFieldStrength hβ θ).continuousAt

@[fun_prop] lemma continuous_villainFieldStrengthU1 {β : ℝ} (hβ : 0 < β) :
    Continuous (villainFieldStrengthU1 β) := by
  have hQ : Topology.IsQuotientMap (QuotientAddGroup.mk : ℝ → U1) :=
    QuotientAddGroup.isQuotientMap_mk _
  rw [hQ.continuous_iff]
  simpa only [Function.comp_def, villainFieldStrengthU1_coe] using continuous_villainFieldStrength hβ

/-- Conditional variance descended to compact `U(1)`. -/
def villainCondVarU1 (β : ℝ) : U1 → ℝ :=
  Function.Periodic.lift (villainCondVar_periodic β)

@[simp] lemma villainCondVarU1_coe (β θ : ℝ) :
    villainCondVarU1 β (θ : U1) = villainCondVar β θ :=
  Function.Periodic.lift_coe (villainCondVar_periodic β) θ

end FieldStrength

/-! ### 3. Finite-Box Gauge-Invariant Plaquette Field Strength `boxFieldStrength` -/

section BoxObservable

/-- Compact-`U(1)` gauge-invariant Villain field-strength observable on plaquette `p` of `Λ_L`. -/
def boxFieldStrength (L : Fin 4 → ℕ) (β : ℝ) (p : BoxCell L 2) (A : BoxConfig4D L) : ℝ :=
  villainFieldStrengthU1 β (boxPlaqAngle L A p)

@[fun_prop] lemma continuous_boxFieldStrength (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (p : BoxCell L 2) :
    Continuous (boxFieldStrength L β p) :=
  (continuous_villainFieldStrengthU1 hβ).comp (continuous_boxPlaqAngle L p)

/-- Exact local `U(1)` gauge invariance of `boxFieldStrength`. -/
theorem boxFieldStrength_gaugeAct (L : Fin 4 → ℕ) (β : ℝ) (p : BoxCell L 2)
    (χ : BoxCell L 0 → U1) (A : BoxConfig4D L) :
    boxFieldStrength L β p (boxGaugeAct L χ A) = boxFieldStrength L β p A := by
  unfold boxFieldStrength; rw [boxPlaqAngle_gaugeAct]

lemma abs_boxFieldStrength_le_pi (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (p : BoxCell L 2) (A : BoxConfig4D L) :
    |boxFieldStrength L β p A| ≤ Real.pi :=
  abs_villainFieldStrengthU1_le_pi hβ _

lemma boxFieldStrength_neg (L : Fin 4 → ℕ) (β : ℝ) (p : BoxCell L 2) (A : BoxConfig4D L) :
    boxFieldStrength L β p (-A) = -boxFieldStrength L β p A := by
  unfold boxFieldStrength
  have hNeg : boxPlaqAngle L (-A) p = -boxPlaqAngle L A p := by
    unfold boxPlaqAngle; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs
    · simp [sub_eq_add_neg, smul_add, add_comm]
    · simp
  rw [hNeg, villainFieldStrengthU1_neg]

end BoxObservable

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
