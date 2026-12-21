/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2MigdalWitten
import EverythingIsALie.Topology.DiracEta.GaussianPoissonSummation
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Continuum Heat Equation and Non-Abelian Instanton Poisson Summation on `SU(2)`

Establishes that the 2D `SU(2)` Yang–Mills heat kernel `heatKernel t U` satisfies the exact
continuum Laplace–Beltrami heat equation on `SU(2) ≅ S³` and the exact non-Abelian winding-number
instanton Poisson summation formula:

1. **Radial Laplace–Beltrami operator and eigenfunctions on `SU(2) ≅ S³`:**
   defines `su2RadialLaplacian`, proves its equivalence with `(1 / 4) (f''(θ) + 2 cot(θ) f'(θ))`
   on `C²` radial class functions, and proves that every irreducible character `χ_n(su2Torus θ)`
   is an exact eigenfunction with eigenvalue `-su2Casimir n = -n(n + 2) / 4`.
2. **Exact continuum heat equation PDE (`heatKernel_solves_heat_equation`):**
   justifies term-by-term time and spatial differentiation of the character series and proves
   `∂_t K_t(su2Torus θ) = su2RadialLaplacian (K_t ∘ su2Torus) θ` for all `t > 0` and `θ ∈ (0, π)`.
3. **Exact non-Abelian `SU(2)` instanton Poisson summation (`heatKernel_poisson_summation`):**
   differentiates the 1D Gaussian Poisson summation identity to obtain the exact instanton
   winding-number expansion of `K_t(su2Torus θ)` for all `t > 0` and `θ ∈ (0, π)`.
-/

namespace EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.Topology.VanDerBlij EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion MeasureTheory Filter _root_.Topology
noncomputable section

/-! ### 1. Exact Radial Laplace–Beltrami Operator and Character Eigenfunctions on `SU(2) ≅ S³` -/

/-- Radial Laplace–Beltrami operator on class functions `f : ℝ → ℝ` on `SU(2) ≅ S³` (normalized
to match the quadratic Casimir `C₂(n/2) = n(n + 2) / 4`):
`(Δ_{SU(2)} f)(θ) = (1 / (4 sin θ)) (d²/dθ²)(sin θ · f(θ)) + (1 / 4) f(θ)`. -/
def su2RadialLaplacian (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / (4 * Real.sin θ)) * deriv (deriv (fun x => Real.sin x * f x)) θ + (1 / 4) * f θ

/-- Expanded second-order differential form of `su2RadialLaplacian` for twice-differentiable
functions at `θ` with `sin θ ≠ 0`:
`(Δ_{SU(2)} f)(θ) = (1 / 4) (f''(θ) + 2 (cos θ / sin θ) f'(θ))`. -/
theorem su2RadialLaplacian_eq_expanded {f : ℝ → ℝ} {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hf1 : ∀ᶠ x in nhds θ, DifferentiableAt ℝ f x) (hf2 : DifferentiableAt ℝ (deriv f) θ) :
    su2RadialLaplacian f θ =
      (1 / 4) * (deriv (deriv f) θ + 2 * (Real.cos θ / Real.sin θ) * deriv f θ) := by
  have h1 : deriv (fun x => Real.sin x * f x) =ᶠ[nhds θ]
      fun x => Real.cos x * f x + Real.sin x * deriv f x := by
    filter_upwards [hf1] with x hx
    exact ((Real.hasDerivAt_sin x).mul hx.hasDerivAt).deriv
  have hd_cos_f : HasDerivAt (fun x => Real.cos x * f x)
      (-Real.sin θ * f θ + Real.cos θ * deriv f θ) θ :=
    (Real.hasDerivAt_cos θ).mul (hf1.self_of_nhds).hasDerivAt
  have hd_sin_f' : HasDerivAt (fun x => Real.sin x * deriv f x)
      (Real.cos θ * deriv f θ + Real.sin θ * deriv (deriv f) θ) θ :=
    (Real.hasDerivAt_sin θ).mul hf2.hasDerivAt
  have hd_sum : HasDerivAt (fun x => Real.cos x * f x + Real.sin x * deriv f x)
      ((-Real.sin θ * f θ + Real.cos θ * deriv f θ) +
        (Real.cos θ * deriv f θ + Real.sin θ * deriv (deriv f) θ)) θ :=
    hd_cos_f.fun_add hd_sin_f'
  have h2 : deriv (deriv (fun x => Real.sin x * f x)) θ =
      -Real.sin θ * f θ + 2 * Real.cos θ * deriv f θ + Real.sin θ * deriv (deriv f) θ := by
    rw [h1.deriv_eq, hd_sum.deriv]; ring
  rw [su2RadialLaplacian, h2]
  field_simp [hsin]; ring

/-- Expanded form of `su2RadialLaplacian` for any `C²` function at `θ ∈ (0, π)`. -/
theorem su2RadialLaplacian_eq_expanded_of_contDiffAt {f : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hf : ContDiffAt ℝ 2 f θ) :
    su2RadialLaplacian f θ =
      (1 / 4) * (deriv (deriv f) θ + 2 * (Real.cos θ / Real.sin θ) * deriv f θ) := by
  have hf1 : ∀ᶠ x in nhds θ, DifferentiableAt ℝ f x :=
    (hf.eventually (by decide)).mono fun _ hx => hx.differentiableAt (by decide)
  have hf2 : DifferentiableAt ℝ (deriv f) θ :=
    (hf.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  exact su2RadialLaplacian_eq_expanded (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne' hf1 hf2

/-- Weyl character quotient formula on the open alcove `θ ∈ (0, π)`:
`χ_n(su2Torus θ) = sin((n + 1) θ) / sin θ`. -/
theorem su2CharOnGroup_su2Torus_eq_sin_div_sin (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    su2CharOnGroup n (su2Torus θ) = Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ := by
  rw [su2CharOnGroup_torus, eq_div_iff (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne', mul_comm,
    su2_weyl_character_formula_real]
  push_cast; rfl

/-- Exact radial Laplace–Beltrami eigenfunction equation for every `SU(2)` irreducible character:
`su2RadialLaplacian (χ_n ∘ su2Torus) θ = -su2Casimir n * χ_n(su2Torus θ)` for `θ ∈ (0, π)`. -/
theorem su2RadialLaplacian_su2CharOnGroup (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    su2RadialLaplacian (fun x => su2CharOnGroup n (su2Torus x)) θ =
      -su2Casimir n * su2CharOnGroup n (su2Torus θ) := by
  have hfun : (fun x : ℝ => Real.sin x * su2CharOnGroup n (su2Torus x)) =
      fun x : ℝ => Real.sin (((n : ℝ) + 1) * x) := funext fun x => by
    rw [su2CharOnGroup_torus, su2_weyl_character_formula_real]; push_cast; rfl
  have hd1 : deriv (fun x : ℝ => Real.sin (((n : ℝ) + 1) * x)) =
      fun x : ℝ => ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * x) := funext fun x => by
    have hlin : HasDerivAt (fun y : ℝ => ((n : ℝ) + 1) * y) ((n : ℝ) + 1) x := by
      simpa using (hasDerivAt_id x).const_mul ((n : ℝ) + 1)
    rw [(hlin.sin).deriv, mul_comm]
  have hd2 : deriv (fun x : ℝ => ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * x)) θ =
      -((n : ℝ) + 1) ^ 2 * Real.sin (((n : ℝ) + 1) * θ) := by
    have hlin : HasDerivAt (fun y : ℝ => ((n : ℝ) + 1) * y) ((n : ℝ) + 1) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((n : ℝ) + 1)
    rw [(hlin.cos.const_mul ((n : ℝ) + 1)).deriv]; ring
  rw [su2RadialLaplacian, hfun, hd1, hd2, su2CharOnGroup_su2Torus_eq_sin_div_sin n hθ0 hθπ,
    su2Casimir]
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  set s := Real.sin (((n : ℝ) + 1) * θ)
  field_simp [hsin]; ring

/-! ### 2. Exact Continuum Heat Equation PDE -/

/-- General super-polynomial decay bound: `∑_n (n + 1)^k exp(-t C₂(n/2))` converges for every
`k : ℕ` and `t > 0`. -/
lemma summable_pow_mul_exp_neg_casimir (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-t * su2Casimir n)) := by
  rw [← summable_nat_add_iff 1]
  let C : ℝ := ((k + 1).factorial : ℝ) * (8 / t) ^ (k + 1)
  have hdom : Summable (fun n : ℕ => C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hdom
  set m : ℕ := n + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  set x : ℝ := t * su2Casimir m
  have hx : 0 < x := by simp only [x, su2Casimir]; positivity
  have hfac_le : x ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans
      (Real.sum_le_exp_of_nonneg hx.le (k + 2))
  have hexp_le : Real.exp (-x) ≤ ((k + 1).factorial : ℝ) / x ^ (k + 1) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx _), one_mul]
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))).mp hfac_le
    linarith
  have hcas_lb : (t / 8) * ((m : ℝ) + 1) ^ 2 ≤ x := by
    simp only [x, su2Casimir]
    have hmul : ((m : ℝ) + 1) ^ 2 ≤ 2 * ((m : ℝ) * ((m : ℝ) + 2)) := by nlinarith
    nlinarith
  have hpow_lb : ((t / 8) * ((m : ℝ) + 1) ^ 2) ^ (k + 1) ≤ x ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) hcas_lb (k + 1)
  have hstep1 : ((m : ℝ) + 1) ^ k * Real.exp (-t * su2Casimir m) ≤
      ((m : ℝ) + 1) ^ k * (((k + 1).factorial : ℝ) / ((t / 8) * ((m : ℝ) + 1) ^ 2) ^ (k + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hexp_le' : Real.exp (-t * su2Casimir m) ≤ ((k + 1).factorial : ℝ) / x ^ (k + 1) := by
      simpa [x, neg_mul] using hexp_le
    exact hexp_le'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_lb)
  have hstep2 : ((m : ℝ) + 1) ^ k * (((k + 1).factorial : ℝ) / ((t / 8) * ((m : ℝ) + 1) ^ 2) ^ (k + 1)) =
      C * (1 / ((m : ℝ) + 1) ^ (k + 2)) := by
    simp only [C, mul_pow, div_pow, ← pow_mul]
    have hexp_eq : 2 * (k + 1) = k + (k + 2) := by omega
    rw [hexp_eq]
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp [hm_ne, ht_ne]
    rw [← pow_add]
  have hstep3 : C * (1 / ((m : ℝ) + 1) ^ (k + 2)) ≤ C * (1 / (m : ℝ) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      _ ≤ ((m : ℝ) + 1) ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  exact (hstep1.trans_eq hstep2).trans hstep3

/-- Exact term-by-term time derivative of the 2D `SU(2)` heat kernel at every `t > 0` and `U ∈ SU(2)`. -/
theorem hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (U : CompactSU 2) :
    HasDerivAt (fun s : ℝ => heatKernel s U)
      (∑' n : ℕ, -su2Casimir n * ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n U)
      t := by
  let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht
  let g : ℕ → ℝ → ℝ := fun n s => ((n : ℝ) + 1) * Real.exp (-s * su2Casimir n) * su2CharOnGroup n U
  let g' : ℕ → ℝ → ℝ := fun n s => -su2Casimir n * ((n : ℝ) + 1) * Real.exp (-s * su2Casimir n) * su2CharOnGroup n U
  have hts : HasDerivAt (fun s : ℝ => ∑' n : ℕ, g n s) (∑' n : ℕ, g' n t) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ => ((n : ℝ) + 1) ^ 4 * Real.exp (-a * su2Casimir n))
      (g := g) (g' := g')
      (summable_pow_mul_exp_neg_casimir 4 ha) isOpen_Ioi isPreconnected_Ioi ?_ ?_
      (Set.mem_Ioi.mpr (half_lt_self ht)) (hasSum_heatKernel ht U).summable
      (Set.mem_Ioi.mpr (half_lt_self ht))
    · intro n s _
      have hlin : HasDerivAt (fun r : ℝ => -r * su2Casimir n) (-su2Casimir n) s := by
        simpa using (hasDerivAt_id s).neg.mul_const (su2Casimir n)
      have h := (hlin.exp.const_mul ((n : ℝ) + 1)).mul_const (su2CharOnGroup n U)
      have hval : ((n : ℝ) + 1) * (Real.exp (-s * su2Casimir n) * -su2Casimir n) * su2CharOnGroup n U = g' n s := by
        dsimp only [g']; ring
      exact hval ▸ h
    · intro n s hs
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (su2Casimir_nonneg n), abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        abs_of_pos (Real.exp_pos _)]
      have hcas : su2Casimir n ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [su2Casimir]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hexp : Real.exp (-s * su2Casimir n) ≤ Real.exp (-a * su2Casimir n) :=
        Real.exp_le_exp.mpr (by nlinarith [show a < s from hs, su2Casimir_nonneg n])
      have hch : |su2CharOnGroup n U| ≤ (n : ℝ) + 1 := abs_su2CharOnGroup_le n U
      calc su2Casimir n * ((n : ℝ) + 1) * Real.exp (-s * su2Casimir n) * |su2CharOnGroup n U|
          ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) * Real.exp (-a * su2Casimir n) * ((n : ℝ) + 1) := by
            gcongr
        _ = ((n : ℝ) + 1) ^ 4 * Real.exp (-a * su2Casimir n) := by ring
  exact hts

/-- Exact identity `sin θ · K_t(su2Torus θ) = ∑_n (n + 1) exp(-t C₂(n/2)) sin((n + 1) θ)`. -/
lemma sin_mul_heatKernel_eq_tsum (t θ : ℝ) :
    Real.sin θ * heatKernel t (su2Torus θ) =
      ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ) := by
  rw [heatKernel, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hw : Real.sin θ * su2CharOnGroup n (su2Torus θ) = Real.sin (((n : ℝ) + 1) * θ) := by
    rw [su2CharOnGroup_torus, su2_weyl_character_formula_real]; push_cast; rfl
  calc Real.sin θ * (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ))
      = ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * (Real.sin θ * su2CharOnGroup n (su2Torus θ)) := by ring
    _ = ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ) := by rw [hw]

/-- Exact first spatial derivative of `x ↦ sin x · K_t(su2Torus x)` for all `t > 0` and `θ : ℝ`. -/
theorem hasDerivAt_sin_mul_heatKernel {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin x * heatKernel t (su2Torus x))
      (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n) * Real.cos (((n : ℝ) + 1) * θ))
      θ := by
  simp_rw [sin_mul_heatKernel_eq_tsum t]
  let g : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * x)
  let g' : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n) * Real.cos (((n : ℝ) + 1) * x)
  refine hasDerivAt_tsum (u := fun n : ℕ => ((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n))
    (g := g) (g' := g') (summable_pow_mul_exp_neg_casimir 2 ht) ?_ ?_ (y₀ := (0 : ℝ))
    (by simp [g]) θ
  · intro n y
    have hlin : HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x) ((n : ℝ) + 1) y := by
      simpa using (hasDerivAt_id y).const_mul ((n : ℝ) + 1)
    have h := hlin.sin.const_mul (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n))
    have hval : ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) *
        (Real.cos (((n : ℝ) + 1) * y) * ((n : ℝ) + 1)) = g' n y := by dsimp only [g']; ring
    exact hval ▸ h
  · intro n y
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Exact second spatial derivative of `x ↦ sin x · K_t(su2Torus x)` for all `t > 0` and `θ : ℝ`. -/
theorem hasDerivAt_deriv_sin_mul_heatKernel {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => Real.sin x * heatKernel t (su2Torus x)))
      (∑' n : ℕ, -((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ))
      θ := by
  have hd1 : deriv (fun x : ℝ => Real.sin x * heatKernel t (su2Torus x)) =
      fun x : ℝ => ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n) *
        Real.cos (((n : ℝ) + 1) * x) :=
    funext fun x => (hasDerivAt_sin_mul_heatKernel ht x).deriv
  rw [hd1]
  let g : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n) * Real.cos (((n : ℝ) + 1) * x)
  let g' : ℕ → ℝ → ℝ := fun n x => -((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * x)
  refine hasDerivAt_tsum (u := fun n : ℕ => ((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n))
    (g := g) (g' := g') (summable_pow_mul_exp_neg_casimir 3 ht) ?_ ?_ (y₀ := (0 : ℝ))
    (by simpa [g] using summable_pow_mul_exp_neg_casimir 2 ht) θ
  · intro n y
    have hlin : HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x) ((n : ℝ) + 1) y := by
      simpa using (hasDerivAt_id y).const_mul ((n : ℝ) + 1)
    have h := hlin.cos.const_mul (((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n))
    have hval : ((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n) *
        (-Real.sin (((n : ℝ) + 1) * y) * ((n : ℝ) + 1)) = g' n y := by dsimp only [g']; ring
    exact hval ▸ h
  · intro n y
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 3), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- **Exact Continuum Heat Equation on `SU(2) ≅ S³`:**
for every `t > 0` and `θ ∈ (0, π)`,
`∂_t K_t(su2Torus θ) = su2RadialLaplacian (K_t ∘ su2Torus) θ`. -/
theorem heatKernel_solves_heat_equation {t θ : ℝ} (ht : 0 < t) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    deriv (fun s : ℝ => heatKernel s (su2Torus θ)) t =
      su2RadialLaplacian (fun x => heatKernel t (su2Torus x)) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hdt : deriv (fun s : ℝ => heatKernel s (su2Torus θ)) t =
      ∑' n : ℕ, -su2Casimir n * ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ) :=
    (hasDerivAt_heatKernel_time ht (su2Torus θ)).deriv
  have hd2 : deriv (deriv (fun x : ℝ => Real.sin x * heatKernel t (su2Torus x))) θ =
      ∑' n : ℕ, -((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ) :=
    (hasDerivAt_deriv_sin_mul_heatKernel ht θ).deriv
  have hs1_base : Summable (fun n : ℕ =>
      -((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ)) :=
    Summable.of_norm_bounded (summable_pow_mul_exp_neg_casimir 3 ht) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 3), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hs1 : Summable (fun n : ℕ => (1 / (4 * Real.sin θ)) *
      (-((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ))) :=
    hs1_base.mul_left (1 / (4 * Real.sin θ))
  have hs2 : Summable (fun n : ℕ => (1 / 4 : ℝ) *
      (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ))) :=
    (hasSum_heatKernel ht (su2Torus θ)).summable.mul_left (1 / 4 : ℝ)
  have hterm : ∀ n : ℕ,
      -su2Casimir n * ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ) =
        (1 / (4 * Real.sin θ)) *
          (-((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ)) +
        (1 / 4 : ℝ) *
          (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ)) := fun n => by
    have hw : Real.sin (((n : ℝ) + 1) * θ) = Real.sin θ * su2CharOnGroup n (su2Torus θ) := by
      rw [su2CharOnGroup_torus, su2_weyl_character_formula_real]; push_cast; rfl
    rw [hw]
    generalize Real.exp (-t * su2Casimir n) = e
    generalize su2CharOnGroup n (su2Torus θ) = χ
    rw [su2Casimir]; field_simp [hsin]; ring
  calc deriv (fun s : ℝ => heatKernel s (su2Torus θ)) t
      = ∑' n : ℕ, -su2Casimir n * ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ) := hdt
    _ = ∑' n : ℕ, ((1 / (4 * Real.sin θ)) *
          (-((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ)) +
        (1 / 4 : ℝ) *
          (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ))) := tsum_congr hterm
    _ = (∑' n : ℕ, (1 / (4 * Real.sin θ)) *
          (-((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ))) +
        (∑' n : ℕ, (1 / 4 : ℝ) *
          (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ))) :=
      (hs1.hasSum.add hs2.hasSum).tsum_eq
    _ = (1 / (4 * Real.sin θ)) *
          (∑' n : ℕ, -((n : ℝ) + 1) ^ 3 * Real.exp (-t * su2Casimir n) * Real.sin (((n : ℝ) + 1) * θ)) +
        (1 / 4 : ℝ) *
          (∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n (su2Torus θ)) := by
      rw [tsum_mul_left, tsum_mul_left]
    _ = su2RadialLaplacian (fun x => heatKernel t (su2Torus x)) θ := by
      rw [su2RadialLaplacian, hd2, heatKernel]

/-! ### 3. Exact Non-Abelian `SU(2)` Instanton Poisson Summation Formula -/

/-- Uniform Gaussian envelope: `|u| exp(-a u²) ≤ max 1 (1 / a)` for every `a > 0` and `u : ℝ`. -/
private lemma abs_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    |u| * Real.exp (-a * u ^ 2) ≤ max 1 (1 / a) := by
  have h1 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have h2 : 1 + u ^ 2 ≤ max 1 (1 / a) * (1 + a * u ^ 2) := by
    have hM1 : 1 ≤ max 1 (1 / a) := le_max_left _ _
    have hM2 : 1 / a ≤ max 1 (1 / a) := le_max_right _ _
    have hu : u ^ 2 ≤ max 1 (1 / a) * (a * u ^ 2) := by
      have heq : u ^ 2 = (1 / a) * (a * u ^ 2) := by field_simp [ha.ne']
      conv_lhs => rw [heq]
      exact mul_le_mul_of_nonneg_right hM2 (by positivity)
    linarith
  have h3 : 1 + a * u ^ 2 ≤ Real.exp (a * u ^ 2) := by linarith [Real.add_one_le_exp (a * u ^ 2)]
  have h4 : |u| ≤ max 1 (1 / a) * Real.exp (a * u ^ 2) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (le_trans zero_le_one (le_max_left _ _))))
  calc |u| * Real.exp (-a * u ^ 2)
      ≤ max 1 (1 / a) * Real.exp (a * u ^ 2) * Real.exp (-a * u ^ 2) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = max 1 (1 / a) := by rw [mul_assoc, ← Real.exp_add]; simp

private lemma summable_int_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => |(m : ℝ)| * Real.exp (-c * (m : ℝ) ^ 2)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((summable_exp_neg_mul_int_sq hc2).mul_left (max 1 (1 / (c / 2))))
  have hexp_split : Real.exp (-c * (m : ℝ) ^ 2) =
      Real.exp (-(c / 2) * (m : ℝ) ^ 2) * Real.exp (-(c / 2) * (m : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_mul_exp_neg_mul_sq_le hc2 (m : ℝ)) (Real.exp_pos _).le

/-- Real 1D theta Poisson summation identity:
`∑_{m : ℤ} exp(-t m² / 4) cos(m θ) = √(4π / t) ∑_{k : ℤ} exp(-(θ + 2π k)² / t)`. -/
private lemma real_theta_poisson {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    (∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2 / 4) * Real.cos ((m : ℝ) * θ)) =
      Real.sqrt (4 * Real.pi / t) *
        ∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by
  have ha_pos : 0 < t / (4 * Real.pi) := by positivity
  have ha : 0 < ((t / (4 * Real.pi) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact ha_pos
  have hq := Complex.tsum_exp_neg_quadratic ha (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsqrt : (1 : ℂ) / ((t / (4 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * Real.pi / t) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ha_pos.le, ← Real.sqrt_eq_rpow, ← Complex.ofReal_one,
      ← Complex.ofReal_div]
    congr 1
    rw [Real.sqrt_div ht.le, Real.sqrt_div (by positivity), one_div_div]
  have hLHS_s : Summable (fun m : ℤ => Complex.exp (-Real.pi * ((t / (4 * Real.pi) : ℝ) : ℂ) * (m : ℂ) ^ 2 +
      2 * Real.pi * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) * (m : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq (by positivity : 0 < t / 4)) fun m => ?_
    rw [Complex.norm_exp]
    have heq : -Real.pi * ((t / (4 * Real.pi) : ℝ) : ℂ) * (m : ℂ) ^ 2 +
        2 * Real.pi * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) * (m : ℂ) =
        ((-(t / 4) * (m : ℝ) ^ 2 : ℝ) : ℂ) + ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpiC]
    rw [heq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hRHS_eq : (∑' k : ℤ, Complex.exp (-Real.pi / ((t / (4 * Real.pi) : ℝ) : ℂ) *
      ((k : ℂ) + Complex.I * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))) ^ 2)) =
      ((∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp]; congr 1
    have hI : Complex.I * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) = ((θ / (2 * Real.pi) : ℝ) : ℂ) := by
      calc Complex.I * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * ((θ / (2 * Real.pi) : ℝ) : ℂ) := by ring
        _ = ((θ / (2 * Real.pi) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI]; push_cast; field_simp [hpiC, htC]; ring
  rw [hsqrt, hRHS_eq] at hq
  have hre_eq := congrArg Complex.re hq
  rw [Complex.re_tsum hLHS_s, ← Complex.ofReal_mul, Complex.ofReal_re] at hre_eq
  rw [← hre_eq]
  refine tsum_congr fun m => ?_
  have heq : -Real.pi * ((t / (4 * Real.pi) : ℝ) : ℂ) * (m : ℂ) ^ 2 +
      2 * Real.pi * (-Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) * (m : ℂ) =
      ((-t * (m : ℝ) ^ 2 / 4 : ℝ) : ℂ) + ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hpiC]
  rw [heq, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, show -(m : ℝ) * θ = -((m : ℝ) * θ) by ring, Real.cos_neg]

private lemma abs_mul_exp_neg_sq_div_two_le {t : ℝ} (ht : 0 < t) (u : ℝ) :
    |u| * Real.exp (-(u ^ 2) / (2 * t)) ≤ max 1 (2 * t) := by
  have h := abs_mul_exp_neg_mul_sq_le (by positivity : 0 < 1 / (2 * t)) u
  simpa [neg_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

private lemma exp_neg_shifted_sq_le {t R y : ℝ} (ht : 0 < t) (hy : y ^ 2 ≤ R ^ 2) (k : ℤ) :
    Real.exp (-((y + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t)) ≤
      Real.exp (R ^ 2 / (2 * t)) * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2) := by
  set u : ℝ := y + 2 * Real.pi * (k : ℝ)
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : (2 * Real.pi * (k : ℝ)) ^ 2 ≤ 2 * u ^ 2 + 2 * R ^ 2 := by
    have : 2 * Real.pi * (k : ℝ) = u - y := by simp only [u]; ring
    rw [this]; nlinarith [sq_nonneg (u + y)]
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * t)
  have h1 : (2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t) = (Real.pi ^ 2 / t) * (k : ℝ) ^ 2 := by ring
  have h2 : (2 * u ^ 2 + 2 * R ^ 2) / (4 * t) = u ^ 2 / (2 * t) + R ^ 2 / (2 * t) := by ring
  rw [h1, h2] at hdiv
  rw [neg_div]; linarith

/-- Summability of the non-Abelian `SU(2)` instanton Poisson series for every `t > 0` and `θ : ℝ`. -/
lemma summable_instanton_terms {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Summable (fun k : ℤ => (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t)) := by
  let M : ℝ := max 1 (2 * t) * Real.exp (θ ^ 2 / (2 * t))
  refine Summable.of_norm_bounded ((summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 / t)).mul_left M) fun k => ?_
  set u : ℝ := θ + 2 * Real.pi * (k : ℝ)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-(u ^ 2) / t) = Real.exp (-(u ^ 2) / (2 * t)) * Real.exp (-(u ^ 2) / (2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  calc |u| * Real.exp (-(u ^ 2) / (2 * t)) * Real.exp (-(u ^ 2) / (2 * t))
      ≤ max 1 (2 * t) * (Real.exp (θ ^ 2 / (2 * t)) * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2)) :=
        mul_le_mul (abs_mul_exp_neg_sq_div_two_le ht u) (exp_neg_shifted_sq_le ht le_rfl k)
          (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
    _ = M * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2) := by simp only [M]; ring

/-- **Exact Non-Abelian `SU(2)` Instanton Poisson Summation Formula:**
for every `t > 0` and `θ ∈ (0, π)`,
`K_t(su2Torus θ) = e^{t/4} (2 √π / (t^{3/2} sin θ)) ∑_{k : ℤ} (θ + 2π k) exp(-(θ + 2π k)² / t)`. -/
theorem heatKernel_poisson_summation {t θ : ℝ} (ht : 0 < t) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    heatKernel t (su2Torus θ) =
      Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ)) *
        ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by
  let gL : ℤ → ℝ → ℝ := fun m x => Real.exp (-t * (m : ℝ) ^ 2 / 4) * Real.cos ((m : ℝ) * x)
  let gL' : ℤ → ℝ → ℝ := fun m x => -(m : ℝ) * Real.exp (-t * (m : ℝ) ^ 2 / 4) * Real.sin ((m : ℝ) * x)
  have hd_lhs : HasDerivAt (fun x : ℝ => ∑' m : ℤ, gL m x) (∑' m : ℤ, gL' m θ) θ := by
    refine hasDerivAt_tsum (u := fun m : ℤ => |(m : ℝ)| * Real.exp (-(t / 4) * (m : ℝ) ^ 2))
      (g := gL) (g' := gL') (summable_int_mul_exp_neg_sq (by positivity)) ?_ ?_ (y₀ := (0 : ℝ))
      ((summable_exp_neg_mul_int_sq (by positivity : 0 < t / 4)).congr fun m => by
        simp only [gL, mul_zero, Real.cos_zero, mul_one]; congr 1; ring) θ
    · intro m y
      have hlin : HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) y := by
        simpa using (hasDerivAt_id y).const_mul (m : ℝ)
      have h := hlin.cos.const_mul (Real.exp (-t * (m : ℝ) ^ 2 / 4))
      have hval : Real.exp (-t * (m : ℝ) ^ 2 / 4) * (-Real.sin ((m : ℝ) * y) * (m : ℝ)) = gL' m y := by
        dsimp only [gL']; ring
      exact hval ▸ h
    · intro m y
      dsimp only [gL']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        show -t * (m : ℝ) ^ 2 / 4 = -(t / 4) * (m : ℝ) ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  let gR : ℤ → ℝ → ℝ := fun k x => Real.exp (-((x + 2 * Real.pi * (k : ℝ)) ^ 2) / t)
  let gR' : ℤ → ℝ → ℝ := fun k x =>
    -(2 / t) * (x + 2 * Real.pi * (k : ℝ)) * Real.exp (-((x + 2 * Real.pi * (k : ℝ)) ^ 2) / t)
  have hd_rhs_sum : HasDerivAt (fun x : ℝ => ∑' k : ℤ, gR k x) (∑' k : ℤ, gR' k θ) θ := by
    let R : ℝ := |θ| + 1
    have hR : 0 < R := by dsimp only [R]; positivity
    let M : ℝ := (2 / t) * max 1 (2 * t) * Real.exp (R ^ 2 / (2 * t))
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℤ => M * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2))
      (g := gR) (g' := gR')
      ((summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 / t)).mul_left M)
      isOpen_Ioo isPreconnected_Ioo ?_ ?_
      (show θ ∈ Set.Ioo (θ - 1) (θ + 1) by constructor <;> linarith)
      ((summable_shifted_exp_neg_sq (by positivity : 0 < 4 * Real.pi / t) (θ / (2 * Real.pi))).congr fun k => by
        dsimp only [gR]; congr 1; field_simp [Real.pi_ne_zero, ht.ne']; ring)
      (show θ ∈ Set.Ioo (θ - 1) (θ + 1) by constructor <;> linarith)
    · intro k y _
      have hadd : HasDerivAt (fun x : ℝ => x + 2 * Real.pi * (k : ℝ)) 1 y :=
        (hasDerivAt_id y).add_const _
      have hsq : HasDerivAt (fun x : ℝ => (x + 2 * Real.pi * (k : ℝ)) ^ 2)
          (2 * (y + 2 * Real.pi * (k : ℝ))) y := by
        simpa using hadd.fun_pow 2
      have hdiv : HasDerivAt (fun x : ℝ => -((x + 2 * Real.pi * (k : ℝ)) ^ 2) / t)
          (-(2 * (y + 2 * Real.pi * (k : ℝ))) / t) y := hsq.neg.div_const t
      have hval : Real.exp (-((y + 2 * Real.pi * (k : ℝ)) ^ 2) / t) *
          (-(2 * (y + 2 * Real.pi * (k : ℝ))) / t) = gR' k y := by dsimp only [gR']; ring
      exact hval ▸ hdiv.exp
    · intro k y hy
      dsimp only [gR']
      set u : ℝ := y + 2 * Real.pi * (k : ℝ)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 2 / t), abs_of_pos (Real.exp_pos _)]
      have hexp_split : Real.exp (-(u ^ 2) / t) =
          Real.exp (-(u ^ 2) / (2 * t)) * Real.exp (-(u ^ 2) / (2 * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      have hyR : y ^ 2 ≤ R ^ 2 := by
        have hyabs : |y| ≤ R := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2, le_abs_self θ, neg_abs_le θ]
        rw [← sq_abs y, ← sq_abs R]
        exact sq_le_sq' (by linarith [abs_nonneg y, abs_nonneg R]) (by rwa [abs_of_pos hR])
      calc 2 / t * |u| * (Real.exp (-(u ^ 2) / (2 * t)) * Real.exp (-(u ^ 2) / (2 * t)))
          = 2 / t * ((|u| * Real.exp (-(u ^ 2) / (2 * t))) * Real.exp (-(u ^ 2) / (2 * t))) := by ring
        _ ≤ 2 / t * (max 1 (2 * t) * (Real.exp (R ^ 2 / (2 * t)) * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (abs_mul_exp_neg_sq_div_two_le ht u) (exp_neg_shifted_sq_le ht hyR k)
              (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))) (by positivity)
        _ = M * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2) := by simp only [M]; ring
  have hd_rhs := hd_rhs_sum.const_mul (Real.sqrt (4 * Real.pi / t))
  have hfun_eq : (fun x : ℝ => ∑' m : ℤ, gL m x) =
      fun x : ℝ => Real.sqrt (4 * Real.pi / t) * ∑' k : ℤ, gR k x :=
    funext (real_theta_poisson ht)
  rw [hfun_eq] at hd_lhs
  have hderiv_eq : (∑' m : ℤ, gL' m θ) = Real.sqrt (4 * Real.pi / t) * ∑' k : ℤ, gR' k θ :=
    hd_lhs.unique hd_rhs
  have htsum_Z : (∑' m : ℤ, (m : ℝ) * Real.exp (-t * (m : ℝ) ^ 2 / 4) * Real.sin ((m : ℝ) * θ)) =
      2 * ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4) * Real.sin (((n : ℝ) + 1) * θ) := by
    let f : ℤ → ℝ := fun m => (m : ℝ) * Real.exp (-t * (m : ℝ) ^ 2 / 4) * Real.sin ((m : ℝ) * θ)
    have hsf : Summable f := Summable.of_norm_bounded (summable_int_mul_exp_neg_sq (by positivity : 0 < t / 4)) fun m => by
      simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        show -t * (m : ℝ) ^ 2 / 4 = -(t / 4) * (m : ℝ) ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    let eInt : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ :=
      { toFun := fun o => match o with
          | Sum.inl (Sum.inl ()) => 0
          | Sum.inl (Sum.inr n) => (n + 1 : ℕ)
          | Sum.inr n => -((n + 1 : ℕ) : ℤ)
        invFun := fun m => match m with
          | Int.ofNat 0 => Sum.inl (Sum.inl ())
          | Int.ofNat (n + 1) => Sum.inl (Sum.inr n)
          | Int.negSucc n => Sum.inr n
        left_inv := fun o => by rcases o with (⟨⟩ | n) | n <;> rfl
        right_inv := fun m => by rcases m with (_ | n) | n <;> rfl }
    have hs1 : Summable (f ∘ eInt) := eInt.summable_iff.mpr hsf
    have hsL : Summable ((f ∘ eInt) ∘ Sum.inl) := hs1.comp_injective Sum.inl_injective
    have hsR : Summable ((f ∘ eInt) ∘ Sum.inr) := hs1.comp_injective Sum.inr_injective
    have hsL1 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inl) := hsL.comp_injective Sum.inl_injective
    have hsL2 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inr) := hsL.comp_injective Sum.inr_injective
    have hsplit : (∑' m : ℤ, f m) = f 0 + (∑' n : ℕ, f (n + 1 : ℕ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
      rw [← eInt.tsum_eq]
      change (∑' c : (Unit ⊕ ℕ) ⊕ ℕ, (f ∘ eInt) c) = _
      rw [hsL.tsum_sum hsR]
      change (∑' x : Unit ⊕ ℕ, ((f ∘ eInt) ∘ Sum.inl) x) + _ = _
      rw [hsL1.tsum_sum hsL2]; simp [eInt]
    have heven : ∀ n : ℕ, f (-((n + 1 : ℕ) : ℤ)) = f (n + 1 : ℕ) := fun n => by
      simp only [f, Int.cast_neg, Int.cast_natCast, neg_sq, neg_mul, Real.sin_neg]; ring
    have hf0 : f 0 = 0 := by simp [f]
    rw [show (∑' m : ℤ, (m : ℝ) * Real.exp (-t * (m : ℝ) ^ 2 / 4) * Real.sin ((m : ℝ) * θ)) = ∑' m, f m from rfl,
      hsplit, hf0, zero_add]
    simp_rw [heven, ← two_mul]
    congr 1; refine tsum_congr fun n => ?_; simp [f, Nat.cast_add, Nat.cast_one]
  have hneg_lhs : (∑' m : ℤ, gL' m θ) =
      -(∑' m : ℤ, (m : ℝ) * Real.exp (-t * (m : ℝ) ^ 2 / 4) * Real.sin ((m : ℝ) * θ)) := by
    rw [← tsum_neg]; refine tsum_congr fun m => by dsimp only [gL']; ring
  have hneg_rhs : (∑' k : ℤ, gR' k θ) =
      -(2 / t) * ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) *
        Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k => by dsimp only [gR']; ring
  rw [hneg_lhs, htsum_Z, hneg_rhs] at hderiv_eq
  have hnat_eq : (∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4) * Real.sin (((n : ℝ) + 1) * θ)) =
      (Real.sqrt (4 * Real.pi / t) / t) *
        ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by
    linarith [show Real.sqrt (4 * Real.pi / t) * (-(2 / t) *
        ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t)) =
        -(2 * ((Real.sqrt (4 * Real.pi / t) / t) *
        ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t))) by ring]
  have hsin_K : Real.sin θ * heatKernel t (su2Torus θ) =
      Real.exp (t / 4) *
        ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4) * Real.sin (((n : ℝ) + 1) * θ) := by
    rw [sin_mul_heatKernel_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hexp : Real.exp (-t * su2Casimir n) = Real.exp (t / 4) * Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4) := by
      rw [← Real.exp_add, su2Casimir]; congr 1; ring
    rw [hexp]; ring
  have hconst : Real.sqrt (4 * Real.pi / t) / t = 2 * Real.sqrt Real.pi / t ^ (3 / 2 : ℝ) := by
    have ht32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [ht32, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [ht.ne', hst]
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  rw [hnat_eq, hconst] at hsin_K
  rw [← mul_right_inj' hsin, hsin_K]
  field_simp [hsin]

end
end EverythingIsALie.YangMills2D.SU2
