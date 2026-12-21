/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.BianeMoments
import EverythingIsALie.YangMills2D.Continuum.SUNWoundWilsonLoops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Large-`N` Planar Master Field, Wound Wilson Loop Convergence, and `t = 4` Phase Transition

Connects the all-`N` first-principles 2D continuum `SU(N)` Yang–Mills system (`suNYM2DSystem`) to
Biane's free unitary Brownian motion (`YangMills2DBianeMoments`) and Lévy's (2017) large-`N`
planar master field on `ℝ²`:

1. **Exact Large-`N` Convergence of Wound Continuum Wilson Loops (`tendsto_suN_woundLoop_biane`):**
   under `'t Hooft` area scaling `A = t / N` (`t > 0`), the normalized `CompactSU N` continuum
   wound Wilson loop expectations `(1 / N) ∫ K_{t/N}(U) star(Tr(U^k)) dU` converge as `N → ∞` to
   `bianeMoment k t` for `k = 1, 2, 3`.
2. **Exact Planar Master-Field Makeenko–Migdal Equation (`masterNestedFig8_makeenko_migdal`):**
   exact factorized loop equation for the nested figure-8 loop on `ℝ²`.
3. **Biane's `t = 4` Spectral-Support Wrapping Transition (`bianeSupportHalfAngle`):**
   exact derivative `(1 / 2) √((4 - t) / t) > 0` on `(0, 4)`, strict monotonicity on `[0, 4]`,
   strictly `< π` on `[0, 4)`, and topological closure `bianeSupportHalfAngle 4 = π`.
-/

namespace EverythingIsALie.YangMills2D.BianeMasterField
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Topology Matrix
open Filter MeasureTheory
open EverythingIsALie.Lie EverythingIsALie.YangMills2D.CompactGroup
open EverythingIsALie.YangMills2D.SUN

noncomputable section

/-! ### 1. Exact Large-`N` Convergence of 2D `SU(N)` Wound Wilson Loops to Biane's Master Field -/

/-- Normalized `'t Hooft`-scaled (`A = t / N`) continuum 2D `SU(N)` winding-`k` Wilson loop
expectation `(1 / N) ∫ K_{t/N}(U) star(Tr(U^k)) dU`. -/
def suNWoundLoopExpect (k N : ℕ) (t : ℝ) : ℂ :=
  if hN : 2 ≤ N then
    (1 / (N : ℂ)) * ∫ U : CompactSU N,
      heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) U * star (U.1 ^ k).trace ∂(suNHaarMeasure N)
  else 0

private lemma tendsto_inv_nat : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private lemma tendsto_exp_div_nat (c : ℝ) :
    Tendsto (fun N : ℕ => Real.exp (c / (N : ℝ))) atTop (nhds 1) := by
  have h : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_const_nhds (x := c)).mul tendsto_inv_nat
    simp only [mul_one_div, mul_zero] at h0; exact h0
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h

private lemma tendsto_exp_sub_exp_mul_nat (c : ℝ) :
    Tendsto (fun N : ℕ => (Real.exp (c / (N : ℝ)) - Real.exp (-c / (N : ℝ))) * (N : ℝ)) atTop (nhds (2 * c)) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (c * x) - Real.exp (-c * x)) (2 * c) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (c * x)) c 0 := by
      have hl : HasDerivAt (fun x : ℝ => c * x) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      simpa using hl.exp
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c) 0 := by
      have hl : HasDerivAt (fun x : ℝ => -c * x) (-c) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
      simpa using hl.exp
    exact (h1.sub h2).congr_deriv (by ring)
  have hslope : Tendsto (fun x : ℝ => x⁻¹ * (Real.exp (c * x) - Real.exp (-c * x))) (𝓝[≠] 0) (nhds (2 * c)) := by
    simpa [hasDerivAt_iff_tendsto_slope_zero, slope_def_field, div_eq_inv_mul] using hd
  have hinv_ne : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_nat <|
      (eventually_ge_atTop 1).mono fun N hN => div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  refine (hslope.comp hinv_ne).congr' ((eventually_ge_atTop 1).mono fun N _ => ?_)
  simp only [Function.comp_apply, one_div, inv_inv]; ring_nf

/-- Exact large-`N` convergence of winding-1 continuum `SU(N)` Wilson loops to `bianeMoment 1 t`. -/
theorem tendsto_suN_woundLoop_biane_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => suNWoundLoopExpect 1 N t) atTop (nhds (bianeMoment 1 t : ℂ)) := by
  have hreal : Tendsto (fun N : ℕ => Real.exp (-(t / (N : ℝ)) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))))
      atTop (nhds (bianeMoment 1 t)) := by
    rw [bianeMoment_one]
    have harg : Tendsto (fun N : ℕ => -t / 2 + (t / 2) * ((1 : ℝ) / (N : ℝ)) ^ 2) atTop (nhds (-t / 2)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_nat.pow 2))
    refine ((Real.continuous_exp.tendsto _).comp harg).congr' ((eventually_ge_atTop 2).mono fun N hN => ?_)
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]; congr 1; field_simp [hN0]; ring
  refine ((Complex.continuous_ofReal.tendsto _).comp hreal).congr' ((eventually_ge_atTop 2).mono fun N hN => ?_)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply, suNWoundLoopExpect, dif_pos hN, pow_one]
  rw [suN_wilsonLoop_fund_trace hN (div_pos ht (by positivity))]; field_simp [hN0]

/-- Exact large-`N` convergence of winding-2 continuum `SU(N)` Wilson loops to `bianeMoment 2 t`. -/
theorem tendsto_suN_woundLoop_biane_two {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => suNWoundLoopExpect 2 N t) atTop (nhds (bianeMoment 2 t : ℂ)) := by
  let W2 : ℕ → ℝ := fun N =>
    (suNWeylDimReal N (symPart N 2) * Real.exp (-(t / (N : ℝ)) * suNCasimir N (symPart N 2)) -
     suNWeylDimReal N (antisymPart N 2) * Real.exp (-(t / (N : ℝ)) * suNCasimir N (antisymPart N 2))) / (N : ℝ)
  have hreal : Tendsto W2 atTop (nhds (bianeMoment 2 t)) := by
    rw [bianeMoment_two]
    have hpref : Tendsto (fun N : ℕ => Real.exp (-t + 2 * t * ((1 : ℝ) / (N : ℝ)) ^ 2)) atTop (nhds (Real.exp (-t))) :=
      (Real.continuous_exp.tendsto _).comp (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_nat.pow 2)))
    have hcos : Tendsto (fun N : ℕ => (Real.exp (-t / (N : ℝ)) + Real.exp (t / (N : ℝ))) / 2) atTop (nhds 1) := by
      simpa using ((tendsto_exp_div_nat (-t)).add (tendsto_exp_div_nat t)).div_const 2
    have hsin : Tendsto (fun N : ℕ => (Real.exp (t / (N : ℝ)) - Real.exp (-t / (N : ℝ))) * (N : ℝ) / 2) atTop (nhds t) := by
      simpa using (tendsto_exp_sub_exp_mul_nat t).div_const 2
    refine (hpref.mul (hcos.sub hsin)).congr' ((eventually_ge_atTop 3).mono fun N hN => ?_)
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    dsimp only [W2]
    rw [suNWeylDimReal_sym2 (by omega), suNWeylDimReal_antisym2 (by omega),
      suNCasimir_sym (by omega) 2, suNCasimir_antisym (by omega) (by omega), Nat.cast_ofNat]
    have he1 : Real.exp (-(t / (N : ℝ)) * (2 * ((N : ℝ) - 1) * ((N : ℝ) + 2) / (2 * (N : ℝ)))) =
        Real.exp (-t + 2 * t * ((1 : ℝ) / (N : ℝ)) ^ 2) * Real.exp (-t / (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hN0]; ring
    have he2 : Real.exp (-(t / (N : ℝ)) * (2 * ((N : ℝ) - 2) * ((N : ℝ) + 1) / (2 * (N : ℝ)))) =
        Real.exp (-t + 2 * t * ((1 : ℝ) / (N : ℝ)) ^ 2) * Real.exp (t / (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hN0]; ring
    rw [he1, he2]; field_simp [hN0]; ring
  refine ((Complex.continuous_ofReal.tendsto _).comp hreal).congr' ((eventually_ge_atTop 3).mono fun N hN => ?_)
  have hN2 : 2 ≤ N := by omega
  simp only [Function.comp_apply, suNWoundLoopExpect, dif_pos hN2, W2]
  rw [suN_wilsonLoop_wind2_trace hN (div_pos ht (by positivity))]; push_cast; ring

/-- Exact large-`N` convergence of winding-3 continuum `SU(N)` Wilson loops to `bianeMoment 3 t`. -/
theorem tendsto_suN_woundLoop_biane_three {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => suNWoundLoopExpect 3 N t) atTop (nhds (bianeMoment 3 t : ℂ)) := by
  let W3 : ℕ → ℝ := fun N =>
    (suNWeylDimReal N (symPart N 3) * Real.exp (-(t / (N : ℝ)) * suNCasimir N (symPart N 3)) -
     suNWeylDimReal N (hook21Part N) * Real.exp (-(t / (N : ℝ)) * suNCasimir N (hook21Part N)) +
     suNWeylDimReal N (antisymPart N 3) * Real.exp (-(t / (N : ℝ)) * suNCasimir N (antisymPart N 3))) / (N : ℝ)
  have hreal : Tendsto W3 atTop (nhds (bianeMoment 3 t)) := by
    rw [bianeMoment_three]
    have hpref : Tendsto (fun N : ℕ => Real.exp (-(3 / 2 : ℝ) * t + (9 / 2 : ℝ) * t * ((1 : ℝ) / (N : ℝ)) ^ 2))
        atTop (nhds (Real.exp (-(3 / 2 : ℝ) * t))) :=
      (Real.continuous_exp.tendsto _).comp (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_nat.pow 2)))
    have hq1 : Tendsto (fun N : ℕ => ((Real.exp ((3 / 2 : ℝ) * t / (N : ℝ)) - Real.exp (-(3 / 2 : ℝ) * t / (N : ℝ))) * (N : ℝ)) ^ 2)
        atTop (nhds ((3 * t) ^ 2)) := by
      have h := (tendsto_exp_sub_exp_mul_nat ((3 / 2 : ℝ) * t)).pow 2
      rwa [show 2 * ((3 / 2 : ℝ) * t) = 3 * t by ring, show -((3 / 2 : ℝ) * t) = -(3 / 2 : ℝ) * t by ring] at h
    have hq2 : Tendsto (fun N : ℕ => 3 * ((Real.exp (3 * t / (N : ℝ)) - Real.exp (-(3 * t) / (N : ℝ))) * (N : ℝ)))
        atTop (nhds (18 * t)) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_exp_sub_exp_mul_nat (3 * t))
      rwa [show (3 : ℝ) * (2 * (3 * t)) = 18 * t by ring] at h
    have hq3 : Tendsto (fun N : ℕ => 2 * (Real.exp (3 * t / (N : ℝ)) + 1 + Real.exp (-(3 * t) / (N : ℝ))))
        atTop (nhds 6) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_exp_div_nat (3 * t)).add (tendsto_const_nhds (x := (1 : ℝ)))).add (tendsto_exp_div_nat (-(3 * t))))
      norm_num at h; exact h
    have hinner : Tendsto (fun N : ℕ =>
        (1 / 6 : ℝ) * (((Real.exp ((3 / 2 : ℝ) * t / (N : ℝ)) - Real.exp (-(3 / 2 : ℝ) * t / (N : ℝ))) * (N : ℝ)) ^ 2 -
          3 * ((Real.exp (3 * t / (N : ℝ)) - Real.exp (-(3 * t) / (N : ℝ))) * (N : ℝ)) +
          2 * (Real.exp (3 * t / (N : ℝ)) + 1 + Real.exp (-(3 * t) / (N : ℝ)))))
        atTop (nhds (1 - 3 * t + (3 / 2 : ℝ) * t ^ 2)) := by
      have h := (tendsto_const_nhds (x := (1 / 6 : ℝ))).mul ((hq1.sub hq2).add hq3)
      rwa [show (1 / 6 : ℝ) * ((3 * t) ^ 2 - 18 * t + 6) = 1 - 3 * t + (3 / 2 : ℝ) * t ^ 2 by ring] at h
    refine (hpref.mul hinner).congr' ((eventually_ge_atTop 4).mono fun N hN => ?_)
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    dsimp only [W3]
    rw [suNWeylDimReal_sym3 (by omega), suNWeylDimReal_hook21 (by omega), suNWeylDimReal_antisym3 (by omega),
      suNCasimir_sym (by omega) 3, suNCasimir_hook21 (by omega), suNCasimir_antisym (by omega) (by omega), Nat.cast_ofNat]
    have he3 : Real.exp (-(t / (N : ℝ)) * (3 * ((N : ℝ) - 1) * ((N : ℝ) + 3) / (2 * (N : ℝ)))) =
        Real.exp (-(3 / 2 : ℝ) * t + (9 / 2 : ℝ) * t * ((1 : ℝ) / (N : ℝ)) ^ 2) * Real.exp (-(3 * t) / (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hN0]; ring
    have he21 : Real.exp (-(t / (N : ℝ)) * (3 * ((N : ℝ) ^ 2 - 3) / (2 * (N : ℝ)))) =
        Real.exp (-(3 / 2 : ℝ) * t + (9 / 2 : ℝ) * t * ((1 : ℝ) / (N : ℝ)) ^ 2) := by
      congr 1; field_simp [hN0]; ring
    have he111 : Real.exp (-(t / (N : ℝ)) * (3 * ((N : ℝ) - 3) * ((N : ℝ) + 1) / (2 * (N : ℝ)))) =
        Real.exp (-(3 / 2 : ℝ) * t + (9 / 2 : ℝ) * t * ((1 : ℝ) / (N : ℝ)) ^ 2) * Real.exp (3 * t / (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hN0]; ring
    have hsq : (Real.exp ((3 / 2 : ℝ) * t / (N : ℝ)) - Real.exp (-(3 / 2 : ℝ) * t / (N : ℝ))) ^ 2 =
        Real.exp (3 * t / (N : ℝ)) - 2 + Real.exp (-(3 * t) / (N : ℝ)) := by
      have ha : Real.exp ((3 / 2 : ℝ) * t / (N : ℝ)) ^ 2 = Real.exp (3 * t / (N : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-(3 / 2 : ℝ) * t / (N : ℝ)) ^ 2 = Real.exp (-(3 * t) / (N : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hab : Real.exp ((3 / 2 : ℝ) * t / (N : ℝ)) * Real.exp (-(3 / 2 : ℝ) * t / (N : ℝ)) = 1 := by
        rw [← Real.exp_add, show (3 / 2 : ℝ) * t / (N : ℝ) + -(3 / 2 : ℝ) * t / (N : ℝ) = 0 by ring, Real.exp_zero]
      linear_combination ha + hb - 2 * hab
    rw [he3, he21, he111, mul_pow, hsq]; field_simp [hN0]; ring
  refine ((Complex.continuous_ofReal.tendsto _).comp hreal).congr' ((eventually_ge_atTop 4).mono fun N hN => ?_)
  have hN2 : 2 ≤ N := by omega
  simp only [Function.comp_apply, suNWoundLoopExpect, dif_pos hN2, W3]
  rw [suN_wilsonLoop_wind3_trace hN (div_pos ht (by positivity))]; push_cast; ring

/-- **Large-`N` Convergence of 2D `SU(N)` Continuum Wound Wilson Loops to Biane's Master Field:**
for every `t > 0`, the `'t Hooft`-scaled normalized continuum `SU(N)` wound Wilson loops converge
to `bianeMoment k t` for `k = 1, 2, 3`. -/
theorem tendsto_suN_woundLoop_biane {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => suNWoundLoopExpect 1 N t) atTop (nhds (bianeMoment 1 t : ℂ)) ∧
    Tendsto (fun N : ℕ => suNWoundLoopExpect 2 N t) atTop (nhds (bianeMoment 2 t : ℂ)) ∧
    Tendsto (fun N : ℕ => suNWoundLoopExpect 3 N t) atTop (nhds (bianeMoment 3 t : ℂ)) :=
  ⟨tendsto_suN_woundLoop_biane_one ht, tendsto_suN_woundLoop_biane_two ht, tendsto_suN_woundLoop_biane_three ht⟩

/-! ### 2. Exact Planar Master-Field Makeenko–Migdal Equation & Biane's `t = 4` Phase Transition -/

/-- Large-`N` planar master-field expectation of a simple loop enclosing area `A`. -/
def masterSimpleLoop (A : ℝ) : ℝ := bianeMoment 1 A

/-- Large-`N` planar master-field expectation of a disjoint figure-8 loop enclosing areas `A₁, A₂`. -/
def masterFig8Loop (A₁ A₂ : ℝ) : ℝ := bianeMoment 1 A₁ * bianeMoment 1 A₂

/-- Large-`N` planar master-field expectation of a nested figure-8 loop (winding 2 on `A₁`,
winding 1 on `A₂`): `exp(-A₂ / 2 - A₁) (1 - A₁)`. -/
def masterNestedFig8 (A₁ A₂ : ℝ) : ℝ := bianeMoment 1 A₂ * bianeMoment 2 A₁

/-- **Exact Planar Large-`N` Makeenko–Migdal Loop Equation:**
for all `A₁, A₂ : ℝ`, the nested figure-8 loop satisfies the exact factorized loop equation
`∂_{A₁} Φ(A₁, A₂) - 2 ∂_{A₂} Φ(A₁, A₂) = -(Φ_simple(A₁) * Φ_simple(A₁ + A₂))`. -/
theorem masterNestedFig8_makeenko_migdal (A₁ A₂ : ℝ) :
    deriv (fun a => masterNestedFig8 a A₂) A₁ - 2 * deriv (fun b => masterNestedFig8 A₁ b) A₂ =
      -(masterSimpleLoop A₁ * masterSimpleLoop (A₁ + A₂)) := by
  have hd1 : HasDerivAt (fun a => masterNestedFig8 a A₂)
      (Real.exp (-A₂ / 2) * (Real.exp (-A₁) * (A₁ - 2))) A₁ := by
    have h2 : HasDerivAt (bianeMoment 2) (Real.exp (-A₁) * (A₁ - 2)) A₁ := by
      refine (hasDerivAt_bianeMoment (k := 2) (by omega) A₁).congr_deriv ?_
      rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, bianeMoment_one, bianeMoment_two]
      have hexp : Real.exp (-A₁ / 2) * Real.exp (-A₁ / 2) = Real.exp (-A₁) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination -(1 : ℝ) * hexp
    simpa only [masterNestedFig8, bianeMoment_one] using h2.const_mul (Real.exp (-A₂ / 2))
  have hd2 : HasDerivAt (fun b => masterNestedFig8 A₁ b)
      ((-1 / 2 : ℝ) * Real.exp (-A₂ / 2) * (Real.exp (-A₁) * (1 - A₁))) A₂ := by
    have h1 : HasDerivAt (bianeMoment 1) ((-1 / 2 : ℝ) * Real.exp (-A₂ / 2)) A₂ := by
      refine (hasDerivAt_bianeMoment (k := 1) (by omega) A₂).congr_deriv ?_
      simp [bianeMoment_one]
    simpa only [masterNestedFig8, bianeMoment_two] using h1.mul_const (Real.exp (-A₁) * (1 - A₁))
  rw [hd1.deriv, hd2.deriv, masterSimpleLoop, masterSimpleLoop, bianeMoment_one, bianeMoment_one]
  have hexp : Real.exp (-A₁ / 2) * Real.exp (-(A₁ + A₂) / 2) = Real.exp (-A₂ / 2) * Real.exp (-A₁) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination hexp

/-- Biane's (1997) free unitary Brownian motion spectral-support half-angle `α(t)` on `S¹` for
`t ∈ [0, 4]`: `α(t) = (1 / 2) √(t (4 - t)) + arccos (1 - t / 2)`. -/
def bianeSupportHalfAngle (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (t * (4 - t)) + Real.arccos (1 - t / 2)

theorem bianeSupportHalfAngle_zero : bianeSupportHalfAngle 0 = 0 := by
  simp [bianeSupportHalfAngle]

theorem bianeSupportHalfAngle_four : bianeSupportHalfAngle 4 = Real.pi := by
  unfold bianeSupportHalfAngle; norm_num

theorem continuous_bianeSupportHalfAngle : Continuous bianeSupportHalfAngle :=
  (continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))).add
    (Real.continuous_arccos.comp (continuous_const.sub (continuous_id.div_const 2)))

/-- Exact derivative of Biane's spectral-support half-angle on `(0, 4)`:
`α'(t) = (1 / 2) √((4 - t) / t) > 0`. -/
theorem hasDerivAt_bianeSupportHalfAngle {t : ℝ} (ht0 : 0 < t) (ht4 : t < 4) :
    HasDerivAt bianeSupportHalfAngle (Real.sqrt ((4 - t) / t) / 2) t := by
  have hprod_pos : 0 < t * (4 - t) := mul_pos ht0 (sub_pos.mpr ht4)
  have hsqrt_pos : 0 < Real.sqrt (t * (4 - t)) := Real.sqrt_pos.mpr hprod_pos
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.sqrt (x * (4 - x)))
      ((1 / 2 : ℝ) * ((4 - 2 * t) / (2 * Real.sqrt (t * (4 - t))))) t := by
    have hinner : HasDerivAt (fun x : ℝ => x * (4 - x)) (4 - 2 * t) t := by
      have h := (hasDerivAt_id t).fun_mul ((hasDerivAt_const t (4 : ℝ)).fun_sub (hasDerivAt_id t))
      exact h.congr_deriv (by simp; ring)
    exact (hinner.sqrt hprod_pos.ne').const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.arccos (1 - x / 2))
      (-(1 / Real.sqrt (1 - (1 - t / 2) ^ 2)) * (-1 / 2 : ℝ)) t := by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x / 2) (-1 / 2 : ℝ) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 2)
      exact h.congr_deriv (by simp; ring)
    exact (Real.hasDerivAt_arccos (by linarith) (by linarith)).comp t hlin
  refine (h1.add h2).congr_deriv ?_
  have hsq1 : Real.sqrt (1 - (1 - t / 2) ^ 2) = Real.sqrt (t * (4 - t)) / 2 := by
    rw [show 1 - (1 - t / 2) ^ 2 = t * (4 - t) / 4 by ring, Real.sqrt_div (by positivity),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hratio : (4 - t) / Real.sqrt (t * (4 - t)) = Real.sqrt ((4 - t) / t) := by
    rw [Real.sqrt_mul ht0.le, Real.sqrt_div (by linarith : 0 ≤ 4 - t)]
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hs4 : Real.sqrt (4 - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht4)).ne'
    have hsq4 : 4 - t = Real.sqrt (4 - t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    conv_lhs => arg 1; rw [hsq4]
    field_simp [hst, hs4]
  rw [hsq1]
  have hne : Real.sqrt (t * (4 - t)) ≠ 0 := hsqrt_pos.ne'
  calc (1 / 2 : ℝ) * ((4 - 2 * t) / (2 * Real.sqrt (t * (4 - t)))) +
        -(1 / (Real.sqrt (t * (4 - t)) / 2)) * (-1 / 2 : ℝ)
      = ((4 - t) / Real.sqrt (t * (4 - t))) / 2 := by field_simp [hne]; ring
    _ = Real.sqrt ((4 - t) / t) / 2 := by rw [hratio]

/-- Biane's spectral-support half-angle is strictly increasing on `[0, 4]`. -/
theorem strictMonoOn_bianeSupportHalfAngle :
    StrictMonoOn bianeSupportHalfAngle (Set.Icc 0 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 4) continuous_bianeSupportHalfAngle.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_bianeSupportHalfAngle ht.1 ht.2).deriv]
  exact div_pos (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ht.2) ht.1)) two_pos

/-- Strictly before the `t = 4` topological wrapping transition, the spectral support is a proper
sub-arc of `S¹`: `0 ≤ bianeSupportHalfAngle t < π` for every `t ∈ [0, 4)`. -/
theorem bianeSupportHalfAngle_lt_pi {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t < 4) :
    0 ≤ bianeSupportHalfAngle t ∧ bianeSupportHalfAngle t < Real.pi := by
  refine ⟨?_, ?_⟩
  · rw [← bianeSupportHalfAngle_zero]
    exact strictMonoOn_bianeSupportHalfAngle.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨ht0, ht4.le⟩ ht0
  · rw [← bianeSupportHalfAngle_four]
    exact strictMonoOn_bianeSupportHalfAngle ⟨ht0, ht4.le⟩ ⟨by norm_num, le_rfl⟩ ht4

/-- **Master Theorem for Biane's Free Unitary Brownian Motion and Lévy's Large-`N` Planar Master Field:**
bundles exact low-degree Biane moments and sign change, the exact all-`k` Biane ODE, exact
`'t Hooft`-scaled large-`N` continuum `SU(N)` wound Wilson loop convergence (`k = 1, 2, 3`),
the exact planar Makeenko–Migdal loop equation for `masterNestedFig8`, and Biane's `t = 4`
spectral-support wrapping transition (`bianeSupportHalfAngle`). -/
theorem yang_mills_2d_biane_master_field_master :
    (∀ t : ℝ, bianeMoment 0 t = 1 ∧ bianeMoment 1 t = Real.exp (-t / 2) ∧
      bianeMoment 2 t = Real.exp (-t) * (1 - t) ∧
      bianeMoment 3 t = Real.exp (-(3 / 2 : ℝ) * t) * (1 - 3 * t + (3 / 2 : ℝ) * t ^ 2)) ∧
    (∀ k : ℕ, bianeMoment k 0 = 1) ∧
    (∀ t : ℝ, (t < 1 → 0 < bianeMoment 2 t) ∧ bianeMoment 2 1 = 0 ∧ (1 < t → bianeMoment 2 t < 0)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ t : ℝ,
      HasDerivAt (bianeMoment k)
        (-(k : ℝ) / 2 * bianeMoment k t -
          (k : ℝ) / 2 * ∑ m ∈ Finset.Ico 1 k, bianeMoment m t * bianeMoment (k - m) t) t) ∧
    (∀ {t : ℝ}, 0 < t →
      Tendsto (fun N : ℕ => suNWoundLoopExpect 1 N t) atTop (nhds (bianeMoment 1 t : ℂ)) ∧
      Tendsto (fun N : ℕ => suNWoundLoopExpect 2 N t) atTop (nhds (bianeMoment 2 t : ℂ)) ∧
      Tendsto (fun N : ℕ => suNWoundLoopExpect 3 N t) atTop (nhds (bianeMoment 3 t : ℂ))) ∧
    (∀ A₁ A₂ : ℝ,
      deriv (fun a => masterNestedFig8 a A₂) A₁ - 2 * deriv (fun b => masterNestedFig8 A₁ b) A₂ =
        -(masterSimpleLoop A₁ * masterSimpleLoop (A₁ + A₂))) ∧
    (bianeSupportHalfAngle 0 = 0 ∧ bianeSupportHalfAngle 4 = Real.pi ∧
      StrictMonoOn bianeSupportHalfAngle (Set.Icc 0 4) ∧
      ∀ {t : ℝ}, 0 ≤ t → t < 4 → 0 ≤ bianeSupportHalfAngle t ∧ bianeSupportHalfAngle t < Real.pi) :=
  ⟨fun t => ⟨bianeMoment_zero t, bianeMoment_one t, bianeMoment_two t, bianeMoment_three t⟩,
   bianeMoment_at_zero, bianeMoment_two_sign, fun hk t => hasDerivAt_bianeMoment hk t,
   fun ht => tendsto_suN_woundLoop_biane ht, masterNestedFig8_makeenko_migdal,
   ⟨bianeSupportHalfAngle_zero, bianeSupportHalfAngle_four, strictMonoOn_bianeSupportHalfAngle,
     fun ht0 ht4 => bianeSupportHalfAngle_lt_pi ht0 ht4⟩⟩

end
end EverythingIsALie.YangMills2D.BianeMasterField
