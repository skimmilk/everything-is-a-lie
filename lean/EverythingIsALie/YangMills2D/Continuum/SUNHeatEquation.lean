/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.SUNRadialLaplacian
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Exact All-`N` (`N ≥ 2`) Continuum Bi-Invariant Heat Equation PDE and Dirac-Delta Limit on `SU(N)`

Builds on `YangMills2DSUNRadialLaplacian` to prove that the continuum 2D `SU(N)` Yang–Mills heat
kernel `heatKernelG (suNYM2DSystem N hN) t` satisfies the exact radial bi-invariant
Laplace–Beltrami heat equation on `CompactSU N` for every `N ≥ 2`:

1. **Super-polynomial summability and term-by-term differentiation:**
   proves `summable_suN_poly_mul_exp_neg_casimir`, exact term-by-term time differentiation
   `hasDerivAt_suN_heatKernel_time`, and exact term-by-term spatial differentiation
   `hasDerivAt_suN_weylDenom_mul_heatKernel` and `torusProjectedLaplacian_suN_weylDenom_mul_heatKernel`.
2. **Exact all-`N` continuum heat equation PDE (`suN_heatKernel_solves_heat_equation`):**
   `∂_t K_t(suNTorusProj N θ) = suNRadialLaplacian N (K_t ∘ suNTorusProj N) θ` for every `N ≥ 2`,
   every `t > 0`, and every regular torus point (`suNFullWeylDenom N θ ≠ 0`).
3. **Exact character Dirac-delta initial condition (`t → 0⁺`), `N = 2, 3` non-vacuity benchmarks,
   and master summary theorem `yang_mills_2d_suN_heat_equation_master`.**
-/

namespace EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real BigOperators Topology
open Filter MeasureTheory
open EverythingIsALie.Lie
open EverythingIsALie.YangMills2D.CompactGroup

noncomputable section

/-! ### 1. Super-Polynomial Summability and Term-by-Term Differentiation Bounds -/

private lemma summable_poly_mul_exp_neg_sq_heat (K : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ K * Real.exp (-c * (m : ℝ) ^ 2)) := by
  rw [← summable_nat_add_iff 1]
  let C : ℝ := 2 ^ K * (((K + 1).factorial : ℝ) / c ^ (K + 1))
  have hdom : Summable (fun n : ℕ => C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hdom
  set m : ℕ := n + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  set x : ℝ := c * (m : ℝ) ^ 2
  have hx : 0 < x := by positivity
  have hexp_ge : x ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le (K + 1)
  have hexp_le : Real.exp (-x) ≤ ((K + 1).factorial : ℝ) / x ^ (K + 1) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (by positivity : (0 : ℝ) ≤ ((K + 1).factorial : ℝ))
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at hmul; linarith
  have hpoly : ((m : ℝ) + 1) ^ K ≤ 2 ^ K * (m : ℝ) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) K
  have hpow_le : (m : ℝ) ^ K / (m : ℝ) ^ (2 * (K + 1)) ≤ 1 / (m : ℝ) ^ 2 := by
    have heq : (m : ℝ) ^ (2 * (K + 1)) = (m : ℝ) ^ K * ((m : ℝ) ^ K * (m : ℝ) ^ 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hmul := mul_le_mul_of_nonneg_right (one_le_pow₀ hm1 (n := K)) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ K * (m : ℝ) ^ 2)
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  calc ((m : ℝ) + 1) ^ K * Real.exp (-c * (m : ℝ) ^ 2)
      = ((m : ℝ) + 1) ^ K * Real.exp (-x) := by simp only [x, neg_mul]
    _ ≤ (2 ^ K * (m : ℝ) ^ K) * (((K + 1).factorial : ℝ) / x ^ (K + 1)) :=
        mul_le_mul hpoly hexp_le (Real.exp_pos _).le (by positivity)
    _ = C * ((m : ℝ) ^ K / (m : ℝ) ^ (2 * (K + 1))) := by simp only [C, x, mul_pow, ← pow_mul]; ring
    _ ≤ C * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- General super-polynomial summability over all dominant `SU(N)` partitions:
`∑_{lam} (lam 0 + 1)^K exp(-t C₂(lam)) < ∞` for every `N ≥ 2`, `K : ℕ`, and `t > 0`. -/
lemma summable_suN_poly_mul_exp_neg_casimir {N : ℕ} (hN : 2 ≤ N) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun lam : SUNDomPart N =>
      ((lam.val ⟨0, by omega⟩ : ℝ) + 1) ^ K * Real.exp (-t * suNCasimir N lam.val)) := by
  let e : (Σ m : ℕ, SUNDomPartShell N hN m) ≃ SUNDomPart N :=
    Equiv.sigmaFiberEquiv (fun lam : SUNDomPart N => lam.val ⟨0, by omega⟩)
  rw [← e.summable_iff]
  have hnn : ∀ p : (Σ m : ℕ, SUNDomPartShell N hN m),
      0 ≤ (((e p).val ⟨0, by omega⟩ : ℝ) + 1) ^ K * Real.exp (-t * suNCasimir N (e p).val) := fun _ =>
    mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le
  refine (summable_sigma_of_nonneg hnn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun p => hnn ⟨m, p⟩) (fun m => ?_)
    (summable_poly_mul_exp_neg_sq_heat (K + (N - 1)) (show (0 : ℝ) < t / 4 by linarith))
  rw [tsum_fintype]
  have hterm : ∀ p : SUNDomPartShell N hN m,
      ((p.1.val ⟨0, by omega⟩ : ℝ) + 1) ^ K * Real.exp (-t * suNCasimir N p.1.val) ≤
        ((m : ℝ) + 1) ^ K * Real.exp (-(t / 4) * (m : ℝ) ^ 2) := fun p => by
    rw [p.2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hc := suNCasimir_ge_quarter_sq hN p.1; rw [p.2] at hc; nlinarith
  calc ∑ p : SUNDomPartShell N hN m,
        ((p.1.val ⟨0, by omega⟩ : ℝ) + 1) ^ K * Real.exp (-t * suNCasimir N p.1.val)
      ≤ ∑ _p : SUNDomPartShell N hN m,
          ((m : ℝ) + 1) ^ K * Real.exp (-(t / 4) * (m : ℝ) ^ 2) := Finset.sum_le_sum fun p _ => hterm p
    _ = (Fintype.card (SUNDomPartShell N hN m) : ℝ) *
          (((m : ℝ) + 1) ^ K * Real.exp (-(t / 4) * (m : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) ^ (N - 1) * (((m : ℝ) + 1) ^ K * Real.exp (-(t / 4) * (m : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_suNDomPartShell_le hN m
    _ = ((m : ℝ) + 1) ^ (K + (N - 1)) * Real.exp (-(t / 4) * (m : ℝ) ^ 2) := by rw [pow_add]; ring

/-! ### 2. Exact All-`N` Continuum Heat Equation PDE on `SU(N)` -/

/-- **Exact Term-by-Term Time Derivative of the All-`N` `SU(N)` Continuum Heat Kernel:**
for every `N ≥ 2`, `t > 0`, and `U : CompactSU N`,
`∂_t K_t(U) = ∑'_{lam} -C₂(lam) d_lam exp(-t C₂(lam)) χ_lam(U)`. -/
theorem hasDerivAt_suN_heatKernel_time {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    (U : CompactSU N) :
    HasDerivAt (fun s : ℝ => heatKernelG (suNYM2DSystem N hN) s U)
      (∑' lam : SUNDomPart N,
        -((suNCasimir N lam.val : ℝ) : ℂ) * ((suNYM2DSystem N hN).dim lam : ℂ) *
          (Real.exp (-t * suNCasimir N lam.val) : ℂ) * (suNYM2DSystem N hN).char lam U)
      t := by
  let S := suNYM2DSystem N hN
  let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht
  let K : ℕ := 2 + 2 * (N * (N - 1) / 2)
  let C : ℝ := (N : ℝ) * ((N : ℝ) + 1)
  let u : SUNDomPart N → ℝ := fun lam =>
    C * (((lam.val ⟨0, by omega⟩ : ℝ) + 1) ^ K * Real.exp (-a * suNCasimir N lam.val))
  have hu : Summable u := (summable_suN_poly_mul_exp_neg_casimir hN K ha).mul_left C
  let g : SUNDomPart N → ℝ → ℂ := fun lam s =>
    (S.dim lam : ℂ) * (Real.exp (-s * S.casimir lam) : ℂ) * S.char lam U
  let g' : SUNDomPart N → ℝ → ℂ := fun lam s =>
    -((S.casimir lam : ℝ) : ℂ) * (S.dim lam : ℂ) * (Real.exp (-s * S.casimir lam) : ℂ) * S.char lam U
  refine hasDerivAt_tsum_of_isPreconnected (u := u) (g := g) (g' := g')
    hu isOpen_Ioi isPreconnected_Ioi ?_ ?_ (Set.mem_Ioi.mpr (half_lt_self ht))
    (hasSum_heatKernelG S ht U).summable (Set.mem_Ioi.mpr (half_lt_self ht))
  · intro lam s _
    have hlin : HasDerivAt (fun r : ℝ => -r * S.casimir lam) (-S.casimir lam) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (S.casimir lam)
    exact ((hlin.exp.ofReal_comp.const_mul (S.dim lam : ℂ)).mul_const (S.char lam U)).congr_deriv
      (by dsimp only [g']; push_cast; ring)
  · intro lam s hs
    set M : ℝ := (lam.val ⟨0, by omega⟩ : ℝ) + 1
    have hdim : (S.dim lam : ℝ) ≤ M ^ (N * (N - 1) / 2) := suNYM2DSystem_dim_le_poly hN lam
    have hcas : suNCasimir N lam.val ≤ C * M ^ 2 := suNCasimir_le_poly hN lam
    have hexp : Real.exp (-s * suNCasimir N lam.val) ≤ Real.exp (-a * suNCasimir N lam.val) :=
      Real.exp_le_exp.mpr (by nlinarith [show a < s from hs, suNCasimir_nonneg hN lam])
    dsimp only [g', u, S]
    change ‖-((suNCasimir N lam.val : ℝ) : ℂ) * ((suNYM2DSystem N hN).dim lam : ℂ) *
        (Real.exp (-s * suNCasimir N lam.val) : ℂ) * (suNYM2DSystem N hN).char lam U‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (suNCasimir_nonneg hN lam),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc suNCasimir N lam.val * ((suNYM2DSystem N hN).dim lam : ℝ) *
          Real.exp (-s * suNCasimir N lam.val) * ‖(suNYM2DSystem N hN).char lam U‖
        ≤ (C * M ^ 2) * M ^ (N * (N - 1) / 2) * Real.exp (-a * suNCasimir N lam.val) *
            M ^ (N * (N - 1) / 2) := by
          have hch : ‖(suNYM2DSystem N hN).char lam U‖ ≤ M ^ (N * (N - 1) / 2) :=
            ((suNYM2DSystem N hN).char_norm_le lam U).trans hdim
          gcongr
      _ = C * (M ^ K * Real.exp (-a * suNCasimir N lam.val)) := by simp only [K, pow_add, two_mul]; ring

lemma suN_weylDenom_mul_heatKernel_eq_tsum {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (φ : Fin N → ℝ) :
    suNFullWeylDenom N φ * heatKernelG (suNYM2DSystem N hN) t (suNTorusProj N φ) =
      ∑' lam : SUNDomPart N,
        ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNAltExp N (suNShiftWeight N lam.val) φ := by
  unfold heatKernelG; rw [← tsum_mul_left]
  refine tsum_congr fun lam => ?_
  change suNFullWeylDenom N φ * (((suNYM2DSystem N hN).dim lam : ℂ) *
      (Real.exp (-t * suNCasimir N lam.val) : ℂ) * (suNYM2DSystem N hN).char lam (suNTorusProj N φ)) = _
  rw [← suNFullWeylDenom_mul_char_proj hN lam φ]; ring

private lemma summable_tsum_suNDirAlt {N : ℕ} (hN : 2 ≤ N) (p : ℕ) {t : ℝ} (ht : 0 < t)
    (w φ : Fin N → ℝ) {B : ℝ} (hw : ∀ k, |w k| ≤ B) :
    Summable (fun lam : SUNDomPart N =>
      ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        suNDirAlt N p (suNShiftWeight N lam.val) w φ) := by
  let C : ℝ := (N.factorial : ℝ) * ((N : ℝ) * ((N : ℝ) + 2) * B) ^ p
  refine Summable.of_norm_bounded
    ((summable_suN_poly_mul_exp_neg_casimir hN (N * (N - 1) / 2 + p) ht).mul_left C) fun lam => ?_
  set M : ℝ := (lam.val ⟨0, by omega⟩ : ℝ) + 1
  have hdim := suNYM2DSystem_dim_le_poly hN lam
  have hdir := norm_suNDirAlt_le hN p lam w φ hw
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ((suNYM2DSystem N hN).dim lam : ℝ) * Real.exp (-t * suNCasimir N lam.val) *
        ‖suNDirAlt N p (suNShiftWeight N lam.val) w φ‖
      ≤ M ^ (N * (N - 1) / 2) * Real.exp (-t * suNCasimir N lam.val) * (C * M ^ p) := by gcongr
    _ = C * (M ^ (N * (N - 1) / 2 + p) * Real.exp (-t * suNCasimir N lam.val)) := by rw [pow_add]; ring

/-- Exact term-by-term `p`-th directional derivative of the `suNDirAlt` series along any direction `w`. -/
theorem hasDerivAt_suN_weylDenom_mul_heatKernel {N : ℕ} (hN : 2 ≤ N) (p : ℕ) {t : ℝ} (ht : 0 < t)
    (w φ : Fin N → ℝ) {B : ℝ} (hw : ∀ k, |w k| ≤ B) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ => ∑' lam : SUNDomPart N,
        ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNDirAlt N p (suNShiftWeight N lam.val) w (fun k => φ k + r * w k))
      (∑' lam : SUNDomPart N,
        ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNDirAlt N (p + 1) (suNShiftWeight N lam.val) w (fun k => φ k + s * w k))
      s := by
  let K : ℕ := N * (N - 1) / 2 + (p + 1)
  let C : ℝ := (N.factorial : ℝ) * ((N : ℝ) * ((N : ℝ) + 2) * B) ^ (p + 1)
  let u : SUNDomPart N → ℝ := fun lam =>
    C * (((lam.val ⟨0, by omega⟩ : ℝ) + 1) ^ K * Real.exp (-t * suNCasimir N lam.val))
  refine hasDerivAt_tsum (u := u) ((summable_suN_poly_mul_exp_neg_casimir hN K ht).mul_left C)
    (fun lam y => (hasDerivAt_suNDirAlt_line N p (suNShiftWeight N lam.val) w φ y).const_mul _)
    (fun lam y => ?_) (summable_tsum_suNDirAlt hN p ht w (fun k => φ k + 0 * w k) hw) s
  set M : ℝ := (lam.val ⟨0, by omega⟩ : ℝ) + 1
  have hdim := suNYM2DSystem_dim_le_poly hN lam
  have hdir := norm_suNDirAlt_le hN (p + 1) lam w (fun k => φ k + y * w k) hw
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ((suNYM2DSystem N hN).dim lam : ℝ) * Real.exp (-t * suNCasimir N lam.val) *
        ‖suNDirAlt N (p + 1) (suNShiftWeight N lam.val) w (fun k => φ k + y * w k)‖
      ≤ M ^ (N * (N - 1) / 2) * Real.exp (-t * suNCasimir N lam.val) * (C * M ^ (p + 1)) := by gcongr
    _ = u lam := by simp only [u, K, pow_add]; ring

/-- Exact term-by-term projected torus Laplacian of `φ ↦ suNFullWeylDenom N φ * K_t(suNTorusProj N φ)`. -/
theorem torusProjectedLaplacian_suN_weylDenom_mul_heatKernel {N : ℕ} (hN : 2 ≤ N)
    {t : ℝ} (ht : 0 < t) (θ : Fin N → ℝ) :
    torusProjectedLaplacian N
        (fun φ => suNFullWeylDenom N φ * heatKernelG (suNYM2DSystem N hN) t (suNTorusProj N φ)) θ =
      ∑' lam : SUNDomPart N,
        ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          torusProjectedLaplacian N (suNAltExp N (suNShiftWeight N lam.val)) θ := by
  let S := suNYM2DSystem N hN
  let F : (Fin N → ℝ) → ℂ := fun φ => suNFullWeylDenom N φ * heatKernelG S t (suNTorusProj N φ)
  have hF_eq := suN_weylDenom_mul_heatKernel_eq_tsum hN t
  have hsingle_b : ∀ j k : Fin N, |(Pi.single j (1 : ℝ) : Fin N → ℝ) k| ≤ 1 := fun j k => by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have hupd_eq : ∀ (φ : Fin N → ℝ) (j : Fin N) (r : ℝ),
      (fun k => (Function.update φ j 0) k + r * (Pi.single j (1 : ℝ) : Fin N → ℝ) k) =
        Function.update φ j r := fun φ j r => by
    funext k; by_cases hk : k = j
    · subst hk; simp only [Function.update_self, Pi.single_eq_same, mul_one, zero_add]
    · simp only [Function.update_of_ne hk, Pi.single_eq_of_ne hk, mul_zero, add_zero]
  have hpart1 : ∀ j : Fin N, partialDeriv j F = fun φ =>
      ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        suNDirAlt N 1 (suNShiftWeight N lam.val) (Pi.single j 1) φ := fun j => by
    funext φ; unfold partialDeriv
    have hd := hasDerivAt_suN_weylDenom_mul_heatKernel hN 0 ht (Pi.single j 1) (Function.update φ j 0)
      (hsingle_b j) (φ j)
    have hfun : (fun r : ℝ => ∑' lam : SUNDomPart N,
        (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNDirAlt N 0 (suNShiftWeight N lam.val) (Pi.single j 1)
            (fun k => Function.update φ j 0 k + r * (Pi.single j (1 : ℝ) : Fin N → ℝ) k)) =
        fun r => F (Function.update φ j r) := funext fun r => by
      dsimp only [F]; rw [hF_eq]; refine tsum_congr fun lam => by rw [suNDirAlt_zero, hupd_eq]
    rw [hfun, hupd_eq, Function.update_eq_self] at hd; exact hd.deriv
  have hpart2 : ∀ j : Fin N, partialDeriv j (partialDeriv j F) θ =
      ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        suNDirAlt N 2 (suNShiftWeight N lam.val) (Pi.single j 1) θ := fun j => by
    rw [hpart1 j]; unfold partialDeriv
    have hd := hasDerivAt_suN_weylDenom_mul_heatKernel hN 1 ht (Pi.single j 1) (Function.update θ j 0)
      (hsingle_b j) (θ j)
    have hfun : (fun r : ℝ => ∑' lam : SUNDomPart N,
        (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNDirAlt N 1 (suNShiftWeight N lam.val) (Pi.single j 1)
            (fun k => Function.update θ j 0 k + r * (Pi.single j (1 : ℝ) : Fin N → ℝ) k)) =
        fun r => ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNDirAlt N 1 (suNShiftWeight N lam.val) (Pi.single j 1) (Function.update θ j r) :=
      funext fun r => tsum_congr fun lam => by rw [hupd_eq]
    rw [hfun, hupd_eq, Function.update_eq_self] at hd; exact hd.deriv
  have hsum1 : sumDeriv F = fun φ =>
      ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        suNDirAlt N 1 (suNShiftWeight N lam.val) (fun _ => 1) φ := by
    funext φ; unfold sumDeriv
    have hd := hasDerivAt_suN_weylDenom_mul_heatKernel hN 0 ht (fun _ => 1) φ (fun _ => by norm_num : ∀ k : Fin N, |(1 : ℝ)| ≤ 1) 0
    have hfun : (fun r : ℝ => ∑' lam : SUNDomPart N,
        (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNDirAlt N 0 (suNShiftWeight N lam.val) (fun _ => 1) (fun k => φ k + r * 1)) =
        fun r => F (fun k => φ k + r) := funext fun r => by
      dsimp only [F]; rw [hF_eq]; refine tsum_congr fun lam => by rw [suNDirAlt_zero]; simp only [mul_one]; rfl
    rw [hfun] at hd; simpa only [zero_mul, add_zero] using hd.deriv
  have hsum2 : sumDeriv (sumDeriv F) θ =
      ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        suNDirAlt N 2 (suNShiftWeight N lam.val) (fun _ => 1) θ := by
    rw [hsum1]; unfold sumDeriv
    have hd := hasDerivAt_suN_weylDenom_mul_heatKernel hN 1 ht (fun _ => 1) θ (fun _ => by norm_num : ∀ k : Fin N, |(1 : ℝ)| ≤ 1) 0
    simp only [mul_one, add_zero] at hd; exact hd.deriv
  change torusProjectedLaplacian N F θ = _
  unfold torusProjectedLaplacian; simp_rw [hpart2, hsum2]
  have hs_part : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Summable (fun lam : SUNDomPart N =>
        (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          suNDirAlt N 2 (suNShiftWeight N lam.val) (Pi.single j 1) θ) := fun j _ =>
    summable_tsum_suNDirAlt hN 2 ht (Pi.single j 1) θ (hsingle_b j)
  have hs_sum := summable_tsum_suNDirAlt hN 2 ht (fun _ => 1) θ (fun _ => by norm_num : ∀ k : Fin N, |(1 : ℝ)| ≤ 1)
  rw [← Summable.tsum_finsetSum hs_part, ← tsum_mul_left,
    ← Summable.tsum_sub (summable_sum hs_part) (hs_sum.mul_left _), ← tsum_mul_left]
  refine tsum_congr fun lam => ?_
  simp_rw [partialDeriv_sq_suNAltExp, sumDeriv_sq_suNAltExp, ← Finset.mul_sum]; ring

/-- **Exact All-`N` Continuum Heat Equation PDE on `SU(N)`:**
for every `N ≥ 2`, every `t > 0`, and every regular torus angle `θ : Fin N → ℝ`
(`suNFullWeylDenom N θ ≠ 0`),
`∂_t K_t(suNTorusProj N θ) = suNRadialLaplacian N (K_t ∘ suNTorusProj N) θ`. -/
theorem suN_heatKernel_solves_heat_equation {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    {θ : Fin N → ℝ} (hreg : suNFullWeylDenom N θ ≠ 0) :
    deriv (fun s : ℝ => heatKernelG (suNYM2DSystem N hN) s (suNTorusProj N θ)) t =
      suNRadialLaplacian N (fun φ => heatKernelG (suNYM2DSystem N hN) t (suNTorusProj N φ)) θ := by
  let S := suNYM2DSystem N hN
  rw [(hasDerivAt_suN_heatKernel_time hN ht (suNTorusProj N θ)).deriv]
  unfold suNRadialLaplacian
  rw [torusProjectedLaplacian_suN_weylDenom_mul_heatKernel hN ht θ]
  have hterm_lap : ∀ lam : SUNDomPart N,
      (1 / suNFullWeylDenom N θ) *
        ((S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          torusProjectedLaplacian N (suNAltExp N (suNShiftWeight N lam.val)) θ) =
      -((suNCasimir N lam.val + suNRhoNormSq N : ℝ) : ℂ) *
        (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        S.char lam (suNTorusProj N θ) := fun lam => by
    rw [torusProjectedLaplacian_suNAltExp N, suNShiftWeight_normSq_eq (by omega) lam.val,
      ← suNFullWeylDenom_mul_char_proj hN lam θ]
    field_simp [hreg]; ring
  rw [← tsum_mul_left, show (fun lam : SUNDomPart N => (1 / suNFullWeylDenom N θ) *
      ((S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        torusProjectedLaplacian N (suNAltExp N (suNShiftWeight N lam.val)) θ)) =
      fun lam => -((suNCasimir N lam.val + suNRhoNormSq N : ℝ) : ℂ) *
        (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        S.char lam (suNTorusProj N θ) from funext hterm_lap]
  have hsum_hk : Summable (fun lam : SUNDomPart N =>
      (suNRhoNormSq N : ℂ) *
        ((S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          S.char lam (suNTorusProj N θ))) :=
    (hasSum_heatKernelG S ht (suNTorusProj N θ)).summable.mul_left _
  have hsum_cas : Summable (fun lam : SUNDomPart N =>
      -((suNCasimir N lam.val + suNRhoNormSq N : ℝ) : ℂ) *
        (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        S.char lam (suNTorusProj N θ)) := by
    let C : ℝ := (N : ℝ) * ((N : ℝ) + 1) + |suNRhoNormSq N|
    refine Summable.of_norm_bounded
      ((summable_suN_poly_mul_exp_neg_casimir hN (2 + 2 * (N * (N - 1) / 2)) ht).mul_left C)
      fun lam => ?_
    set M : ℝ := (lam.val ⟨0, by omega⟩ : ℝ) + 1
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ (by simp [M] : 1 ≤ M)
    have hdim := suNYM2DSystem_dim_le_poly hN lam
    have hcoef : |suNCasimir N lam.val + suNRhoNormSq N| ≤ C * M ^ 2 := by
      calc |suNCasimir N lam.val + suNRhoNormSq N|
          ≤ |suNCasimir N lam.val| + |suNRhoNormSq N| := abs_add_le _ _
        _ = suNCasimir N lam.val + |suNRhoNormSq N| := by rw [abs_of_nonneg (suNCasimir_nonneg hN lam)]
        _ ≤ (N : ℝ) * ((N : ℝ) + 1) * M ^ 2 + |suNRhoNormSq N| * M ^ 2 := by
            nlinarith [suNCasimir_le_poly hN lam, abs_nonneg (suNRhoNormSq N)]
        _ = C * M ^ 2 := by simp only [C]; ring
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc |suNCasimir N lam.val + suNRhoNormSq N| * (S.dim lam : ℝ) *
          Real.exp (-t * suNCasimir N lam.val) * ‖S.char lam (suNTorusProj N θ)‖
        ≤ (C * M ^ 2) * M ^ (N * (N - 1) / 2) * Real.exp (-t * suNCasimir N lam.val) *
            M ^ (N * (N - 1) / 2) := by
          have hch : ‖S.char lam (suNTorusProj N θ)‖ ≤ M ^ (N * (N - 1) / 2) :=
            (S.char_norm_le lam (suNTorusProj N θ)).trans hdim
          gcongr
      _ = C * (M ^ (2 + 2 * (N * (N - 1) / 2)) * Real.exp (-t * suNCasimir N lam.val)) := by
          rw [pow_add, two_mul, pow_add]; ring
  dsimp only
  rw [show heatKernelG (suNYM2DSystem N hN) t (suNTorusProj N θ) =
      ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        S.char lam (suNTorusProj N θ) from rfl,
    ← tsum_mul_left, ← Summable.tsum_add hsum_cas hsum_hk]
  refine tsum_congr fun lam => ?_; push_cast; ring

/-! ### 3. Character Dirac-Delta Initial Condition, `N = 2, 3` Benchmarks, and Master Theorem -/

/-- **Exact All-`N` Character Dirac-Delta Initial Condition (`t → 0⁺`):**
for every `N ≥ 2` and every dominant partition `lam : SUNDomPart N`,
`∫ U, K_t(U) star(χ_lam(U)) ∂μ → χ_lam(1)` as `t → 0⁺`. -/
theorem tendsto_suN_heatKernel_integral_char {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    Tendsto
      (fun t : ℝ =>
        ∫ U : CompactSU N,
          heatKernelG (suNYM2DSystem N hN) t U * star ((suNYM2DSystem N hN).char lam U)
            ∂(suNHaarMeasure N))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((suNYM2DSystem N hN).char lam 1)) := by
  have hlim : Tendsto
      (fun t : ℝ => (suNWeylDimReal N lam.val : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((suNYM2DSystem N hN).char lam 1)) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-t * suNCasimir N lam.val))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-(0 : ℝ) * suNCasimir N lam.val))) :=
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hmul := (tendsto_const_nhds (x := (suNWeylDimReal N lam.val : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp)
    have hval : (suNWeylDimReal N lam.val : ℂ) * (Real.exp (-(0 : ℝ) * suNCasimir N lam.val) : ℂ) =
        (suNYM2DSystem N hN).char lam 1 := by
      rw [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one,
        (suNYM2DSystem N hN).char_one lam, ← Complex.ofReal_natCast, suNYM2DSystem_dim_cast hN lam]
    rwa [hval] at hmul
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (suN_wilsonLoop_area_law hN ht lam).symm

/-- **Exact All-`N` Finite Linear-Combination Dirac-Delta Initial Condition (`t → 0⁺`):**
for every finite linear combination `f(U) = ∑_{lam ∈ F} c(lam) χ_lam(U)` of irreducible
`SU(N)` characters, `∫ U, K_t(U) star(f(U)) ∂μ → star(f(1))` as `t → 0⁺`. -/
theorem tendsto_suN_heatKernel_integral_char_linearComb {N : ℕ} (hN : 2 ≤ N)
    (F : Finset (SUNDomPart N)) (c : SUNDomPart N → ℂ) :
    let f : CompactSU N → ℂ := fun U => ∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam U
    Tendsto
      (fun t : ℝ => ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * star (f U) ∂(suNHaarMeasure N))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (star (f 1))) := by
  intro f
  have hsum_lim : Tendsto
      (fun t : ℝ => ∑ lam ∈ F, star (c lam) *
        ∫ U : CompactSU N,
          heatKernelG (suNYM2DSystem N hN) t U * star ((suNYM2DSystem N hN).char lam U)
            ∂(suNHaarMeasure N))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ lam ∈ F, star (c lam) * (suNYM2DSystem N hN).char lam 1)) :=
    tendsto_finsetSum F fun lam _ =>
      (tendsto_const_nhds (x := star (c lam))).mul (tendsto_suN_heatKernel_integral_char hN lam)
  have htarget : ∑ lam ∈ F, star (c lam) * (suNYM2DSystem N hN).char lam 1 = star (f 1) := by
    simp only [f, star_sum, star_mul']
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [(suNYM2DSystem N hN).char_one lam, Complex.star_def, Complex.conj_natCast, mul_comm]
  rw [htarget] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hint : ∀ lam ∈ F, Integrable
      (fun U : CompactSU N =>
        star (c lam) * (heatKernelG (suNYM2DSystem N hN) t U * star ((suNYM2DSystem N hN).char lam U)))
      (suNHaarMeasure N) := fun lam _ =>
    (continuous_const.mul
      ((continuous_heatKernelG (suNYM2DSystem N hN) ht).mul
        (continuous_star.comp ((suNYM2DSystem N hN).char_cont lam)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrew : (fun U : CompactSU N => heatKernelG (suNYM2DSystem N hN) t U * star (f U)) =
      fun U => ∑ lam ∈ F,
        star (c lam) * (heatKernelG (suNYM2DSystem N hN) t U * star ((suNYM2DSystem N hN).char lam U)) := by
    funext U; simp only [f, star_sum, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, integral_finsetSum F hint]
  exact Finset.sum_congr rfl fun lam _ => (integral_const_mul _ _).symm

/-- Concrete `N = 2, 3` non-vacuity benchmarks: `suNRhoNormSq 2 = 1 / 4`, `suNRhoNormSq 3 = 1`,
explicit regular torus points (`suNFullWeylDenom ≠ 0`), and verified heat equations at those points. -/
theorem suN_heat_equation_sanity_2_3 {t : ℝ} (ht : 0 < t) :
    suNRhoNormSq 2 = 1 / 4 ∧
    suNRhoNormSq 3 = 1 ∧
    suNFullWeylDenom 2 ![Real.pi / 2, -(Real.pi / 2)] ≠ 0 ∧
    suNFullWeylDenom 3 ![Real.pi / 2, 0, -(Real.pi / 2)] ≠ 0 ∧
    deriv (fun s : ℝ =>
        heatKernelG (suNYM2DSystem 2 (by norm_num)) s
          (suNTorusProj 2 ![Real.pi / 2, -(Real.pi / 2)])) t =
      suNRadialLaplacian 2
        (fun φ => heatKernelG (suNYM2DSystem 2 (by norm_num)) t (suNTorusProj 2 φ))
        ![Real.pi / 2, -(Real.pi / 2)] ∧
    deriv (fun s : ℝ =>
        heatKernelG (suNYM2DSystem 3 (by norm_num)) s
          (suNTorusProj 3 ![Real.pi / 2, 0, -(Real.pi / 2)])) t =
      suNRadialLaplacian 3
        (fun φ => heatKernelG (suNYM2DSystem 3 (by norm_num)) t (suNTorusProj 3 φ))
        ![Real.pi / 2, 0, -(Real.pi / 2)] := by
  have hnegi : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hreg2 : suNFullWeylDenom 2 ![Real.pi / 2, -(Real.pi / 2)] ≠ 0 := by
    have havg : suNAngleAvg 2 ![Real.pi / 2, -(Real.pi / 2)] = 0 := by
      simp [suNAngleAvg, Fin.sum_univ_two]
    have hang : suNAngle 2 (suNTorusProjAngles 2 ![Real.pi / 2, -(Real.pi / 2)]) =
        ![Real.pi / 2, -(Real.pi / 2)] := funext fun i => by
      rw [suNAngle_suNTorusProjAngles (by omega), havg, sub_zero]
    have hval : suNFullWeylDenom 2 ![Real.pi / 2, -(Real.pi / 2)] = 2 * Complex.I := by
      unfold suNFullWeylDenom; rw [← hang, suNFullWeylAlt_eq_lie_suNWeylAlt]
      change EverythingIsALie.CompactLie.suNWeylDenom 2 (suNTorusProjAngles 2 _) = _
      rw [suNWeylDenom_eq_vandermonde]
      have hd : ∀ i : Fin 2, suNTorusDiag 2 (suNTorusProjAngles 2 ![Real.pi / 2, -(Real.pi / 2)]) i =
          (![Complex.I, -Complex.I] : Fin 2 → ℂ) i := fun i => by
        change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle 2 (suNTorusProjAngles 2 _) i : ℂ) * Complex.I) = _
        rw [hang]; fin_cases i
        · simp [Complex.exp_pi_div_two_mul_I]
        · simp [hnegi]
      simp_rw [Finset.prod_filter, hd]; simp [Fin.prod_univ_two]; ring
    rw [hval]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hreg3 : suNFullWeylDenom 3 ![Real.pi / 2, 0, -(Real.pi / 2)] ≠ 0 := by
    have havg : suNAngleAvg 3 ![Real.pi / 2, 0, -(Real.pi / 2)] = 0 := by
      simp [suNAngleAvg, Fin.sum_univ_three]
    have hang : suNAngle 3 (suNTorusProjAngles 3 ![Real.pi / 2, 0, -(Real.pi / 2)]) =
        ![Real.pi / 2, 0, -(Real.pi / 2)] := funext fun i => by
      rw [suNAngle_suNTorusProjAngles (by omega), havg, sub_zero]
    have hval : suNFullWeylDenom 3 ![Real.pi / 2, 0, -(Real.pi / 2)] = -4 * Complex.I := by
      unfold suNFullWeylDenom; rw [← hang, suNFullWeylAlt_eq_lie_suNWeylAlt]
      change EverythingIsALie.CompactLie.suNWeylDenom 3 (suNTorusProjAngles 3 _) = _
      rw [suNWeylDenom_eq_vandermonde]
      have hd : ∀ i : Fin 3, suNTorusDiag 3 (suNTorusProjAngles 3 ![Real.pi / 2, 0, -(Real.pi / 2)]) i =
          (![Complex.I, 1, -Complex.I] : Fin 3 → ℂ) i := fun i => by
        change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle 3 (suNTorusProjAngles 3 _) i : ℂ) * Complex.I) = _
        rw [hang]; fin_cases i
        · simp [Complex.exp_pi_div_two_mul_I]
        · simp
        · simp [hnegi]
      simp_rw [Finset.prod_filter, hd]; simp [Fin.prod_univ_three]
      linear_combination 2 * Complex.I * Complex.I_sq
    rw [hval]; exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact ⟨by rw [suNRhoNormSq_eq]; norm_num, by rw [suNRhoNormSq_eq]; norm_num, hreg2, hreg3,
    suN_heatKernel_solves_heat_equation (by norm_num) ht hreg2,
    suN_heatKernel_solves_heat_equation (by norm_num) ht hreg3⟩

/-- **Master Theorem for the All-`N` (`N ≥ 2`) Continuum Bi-Invariant Radial Laplace–Beltrami Heat
Equation on `SU(N)`:**
bundles the Weyl-vector norm identity `suNRhoNormSq N = N (N² - 1) / 24`, the exact torus
character Weyl bridge, the exact radial Laplace–Beltrami eigenfunction equation on every
irreducible `SU(N)` character, the exact continuum heat equation PDE
`∂_t K_t = Δ_{SU(N)} K_t` at every regular torus point for all `t > 0`, and the exact character
and finite-linear-combination Dirac-delta initial conditions as `t → 0⁺`. -/
theorem yang_mills_2d_suN_heat_equation_master {N : ℕ} (hN : 2 ≤ N) :
    suNRhoNormSq N = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 24 ∧
    (∀ (lam : SUNDomPart N) (θ : Fin N → ℝ), ∑ j : Fin N, θ j = 0 →
      (suNYM2DSystem N hN).char lam (suNTorusProj N θ) * suNFullWeylDenom N θ =
        suNFullWeylAlt N (fun j => lam.val j + suNRho N j) θ) ∧
    (∀ (lam : SUNDomPart N) (θ : Fin N → ℝ), suNFullWeylDenom N θ ≠ 0 →
      suNRadialLaplacian N (fun φ => (suNYM2DSystem N hN).char lam (suNTorusProj N φ)) θ =
        -(suNCasimir N lam.val : ℂ) * (suNYM2DSystem N hN).char lam (suNTorusProj N θ)) ∧
    (∀ (t : ℝ) (θ : Fin N → ℝ), 0 < t → suNFullWeylDenom N θ ≠ 0 →
      deriv (fun s : ℝ => heatKernelG (suNYM2DSystem N hN) s (suNTorusProj N θ)) t =
        suNRadialLaplacian N (fun φ => heatKernelG (suNYM2DSystem N hN) t (suNTorusProj N φ)) θ) ∧
    (∀ lam : SUNDomPart N,
      Tendsto
        (fun t : ℝ =>
          ∫ U : CompactSU N,
            heatKernelG (suNYM2DSystem N hN) t U * star ((suNYM2DSystem N hN).char lam U)
              ∂(suNHaarMeasure N))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((suNYM2DSystem N hN).char lam 1))) ∧
    (∀ (F : Finset (SUNDomPart N)) (c : SUNDomPart N → ℂ),
      let f : CompactSU N → ℂ := fun U => ∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam U
      Tendsto
        (fun t : ℝ => ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * star (f U) ∂(suNHaarMeasure N))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (star (f 1)))) :=
  ⟨suNRhoNormSq_eq N,
   fun lam _ hsum => suN_char_mul_weylDenom_eq hN lam hsum,
   fun lam _ hreg => suNRadialLaplacian_char hN lam hreg,
   fun _ _ ht hreg => suN_heatKernel_solves_heat_equation hN ht hreg,
   fun lam => tendsto_suN_heatKernel_integral_char hN lam,
   fun F c => tendsto_suN_heatKernel_integral_char_linearComb hN F c⟩

end
end EverythingIsALie.YangMills2D.SUN
