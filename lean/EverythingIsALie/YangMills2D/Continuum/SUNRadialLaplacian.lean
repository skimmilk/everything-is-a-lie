/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SUNMigdalWittenInstance

/-!
# All-`N` (`N ≥ 2`) `SU(N)` Projected Maximal Torus, Alternating Weyl Sums, and Radial Laplace–Beltrami Operator

Establishes the differential-operator and character-eigenfunction layer on the maximal torus of
`CompactSU N` for every `N ≥ 2`:

1. **Smooth projected maximal torus `suNTorusProj`, full-angle alternating Weyl sum
   `suNFullWeylAlt`, and Weyl denominator `suNFullWeylDenom`:**
   embeds `φ : Fin N → ℝ` into `CompactSU N` via `diag(exp(i (φ_j - (1 / N) ∑_k φ_k)))`,
   and bridges `suNGroupIrrep_torus_weyl_character` to all `φ : Fin N → ℝ` via the shifted
   mean-centered weight `suNShiftWeight N lam`.
2. **Exact bi-invariant radial Laplace–Beltrami operator `suNRadialLaplacian N`:**
   proves the exact projected-Laplacian eigenvalue identity on `suNAltExp` and `suNFullWeylAlt`,
   the exact Weyl-vector norm identity `suNRhoNormSq N = N (N² - 1) / 24`, the exact Casimir
   shift identity, and the character eigenfunction theorem
   `suNRadialLaplacian N (χ_lam ∘ suNTorusProj N) θ = -suNCasimir N lam.val * χ_lam(suNTorusProj N θ)`
   at every regular torus point (`suNFullWeylDenom N θ ≠ 0`).
-/

namespace EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real BigOperators
open EverythingIsALie.Lie
open EverythingIsALie.YangMills2D.CompactGroup

noncomputable section

/-! ### 1. Projected Maximal Torus, Alternating Weyl Sums, and Torus Character Bridge -/

/-- Mean angle `(1 / N) ∑_j φ_j` of an `N`-tuple of torus coordinates `φ : Fin N → ℝ`. -/
def suNAngleAvg (N : ℕ) (φ : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, φ j) / (N : ℝ)

/-- Zero-sum projection of `φ : Fin N → ℝ` onto the `(N - 1)`-dimensional maximal torus coordinates. -/
def suNTorusProjAngles (N : ℕ) (φ : Fin N → ℝ) : Fin (N - 1) → ℝ :=
  fun k => φ ⟨k.1, by omega⟩ - suNAngleAvg N φ

/-- Smooth maximal-torus map `(Fin N → ℝ) → CompactSU N` sending `φ` to
`diag(exp(i (φ_j - (1 / N) ∑_k φ_k)))`, invariant under uniform shifts `φ ↦ φ + s · 1`. -/
def suNTorusProj (N : ℕ) (φ : Fin N → ℝ) : CompactSU N :=
  suNTorus N (suNTorusProjAngles N φ)

lemma suNAngle_suNTorusProjAngles {N : ℕ} (hN : 1 ≤ N) (φ : Fin N → ℝ) (i : Fin N) :
    suNAngle N (suNTorusProjAngles N φ) i = φ i - suNAngleAvg N φ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold suNAngle
  by_cases hi : i.1 < N - 1
  · simp [hi, suNTorusProjAngles]
  · rw [dif_neg hi]
    have hiL : i = ⟨N - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
    have hsum0 : ∑ j : Fin N, (φ j - suNAngleAvg N φ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, suNAngleAvg, mul_div_cancel₀ _ hN0, sub_self]
    have hsplit : ∑ j : Fin N, (φ j - suNAngleAvg N φ) =
        (∑ k : Fin (N - 1), suNTorusProjAngles N φ k) + (φ ⟨N - 1, by omega⟩ - suNAngleAvg N φ) := by
      cases N with
      | zero => omega
      | succ m => rw [Fin.sum_univ_castSucc]; rfl
    rw [hiL]; linarith

lemma suNTorusProj_add_const {N : ℕ} (hN : 1 ≤ N) (φ : Fin N → ℝ) (s : ℝ) :
    suNTorusProj N (fun k => φ k + s) = suNTorusProj N φ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg : suNAngleAvg N (fun k => φ k + s) = suNAngleAvg N φ + s := by
    unfold suNAngleAvg
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hN0]
  unfold suNTorusProj; congr 1; funext k; simp [suNTorusProjAngles, havg]

/-- General alternating exponential sum `∑_{σ ∈ S_N} sgn(σ) exp(i ∑_j v_j φ_{σ(j)})` for real weights `v`. -/
def suNAltExp (N : ℕ) (v φ : Fin N → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    Complex.exp (Complex.I * ∑ j : Fin N, ((v j * φ (σ j) : ℝ) : ℂ))

/-- Full-angle alternating Weyl numerator `suNFullWeylAlt N μ θ` for `μ : Fin N → ℕ` and `θ : Fin N → ℝ`. -/
def suNFullWeylAlt (N : ℕ) (μ : Fin N → ℕ) (θ : Fin N → ℝ) : ℂ :=
  suNAltExp N (fun j => (μ j : ℝ)) θ

/-- Full-angle Weyl denominator `suNFullWeylDenom N θ := suNFullWeylAlt N (suNRho N) θ`. -/
def suNFullWeylDenom (N : ℕ) (θ : Fin N → ℝ) : ℂ :=
  suNFullWeylAlt N (suNRho N) θ

/-- Shifted mean-centered weight `lam_j + ρ_j - (1 / N) ∑_k lam_k` governing `Δ(φ) χ_lam(suNTorusProj N φ)`. -/
def suNShiftWeight (N : ℕ) (lam : Fin N → ℕ) (j : Fin N) : ℝ :=
  (lam j : ℝ) + (suNRho N j : ℝ) - suNPartAvg N lam

lemma suNFullWeylAlt_eq_lie_suNWeylAlt (N : ℕ) (μ : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    suNFullWeylAlt N μ (suNAngle N θ) = EverythingIsALie.CompactLie.suNWeylAlt N μ θ := by
  unfold suNFullWeylAlt suNAltExp EverythingIsALie.CompactLie.suNWeylAlt
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ fun σ => ?_
  have hsgn : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := by
    rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin N, (((μ j : ℝ) * suNAngle N θ (σ j) : ℝ) : ℂ)) =
    ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℂ) *
      ∏ i : Fin N, Complex.exp (((μ (σ⁻¹ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)
  rw [hsgn, ← Complex.exp_sum]; congr 2; rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (Equiv.sum_comp σ (fun i => ((μ (σ⁻¹ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I))
  rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j]
  simp only [Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

lemma suNAltExp_sub_const (N : ℕ) (v φ : Fin N → ℝ) (c : ℝ) :
    suNAltExp N v (fun k => φ k - c) =
      Complex.exp (-Complex.I * ((c * ∑ j : Fin N, v j : ℝ) : ℂ)) * suNAltExp N v φ := by
  unfold suNAltExp; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, ← Complex.exp_add]; congr 2
  have hsum : ∑ j : Fin N, ((v j * (φ (σ j) - c) : ℝ) : ℂ) =
      (∑ j : Fin N, ((v j * φ (σ j) : ℝ) : ℂ)) - ((c * ∑ j : Fin N, v j : ℝ) : ℂ) := by
    simp only [mul_sub, Complex.ofReal_sub, Finset.sum_sub_distrib, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

/-- Global torus Weyl character identity for every `N ≥ 2`, `lam : SUNDomPart N`, and `φ : Fin N → ℝ`:
`suNFullWeylDenom N φ * (suNYM2DSystem N hN).char lam (suNTorusProj N φ) = suNAltExp N (suNShiftWeight N lam.val) φ`. -/
theorem suNFullWeylDenom_mul_char_proj {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (φ : Fin N → ℝ) :
    suNFullWeylDenom N φ * (suNYM2DSystem N hN).char lam (suNTorusProj N φ) =
      suNAltExp N (suNShiftWeight N lam.val) φ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchar := suNGroupIrrep_torus_weyl_character hN lam.val (lam.dom hN) (suNTorusProjAngles N φ)
  have hfun : suNAngle N (suNTorusProjAngles N φ) = fun k => φ k - suNAngleAvg N φ :=
    funext (suNAngle_suNTorusProjAngles (by omega) φ)
  have hden : EverythingIsALie.CompactLie.suNWeylDenom N (suNTorusProjAngles N φ) =
      Complex.exp (-Complex.I * ((suNAngleAvg N φ * ∑ j : Fin N, (suNRho N j : ℝ) : ℝ) : ℂ)) *
        suNFullWeylDenom N φ := by
    unfold EverythingIsALie.CompactLie.suNWeylDenom
    rw [← suNFullWeylAlt_eq_lie_suNWeylAlt, hfun]
    exact suNAltExp_sub_const N (fun j => (suNRho N j : ℝ)) φ (suNAngleAvg N φ)
  have hnum : EverythingIsALie.CompactLie.suNWeylAlt N (fun i => lam.val i + (N - 1 - i.1)) (suNTorusProjAngles N φ) =
      Complex.exp (-Complex.I * ((suNAngleAvg N φ * ∑ j : Fin N, (suNRho N j : ℝ) : ℝ) : ℂ)) *
        suNAltExp N (suNShiftWeight N lam.val) φ := by
    rw [← suNFullWeylAlt_eq_lie_suNWeylAlt, hfun]; unfold suNFullWeylAlt suNAltExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]; congr 2
    have hφσ : ∑ j : Fin N, φ (σ j) = (N : ℝ) * suNAngleAvg N φ := by
      rw [Equiv.sum_comp σ φ, suNAngleAvg, mul_div_cancel₀ _ hN0]
    have hsumR : ∑ j : Fin N, ((lam.val j + (N - 1 - j.1) : ℕ) : ℝ) * (φ (σ j) - suNAngleAvg N φ) =
        -(suNAngleAvg N φ * ∑ j : Fin N, (suNRho N j : ℝ)) +
          ∑ j : Fin N, suNShiftWeight N lam.val j * φ (σ j) := by
      have h1 : ∑ j : Fin N, ((lam.val j + (N - 1 - j.1) : ℕ) : ℝ) * (φ (σ j) - suNAngleAvg N φ) =
          (∑ j : Fin N, ((lam.val j : ℝ) + (suNRho N j : ℝ)) * φ (σ j)) -
            suNAngleAvg N φ * ((∑ j : Fin N, (lam.val j : ℝ)) + ∑ j : Fin N, (suNRho N j : ℝ)) := by
        simp only [Nat.cast_add, suNRho, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_add_distrib]; ring
      have h2 : ∑ j : Fin N, suNShiftWeight N lam.val j * φ (σ j) =
          (∑ j : Fin N, ((lam.val j : ℝ) + (suNRho N j : ℝ)) * φ (σ j)) -
            suNAngleAvg N φ * ∑ j : Fin N, (lam.val j : ℝ) := by
        simp only [suNShiftWeight, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hφσ, suNPartAvg]
        field_simp [hN0]
      linarith
    have hsumC : ∑ j : Fin N, ((((lam.val j + (N - 1 - j.1) : ℕ) : ℝ) * (φ (σ j) - suNAngleAvg N φ) : ℝ) : ℂ) =
        -((suNAngleAvg N φ * ∑ j : Fin N, (suNRho N j : ℝ) : ℝ) : ℂ) +
          ∑ j : Fin N, ((suNShiftWeight N lam.val j * φ (σ j) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Complex.ofReal_add]
      exact congrArg ((↑) : ℝ → ℂ) hsumR
    rw [hsumC]; ring
  have hchar' : EverythingIsALie.CompactLie.suNWeylDenom N (suNTorusProjAngles N φ) *
      (suNYM2DSystem N hN).char lam (suNTorusProj N φ) =
      EverythingIsALie.CompactLie.suNWeylAlt N (fun i => lam.val i + (N - 1 - i.1)) (suNTorusProjAngles N φ) :=
    hchar
  rw [hden, hnum, mul_assoc] at hchar'
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hchar'

/-- Exact torus character bridge on the zero-sum Cartan hyperplane `∑ j, θ j = 0`:
`(suNYM2DSystem N hN).char lam (suNTorusProj N θ) * suNFullWeylDenom N θ = suNFullWeylAlt N (lam + ρ) θ`. -/
theorem suN_char_mul_weylDenom_eq {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {θ : Fin N → ℝ} (hsum : ∑ j : Fin N, θ j = 0) :
    (suNYM2DSystem N hN).char lam (suNTorusProj N θ) * suNFullWeylDenom N θ =
      suNFullWeylAlt N (fun j => lam.val j + suNRho N j) θ := by
  rw [mul_comm, suNFullWeylDenom_mul_char_proj hN lam θ]
  unfold suNFullWeylAlt suNAltExp
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 3
  have hσ : ∑ j : Fin N, θ (σ j) = 0 := (Equiv.sum_comp σ θ).trans hsum
  have hR : ∑ j : Fin N, suNShiftWeight N lam.val j * θ (σ j) =
      ∑ j : Fin N, ((lam.val j + suNRho N j : ℕ) : ℝ) * θ (σ j) := by
    simp only [suNShiftWeight, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hσ,
      mul_zero, sub_zero, Nat.cast_add]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hR]

/-! ### 2. Exact Radial Bi-Invariant Laplace–Beltrami Operator and Character Eigenfunctions -/

/-- Partial derivative along coordinate `j : Fin N` at `θ : Fin N → ℝ`. -/
def partialDeriv {N : ℕ} (j : Fin N) (g : (Fin N → ℝ) → ℂ) (θ : Fin N → ℝ) : ℂ :=
  deriv (fun s : ℝ => g (Function.update θ j s)) (θ j)

/-- Central directional derivative along `(1, …, 1) ∈ ℝ^N` at `θ : Fin N → ℝ`. -/
def sumDeriv {N : ℕ} (g : (Fin N → ℝ) → ℂ) (θ : Fin N → ℝ) : ℂ :=
  deriv (fun s : ℝ => g (fun k => θ k + s)) 0

/-- Projected flat Laplacian `(1 / 2) (∑_j ∂_j² - (1 / N) D_1²)` on `SU(N)` torus functions. -/
def torusProjectedLaplacian (N : ℕ) (g : (Fin N → ℝ) → ℂ) (θ : Fin N → ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ((∑ j : Fin N, partialDeriv j (partialDeriv j g) θ) -
      (1 / (N : ℂ)) * sumDeriv (sumDeriv g) θ)

/-- Squared norm `‖ρ‖² = (1 / 2) (∑ ρ_j² - (∑ ρ_j)² / N) = N (N² - 1) / 24` of the `SU(N)` Weyl vector. -/
def suNRhoNormSq (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ j : Fin N, (suNRho N j : ℝ) ^ 2) - ((∑ j : Fin N, (suNRho N j : ℝ)) ^ 2) / (N : ℝ))

/-- Exact radial bi-invariant Laplace–Beltrami operator on `SU(N)` at regular torus angles `θ`:
`(Δ_{SU(N)} f)(θ) = (1 / Δ(θ)) · (torusProjectedLaplacian N (Δ · f) θ) + ‖ρ‖² f(θ)`. -/
def suNRadialLaplacian (N : ℕ) (f : (Fin N → ℝ) → ℂ) (θ : Fin N → ℝ) : ℂ :=
  (1 / suNFullWeylDenom N θ) *
      torusProjectedLaplacian N (fun φ => suNFullWeylDenom N φ * f φ) θ +
    (suNRhoNormSq N : ℂ) * f θ

/-- `p`-th directional derivative of `suNAltExp N v` along direction `w : Fin N → ℝ`. -/
def suNDirAlt (N p : ℕ) (v w φ : Fin N → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (Complex.I * ((∑ k : Fin N, v k * w (σ k) : ℝ) : ℂ)) ^ p *
    Complex.exp (Complex.I * ∑ k : Fin N, ((v k * φ (σ k) : ℝ) : ℂ))

lemma suNDirAlt_zero (N : ℕ) (v w φ : Fin N → ℝ) :
    suNDirAlt N 0 v w φ = suNAltExp N v φ := by
  simp [suNDirAlt, suNAltExp]

lemma hasDerivAt_suNDirAlt_line (N p : ℕ) (v w φ : Fin N → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => suNDirAlt N p v w (fun k => φ k + r * w k))
      (suNDirAlt N (p + 1) v w (fun k => φ k + s * w k)) s := by
  unfold suNDirAlt
  refine HasDerivAt.fun_sum fun σ _ => ?_
  set a : ℝ := ∑ k : Fin N, v k * φ (σ k)
  set b : ℝ := ∑ k : Fin N, v k * w (σ k)
  have harg : ∀ r : ℝ,
      Complex.I * ∑ k : Fin N, ((v k * (φ (σ k) + r * w (σ k)) : ℝ) : ℂ) =
        Complex.I * ((a : ℂ) + (r : ℂ) * (b : ℂ)) := fun r => by
    congr 1; rw [← Complex.ofReal_sum]
    have hR : ∑ k : Fin N, v k * (φ (σ k) + r * w (σ k)) = a + r * b := by
      simp only [a, b, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hR]; push_cast; rfl
  simp_rw [harg]
  have hlin : HasDerivAt (fun r : ℝ => Complex.I * ((a : ℂ) + (r : ℂ) * (b : ℂ)))
      (Complex.I * (b : ℂ)) s := by
    have h1 : HasDerivAt (fun r : ℝ => (a : ℂ) + (r : ℂ) * (b : ℂ)) (1 * (b : ℂ)) s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (b : ℂ)).const_add (a : ℂ)
    simpa [one_mul] using h1.const_mul Complex.I
  exact (hlin.cexp.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ) * (Complex.I * (b : ℂ)) ^ p)).congr_deriv
    (by rw [pow_succ]; ring)

lemma hasDerivAt_suNDirAlt_update (N p : ℕ) (v φ : Fin N → ℝ) (j : Fin N) (s : ℝ) :
    HasDerivAt (fun r : ℝ => suNDirAlt N p v (Pi.single j 1) (Function.update φ j r))
      (suNDirAlt N (p + 1) v (Pi.single j 1) (Function.update φ j s)) s := by
  have hupd : ∀ r : ℝ, Function.update φ j r =
      fun k => (Function.update φ j 0) k + r * (Pi.single j (1 : ℝ) : Fin N → ℝ) k := fun r => by
    funext k
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self, Pi.single_eq_same, mul_one, zero_add]
    · simp only [Function.update_of_ne hk, Pi.single_eq_of_ne hk, mul_zero, add_zero]
  have heq : (fun r : ℝ => suNDirAlt N p v (Pi.single j 1) (Function.update φ j r)) =
      fun r => suNDirAlt N p v (Pi.single j 1)
        (fun k => (Function.update φ j 0) k + r * (Pi.single j (1 : ℝ) : Fin N → ℝ) k) :=
    funext fun r => congrArg _ (hupd r)
  rw [heq, hupd s]
  exact hasDerivAt_suNDirAlt_line N p v (Pi.single j 1) (Function.update φ j 0) s

private lemma dot_single_perm {N : ℕ} (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    ∑ k : Fin N, v k * (Pi.single j (1 : ℝ) : Fin N → ℝ) (σ k) = v (σ⁻¹ j) := by
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j, Pi.single_eq_same, mul_one]
  · intro k _ hk
    have hne : σ k ≠ j := fun h => hk ((Equiv.eq_symm_apply σ).mpr h)
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma partialDeriv_sq_suNAltExp (N : ℕ) (v θ : Fin N → ℝ) (j : Fin N) :
    partialDeriv j (partialDeriv j (suNAltExp N v)) θ = suNDirAlt N 2 v (Pi.single j 1) θ := by
  have h1 : partialDeriv j (suNAltExp N v) = suNDirAlt N 1 v (Pi.single j 1) := by
    funext φ; unfold partialDeriv
    have h := hasDerivAt_suNDirAlt_update N 0 v φ j (φ j)
    simp_rw [suNDirAlt_zero] at h; simpa [Function.update_eq_self] using h.deriv
  rw [h1]; unfold partialDeriv
  simpa [Function.update_eq_self] using (hasDerivAt_suNDirAlt_update N 1 v θ j (θ j)).deriv

lemma sumDeriv_sq_suNAltExp (N : ℕ) (v θ : Fin N → ℝ) :
    sumDeriv (sumDeriv (suNAltExp N v)) θ = suNDirAlt N 2 v (fun _ => 1) θ := by
  have h1 : sumDeriv (suNAltExp N v) = suNDirAlt N 1 v (fun _ => 1) := by
    funext φ; unfold sumDeriv
    have h := hasDerivAt_suNDirAlt_line N 0 v (fun _ => 1) φ 0
    simp_rw [suNDirAlt_zero, mul_one] at h; simpa using h.deriv
  rw [h1]; unfold sumDeriv
  have h := hasDerivAt_suNDirAlt_line N 1 v (fun _ => 1) θ 0
  simp_rw [mul_one] at h; simpa using h.deriv

/-- Exact projected Laplacian eigenvalue identity for `suNAltExp N v` with arbitrary real weights `v`. -/
theorem torusProjectedLaplacian_suNAltExp (N : ℕ) (v θ : Fin N → ℝ) :
    torusProjectedLaplacian N (suNAltExp N v) θ =
      -(((1 / 2 : ℝ) * ((∑ j : Fin N, v j ^ 2) - ((∑ j : Fin N, v j) ^ 2) / (N : ℝ)) : ℝ) : ℂ) *
        suNAltExp N v θ := by
  have hlap_part : ∑ j : Fin N, partialDeriv j (partialDeriv j (suNAltExp N v)) θ =
      -(((∑ j : Fin N, v j ^ 2 : ℝ) : ℂ)) * suNAltExp N v θ := by
    simp_rw [partialDeriv_sq_suNAltExp]; unfold suNDirAlt suNAltExp
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [dot_single_perm, mul_pow, Complex.I_sq, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsq : ∑ i : Fin N, ((v (σ⁻¹ i) : ℂ) ^ 2) = ((∑ j : Fin N, v j ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; simp only [Complex.ofReal_pow]
      exact Equiv.sum_comp σ⁻¹ (fun j => (v j : ℂ) ^ 2)
    rw [hsq]; ring
  have hlap_sum : sumDeriv (sumDeriv (suNAltExp N v)) θ =
      -(((∑ j : Fin N, v j : ℝ) ^ 2 : ℝ) : ℂ) * suNAltExp N v θ := by
    rw [sumDeriv_sq_suNAltExp]; unfold suNDirAlt suNAltExp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [mul_one, mul_pow, Complex.I_sq, Complex.ofReal_pow]; ring
  unfold torusProjectedLaplacian; rw [hlap_part, hlap_sum]; push_cast; ring

/-- Exact projected Laplacian eigenvalue identity on `suNFullWeylAlt N μ` for any `μ : Fin N → ℕ`. -/
theorem torusProjectedLaplacian_suNFullWeylAlt (N : ℕ) (μ : Fin N → ℕ) (θ : Fin N → ℝ) :
    torusProjectedLaplacian N (suNFullWeylAlt N μ) θ =
      -(((1 / 2 : ℝ) *
        ((∑ j : Fin N, (μ j : ℝ) ^ 2) - ((∑ j : Fin N, (μ j : ℝ)) ^ 2) / (N : ℝ)) : ℝ) : ℂ) *
        suNFullWeylAlt N μ θ :=
  torusProjectedLaplacian_suNAltExp N (fun j => (μ j : ℝ)) θ

private lemma sum_range_nat_real' (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

private lemma sum_range_sq_real (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (i : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

private lemma sum_fin_suNRho_eq_range (N : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin N, f (suNRho N j) = ∑ k ∈ Finset.range N, f k := by
  refine Finset.sum_bij (fun (j : Fin N) _ => N - 1 - j.1)
    (fun j _ => Finset.mem_range.mpr (by have := j.isLt; omega))
    (fun j₁ _ j₂ _ h => Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega))
    (fun k hk => ⟨⟨N - 1 - k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_univ _, by have := Finset.mem_range.mp hk; dsimp; omega⟩)
    (fun _ _ => rfl)

lemma suNRho_sum (N : ℕ) :
    ∑ j : Fin N, (suNRho N j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  rw [sum_fin_suNRho_eq_range N (fun k => (k : ℝ))]; linarith [sum_range_nat_real' N]

lemma suNRho_sq_sum (N : ℕ) :
    ∑ j : Fin N, (suNRho N j : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  rw [sum_fin_suNRho_eq_range N (fun k => (k : ℝ) ^ 2)]; linarith [sum_range_sq_real N]

/-- Exact closed form of the `SU(N)` Weyl-vector norm squared: `suNRhoNormSq N = N (N² - 1) / 24`. -/
theorem suNRhoNormSq_eq (N : ℕ) :
    suNRhoNormSq N = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 24 := by
  unfold suNRhoNormSq; rw [suNRho_sq_sum, suNRho_sum]
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hN0R : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    field_simp [hN0R]; ring

/-- Exact Casimir shift identity:
`(1 / 2) (∑ (lam_j + ρ_j)² - (∑ (lam_j + ρ_j))² / N) - suNRhoNormSq N = suNCasimir N lam`. -/
theorem suNCasimir_eq_shifted_normSq_sub_rho {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℕ) :
    (1 / 2 : ℝ) *
      ((∑ j : Fin N, ((lam j : ℝ) + (suNRho N j : ℝ)) ^ 2) -
        ((∑ j : Fin N, ((lam j : ℝ) + (suNRho N j : ℝ))) ^ 2) / (N : ℝ)) -
      suNRhoNormSq N = suNCasimir N lam := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ∑ j : Fin N, ((lam j : ℝ) + (suNRho N j : ℝ)) ^ 2 =
      (∑ j : Fin N, (lam j : ℝ) ^ 2) + 2 * (∑ j : Fin N, (lam j : ℝ) * (suNRho N j : ℝ)) +
        ∑ j : Fin N, (suNRho N j : ℝ) ^ 2 := by
    have hpt : ∀ j : Fin N, ((lam j : ℝ) + (suNRho N j : ℝ)) ^ 2 =
        (lam j : ℝ) ^ 2 + 2 * ((lam j : ℝ) * (suNRho N j : ℝ)) + (suNRho N j : ℝ) ^ 2 := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin : ∑ j : Fin N, (lam j : ℝ) * ((lam j : ℝ) + (N : ℝ) + 1 - 2 * ((j.1 : ℝ) + 1)) =
      (∑ j : Fin N, (lam j : ℝ) ^ 2) +
        2 * (∑ j : Fin N, (lam j : ℝ) * (suNRho N j : ℝ)) -
        ((N : ℝ) - 1) * (∑ j : Fin N, (lam j : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrho : (suNRho N j : ℝ) = (N : ℝ) - 1 - (j.1 : ℝ) := by
      unfold suNRho
      rw [show N - 1 - j.1 = N - (j.1 + 1) by omega, Nat.cast_sub j.isLt, Nat.cast_succ]; ring
    rw [hrho]; ring
  unfold suNRhoNormSq suNCasimir
  rw [hsq, Finset.sum_add_distrib, hlin, suNRho_sum]
  field_simp [hN0]; ring

lemma suNShiftWeight_normSq_eq {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℕ) :
    (1 / 2 : ℝ) *
      ((∑ j : Fin N, suNShiftWeight N lam j ^ 2) -
        ((∑ j : Fin N, suNShiftWeight N lam j) ^ 2) / (N : ℝ)) =
      suNCasimir N lam + suNRhoNormSq N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift : (∑ j : Fin N, suNShiftWeight N lam j ^ 2) -
      ((∑ j : Fin N, suNShiftWeight N lam j) ^ 2) / (N : ℝ) =
      (∑ j : Fin N, ((lam j : ℝ) + (suNRho N j : ℝ)) ^ 2) -
        ((∑ j : Fin N, ((lam j : ℝ) + (suNRho N j : ℝ))) ^ 2) / (N : ℝ) := by
    let u : Fin N → ℝ := fun j => (lam j : ℝ) + (suNRho N j : ℝ)
    change (∑ j : Fin N, suNShiftWeight N lam j ^ 2) -
        ((∑ j : Fin N, suNShiftWeight N lam j) ^ 2) / (N : ℝ) =
      (∑ j : Fin N, u j ^ 2) - ((∑ j : Fin N, u j) ^ 2) / (N : ℝ)
    have hpt : ∀ j : Fin N, suNShiftWeight N lam j ^ 2 =
        u j ^ 2 - 2 * suNPartAvg N lam * u j + (suNPartAvg N lam) ^ 2 := fun j => by
      dsimp only [u]; unfold suNShiftWeight; ring
    have hsum1 : ∑ j : Fin N, suNShiftWeight N lam j =
        (∑ j : Fin N, u j) - (N : ℝ) * suNPartAvg N lam := by
      simp only [u, suNShiftWeight, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum1]
    field_simp [hN0]; ring
  rw [hshift]; linarith [suNCasimir_eq_shifted_normSq_sub_rho hN lam]

/-- **Exact Radial Laplace–Beltrami Eigenfunction Theorem for All-`N` `SU(N)` Characters:**
for every `N ≥ 2`, `lam : SUNDomPart N`, and every regular torus angle `θ : Fin N → ℝ`
(`suNFullWeylDenom N θ ≠ 0`),
`suNRadialLaplacian N (χ_lam ∘ suNTorusProj N) θ = -suNCasimir N lam.val * χ_lam(suNTorusProj N θ)`. -/
theorem suNRadialLaplacian_char {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {θ : Fin N → ℝ} (hreg : suNFullWeylDenom N θ ≠ 0) :
    suNRadialLaplacian N (fun φ => (suNYM2DSystem N hN).char lam (suNTorusProj N φ)) θ =
      -(suNCasimir N lam.val : ℂ) * (suNYM2DSystem N hN).char lam (suNTorusProj N θ) := by
  unfold suNRadialLaplacian
  have hfun : (fun φ : Fin N → ℝ =>
      suNFullWeylDenom N φ * (suNYM2DSystem N hN).char lam (suNTorusProj N φ)) =
      suNAltExp N (suNShiftWeight N lam.val) :=
    funext (suNFullWeylDenom_mul_char_proj hN lam)
  rw [hfun, torusProjectedLaplacian_suNAltExp N, suNShiftWeight_normSq_eq (by omega) lam.val,
    ← suNFullWeylDenom_mul_char_proj hN lam θ]
  push_cast; field_simp [hreg]; ring

/-! ### 3. Polynomial Growth Bounds for Casimir and Alternating Directional Derivatives -/

lemma suNYM2DSystem_dim_le_poly {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    ((suNYM2DSystem N hN).dim lam : ℝ) ≤ ((lam.val ⟨0, by omega⟩ : ℝ) + 1) ^ (N * (N - 1) / 2) := by
  rw [suNYM2DSystem_dim_cast hN lam]
  simpa [add_comm] using suNWeylDimReal_le_poly (by omega) lam

lemma suNCasimir_le_poly {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    suNCasimir N lam.val ≤ (N : ℝ) * ((N : ℝ) + 1) * ((lam.val ⟨0, by omega⟩ : ℝ) + 1) ^ 2 := by
  set M : ℝ := (lam.val ⟨0, by omega⟩ : ℝ) + 1
  have hM1 : 1 ≤ M := by simp [M]
  unfold suNCasimir
  have hsub : 0 ≤ ((∑ i : Fin N, (lam.val i : ℝ)) ^ 2) / (N : ℝ) := by positivity
  have hsum : ∑ i : Fin N, (lam.val i : ℝ) * ((lam.val i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) ≤
      (N : ℝ) * (((N : ℝ) + 1) * M ^ 2) := by
    calc ∑ i : Fin N, (lam.val i : ℝ) * ((lam.val i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1))
        ≤ ∑ _i : Fin N, ((N : ℝ) + 1) * M ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi : (lam.val i : ℝ) ≤ M := by
            have hle : (lam.val i : ℝ) ≤ (lam.val ⟨0, by omega⟩ : ℝ) :=
              Nat.cast_le.mpr (lam.antitone (Fin.le_def.mpr (Nat.zero_le _)))
            linarith
          have h2 : (lam.val i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1) ≤ ((N : ℝ) + 1) * M := by
            nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
          have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (lam.val i))
          have h4 := mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) * M)
          linarith [show M * (((N : ℝ) + 1) * M) = ((N : ℝ) + 1) * M ^ 2 by ring]
      _ = (N : ℝ) * (((N : ℝ) + 1) * M ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnn : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) * M ^ 2 := by positivity
  linarith

lemma norm_suNDirAlt_le {N : ℕ} (hN : 2 ≤ N) (p : ℕ) (lam : SUNDomPart N)
    (w φ : Fin N → ℝ) {B : ℝ} (hw : ∀ k, |w k| ≤ B) :
    ‖suNDirAlt N p (suNShiftWeight N lam.val) w φ‖ ≤
      (N.factorial : ℝ) * ((N : ℝ) * ((N : ℝ) + 2) * B) ^ p *
        ((lam.val ⟨0, by omega⟩ : ℝ) + 1) ^ p := by
  set M : ℝ := (lam.val ⟨0, by omega⟩ : ℝ) + 1
  have hM1 : 1 ≤ M := by simp [M]
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg : suNPartAvg N lam.val ≤ M := by
    unfold suNPartAvg; rw [div_le_iff₀ hN0]
    calc ∑ i : Fin N, (lam.val i : ℝ) ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ => by
            have hle : (lam.val i : ℝ) ≤ (lam.val ⟨0, by omega⟩ : ℝ) :=
              Nat.cast_le.mpr (lam.antitone (Fin.le_def.mpr (Nat.zero_le _)))
            linarith
      _ = M * (N : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hwt : ∀ k : Fin N, |suNShiftWeight N lam.val k| ≤ ((N : ℝ) + 2) * M := fun k => by
    have hk : (lam.val k : ℝ) ≤ M := by
      have hle : (lam.val k : ℝ) ≤ (lam.val ⟨0, by omega⟩ : ℝ) :=
        Nat.cast_le.mpr (lam.antitone (Fin.le_def.mpr (Nat.zero_le _)))
      linarith
    have hrho : (suNRho N k : ℝ) ≤ (N : ℝ) := by
      unfold suNRho; exact_mod_cast (show N - 1 - k.1 ≤ N by omega)
    have havg0 : 0 ≤ suNPartAvg N lam.val :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hN0.le
    unfold suNShiftWeight; rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (lam.val k), Nat.cast_nonneg (α := ℝ) (suNRho N k)]
  unfold suNDirAlt
  calc ‖∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (Complex.I * ((∑ k : Fin N, suNShiftWeight N lam.val k * w (σ k) : ℝ) : ℂ)) ^ p *
          Complex.exp (Complex.I * ∑ k : Fin N, ((suNShiftWeight N lam.val k * φ (σ k) : ℝ) : ℂ))‖
      ≤ ∑ σ : Equiv.Perm (Fin N),
          ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (Complex.I * ((∑ k : Fin N, suNShiftWeight N lam.val k * w (σ k) : ℝ) : ℂ)) ^ p *
            Complex.exp (Complex.I * ∑ k : Fin N, ((suNShiftWeight N lam.val k * φ (σ k) : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), (((N : ℝ) * ((N : ℝ) + 2) * B) * M) ^ p :=
        Finset.sum_le_sum fun σ _ => by
          have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have hexp : ‖Complex.exp (Complex.I * ∑ k : Fin N,
              ((suNShiftWeight N lam.val k * φ (σ k) : ℝ) : ℂ))‖ = 1 := by
            rw [← Complex.ofReal_sum, mul_comm, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, norm_mul, hsgn, hexp, one_mul, mul_one, norm_pow, norm_mul, Complex.norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
          calc |∑ k : Fin N, suNShiftWeight N lam.val k * w (σ k)|
              ≤ ∑ k : Fin N, |suNShiftWeight N lam.val k * w (σ k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin N, (((N : ℝ) + 2) * M) * B := Finset.sum_le_sum fun k _ => by
                rw [abs_mul]; exact mul_le_mul (hwt k) (hw (σ k)) (abs_nonneg _) (by positivity)
            _ = ((N : ℝ) * ((N : ℝ) + 2) * B) * M := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (N.factorial : ℝ) * ((N : ℝ) * ((N : ℝ) + 2) * B) ^ p * M ^ p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_pow, ← mul_assoc]

end
end EverythingIsALie.YangMills2D.SUN
