/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.U1D4SignedComplex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Free 4D Lattice Photon (Spin-Wave) Fourier Modes & Exact Perimeter Law on `T⁴(N)`

Completes the non-compact 4D Gaussian (spin-wave / free lattice photon) analysis on isotropic
periodic 4-tori `T⁴(N)` (`N ≥ 2`):

1. Discrete Fourier diagonalization of `Δ₁` (`fourierCoeff1_hodgeLap1`) with exact eigenvalues
   `λ(p) = ∑_{ν=0}^3 4 sin²(π p_ν / N)`, 4D discrete Parseval identity (`parseval_cochainDot`),
   and exact Fourier representation of the Green's form `spinWaveGreenForm_eq_fourier`.
2. Uniform 3D discrete Green's function bound (`sum_inv_lapEig3_le`):
   `(1 / N³) ∑_{q ≠ 0} (∑_{j=0}^2 4 sin²(π q_j / N))⁻¹ ≤ 27 / 8` for every `N ≥ 2`.
3. Rectangular `R × T` Wilson-loop current `rectLoopCurrent` (`1 ≤ R, T < N`) with exact
   zero-mean (`rectLoopCurrent_mem_zeroMean`) and exact **perimeter-law theorem**
   `spinWave_rect_perimeter_law`:
   - `⟨J_{R×T}, Δ₁⁻¹ J_{R×T}⟩ ≤ (27 / 4) * (2R + 2T)`,
   - `⟨W_{q, R×T}⟩_SW = exp(-(q² / (2β)) ⟨J_{R×T}, Δ₁⁻¹ J_{R×T}⟩) ≥ exp(-(27 q² / (8β)) * (2R + 2T))`,
   - vanishing string tension `-(log ⟨W_{q, R×T}⟩_SW) / (R T) ≤ (27 q² / (4β)) * (1/R + 1/T)`.
-/

namespace EverythingIsALie.LatticeGauge.U1D4SpinWave

open scoped Real BigOperators
open EverythingIsALie.LatticeGauge.WegnerDuality4D

noncomputable section

/-- Isotropic 4-torus side lengths `L_μ = N`. -/
abbrev isoL (N : ℕ) : Fin 4 → ℕ := fun _ => N

/-- Discrete Fourier character `e_p(x) = exp(2π i (p · x) / N)` on `T⁴(N)`. -/
def torusChar (N : ℕ) (p x : Vertex (isoL N)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ ν : Fin 4, ((p ν).val * (x ν).val : ℕ)) : ℂ) / (N : ℂ))

/-- Discrete Fourier transform of a real 1-cochain on `T⁴(N)`. -/
def fourierCoeff1 (N : ℕ) [NeZero N] (f : SCochain ℝ (isoL N) 1) (μ : Fin 4) (p : Vertex (isoL N)) : ℂ :=
  ∑ x : Vertex (isoL N), (f (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x)

/-- Exact 4D lattice Laplacian eigenvalue `λ(p) = ∑_ν 4 sin²(π p_ν / N)`. -/
def lapEig (N : ℕ) (p : Vertex (isoL N)) : ℝ :=
  ∑ ν : Fin 4, 4 * (Real.sin (Real.pi * ((p ν).val : ℝ) / (N : ℝ))) ^ 2

private lemma cexp_zmod_add (N : ℕ) [NeZero N] (p x y : ZMod N) :
    Complex.exp (2 * Real.pi * Complex.I * ((p.val * (x + y).val : ℕ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((p.val * x.val : ℕ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hDivNat : x.val + y.val = (x + y).val + ((x.val + y.val) / N) * N := by
    have h := (Nat.div_add_mod (x.val + y.val) N).symm; rw [← ZMod.val_add] at h; linarith
  have hDiv : ((x.val : ℂ) + (y.val : ℂ)) = ((x + y).val : ℂ) + (((x.val + y.val) / N : ℕ) : ℂ) * (N : ℂ) := by
    exact_mod_cast hDivNat
  rw [← Complex.exp_add, ← add_div, ← mul_add]
  have hSum : ((p.val * x.val : ℕ) : ℂ) + ((p.val * y.val : ℕ) : ℂ) =
      ((p.val * (x + y).val : ℕ) : ℂ) + ((p.val * ((x.val + y.val) / N) : ℕ) : ℂ) * (N : ℂ) := by
    push_cast; linear_combination (p.val : ℂ) * hDiv
  rw [hSum, mul_add, add_div, Complex.exp_add]
  have hInt : 2 * Real.pi * Complex.I * (((p.val * ((x.val + y.val) / N) : ℕ) : ℂ) * (N : ℂ)) / (N : ℂ) =
      ((p.val * ((x.val + y.val) / N) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN]
  rw [hInt, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma torusChar_eq_prod (N : ℕ) (p x : Vertex (isoL N)) :
    torusChar N p x = ∏ ν : Fin 4, Complex.exp (2 * Real.pi * Complex.I * (((p ν).val * (x ν).val : ℕ) : ℂ) / (N : ℂ)) := by
  unfold torusChar; rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]

private lemma torusChar_add (N : ℕ) [NeZero N] (p x y : Vertex (isoL N)) : torusChar N p (x + y) = torusChar N p x * torusChar N p y := by
  rw [torusChar_eq_prod, torusChar_eq_prod, torusChar_eq_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun ν _ => cexp_zmod_add N (p ν) (x ν) (y ν)
private lemma torusChar_stepVec (N : ℕ) [NeZero N] (hN : 2 ≤ N) (p : Vertex (isoL N)) (ν : Fin 4) : torusChar N p (stepVec (isoL N) ν) = Complex.exp (2 * Real.pi * Complex.I * ((p ν).val : ℂ) / (N : ℂ)) := by
  unfold torusChar; congr 1; rw [Finset.sum_eq_single ν (fun ρ _ hρ => by simp [stepVec, hρ]) (fun h => absurd (Finset.mem_univ ν) h)]
  have h1 : ((1 : ZMod N).val) = 1 := ZMod.val_one'' (by omega); simp [stepVec, h1]
private lemma star_torusChar (N : ℕ) (p x : Vertex (isoL N)) : star (torusChar N p x) = Complex.exp (-(2 * Real.pi * Complex.I * ((∑ ν : Fin 4, ((p ν).val * (x ν).val : ℕ)) : ℂ) / (N : ℂ))) := by
  unfold torusChar; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast, map_sum]; ring
private lemma star_torusChar_add (N : ℕ) [NeZero N] (p x y : Vertex (isoL N)) : star (torusChar N p (x + y)) = star (torusChar N p x) * star (torusChar N p y) := by rw [torusChar_add, star_mul, mul_comm]
private lemma star_torusChar_neg_step (N : ℕ) [NeZero N] (p x : Vertex (isoL N)) (ν : Fin 4) : star (torusChar N p (x - stepVec (isoL N) ν)) = star (torusChar N p x) * torusChar N p (stepVec (isoL N) ν) := by
  have h := star_torusChar_add N p (x - stepVec (isoL N) ν) (stepVec (isoL N) ν); rw [sub_add_cancel] at h
  have hUnit : torusChar N p (stepVec (isoL N) ν) * star (torusChar N p (stepVec (isoL N) ν)) = 1 := by rw [star_torusChar]; unfold torusChar; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h, mul_assoc, mul_comm (star _) (torusChar _ _ _), hUnit, mul_one]

/-- Exact eigenvalue identity `F(Δ₁ Φ)_μ(p) = λ(p) * F(Φ)_μ(p)`. -/
theorem fourierCoeff1_hodgeLap1 (N : ℕ) [NeZero N] (hN : 2 ≤ N) (Φ : SCochain ℝ (isoL N) 1) (μ : Fin 4) (p : Vertex (isoL N)) :
    fourierCoeff1 N (hodgeLap1 ℝ (isoL N) Φ) μ p = (lapEig N p : ℂ) * fourierCoeff1 N Φ μ p := by
  unfold fourierCoeff1; simp_rw [hodgeLap1_apply, Complex.ofReal_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  unfold lapEig; rw [Complex.ofReal_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ => ?_
  have hP : ∑ x : Vertex (isoL N), (Φ (edgeCell (isoL N) μ (x + stepVec (isoL N) ν)) : ℂ) * star (torusChar N p x) =
      torusChar N p (stepVec (isoL N) ν) * ∑ x : Vertex (isoL N), (Φ (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x) := by
    rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.addRight (stepVec (isoL N) ν)) _ _ fun x => by
      dsimp only [Equiv.coe_addRight]
      have hx : star (torusChar N p x) = star (torusChar N p (x + stepVec (isoL N) ν)) * torusChar N p (stepVec (isoL N) ν) := by
        have h := star_torusChar_neg_step N p (x + stepVec (isoL N) ν) ν; rwa [add_sub_cancel_right] at h
      rw [hx]; ring
  have hM : ∑ x : Vertex (isoL N), (Φ (edgeCell (isoL N) μ (x - stepVec (isoL N) ν)) : ℂ) * star (torusChar N p x) =
      star (torusChar N p (stepVec (isoL N) ν)) * ∑ x : Vertex (isoL N), (Φ (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x) := by
    rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.subRight (stepVec (isoL N) ν)) _ _ fun x => by
      change (Φ (edgeCell (isoL N) μ (x - stepVec (isoL N) ν)) : ℂ) * star (torusChar N p x) =
        star (torusChar N p (stepVec (isoL N) ν)) * ((Φ (edgeCell (isoL N) μ (x - stepVec (isoL N) ν)) : ℂ) * star (torusChar N p (x - stepVec (isoL N) ν)))
      have hx : star (torusChar N p x) = star (torusChar N p (x - stepVec (isoL N) ν)) * star (torusChar N p (stepVec (isoL N) ν)) := by
        have h := star_torusChar_add N p (x - stepVec (isoL N) ν) (stepVec (isoL N) ν); rwa [sub_add_cancel] at h
      rw [hx]; ring
  have hSplit : ∑ x : Vertex (isoL N), (((2 * Φ (edgeCell (isoL N) μ x) - Φ (edgeCell (isoL N) μ (x + stepVec (isoL N) ν)) -
        Φ (edgeCell (isoL N) μ (x - stepVec (isoL N) ν))) : ℝ) : ℂ) * star (torusChar N p x) =
      (2 - torusChar N p (stepVec (isoL N) ν) - star (torusChar N p (stepVec (isoL N) ν))) *
        ∑ x : Vertex (isoL N), (Φ (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x) := by
    simp_rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hP, hM]
  rw [hSplit]; congr 1
  have hT := torusChar_stepVec N hN p ν
  set θ : ℝ := Real.pi * ((p ν).val : ℝ) / (N : ℝ)
  have h2θ : 2 * Real.pi * Complex.I * ((p ν).val : ℂ) / (N : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  rw [hT, h2θ, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.exp_mul_I, show ((2 * θ : ℝ) : ℂ) * -Complex.I = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  have hCos : (2 : ℂ) - (Complex.cos ((2 * θ : ℝ) : ℂ) + Complex.sin ((2 * θ : ℝ) : ℂ) * Complex.I) -
      (Complex.cos ((2 * θ : ℝ) : ℂ) + -Complex.sin ((2 * θ : ℝ) : ℂ) * Complex.I) =
      ((2 - 2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [hCos, show (2 - 2 * Real.cos (2 * θ) : ℝ) = 4 * Real.sin θ ^ 2 by rw [Real.cos_two_mul', Real.cos_sq']; ring]

private lemma sum_zmod_char_eq (N : ℕ) [NeZero N] (x y : ZMod N) :
    ∑ p : ZMod N, Complex.exp (2 * Real.pi * Complex.I * ((p.val * x.val : ℕ) : ℂ) / (N : ℂ)) *
      star (Complex.exp (2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ))) =
      if x = y then (N : ℂ) else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hTerm : ∀ p : ZMod N, Complex.exp (2 * Real.pi * Complex.I * ((p.val * x.val : ℕ) : ℂ) / (N : ℂ)) *
      star (Complex.exp (2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ))) =
      (Complex.exp (2 * Real.pi * Complex.I * (((x - y).val : ℕ) : ℂ) / (N : ℂ))) ^ p.val := fun p => by
    have hDiff : Complex.exp (2 * Real.pi * Complex.I * ((p.val * (x - y).val : ℕ) : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((p.val * x.val : ℕ) : ℂ) / (N : ℂ)) := by
      have h := (cexp_zmod_add N p (x - y) y).symm; rwa [sub_add_cancel] at h
    have hUnit : Complex.exp (2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : 2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ) +
          (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((p.val * y.val : ℕ) : ℂ) / (N : ℂ)) = 0 := by
        simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]; ring
      rw [h0, Complex.exp_zero]
    rw [← hDiff, mul_assoc, hUnit, mul_one, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hTerm]
  have hRange : (∑ p : ZMod N, (Complex.exp (2 * Real.pi * Complex.I * (((x - y).val : ℕ) : ℂ) / (N : ℂ))) ^ p.val) =
      ∑ k ∈ Finset.range N, (Complex.exp (2 * Real.pi * Complex.I * (((x - y).val : ℕ) : ℂ) / (N : ℂ))) ^ k :=
    Finset.sum_bij (fun p _ => p.val) (fun p _ => Finset.mem_range.mpr p.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective N h) (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ => rfl)
  rw [hRange]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((x - y).val : ℕ) : ℂ) / (N : ℂ))
    have hNe1 : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨n, hn⟩
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : ((((x - y).val : ℕ) : ℂ) / (N : ℂ)) = (n : ℂ) := mul_left_cancel₀ hpiI (by linear_combination hn)
      have hEqZ : ((x - y).val : ℤ) = n * (N : ℤ) := by
        have hEqC : (((x - y).val : ℤ) : ℂ) = ((n * (N : ℤ) : ℤ) : ℂ) := by push_cast; field_simp [hN] at hEq; linear_combination hEq
        exact Int.cast_injective hEqC
      have hPos : 0 < (x - y).val := Nat.pos_of_ne_zero fun h0 => hxy (sub_eq_zero.mp ((ZMod.val_eq_zero (x - y)).mp h0))
      have hLt : (x - y).val < N := (x - y).val_lt
      have hn0 : 0 < n := by nlinarith
      have hn1 : n < 1 := by nlinarith
      omega
    have hPow : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hInt : (N : ℂ) * (2 * Real.pi * Complex.I * (((x - y).val : ℕ) : ℂ) / (N : ℂ)) =
          (((x - y).val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN]
      rw [hInt, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [geom_sum_eq hNe1, hPow, sub_self, zero_div]

/-- Exact 4D discrete Parseval identity on `T⁴(N)`. -/
theorem parseval_cochainDot (N : ℕ) [NeZero N] (f g : SCochain ℝ (isoL N) 1) :
    ((cochainDot ℝ f g : ℝ) : ℂ) =
      (1 / ((N : ℂ) ^ 4)) * ∑ μ : Fin 4, ∑ p : Vertex (isoL N), fourierCoeff1 N f μ p * star (fourierCoeff1 N g μ p) := by
  have hOrtho : ∀ x y : Vertex (isoL N), ∑ p : Vertex (isoL N), star (torusChar N p x) * torusChar N p y = if x = y then (N : ℂ) ^ 4 else 0 := fun x y => by
    have hProd : ∀ p : Vertex (isoL N), star (torusChar N p x) * torusChar N p y =
        ∏ ν : Fin 4, Complex.exp (2 * Real.pi * Complex.I * (((p ν).val * (y ν).val : ℕ) : ℂ) / (N : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * (((p ν).val * (x ν).val : ℕ) : ℂ) / (N : ℂ))) := fun p => by
      rw [mul_comm, Finset.prod_mul_distrib, ← torusChar_eq_prod, torusChar_eq_prod N p x, star_prod]
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (ν : Fin 4) (a : ZMod N) => Complex.exp (2 * Real.pi * Complex.I * ((a.val * (y ν).val : ℕ) : ℂ) / (N : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((a.val * (x ν).val : ℕ) : ℂ) / (N : ℂ))))]
    simp_rw [sum_zmod_char_eq]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, Finset.prod_congr rfl fun ν _ => if_pos rfl]; simp
    · rw [if_neg hxy]; obtain ⟨ν, hν⟩ : ∃ ν, y ν ≠ x ν := by by_contra h; push Not at h; exact hxy (funext fun ν => (h ν).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ ν) (if_neg hν)
  have hN4 : ((N : ℂ) ^ 4) ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [eq_comm, one_div_mul_eq_div, div_eq_iff hN4]
  unfold cochainDot; rw [← Fintype.sum_equiv (edgeCellEquiv (isoL N)) _ _ (fun _ => rfl), Fintype.sum_prod_type, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [edgeCellEquiv, Equiv.prodCongr_apply, dir1Equiv, Equiv.coe_fn_mk, Complex.ofReal_sum, Complex.ofReal_mul]
  change ∑ p : Vertex (isoL N), (∑ x, (f (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x)) *
      star (∑ y, (g (edgeCell (isoL N) μ y) : ℂ) * star (torusChar N p y)) =
      (∑ x, (f (edgeCell (isoL N) μ x) : ℂ) * (g (edgeCell (isoL N) μ x) : ℂ)) * (N : ℂ) ^ 4
  have hInner : ∀ p : Vertex (isoL N),
      star (∑ y : Vertex (isoL N), (g (edgeCell (isoL N) μ y) : ℂ) * star (torusChar N p y)) =
      ∑ y : Vertex (isoL N), torusChar N p y * (g (edgeCell (isoL N) μ y) : ℂ) := fun p => by
    rw [star_sum]; refine Finset.sum_congr rfl fun y _ => by rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  have hExp : (∑ p : Vertex (isoL N), (∑ x, (f (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x)) *
      star (∑ y, (g (edgeCell (isoL N) μ y) : ℂ) * star (torusChar N p y))) =
      ∑ x : Vertex (isoL N), ∑ y : Vertex (isoL N), ∑ p : Vertex (isoL N),
        (f (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x) * (torusChar N p y * (g (edgeCell (isoL N) μ y) : ℂ)) := by
    simp_rw [hInner, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hExp, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
  have hRe : ∑ y : Vertex (isoL N), ∑ p : Vertex (isoL N),
      (f (edgeCell (isoL N) μ x) : ℂ) * star (torusChar N p x) * (torusChar N p y * (g (edgeCell (isoL N) μ y) : ℂ)) =
      ∑ y : Vertex (isoL N), ((f (edgeCell (isoL N) μ x) : ℂ) * (g (edgeCell (isoL N) μ y) : ℂ)) *
        ∑ p : Vertex (isoL N), star (torusChar N p x) * torusChar N p y :=
    Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [hRe]; simp_rw [hOrtho x]
  rw [Finset.sum_eq_single x (fun y _ hy => by rw [if_neg hy.symm, mul_zero]) (fun h => absurd (Finset.mem_univ x) h), if_pos rfl]

lemma lapEig_pos_of_ne_zero (N : ℕ) [NeZero N] {p : Vertex (isoL N)} (hp : p ≠ 0) : 0 < lapEig N p := by
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, p ν ≠ 0 := by by_contra h; push Not at h; exact hp (funext h)
  have hPos : 0 < 4 * (Real.sin (Real.pi * ((p ν).val : ℝ) / (N : ℝ))) ^ 2 := by
    have hvPos : 0 < (p ν).val := Nat.pos_of_ne_zero fun h0 => hν ((ZMod.val_eq_zero _).mp h0)
    have hvLt : (p ν).val < N := (p ν).val_lt
    have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hSin : 0 < Real.sin (Real.pi * ((p ν).val : ℝ) / (N : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hNPos]; nlinarith [Real.pi_pos, (show ((p ν).val : ℝ) < (N : ℝ) by exact_mod_cast hvLt)])
    positivity
  exact lt_of_lt_of_le hPos (Finset.single_le_sum (f := fun ρ : Fin 4 => 4 * (Real.sin (Real.pi * ((p ρ).val : ℝ) / (N : ℝ))) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ ν))

/-- Exact Fourier representation of the 4D spin-wave Green's function quadratic form `⟨J, Δ₁⁻¹ J⟩`. -/
theorem spinWaveGreenForm_eq_fourier (N : ℕ) [NeZero N] (hN : 2 ≤ N) (J : ZeroMean1 (isoL N)) :
    spinWaveGreenForm (isoL N) J =
      (1 / ((N : ℝ) ^ 4)) * ∑ μ : Fin 4, ∑ p ∈ (Finset.univ : Finset (Vertex (isoL N))).erase 0,
        ‖fourierCoeff1 N J.1.ofLp μ p‖ ^ 2 / lapEig N p := by
  obtain ⟨Φ, hΦ⟩ := exists_spinWave_solve (isoL N) J
  rw [spinWaveGreenForm_eq_of_solve (isoL N) hΦ, inner_zeroMean1_eq_cochainDot]
  have hP := parseval_cochainDot N J.1.ofLp Φ.1.ofLp
  have hLap : ∀ μ p, fourierCoeff1 N J.1.ofLp μ p = (lapEig N p : ℂ) * fourierCoeff1 N Φ.1.ofLp μ p := fun μ p => by
    rw [← fourierCoeff1_hodgeLap1 N hN Φ.1.ofLp μ p]; congr 1; exact congrArg (fun X : ZeroMean1 (isoL N) => X.1.ofLp) hΦ.symm
  have hZeroJ : ∀ μ, fourierCoeff1 N J.1.ofLp μ 0 = 0 := fun μ => by
    unfold fourierCoeff1; simp only [torusChar, Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, star_one, mul_one]
    rw [← Complex.ofReal_sum, J.2 μ, Complex.ofReal_zero]
  have hRe : ((cochainDot ℝ J.1.ofLp Φ.1.ofLp : ℝ) : ℂ) =
      (((1 / ((N : ℝ) ^ 4)) * ∑ μ : Fin 4, ∑ p ∈ (Finset.univ : Finset (Vertex (isoL N))).erase 0,
        ‖fourierCoeff1 N J.1.ofLp μ p‖ ^ 2 / lapEig N p : ℝ) : ℂ) := by
    rw [hP]; push_cast; congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vertex (isoL N))), hZeroJ μ, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hlp : 0 < lapEig N p := lapEig_pos_of_ne_zero N (Finset.ne_of_mem_erase hp)
    have hFΦ : fourierCoeff1 N Φ.1.ofLp μ p = fourierCoeff1 N J.1.ofLp μ p / (lapEig N p : ℂ) := by
      rw [hLap μ p, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hlp.ne')]
    rw [hFΦ, Complex.star_def, map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj', ← Complex.ofReal_pow]
  exact Complex.ofReal_injective hRe

/-- Uniform 3D discrete Green's function bound: `(1 / N³) ∑_{q ≠ 0} 1 / λ₃(q) ≤ 27 / 8` for all `N ≥ 2`. -/
theorem sum_inv_lapEig3_le (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    (1 / ((N : ℝ) ^ 3)) * ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0,
      1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2) ≤ 27 / 8 := by
  let dist1 : ZMod N → ℕ := fun a => min a.val (N - a.val)
  let max3 : (Fin 3 → ZMod N) → ℕ := fun q => (Finset.univ : Finset (Fin 3)).sup (fun j => dist1 (q j))
  have hSinLb : ∀ a : ZMod N, 4 * (dist1 a : ℝ) ^ 2 / ((N : ℝ) ^ 2) ≤ (Real.sin (Real.pi * (a.val : ℝ) / (N : ℝ))) ^ 2 := fun a => by
    have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
    have hEqSin : Real.sin (Real.pi * (a.val : ℝ) / (N : ℝ)) = Real.sin (Real.pi * (dist1 a : ℝ) / (N : ℝ)) := by
      dsimp only [dist1]; by_cases h : a.val ≤ N - a.val
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h), ← Real.sin_pi_sub]; congr 1
        have hSub : ((N - a.val : ℕ) : ℝ) = (N : ℝ) - (a.val : ℝ) := Nat.cast_sub a.val_lt.le
        rw [hSub]; field_simp [hNPos.ne']
    rw [hEqSin]
    have hdLe : (dist1 a : ℝ) ≤ (N : ℝ) / 2 := by
      have h2 : 2 * dist1 a ≤ N := by dsimp only [dist1]; omega
      have h2R : 2 * (dist1 a : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      linarith
    have hArgLe : Real.pi * (dist1 a : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by rw [div_le_div_iff₀ hNPos (by norm_num)]; nlinarith [Real.pi_pos]
    have hJ := Real.mul_le_sin (by positivity) hArgLe
    have hSimp : 2 / Real.pi * (Real.pi * (dist1 a : ℝ) / (N : ℝ)) = 2 * (dist1 a : ℝ) / (N : ℝ) := by field_simp [Real.pi_ne_zero, hNPos.ne']
    rw [hSimp] at hJ
    calc 4 * (dist1 a : ℝ) ^ 2 / ((N : ℝ) ^ 2) = (2 * (dist1 a : ℝ) / (N : ℝ)) ^ 2 := by ring
      _ ≤ (Real.sin (Real.pi * (dist1 a : ℝ) / (N : ℝ))) ^ 2 := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (dist1 a : ℝ) / (N : ℝ) by positivity]) hJ
  have hQBound : ∀ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0,
      1 ≤ max3 q ∧ max3 q ≤ N ∧
      1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2) ≤ ((N : ℝ) ^ 2) / (16 * (max3 q : ℝ) ^ 2) := fun q hq => by
    have hqNe : q ≠ 0 := Finset.ne_of_mem_erase hq
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, q j₀ ≠ 0 := by by_contra h; push Not at h; exact hqNe (funext h)
    have h1 : 1 ≤ max3 q := by
      have hd : 1 ≤ dist1 (q j₀) := by have hpos : 0 < (q j₀).val := Nat.pos_of_ne_zero fun h0 => hj₀ ((ZMod.val_eq_zero _).mp h0); have hlt := (q j₀).val_lt; dsimp only [dist1]; omega
      exact hd.trans (Finset.le_sup (f := fun j => dist1 (q j)) (Finset.mem_univ j₀))
    have hLe : max3 q ≤ N := Finset.sup_le fun j _ => by dsimp only [dist1]; omega
    obtain ⟨jm, _, hjm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun j => dist1 (q j)) Finset.univ_nonempty
    have hMaxEq : max3 q = dist1 (q jm) := le_antisymm (Finset.sup_le fun j _ => hjm j (Finset.mem_univ j)) (Finset.le_sup (f := fun j => dist1 (q j)) (Finset.mem_univ jm))
    have hLb : 16 * (max3 q : ℝ) ^ 2 / ((N : ℝ) ^ 2) ≤ ∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2 := by
      calc 16 * (max3 q : ℝ) ^ 2 / ((N : ℝ) ^ 2) = 4 * (4 * (dist1 (q jm) : ℝ) ^ 2 / ((N : ℝ) ^ 2)) := by rw [hMaxEq]; ring
        _ ≤ 4 * (Real.sin (Real.pi * ((q jm).val : ℝ) / (N : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left (hSinLb (q jm)) (by norm_num)
        _ ≤ ∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin 3 => 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ jm)
    have hPosL : 0 < 16 * (max3 q : ℝ) ^ 2 / ((N : ℝ) ^ 2) := by positivity
    refine ⟨h1, hLe, (one_div_le_one_div_of_le hPosL hLb).trans_eq ?_⟩; field_simp
  have hCard1D : ∀ M : ℕ, ((Finset.univ : Finset (ZMod N)).filter (fun a => dist1 a ≤ M)).card ≤ 2 * M + 1 := fun M => by
    let S1 := (Finset.Icc 0 M).image (fun k : ℕ => (k : ZMod N))
    let S2 := (Finset.Icc 1 M).image (fun k : ℕ => (-(k : ZMod N)))
    have hSub : (Finset.univ : Finset (ZMod N)).filter (fun a => dist1 a ≤ M) ⊆ S1 ∪ S2 := fun a ha => by
      have hd : dist1 a ≤ M := (Finset.mem_filter.mp ha).2
      rcases min_le_iff.mp hd with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.val, Finset.mem_Icc.mpr ⟨Nat.zero_le _, h1⟩, ZMod.natCast_zmod_val a⟩)
      · by_cases ha0 : a.val = 0
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by rw [Nat.cast_zero, (ZMod.val_eq_zero a).mp ha0]⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨N - a.val, Finset.mem_Icc.mpr ⟨by have := a.val_lt; omega, h2⟩, ?_⟩)
          have hSub' : ((N - a.val : ℕ) : ZMod N) = -(a : ZMod N) := by rw [Nat.cast_sub a.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
          rw [hSub', neg_neg]
    calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hSub
      _ ≤ S1.card + S2.card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 0 M).card + (Finset.Icc 1 M).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (M + 1) + M := by simp
      _ = 2 * M + 1 := by omega
  have hCardEq1D : ∀ M : ℕ, 1 ≤ M → ((Finset.univ : Finset (ZMod N)).filter (fun a => dist1 a = M)).card ≤ 2 := fun M _ => by
    let S : Finset (ZMod N) := {(M : ZMod N), -(M : ZMod N)}
    have hSub : (Finset.univ : Finset (ZMod N)).filter (fun a => dist1 a = M) ⊆ S := fun a ha => by
      have hd : dist1 a = M := (Finset.mem_filter.mp ha).2
      have hOr : a.val = M ∨ N - a.val = M := by dsimp only [dist1] at hd; omega
      rcases hOr with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (by rw [← h1, ZMod.natCast_zmod_val]))
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        have hSub' : ((N - a.val : ℕ) : ZMod N) = -(a : ZMod N) := by rw [Nat.cast_sub a.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
        rw [← h2, hSub', neg_neg]
    exact (Finset.card_le_card hSub).trans Finset.card_le_two
  have hShellCard : ∀ M : ℕ, 1 ≤ M → ((Finset.univ : Finset (Fin 3 → ZMod N)).filter (fun q => max3 q = M)).card ≤ 54 * M ^ 2 := fun M hM => by
    let B : Fin 3 → Finset (Fin 3 → ZMod N) := fun i => (Finset.univ : Finset (Fin 3 → ZMod N)).filter (fun q => dist1 (q i) = M ∧ ∀ j : Fin 3, dist1 (q j) ≤ M)
    have hSub : (Finset.univ : Finset (Fin 3 → ZMod N)).filter (fun q => max3 q = M) ⊆ (Finset.univ : Finset (Fin 3)).biUnion B := fun q hq => by
      have hEq : max3 q = M := (Finset.mem_filter.mp hq).2
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun j => dist1 (q j)) Finset.univ_nonempty
      have hMaxI : dist1 (q i) = M := by rw [← hEq]; exact le_antisymm (Finset.le_sup (f := fun j => dist1 (q j)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => hi j (Finset.mem_univ j))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hMaxI, fun j => by rw [← hMaxI]; exact hi j (Finset.mem_univ j)⟩⟩
    have hBCard : ∀ i : Fin 3, (B i).card ≤ 2 * (2 * M + 1) ^ 2 := fun i => by
      let T : Fin 3 → Finset (ZMod N) := fun j => if j = i then (Finset.univ : Finset (ZMod N)).filter (fun a => dist1 a = M) else (Finset.univ : Finset (ZMod N)).filter (fun a => dist1 a ≤ M)
      have hBSub : B i ⊆ Fintype.piFinset T := fun q hq => Fintype.mem_piFinset.mpr fun j => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩; dsimp only [T]; split_ifs with hj
        · subst hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 j⟩
      calc (B i).card ≤ (Fintype.piFinset T).card := Finset.card_le_card hBSub
        _ = ∏ j : Fin 3, (T j).card := Fintype.card_piFinset T
        _ ≤ ∏ j : Fin 3, (if j = i then 2 else 2 * M + 1) := Finset.prod_le_prod' fun j _ => by dsimp only [T]; split_ifs; exact hCardEq1D M hM; exact hCard1D M
        _ = 2 * (2 * M + 1) ^ 2 := by fin_cases i <;> simp [Fin.prod_univ_three] <;> ring
    calc _ ≤ ((Finset.univ : Finset (Fin 3)).biUnion B).card := Finset.card_le_card hSub
      _ ≤ ∑ i : Fin 3, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 2 * (2 * M + 1) ^ 2 := Finset.sum_le_sum fun i _ => hBCard i
      _ = 6 * (2 * M + 1) ^ 2 := by simp; ring
      _ ≤ 54 * M ^ 2 := by nlinarith
  have hGroup : ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0, 1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2) ≤
      ∑ M ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).filter (fun q => max3 q = M), ((N : ℝ) ^ 2) / (16 * (M : ℝ) ^ 2) := by
    have hFib : ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0, ((N : ℝ) ^ 2) / (16 * (max3 q : ℝ) ^ 2) =
        ∑ M ∈ Finset.Icc 1 N, ∑ q ∈ ((Finset.univ : Finset (Fin 3 → ZMod N)).erase 0).filter (fun q => max3 q = M), ((N : ℝ) ^ 2) / (16 * (max3 q : ℝ) ^ 2) :=
      (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_Icc.mpr ⟨(hQBound q hq).1, (hQBound q hq).2.1⟩) _).symm
    calc _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0, ((N : ℝ) ^ 2) / (16 * (max3 q : ℝ) ^ 2) := Finset.sum_le_sum fun q hq => (hQBound q hq).2.2
      _ = _ := hFib
      _ ≤ ∑ M ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).filter (fun q => max3 q = M), ((N : ℝ) ^ 2) / (16 * (M : ℝ) ^ 2) :=
        Finset.sum_le_sum fun M _ => (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩) fun _ _ _ => by positivity).trans_eq
          (Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2])
  have hSumM : ∑ M ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).filter (fun q => max3 q = M), ((N : ℝ) ^ 2) / (16 * (M : ℝ) ^ 2) ≤ (27 / 8 : ℝ) * (N : ℝ) ^ 3 := by
    calc _ = ∑ M ∈ Finset.Icc 1 N, (((Finset.univ : Finset (Fin 3 → ZMod N)).filter (fun q => max3 q = M)).card : ℝ) * (((N : ℝ) ^ 2) / (16 * (M : ℝ) ^ 2)) := Finset.sum_congr rfl fun _ _ => by simp
      _ ≤ ∑ M ∈ Finset.Icc 1 N, (54 * (M : ℝ) ^ 2) * (((N : ℝ) ^ 2) / (16 * (M : ℝ) ^ 2)) := Finset.sum_le_sum fun M hM => mul_le_mul_of_nonneg_right (by exact_mod_cast hShellCard M (Finset.mem_Icc.mp hM).1) (by positivity)
      _ = ∑ _M ∈ Finset.Icc 1 N, (27 / 8 : ℝ) * (N : ℝ) ^ 2 := Finset.sum_congr rfl fun M hM => by have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hM).1; field_simp [hMpos.ne']; ring
      _ = (27 / 8 : ℝ) * (N : ℝ) ^ 3 := by simp; ring
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  calc (1 / ((N : ℝ) ^ 3)) * _ ≤ (1 / ((N : ℝ) ^ 3)) * ((27 / 8 : ℝ) * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left (hGroup.trans hSumM) (by positivity)
    _ = 27 / 8 := by field_simp [hN3.ne']

/-- Rectangular `R × T` Wilson-loop current `J_{R×T}` in the `(0, 3)` plane on `T⁴(N)`. -/
def rectLoopCurrent (N R T : ℕ) [NeZero N] : SCochain ℝ (isoL N) 1 := fun c =>
  if c.1 = dir1 0 then
    if (c.2 0).val < R ∧ c.2 1 = 0 ∧ c.2 2 = 0 ∧ c.2 3 = 0 then 1
    else if (c.2 0).val < R ∧ c.2 1 = 0 ∧ c.2 2 = 0 ∧ c.2 3 = (T : ZMod N) then -1 else 0
  else if c.1 = dir1 3 then
    if c.2 0 = (R : ZMod N) ∧ c.2 1 = 0 ∧ c.2 2 = 0 ∧ (c.2 3).val < T then 1
    else if c.2 0 = 0 ∧ c.2 1 = 0 ∧ c.2 2 = 0 ∧ (c.2 3).val < T then -1 else 0
  else 0

lemma rectLoopCurrent_mem_zeroMean (N R T : ℕ) [NeZero N] (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N) :
    WithLp.toLp 2 (rectLoopCurrent N R T) ∈ ZeroMean1 (isoL N) := by
  intro μ; have hRne : (R : ZMod N) ≠ 0 := by intro h; have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt hRN] at this; omega
  have hTne : (T : ZMod N) ≠ 0 := by intro h; have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt hTN] at this; omega
  fin_cases μ
  · have hEq : ∀ x : Vertex (isoL N), rectLoopCurrent N R T (edgeCell (isoL N) 0 x) =
        (if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 then (1 : ℝ) else 0) -
        (if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = (T : ZMod N) then 1 else 0) := fun x => by
      simp only [rectLoopCurrent, edgeCell, ↓reduceIte]
      by_cases h1 : (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 <;>
        by_cases h2 : (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = (T : ZMod N)
      · exact absurd (h1.2.2.2.symm.trans h2.2.2.2) hTne.symm
      · simp [h1, hTne.symm]
      · simp [h2, hTne]
      · simp [h1, h2]
    change ∑ x : Vertex (isoL N), rectLoopCurrent N R T (edgeCell (isoL N) 0 x) = 0
    simp_rw [hEq, Finset.sum_sub_distrib]; refine sub_eq_zero.mpr ?_
    let vT : Vertex (isoL N) := Pi.single (3 : Fin 4) (T : ZMod N)
    exact Fintype.sum_equiv (Equiv.addRight vT) _ _ fun x => by
      change (if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 then (1 : ℝ) else 0) =
        if ((x + vT) 0).val < R ∧ (x + vT) 1 = 0 ∧ (x + vT) 2 = 0 ∧ (x + vT) 3 = (T : ZMod N) then 1 else 0
      have h0 : (x + vT) 0 = x 0 := by simp [vT, Pi.single_eq_of_ne]
      have h1 : (x + vT) 1 = x 1 := by simp [vT, Pi.single_eq_of_ne]
      have h2 : (x + vT) 2 = x 2 := by simp [vT, Pi.single_eq_of_ne]
      have h3 : (x + vT) 3 = x 3 + (T : ZMod N) := by simp [vT]
      simp [h0, h1, h2, h3]
  · simp [rectLoopCurrent, edgeCell, dir1]
  · simp [rectLoopCurrent, edgeCell, dir1]
  · have h03 : dir1 (3 : Fin 4) ≠ dir1 0 := by intro h; have := congrArg Subtype.val h; simp [dir1] at this
    have hEq : ∀ x : Vertex (isoL N), rectLoopCurrent N R T (edgeCell (isoL N) 3 x) =
        (if x 0 = (R : ZMod N) ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then (1 : ℝ) else 0) -
        (if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then 1 else 0) := fun x => by
      simp only [rectLoopCurrent, edgeCell, if_neg h03, ↓reduceIte]
      by_cases h1 : x 0 = (R : ZMod N) ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T <;>
        by_cases h2 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T
      · exact absurd (h1.1.symm.trans h2.1) hRne
      · simp [h1, hRne]
      · simp [h2, hRne.symm]
      · simp [h1, h2]
    change ∑ x : Vertex (isoL N), rectLoopCurrent N R T (edgeCell (isoL N) 3 x) = 0
    simp_rw [hEq, Finset.sum_sub_distrib]; refine sub_eq_zero.mpr ?_
    let vR : Vertex (isoL N) := Pi.single (0 : Fin 4) (R : ZMod N)
    exact Fintype.sum_equiv (Equiv.subRight vR) _ _ fun x => by
      change (if x 0 = (R : ZMod N) ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then (1 : ℝ) else 0) =
        if (x - vR) 0 = 0 ∧ (x - vR) 1 = 0 ∧ (x - vR) 2 = 0 ∧ ((x - vR) 3).val < T then 1 else 0
      have h0 : (x - vR) 0 = x 0 - (R : ZMod N) := by simp [vR]
      have h1 : (x - vR) 1 = x 1 := by simp [vR, Pi.single_eq_of_ne]
      have h2 : (x - vR) 2 = x 2 := by simp [vR, Pi.single_eq_of_ne]
      have h3 : (x - vR) 3 = x 3 := by simp [vR, Pi.single_eq_of_ne]
      simp [h0, h1, h2, h3, sub_eq_zero]

def rectLoopCurrentZM (N R T : ℕ) [NeZero N] (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N) :
    ZeroMean1 (isoL N) := ⟨WithLp.toLp 2 (rectLoopCurrent N R T), rectLoopCurrent_mem_zeroMean N R T hR hRN hT hTN⟩

private lemma parseval_1d_segment (N M : ℕ) [NeZero N] (hMN : M ≤ N) :
    (1 / (N : ℝ)) * ∑ p : ZMod N, ‖∑ k ∈ Finset.range M, Complex.exp (-(2 * Real.pi * Complex.I * ((p.val * k : ℕ) : ℂ) / (N : ℂ)))‖ ^ 2 = (M : ℝ) := by
  have hC : ((1 / (N : ℝ) * ∑ p : ZMod N, ‖∑ k ∈ Finset.range M, Complex.exp (-(2 * Real.pi * Complex.I * ((p.val * k : ℕ) : ℂ) / (N : ℂ)))‖ ^ 2 : ℝ) : ℂ) = (M : ℂ) := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum, one_div_mul_eq_div, div_eq_iff hN]
    simp_rw [Complex.ofReal_pow]
    have hTerm : ∀ p : ZMod N, (‖∑ k ∈ Finset.range M, Complex.exp (-(2 * Real.pi * Complex.I * ((p.val * k : ℕ) : ℂ) / (N : ℂ)))‖ : ℂ) ^ 2 =
        ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * ((p.val * (l : ZMod N).val : ℕ) : ℂ) / (N : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * ((p.val * (k : ZMod N).val : ℕ) : ℂ) / (N : ℂ))) := fun p => by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hMN), ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hl) hMN),
        Complex.star_def, ← Complex.exp_conj, ← Complex.exp_conj, mul_comm]
      congr 2 <;> (simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]; ring)
    simp_rw [hTerm]; rw [Finset.sum_comm]
    have hIn : ∀ k ∈ Finset.range M, ∑ p : ZMod N, ∑ l ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * ((p.val * (l : ZMod N).val : ℕ) : ℂ) / (N : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((p.val * (k : ZMod N).val : ℕ) : ℂ) / (N : ℂ))) = (N : ℂ) := fun k hk => by
      rw [Finset.sum_comm]; simp_rw [sum_zmod_char_eq]
      rw [Finset.sum_eq_single k (fun l hl hlk => if_neg fun hEq => hlk (by
        have h1 := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hl) hMN), ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hMN)] at h1))
        (fun h => absurd hk h), if_pos rfl]
    rw [Finset.sum_congr rfl hIn, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact Complex.ofReal_injective hC

/-- **Exact 4D Free Lattice Photon (Spin-Wave) Perimeter Law** on isotropic `T⁴(N)` (`N ≥ 2`). -/
theorem spinWave_rect_perimeter_law (N R T : ℕ) [NeZero N] (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N) {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    let J := rectLoopCurrentZM N R T hR hRN hT hTN
    spinWaveGreenForm (isoL N) J ≤ (27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)) ∧
    spinWaveWilsonExpect (isoL N) β q J = (Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * spinWaveGreenForm (isoL N) J) : ℂ) ∧
    Real.exp (-((27 * (q : ℝ) ^ 2) / (8 * β)) * (2 * (R : ℝ) + 2 * (T : ℝ))) ≤ (spinWaveWilsonExpect (isoL N) β q J).re ∧
    -(Real.log (spinWaveWilsonExpect (isoL N) β q J).re) / ((R : ℝ) * (T : ℝ)) ≤
      (27 * (q : ℝ) ^ 2 / (4 * β)) * (1 / (R : ℝ) + 1 / (T : ℝ)) := by
  intro J
  have hTne : (T : ZMod N) ≠ 0 := fun h => by have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt hTN] at this; omega
  have hRne : (R : ZMod N) ≠ 0 := fun h => by have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt hRN] at this; omega
  have h03 : dir1 (3 : Fin 4) ≠ dir1 0 := fun h => by have := congrArg Subtype.val h; simp [dir1] at this
  have hF12 : ∀ (μ : Fin 4) (p : Vertex (isoL N)), (μ = 1 ∨ μ = 2) → fourierCoeff1 N J.1.ofLp μ p = 0 := fun μ p hμ => by
    unfold fourierCoeff1; refine Finset.sum_eq_zero fun x _ => ?_
    rcases hμ with rfl | rfl <;> simp [J, rectLoopCurrentZM, rectLoopCurrent, edgeCell, dir1]
  let seg : ℕ → ZMod N → ℂ := fun M a => ∑ k ∈ Finset.range M, Complex.exp (-(2 * Real.pi * Complex.I * ((a.val * k : ℕ) : ℂ) / (N : ℂ)))
  have hF0 : ∀ p : Vertex (isoL N), fourierCoeff1 N J.1.ofLp 0 p =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I * (((p 3).val * T : ℕ) : ℂ) / (N : ℂ)))) * seg R (p 0) := fun p => by
    unfold fourierCoeff1; simp only [J, rectLoopCurrentZM, rectLoopCurrent, edgeCell, ↓reduceIte]
    have hSplit : ∀ x : Vertex (isoL N), ((if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 then (1 : ℝ)
        else if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = (T : ZMod N) then -1 else 0 : ℝ) : ℂ) * star (torusChar N p x) =
        (if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 then star (torusChar N p x) else 0) -
        (if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = (T : ZMod N) then star (torusChar N p x) else 0) := fun x => by split_ifs <;> simp_all
    simp_rw [hSplit, Finset.sum_sub_distrib, ← Finset.sum_filter, sub_mul, one_mul]; congr 1
    · refine Finset.sum_nbij' (fun x => (x 0).val) (fun k => ![((k : ZMod N)), 0, 0, 0]) ?_ ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hRN), Finset.mem_range.mp hk]⟩
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨_, h1, h2, h3⟩; ext ρ; fin_cases ρ <;> simp [h1, h2, h3]
      · intro k hk; exact ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hRN)
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨_, h1, h2, h3⟩; rw [star_torusChar]; congr 1; simp [Fin.sum_univ_four, h1, h2, h3]
    · rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun x => (x 0).val) (fun k => ![((k : ZMod N)), 0, 0, (T : ZMod N)]) ?_ ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hRN), Finset.mem_range.mp hk]⟩
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨_, h1, h2, h3⟩; ext ρ; fin_cases ρ <;> simp [h1, h2, h3]
      · intro k hk; exact ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hRN)
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨_, h1, h2, h3⟩
        rw [star_torusChar, ← Complex.exp_add]; congr 1
        simp only [Fin.sum_univ_four, h1, h2, h3, ZMod.val_zero, mul_zero, ZMod.val_natCast_of_lt hTN]; push_cast; ring
  have hF3 : ∀ p : Vertex (isoL N), fourierCoeff1 N J.1.ofLp 3 p =
      (Complex.exp (-(2 * Real.pi * Complex.I * (((p 0).val * R : ℕ) : ℂ) / (N : ℂ))) - 1) * seg T (p 3) := fun p => by
    unfold fourierCoeff1; simp only [J, rectLoopCurrentZM, rectLoopCurrent, edgeCell, if_neg h03, ↓reduceIte]
    have hSplit : ∀ x : Vertex (isoL N), ((if x 0 = (R : ZMod N) ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then (1 : ℝ)
        else if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then -1 else 0 : ℝ) : ℂ) * star (torusChar N p x) =
        (if x 0 = (R : ZMod N) ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then star (torusChar N p x) else 0) -
        (if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then star (torusChar N p x) else 0) := fun x => by split_ifs <;> simp_all
    simp_rw [hSplit, Finset.sum_sub_distrib, ← Finset.sum_filter, sub_mul, one_mul]; congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun x => (x 3).val) (fun k => ![(R : ZMod N), 0, 0, ((k : ZMod N))]) ?_ ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2.2.2
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hTN), Finset.mem_range.mp hk]⟩
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h0, h1, h2, _⟩; ext ρ; fin_cases ρ <;> simp [h0, h1, h2]
      · intro k hk; exact ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hTN)
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h0, h1, h2, _⟩
        rw [star_torusChar, ← Complex.exp_add]; congr 1
        simp only [Fin.sum_univ_four, h0, h1, h2, ZMod.val_zero, mul_zero, ZMod.val_natCast_of_lt hRN]; push_cast; ring
    · refine Finset.sum_nbij' (fun x => (x 3).val) (fun k => ![0, 0, 0, ((k : ZMod N))]) ?_ ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2.2.2
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hTN), Finset.mem_range.mp hk]⟩
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h0, h1, h2, _⟩; ext ρ; fin_cases ρ <;> simp [h0, h1, h2]
      · intro k hk; exact ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk) hTN)
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h0, h1, h2, _⟩; rw [star_torusChar]; congr 1; simp [Fin.sum_univ_four, h0, h1, h2]
  have hNorm1Sub : ∀ t : ℝ, ‖1 - Complex.exp (-(t : ℂ) * Complex.I)‖ ^ 2 ≤ 4 := fun t => by
    have h1 : ‖1 - Complex.exp (-(t : ℂ) * Complex.I)‖ ≤ 2 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(t : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]; norm_num
    nlinarith [norm_nonneg (1 - Complex.exp (-(t : ℂ) * Complex.I))]
  have hDirBound : ∀ (M : ℕ) (hMN : M ≤ N) (sp : Vertex (isoL N) ≃ ZMod N × (Fin 3 → ZMod N)) (f : Vertex (isoL N) → ℂ),
      (∀ p, (sp p).2 = 0 → f p = 0) → (∀ p, ‖f p‖ ^ 2 ≤ 4 * ‖seg M (sp p).1‖ ^ 2) →
      (∀ p, ∑ j : Fin 3, 4 * (Real.sin (Real.pi * (((sp p).2 j).val : ℝ) / (N : ℝ))) ^ 2 ≤ lapEig N p) →
      (1 / ((N : ℝ) ^ 4)) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL N))).erase 0, ‖f p‖ ^ 2 / lapEig N p ≤ (27 / 2 : ℝ) * (M : ℝ) := fun M hMN sp f hZero hEst hLam => by
    have hTermLe : ∀ p ∈ (Finset.univ : Finset (Vertex (isoL N))).erase 0, ‖f p‖ ^ 2 / lapEig N p ≤
        if (sp p).2 = 0 then 0 else 4 * ‖seg M (sp p).1‖ ^ 2 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * (((sp p).2 j).val : ℝ) / (N : ℝ))) ^ 2) := fun p _ => by
      split_ifs with hq0
      · rw [hZero p hq0]; simp
      · have hLamPos : 0 < ∑ j : Fin 3, 4 * (Real.sin (Real.pi * (((sp p).2 j).val : ℝ) / (N : ℝ))) ^ 2 := by
          obtain ⟨j, hj⟩ : ∃ j : Fin 3, (sp p).2 j ≠ 0 := by by_contra h; push Not at h; exact hq0 (funext h)
          have hvPos : 0 < ((sp p).2 j).val := Nat.pos_of_ne_zero fun h0 => hj ((ZMod.val_eq_zero _).mp h0)
          have hvLt : ((sp p).2 j).val < N := ((sp p).2 j).val_lt
          have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
          have hSin : 0 < Real.sin (Real.pi * (((sp p).2 j).val : ℝ) / (N : ℝ)) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hNPos]; nlinarith [Real.pi_pos, (show (((sp p).2 j).val : ℝ) < (N : ℝ) by exact_mod_cast hvLt)])
          exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j : Fin 3 => 4 * (Real.sin (Real.pi * (((sp p).2 j).val : ℝ) / (N : ℝ))) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j))
        exact (div_le_div_of_nonneg_right (hEst p) (hLamPos.le.trans (hLam p))).trans (div_le_div_of_nonneg_left (by positivity) hLamPos (hLam p))
    calc _ ≤ (1 / ((N : ℝ) ^ 4)) * ∑ p : Vertex (isoL N), (if (sp p).2 = 0 then 0 else 4 * ‖seg M (sp p).1‖ ^ 2 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * (((sp p).2 j).val : ℝ) / (N : ℝ))) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hTermLe).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by split_ifs <;> positivity)) (by positivity)
      _ = 4 * ((1 / (N : ℝ)) * ∑ a : ZMod N, ‖seg M a‖ ^ 2) * ((1 / ((N : ℝ) ^ 3)) * ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0, 1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2)) := by
          rw [Fintype.sum_equiv sp _ (fun pq => if pq.2 = 0 then 0 else 4 * ‖seg M pq.1‖ ^ 2 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((pq.2 j).val : ℝ) / (N : ℝ))) ^ 2)) (fun _ => rfl), Fintype.sum_prod_type]
          have hDrop0 : ∀ a : ZMod N, ∑ q : Fin 3 → ZMod N, (if q = 0 then 0 else 4 * ‖seg M a‖ ^ 2 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2)) =
              ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0, (if q = 0 then 0 else 4 * ‖seg M a‖ ^ 2 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2)) := fun a => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod N)), if_pos rfl, zero_add]
          simp_rw [hDrop0]
          have hIn : ∀ a : ZMod N, ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0, (if q = 0 then 0 else 4 * ‖seg M a‖ ^ 2 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2)) =
              (4 * ‖seg M a‖ ^ 2) * ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod N)).erase 0, 1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (N : ℝ))) ^ 2) := fun a => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => by rw [if_neg (Finset.ne_of_mem_erase hq)]; ring
          simp_rw [hIn, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ 4 * (M : ℝ) * (27 / 8 : ℝ) := by rw [parseval_1d_segment N M hMN]; exact mul_le_mul_of_nonneg_left (sum_inv_lapEig3_le N hN) (by positivity)
      _ = (27 / 2 : ℝ) * (M : ℝ) := by ring
  let split0 : Vertex (isoL N) ≃ ZMod N × (Fin 3 → ZMod N) :=
    { toFun := fun p => (p 0, ![p 1, p 2, p 3]), invFun := fun pq => ![pq.1, pq.2 0, pq.2 1, pq.2 2],
      left_inv := fun p => by ext ρ; fin_cases ρ <;> rfl, right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext j; fin_cases j <;> rfl) }
  let split3 : Vertex (isoL N) ≃ ZMod N × (Fin 3 → ZMod N) :=
    { toFun := fun p => (p 3, ![p 0, p 1, p 2]), invFun := fun pq => ![pq.2 0, pq.2 1, pq.2 2, pq.1],
      left_inv := fun p => by ext ρ; fin_cases ρ <;> rfl, right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext j; fin_cases j <;> rfl) }
  have hDir0Bound := hDirBound R hRN.le split0 (fourierCoeff1 N J.1.ofLp 0)
    (fun p hq0 => by have hp3 : p 3 = 0 := congrFun hq0 2; rw [hF0 p, hp3]; simp)
    (fun p => by rw [hF0 p, norm_mul, mul_pow, show -(2 * Real.pi * Complex.I * (((p 3).val * T : ℕ) : ℂ) / (N : ℂ)) = -((2 * Real.pi * (((p 3).val * T : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact mul_le_mul_of_nonneg_right (hNorm1Sub _) (sq_nonneg _))
    (fun p => by unfold lapEig; simp only [Fin.sum_univ_three, Fin.sum_univ_four, split0, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith [sq_nonneg (Real.sin (Real.pi * ((p 0).val : ℝ) / (N : ℝ)))])
  have hDir3Bound := hDirBound T hTN.le split3 (fourierCoeff1 N J.1.ofLp 3)
    (fun p hq0 => by have hp0 : p 0 = 0 := congrFun hq0 0; rw [hF3 p, hp0]; simp)
    (fun p => by rw [hF3 p, norm_mul, mul_pow, norm_sub_rev, show -(2 * Real.pi * Complex.I * (((p 0).val * R : ℕ) : ℂ) / (N : ℂ)) = -((2 * Real.pi * (((p 0).val * R : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact mul_le_mul_of_nonneg_right (hNorm1Sub _) (sq_nonneg _))
    (fun p => by unfold lapEig; simp only [Fin.sum_univ_three, Fin.sum_univ_four, split3, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith [sq_nonneg (Real.sin (Real.pi * ((p 3).val : ℝ) / (N : ℝ)))])
  have hGreen : spinWaveGreenForm (isoL N) J ≤ (27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
    rw [spinWaveGreenForm_eq_fourier N hN J, Fin.sum_univ_four]
    simp_rw [hF12 1 _ (Or.inl rfl), hF12 2 _ (Or.inr rfl), norm_zero, zero_pow two_ne_zero, zero_div, Finset.sum_const_zero, add_zero, mul_add]
    linarith
  have hExp := spinWaveWilsonExpect_eq_exp (isoL N) hβ q J
  have hReEq : (spinWaveWilsonExpect (isoL N) β q J).re = Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * spinWaveGreenForm (isoL N) J) := by rw [hExp, Complex.ofReal_re]
  have hPerim : Real.exp (-((27 * (q : ℝ) ^ 2) / (8 * β)) * (2 * (R : ℝ) + 2 * (T : ℝ))) ≤ (spinWaveWilsonExpect (isoL N) β q J).re := by
    rw [hReEq]; refine Real.exp_le_exp.mpr ?_
    calc -((27 * (q : ℝ) ^ 2) / (8 * β)) * (2 * (R : ℝ) + 2 * (T : ℝ)) = -((q : ℝ) ^ 2 / (2 * β) * ((27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)))) := by ring
      _ ≤ -((q : ℝ) ^ 2 / (2 * β) * spinWaveGreenForm (isoL N) J) := neg_le_neg (mul_le_mul_of_nonneg_left hGreen (by positivity))
      _ = -((q : ℝ) ^ 2 / (2 * β)) * spinWaveGreenForm (isoL N) J := by ring
  have hTension : -(Real.log (spinWaveWilsonExpect (isoL N) β q J).re) / ((R : ℝ) * (T : ℝ)) ≤ (27 * (q : ℝ) ^ 2 / (4 * β)) * (1 / (R : ℝ) + 1 / (T : ℝ)) := by
    rw [hReEq, Real.log_exp]
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR; have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hDiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGreen (by positivity : 0 ≤ (q : ℝ) ^ 2 / (2 * β))) (mul_pos hRpos hTpos).le
    calc -(-((q : ℝ) ^ 2 / (2 * β)) * spinWaveGreenForm (isoL N) J) / ((R : ℝ) * (T : ℝ))
        = ((q : ℝ) ^ 2 / (2 * β) * spinWaveGreenForm (isoL N) J) / ((R : ℝ) * (T : ℝ)) := by ring
      _ ≤ ((q : ℝ) ^ 2 / (2 * β) * ((27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)))) / ((R : ℝ) * (T : ℝ)) := hDiv
      _ = (27 * (q : ℝ) ^ 2 / (4 * β)) * (1 / (R : ℝ) + 1 / (T : ℝ)) := by field_simp [hRpos.ne', hTpos.ne', hβ.ne']; ring
  exact ⟨hGreen, hExp, hPerim, hTension⟩

end
end EverythingIsALie.LatticeGauge.U1D4SpinWave
