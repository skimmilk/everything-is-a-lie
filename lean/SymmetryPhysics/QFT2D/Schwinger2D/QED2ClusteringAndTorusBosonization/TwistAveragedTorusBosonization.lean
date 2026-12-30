/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.FayTrisecantTorus
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.LaplaceGaussianFourier
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.TorusFluxGaugeIntegral

/-!
# Exact All-`n` Twist-Averaged Torus Bosonization Identity at Critical `β² = 4π`

Resolves the finite-volume torus obstruction between the massless Dirac fermion determinant and
the critical `β² = 4π` neutral bosonic Coulomb gas on any rectangular torus `T²(L₁, L₂)`
(`ρ = L₂ / L₁ = Im τ > 0`):

1. **Neutral Bosonic Coulomb-Gas Weight (`torusNeutralCoulombEnergy`, `torusCoulombGasWeight`):**
   defines `Z_gas^{T²}(x, y) = exp(-4π (∑_{i<j} G₀(x_i - x_j) + ∑_{i<j} G₀(y_i - y_j) - ∑_{i,j} G₀(x_i - y_j)))`
   from the exact zero-mode-subtracted torus massless Green's function `torusMasslessGreen L₁ L₂`
   and proves its exact theta-function product representation.
2. **Pointwise Twist-Weighted Determinant Identity (`twistWeighted_det_twistedSzegoDimless_sq`):**
   using the all-`n` Fay trisecant identity (`det_twistedSzegoDimless_eq`), keeps the
   position-dependent twist factor `exp(-2π ρ (α₁ + δ₁)²) ‖ϑ₁(u + ∑(z_k - w_k) | iρ)‖²` explicitly
   inside the integrand before averaging over the flat `U(1)` boundary twist `α ∈ [0, 1]²`.
3. **Exact All-`n` Twist-Averaged Torus Bosonization (`twistAveraged_torus_bosonization_dimless`,
   `twistAveraged_torus_bosonization_phys`):** proves for EVERY `n : ℕ` (in particular every
   `n ≥ 1`), every rectangular torus `T²(L₁, L₂)`, and all pairwise distinct positions `(x_i, y_j)`:
   - `∫_{[0,1]²} d²α · e^{-2π ρ α₁²} |ϑ₁(α₂ + iρ α₁ | iρ)|² · |det K_α(z_i - w_j)|² = (1 / √(2 Im τ)) · Z_gas^{T²}(x, y)`
     with the SINGLE universal constant `1 / √(2 Im τ) = 1 / √(2 L₂ / L₁)`, strictly independent
     of `n` and of all positions `(x_i, y_j)`;
   - `(flatPartitionRect L₁ L₂)⁻¹ ∫_{[0,1]²} d²α · detFlat(0, 0, α) · |det S_α^{phys}(z_i - w_j)|² = (η(iρ)² / L₁)^{2n} · Z_gas^{T²}(x, y)`.
4. **Single Antiperiodic Obstruction vs. Twist Averaging (`antiperiodic_szego_sq_eq_ratio`,
   `antiperiodic_szego_halfPeriod_eq_zero`):** proves at `n = 1` that the single antiperiodic
   (`α = (1/2, 1/2)`) kernel squared equals `e^{-2π ρ (d₂/L₂)²} |ϑ₃(z | iρ) / ϑ₃(0 | iρ)|²`
   times `Z_gas^{T²}`, which vanishes identically at the half-period `(L₁/2, L₂/2)` while the
   twist-averaged / bosonic weight is strictly positive.

**Scope honesty:** This establishes the exact all-`n` torus bosonization identity for the
**massless** theory, order by order in the perturbative mass expansion on `T²(L₁, L₂)`. It does
**not** construct an interacting continuum Radon probability measure on `𝒮'(T²)` at `β² = 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real BigOperators Matrix
open MeasureTheory Set
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Torus Complex Coordinates & Neutral Coulomb-Gas Weight -/

/-- Complex torus coordinate `z(x) = (x₁ + i x₂) / L₁` mapping `T²(L₁, L₂)` onto `ℂ / (ℤ + i (L₂/L₁) ℤ)`. -/
def torusComplexCoord (L₁ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 / L₁ : ℝ) : ℂ) + Complex.I * ((p.2 / L₁ : ℝ) : ℂ)

lemma torusComplexCoord_sub (L₁ : ℝ) (x y : ℝ × ℝ) :
    torusComplexCoord L₁ (x - y) = torusComplexCoord L₁ x - torusComplexCoord L₁ y := by
  unfold torusComplexCoord
  simp only [Prod.fst_sub, Prod.snd_sub, sub_div, Complex.ofReal_sub]; ring

lemma torusComplexCoord_eq_rect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (d : ℝ × ℝ) :
    torusComplexCoord L₁ d =
      ((d.1 / L₁ : ℝ) : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * ((d.2 / L₂ : ℝ) : ℂ) := by
  unfold torusComplexCoord
  have h : (L₂ / L₁) * (d.2 / L₂) = d.2 / L₁ := by field_simp [hL₁.ne', hL₂.ne']
  rw [mul_assoc, ← Complex.ofReal_mul, h]

lemma notInTorusLattice_iff_complex {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (d : ℝ × ℝ) :
    NotInTorusLattice L₁ L₂ d ↔ NotInComplexLattice (L₂ / L₁) (torusComplexCoord L₁ d) := by
  constructor
  · intro hd n m heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [torusComplexCoord, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, mul_zero, sub_zero,
      add_zero, zero_add] at hre him
    have h1 : d.1 + ((-n : ℤ) : ℝ) * L₁ = 0 := by
      have := (div_eq_iff hL₁.ne').mp hre; push_cast; linarith
    have h2 : d.2 + ((-m : ℤ) : ℝ) * L₂ = 0 := by
      have : d.2 / L₁ = (L₂ / L₁) * (m : ℝ) := him
      field_simp [hL₁.ne'] at this; push_cast; linarith
    exact hd (-n, -m) (Prod.ext h1 h2)
  · intro hc k hk
    have h1 : d.1 = ((-k.1 : ℤ) : ℝ) * L₁ := by
      have := congrArg Prod.fst hk; dsimp at this; push_cast; linarith
    have h2 : d.2 = ((-k.2 : ℤ) : ℝ) * L₂ := by
      have := congrArg Prod.snd hk; dsimp at this; push_cast; linarith
    refine hc (-k.1) (-k.2) ?_
    rw [torusComplexCoord_eq_rect hL₁ hL₂]
    have d1 : d.1 / L₁ = ((-k.1 : ℤ) : ℝ) := by rw [h1, mul_div_cancel_right₀ _ hL₁.ne']
    have d2 : d.2 / L₂ = ((-k.2 : ℤ) : ℝ) := by rw [h2, mul_div_cancel_right₀ _ hL₂.ne']
    rw [d1, d2]; push_cast; ring

/-- Neutral `n`-pair Coulomb energy on `T²(L₁, L₂)` built from `torusMasslessGreen L₁ L₂`:
`E_n(x, y) = ∑_{i < j} (G₀(x_i - x_j) + G₀(y_i - y_j)) - ∑_{i, j} G₀(x_i - y_j)`. -/
def torusNeutralCoulombEnergy (L₁ L₂ : ℝ) {n : ℕ} (x y : Fin n → ℝ × ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (torusMasslessGreen L₁ L₂ (x i - x j) + torusMasslessGreen L₁ L₂ (y i - y j))) -
    ∑ i : Fin n, ∑ j : Fin n, torusMasslessGreen L₁ L₂ (x i - y j)

/-- Critical `β² = 4π` neutral bosonic Coulomb-gas weight on `T²(L₁, L₂)`:
`Z_gas^{T²}(x, y) = exp(-4π E_n(x, y))`. -/
def torusCoulombGasWeight (L₁ L₂ : ℝ) {n : ℕ} (x y : Fin n → ℝ × ℝ) : ℝ :=
  Real.exp (-4 * Real.pi * torusNeutralCoulombEnergy L₁ L₂ x y)

lemma torusCoulombGasWeight_pos (L₁ L₂ : ℝ) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    0 < torusCoulombGasWeight L₁ L₂ x y := Real.exp_pos _

/-- **Exact Theta-Function Representation of the Torus Neutral Coulomb-Gas Weight:**
under pairwise non-coincidence on `T²(L₁, L₂)`, `Z_gas^{T²}(x, y)` equals
`e^{2π ρ δ₁²} η(iρ)^{2n} (∏_{i < j} ‖ϑ₁(z_i - z_j)‖² ‖ϑ₁(w_j - w_i)‖²) / (∏_{i, j} ‖ϑ₁(z_i - w_j)‖²)`. -/
theorem torusCoulombGasWeight_eq_theta {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {n : ℕ} (x y : Fin n → ℝ × ℝ)
    (hxx : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (x i - x j))
    (hyy : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (y i - y j))
    (hxy : ∀ i j : Fin n, NotInTorusLattice L₁ L₂ (x i - y j)) :
    let ρ := L₂ / L₁
    let z := fun i => torusComplexCoord L₁ (x i)
    let w := fun j => torusComplexCoord L₁ (y j)
    let δ₁ := ∑ k : Fin n, ((x k).2 - (y k).2) / L₂
    torusCoulombGasWeight L₁ L₂ x y =
      Real.exp (2 * Real.pi * ρ * δ₁ ^ 2) * dedekindEtaRect ρ ^ (2 * n) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            (‖jacobiTheta1Rect ρ (z i - z j)‖ ^ 2 * ‖jacobiTheta1Rect ρ (w j - w i)‖ ^ 2)) /
          (∏ i : Fin n, ∏ j : Fin n, ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2)) := by
  intro ρ z w δ₁
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hη : dedekindEtaRect ρ ≠ 0 := (dedekindEtaRect_pos hρ).ne'
  have hG_exp : ∀ d : ℝ × ℝ, NotInTorusLattice L₁ L₂ d →
      Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ d) =
        Real.exp (-2 * Real.pi * ρ * (d.2 / L₂) ^ 2) *
          (‖jacobiTheta1Rect ρ (torusComplexCoord L₁ d)‖ ^ 2 / dedekindEtaRect ρ ^ 2) := fun d hd => by
    rw [exp_neg_four_pi_torusMasslessGreen hL₁ hL₂ hd]
    dsimp only [detFlat]
    rw [zero_add, zero_add, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (dedekindEtaRect_pos hρ).le, ← torusComplexCoord_eq_rect hL₁ hL₂ d]
    dsimp only [ρ]; rw [div_pow, div_pow]
  unfold torusCoulombGasWeight torusNeutralCoulombEnergy
  rw [mul_sub, Real.exp_sub, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
  simp_rw [Finset.mul_sum, Real.exp_sum, mul_add, Real.exp_add]
  have hnum_rw :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (x i - x j)) *
          Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (y i - y j)))) =
      Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (((x i).2 / L₂ - (x j).2 / L₂) ^ 2 + ((y i).2 / L₂ - (y j).2 / L₂) ^ 2)) *
      ((dedekindEtaRect ρ ^ 2)⁻¹ ^ (2 * ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (‖jacobiTheta1Rect ρ (z i - z j)‖ ^ 2 * ‖jacobiTheta1Rect ρ (w j - w i)‖ ^ 2)) := by
    have hstep : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (fun j => i < j),
        Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (x i - x j)) *
          Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (y i - y j)) =
        Real.exp (-2 * Real.pi * ρ * (((x i).2 / L₂ - (x j).2 / L₂) ^ 2 + ((y i).2 / L₂ - (y j).2 / L₂) ^ 2)) *
          ((dedekindEtaRect ρ ^ 2)⁻¹ ^ 2) *
          (‖jacobiTheta1Rect ρ (z i - z j)‖ ^ 2 * ‖jacobiTheta1Rect ρ (w j - w i)‖ ^ 2) := fun i j hj => by
      have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      rw [hG_exp _ (hxx i j hne), hG_exp _ (hyy i j hne), torusComplexCoord_sub, torusComplexCoord_sub]
      have hflip : ‖jacobiTheta1Rect ρ (w i - w j)‖ = ‖jacobiTheta1Rect ρ (w j - w i)‖ := by
        rw [show w i - w j = -(w j - w i) by ring, jacobiTheta1Rect_neg, norm_neg]
      rw [show (x i - x j).2 / L₂ = (x i).2 / L₂ - (x j).2 / L₂ by simp [sub_div],
        show (y i - y j).2 / L₂ = (y i).2 / L₂ - (y j).2 / L₂ by simp [sub_div], hflip]
      rw [mul_add, Real.exp_add]; ring
    rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl (hstep i)]
    simp only [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, ← pow_mul,
      ← Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have hden_rw :
      (∏ i : Fin n, ∏ j : Fin n, Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (x i - y j))) =
      Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j : Fin n, ((x i).2 / L₂ - (y j).2 / L₂) ^ 2) *
      ((dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * n)) *
      (∏ i : Fin n, ∏ j : Fin n, ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2) := by
    have hstep : ∀ i j : Fin n,
        Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (x i - y j)) =
        Real.exp (-2 * Real.pi * ρ * ((x i).2 / L₂ - (y j).2 / L₂) ^ 2) *
          (dedekindEtaRect ρ ^ 2)⁻¹ * ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2 := fun i j => by
      rw [hG_exp _ (hxy i j), torusComplexCoord_sub,
        show (x i - y j).2 / L₂ = (x i).2 / L₂ - (y j).2 / L₂ by simp [sub_div]]; ring
    simp_rw [hstep, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, ← Finset.mul_sum]
  rw [hnum_rw, hden_rw, card_lt_pairs n]
  have hexp_ratio :
      Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (((x i).2 / L₂ - (x j).2 / L₂) ^ 2 + ((y i).2 / L₂ - (y j).2 / L₂) ^ 2)) /
      Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j : Fin n, ((x i).2 / L₂ - (y j).2 / L₂) ^ 2) =
      Real.exp (2 * Real.pi * ρ * δ₁ ^ 2) := by
    rw [← Real.exp_sub, ← mul_sub, sum_sq_neutral_dipole (fun i => (x i).2 / L₂) (fun j => (y j).2 / L₂)]
    have hδ : (∑ k : Fin n, ((x k).2 / L₂ - (y k).2 / L₂)) = δ₁ := by
      dsimp [δ₁]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hδ]; congr 1; ring
  have heta_ratio :
      ((dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * (n - 1))) / ((dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * n)) =
      dedekindEtaRect ρ ^ (2 * n) := by
    have hpow : n * (n - 1) + n = n * n := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.mul_succ, add_comm]
    have hne : (dedekindEtaRect ρ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hη)
    have hne1 : (dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * (n - 1)) ≠ 0 := pow_ne_zero _ hne
    rw [← hpow, pow_add, div_mul_eq_div_div, div_self hne1, one_div, inv_pow, inv_inv, ← pow_mul]
  have hden_ne : (∏ i : Fin n, ∏ j : Fin n, ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr ((jacobiTheta1Rect_ne_zero_iff hρ _).mpr (by
        rw [← torusComplexCoord_sub]; exact (notInTorusLattice_iff_complex hL₁ hL₂ _).mp (hxy i j))))
  have he_ne : Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j : Fin n, ((x i).2 / L₂ - (y j).2 / L₂) ^ 2) ≠ 0 :=
    Real.exp_ne_zero _
  have hηp_ne : (dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * n) ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hη))
  calc (Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (((x i).2 / L₂ - (x j).2 / L₂) ^ 2 + ((y i).2 / L₂ - (y j).2 / L₂) ^ 2)) *
        ((dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * (n - 1))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (‖jacobiTheta1Rect ρ (z i - z j)‖ ^ 2 * ‖jacobiTheta1Rect ρ (w j - w i)‖ ^ 2))) /
      (Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j : Fin n, ((x i).2 / L₂ - (y j).2 / L₂) ^ 2) *
        ((dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * n)) *
        (∏ i : Fin n, ∏ j : Fin n, ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2))
      = (Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (((x i).2 / L₂ - (x j).2 / L₂) ^ 2 + ((y i).2 / L₂ - (y j).2 / L₂) ^ 2)) /
          Real.exp (-2 * Real.pi * ρ * ∑ i : Fin n, ∑ j : Fin n, ((x i).2 / L₂ - (y j).2 / L₂) ^ 2)) *
        (((dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * (n - 1))) / ((dedekindEtaRect ρ ^ 2)⁻¹ ^ (n * n))) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            (‖jacobiTheta1Rect ρ (z i - z j)‖ ^ 2 * ‖jacobiTheta1Rect ρ (w j - w i)‖ ^ 2)) /
          (∏ i : Fin n, ∏ j : Fin n, ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2)) := by
          field_simp [he_ne, hηp_ne, hden_ne]
    _ = _ := by rw [hexp_ratio, heta_ratio]

/-! ### 2. Exact Pointwise Twist-Weighted Determinant & All-`n` Twist-Averaged Bosonization -/

/-- **Pointwise Twist-Weighted Fay–Bosonization Identity:**
for every `α` with `u = α₂ + iρ α₁ ∉ ℤ + iρ ℤ` and pairwise distinct `(x_i, y_j)` on `T²(L₁, L₂)`,
keeps the position-shifted factor `exp(-2π ρ (α₁ + δ₁)²) ‖ϑ₁(u + ∑(z_k - w_k) | iρ)‖²` explicitly
in front of the neutral Coulomb-gas weight `torusCoulombGasWeight L₁ L₂ x y`. -/
theorem twistWeighted_det_twistedSzegoDimless_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {n : ℕ} (x y : Fin n → ℝ × ℝ)
    (hxx : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (x i - x j))
    (hyy : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (y i - y j))
    (hxy : ∀ i j : Fin n, NotInTorusLattice L₁ L₂ (x i - y j))
    {α : ℝ × ℝ}
    (hα : NotInComplexLattice (L₂ / L₁) ((α.2 : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * (α.1 : ℂ))) :
    let ρ := L₂ / L₁
    let u := (α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)
    let z := fun i => torusComplexCoord L₁ (x i)
    let w := fun j => torusComplexCoord L₁ (y j)
    let δ₁ := ∑ k : Fin n, ((x k).2 - (y k).2) / L₂
    Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) * ‖jacobiTheta1Rect ρ u‖ ^ 2 *
        ‖(Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)).det‖ ^ 2 =
      Real.exp (-2 * Real.pi * ρ * (α.1 + δ₁) ^ 2) *
        ‖jacobiTheta1Rect ρ (u + ∑ k : Fin n, (z k - w k))‖ ^ 2 *
        torusCoulombGasWeight L₁ L₂ x y := by
  intro ρ u z w δ₁
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hu_ne : ‖jacobiTheta1Rect ρ u‖ ≠ 0 := norm_ne_zero_iff.mpr ((jacobiTheta1Rect_ne_zero_iff hρ u).mpr hα)
  have hzw : ∀ i j : Fin n, NotInComplexLattice ρ (z i - w j) := fun i j => by
    rw [← torusComplexCoord_sub]; exact (notInTorusLattice_iff_complex hL₁ hL₂ _).mp (hxy i j)
  rw [det_twistedSzegoDimless_eq hρ hα z w hzw]
  simp only [norm_mul, norm_div, norm_pow, norm_prod, mul_pow, div_pow, ← pow_mul,
    Complex.norm_real, Real.norm_of_nonneg (dedekindEtaRect_pos hρ).le]
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * ∑ k : Fin n, (z k - w k))‖ ^ 2 =
      Real.exp (-4 * Real.pi * ρ * α.1 * δ₁) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    have him : (∑ k : Fin n, (z k - w k)).im = ρ * δ₁ := by
      rw [Complex.im_sum]; dsimp [z, w, δ₁, torusComplexCoord]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
        dsimp [ρ]; simp; field_simp [hL₁.ne', hL₂.ne']
    have hre : (2 * Real.pi * Complex.I * (α.1 : ℂ) * ∑ k : Fin n, (z k - w k)).re =
        -2 * Real.pi * ρ * α.1 * δ₁ := by
      have h1 : 2 * Real.pi * Complex.I * (α.1 : ℂ) = ((2 * Real.pi * α.1 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, him]; ring
    rw [hre]; congr 1; push_cast; ring
  have hcomb_exp : Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) * Real.exp (-4 * Real.pi * ρ * α.1 * δ₁) =
      Real.exp (-2 * Real.pi * ρ * (α.1 + δ₁) ^ 2) * Real.exp (2 * Real.pi * ρ * δ₁ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hexp_norm, torusCoulombGasWeight_eq_theta hL₁ hL₂ x y hxx hyy hxy]
  simp only [← Finset.prod_pow, mul_pow]
  have hcancel : ‖jacobiTheta1Rect ρ u‖ ^ 2 * (‖jacobiTheta1Rect ρ (u + ∑ k : Fin n, (z k - w k))‖ ^ 2 /
      ‖jacobiTheta1Rect ρ u‖ ^ 2) = ‖jacobiTheta1Rect ρ (u + ∑ k : Fin n, (z k - w k))‖ ^ 2 :=
    mul_div_cancel₀ _ (pow_ne_zero 2 hu_ne)
  calc Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) * ‖jacobiTheta1Rect ρ u‖ ^ 2 *
        (Real.exp (-4 * Real.pi * ρ * α.1 * δ₁) * dedekindEtaRect ρ ^ (n * 2) *
          (‖jacobiTheta1Rect ρ (u + ∑ k : Fin n, (z k - w k))‖ ^ 2 / ‖jacobiTheta1Rect ρ u‖ ^ 2) *
          ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
              (‖jacobiTheta1Rect ρ (z i - z j)‖ ^ 2 * ‖jacobiTheta1Rect ρ (w j - w i)‖ ^ 2)) /
            (∏ i : Fin n, ∏ j : Fin n, ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2)))
      = (Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) * Real.exp (-4 * Real.pi * ρ * α.1 * δ₁)) *
        (‖jacobiTheta1Rect ρ u‖ ^ 2 * (‖jacobiTheta1Rect ρ (u + ∑ k : Fin n, (z k - w k))‖ ^ 2 /
          ‖jacobiTheta1Rect ρ u‖ ^ 2)) *
        dedekindEtaRect ρ ^ (2 * n) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            (‖jacobiTheta1Rect ρ (z i - z j)‖ ^ 2 * ‖jacobiTheta1Rect ρ (w j - w i)‖ ^ 2)) /
          (∏ i : Fin n, ∏ j : Fin n, ‖jacobiTheta1Rect ρ (z i - w j)‖ ^ 2)) := by
          rw [mul_comm n 2]; ring
    _ = _ := by rw [hcomb_exp, hcancel]; ring

private lemma unitSquare_ae_mem_Ioo :
    ∀ᵐ α : ℝ × ℝ ∂(volume.restrict unitSquare), α ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hdiff : (unitSquare : Set (ℝ × ℝ)) \ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊆
      (({(0 : ℝ), 1} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({(0 : ℝ), 1} : Set ℝ)) := by
    rintro ⟨a, b⟩ ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hnot⟩
    by_contra h
    rw [Set.mem_union, not_or] at h
    apply hnot
    have ha0' : a ≠ 0 := fun heq => h.1 ⟨Or.inl heq, trivial⟩
    have ha1' : a ≠ 1 := fun heq => h.1 ⟨Or.inr heq, trivial⟩
    have hb0' : b ≠ 0 := fun heq => h.2 ⟨trivial, Or.inl heq⟩
    have hb1' : b ≠ 1 := fun heq => h.2 ⟨trivial, Or.inr heq⟩
    exact ⟨⟨lt_of_le_of_ne ha0 ha0'.symm, lt_of_le_of_ne ha1 ha1'⟩,
      ⟨lt_of_le_of_ne hb0 hb0'.symm, lt_of_le_of_ne hb1 hb1'⟩⟩
  have hmeas0 : volume (({(0 : ℝ), 1} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).measure_zero volume, zero_mul]
  have hmeas1 : volume ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ), 1} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).measure_zero volume, mul_zero]
  have hzero : volume ((unitSquare : Set (ℝ × ℝ)) \ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) = 0 :=
    measure_mono_null hdiff (measure_union_null hmeas0 hmeas1)
  unfold unitSquare
  rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc), ae_iff]
  exact measure_mono_null (fun α hα => by
    have h := Classical.not_imp.mp hα
    exact ⟨h.1, h.2⟩) hzero

private lemma notInComplexLattice_of_mem_Ioo {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ × ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    NotInComplexLattice ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) := by
  intro n m heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.intCast_im, one_mul, mul_zero, zero_add] at him
  have hα1 : α.1 = (m : ℝ) := mul_left_cancel₀ hρ.ne' him
  have hm0 : (0 : ℝ) < (m : ℝ) := hα1 ▸ hα.1.1
  have hm1 : (m : ℝ) < 1 := hα1 ▸ hα.1.2
  have : (0 : ℤ) < m := by exact_mod_cast hm0
  have : m < (1 : ℤ) := by exact_mod_cast hm1
  omega

/-- **Exact All-`n` Twist-Averaged Torus Bosonization Theorem (Dimensionless Kernel):**
for EVERY `n : ℕ` (all orders `n ≥ 1` of the mass expansion), EVERY rectangular torus `T²(L₁, L₂)`,
and all pairwise distinct positions `(x_i, y_j)`, integrating the twist-weighted Szegő determinant
squared over all flat `U(1)` boundary twists `α ∈ [0, 1]²` equals the exact neutral `β² = 4π`
bosonic Coulomb-gas weight times the single universal constant `1 / √(2 Im τ) = 1 / √(2 L₂ / L₁)`,
strictly independent of `n` and of all positions `(x_i, y_j)`. -/
theorem twistAveraged_torus_bosonization_dimless {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {n : ℕ} (x y : Fin n → ℝ × ℝ)
    (hxx : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (x i - x j))
    (hyy : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (y i - y j))
    (hxy : ∀ i j : Fin n, NotInTorusLattice L₁ L₂ (x i - y j)) :
    let ρ := L₂ / L₁
    let z := fun i => torusComplexCoord L₁ (x i)
    let w := fun j => torusComplexCoord L₁ (y j)
    ∫ α in unitSquare,
        Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) *
          ‖jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))‖ ^ 2 *
          ‖(Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)).det‖ ^ 2 =
      (1 / Real.sqrt (2 * ρ)) * torusCoulombGasWeight L₁ L₂ x y := by
  intro ρ z w
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hη : dedekindEtaRect ρ ≠ 0 := (dedekindEtaRect_pos hρ).ne'
  set δ₁ : ℝ := ∑ k : Fin n, ((x k).2 - (y k).2) / L₂
  set δ₂ : ℝ := ∑ k : Fin n, ((x k).1 - (y k).1) / L₁
  have hΔ : (∑ k : Fin n, (z k - w k)) = (δ₂ : ℂ) + Complex.I * (ρ : ℂ) * (δ₁ : ℂ) := by
    have hterm : ∀ k : Fin n, z k - w k =
        ((((x k).1 - (y k).1) / L₁ : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((((x k).2 - (y k).2) / L₂ : ℝ) : ℂ) := fun k => by
      rw [← torusComplexCoord_sub, torusComplexCoord_eq_rect hL₁ hL₂]; dsimp [ρ]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]; rfl
  have hae : (fun α : ℝ × ℝ =>
        Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) *
          ‖jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))‖ ^ 2 *
          ‖(Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)).det‖ ^ 2) =ᵐ[volume.restrict unitSquare]
      (fun α : ℝ × ℝ => (dedekindEtaRect ρ ^ 2 * torusCoulombGasWeight L₁ L₂ x y) *
        detFlat L₁ L₂ (δ₁, δ₂) α) := by
    filter_upwards [unitSquare_ae_mem_Ioo] with α hα
    rw [twistWeighted_det_twistedSzegoDimless_sq hL₁ hL₂ x y hxx hyy hxy
      (notInComplexLattice_of_mem_Ioo hρ hα)]
    dsimp only [detFlat]
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (dedekindEtaRect_pos hρ).le, hΔ]
    have hu_eq : ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) + ((δ₂ : ℂ) + Complex.I * (ρ : ℂ) * (δ₁ : ℂ)) =
        ((δ₂ + α.2 : ℝ) : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * ((δ₁ + α.1 : ℝ) : ℂ) := by
      dsimp only [ρ]; push_cast; ring
    rw [hu_eq, add_comm α.1 δ₁]
    dsimp only [ρ] at hη ⊢
    field_simp [hη]
  have hint_sq : ∫ α in unitSquare, detFlat L₁ L₂ (δ₁, δ₂) α = flatPartitionRect L₁ L₂ := by
    have hio : IntegrableOn (detFlat L₁ L₂ (δ₁, δ₂)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
      (continuous_detFlat hL₁ hL₂ (δ₁, δ₂)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hio]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [integral_detFlat_unitSquare hL₁ hL₂ (δ₁, δ₂)]; rfl
  rw [integral_congr_ae hae, integral_const_mul, hint_sq]
  unfold flatPartitionRect
  have hsqrt : Real.sqrt (2 * (L₂ / L₁)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [ρ] at hη ⊢
  field_simp [hη, hsqrt]

/-- **Exact All-`n` Twist-Averaged Torus Bosonization Theorem (Physical Szegő Kernel):**
normalized by `flatPartitionRect L₁ L₂ = ∫_{[0,1]²} detFlat`, for EVERY `n : ℕ` and pairwise
distinct `(x_i, y_j)` on `T²(L₁, L₂)`:
`Z_flat⁻¹ ∫_{[0,1]²} d²α · detFlat(0, 0, α) · |det S_α^{phys}(z_i - w_j)|² =
  (η(iρ)² / L₁)^{2n} · Z_gas^{T²}(x, y)`. -/
theorem twistAveraged_torus_bosonization_phys {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {n : ℕ} (x y : Fin n → ℝ × ℝ)
    (hxx : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (x i - x j))
    (hyy : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (y i - y j))
    (hxy : ∀ i j : Fin n, NotInTorusLattice L₁ L₂ (x i - y j)) :
    let ρ := L₂ / L₁
    let z := fun i => torusComplexCoord L₁ (x i)
    let w := fun j => torusComplexCoord L₁ (y j)
    (flatPartitionRect L₁ L₂)⁻¹ *
      ∫ α in unitSquare, detFlat L₁ L₂ (0, 0) α *
        ‖(Matrix.of fun i j : Fin n => twistedSzegoPhys L₁ L₂ α (z i - w j)).det‖ ^ 2 =
      (dedekindEtaRect ρ ^ 2 / L₁) ^ (2 * n) * torusCoulombGasWeight L₁ L₂ x y := by
  intro ρ z w
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hη : dedekindEtaRect ρ ≠ 0 := (dedekindEtaRect_pos hρ).ne'
  have hdet_scale : ∀ α : ℝ × ℝ,
      ‖(Matrix.of fun i j : Fin n => twistedSzegoPhys L₁ L₂ α (z i - w j)).det‖ ^ 2 =
      (dedekindEtaRect ρ ^ 2 / L₁) ^ (2 * n) *
        ‖(Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)).det‖ ^ 2 := fun α => by
    have hM : (Matrix.of fun i j : Fin n => twistedSzegoPhys L₁ L₂ α (z i - w j)) =
        ((dedekindEtaRect ρ ^ 2 / L₁ : ℝ) : ℂ) •
          (Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)) := by
      ext i j; simp [twistedSzegoPhys_eq_mul_dimless hL₁ hL₂, ρ]
    rw [hM, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm n 2]
  have hrew : ∀ α : ℝ × ℝ,
      detFlat L₁ L₂ (0, 0) α * ‖(Matrix.of fun i j : Fin n => twistedSzegoPhys L₁ L₂ α (z i - w j)).det‖ ^ 2 =
      ((dedekindEtaRect ρ ^ 2 / L₁) ^ (2 * n) / dedekindEtaRect ρ ^ 2) *
        (Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) *
          ‖jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))‖ ^ 2 *
          ‖(Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)).det‖ ^ 2) := fun α => by
    rw [hdet_scale α]; dsimp only [detFlat]
    rw [zero_add, zero_add, norm_div, div_pow, Complex.norm_real,
      Real.norm_of_nonneg (dedekindEtaRect_pos hρ).le]
    dsimp only [ρ] at hη ⊢
    field_simp [hη]
  simp_rw [hrew, integral_const_mul]
  rw [twistAveraged_torus_bosonization_dimless hL₁ hL₂ x y hxx hyy hxy]
  unfold flatPartitionRect
  have hsqrt : Real.sqrt (2 * (L₂ / L₁)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [ρ] at hη ⊢
  field_simp [hη, hsqrt]

/-! ### 3. Single Antiperiodic Obstruction at `n = 1` vs. Twist Averaging -/

/-- **Exact `n = 1` Single Antiperiodic vs. Bosonic Coulomb-Gas Ratio:**
at the single antiperiodic twist `α = (1/2, 1/2)` and any non-coincident `x - y ∉ L₁ ℤ × L₂ ℤ`,
`|K_{(1/2,1/2)}(z(x - y))|² = e^{-2π ρ ((x - y)₂/L₂)²} |ϑ₃(z(x - y) | iρ) / ϑ₃(0 | iρ)|² · Z_gas^{T²}(![x], ![y])`. -/
theorem antiperiodic_szego_sq_eq_ratio {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {x y : ℝ × ℝ} (hxy : NotInTorusLattice L₁ L₂ (x - y)) :
    let ρ := L₂ / L₁
    let z := torusComplexCoord L₁ (x - y)
    ‖twistedSzegoDimless ρ (1 / 2, 1 / 2) z‖ ^ 2 =
      Real.exp (-2 * Real.pi * ρ * ((x - y).2 / L₂) ^ 2) *
        ‖jacobiTheta₂ z (Complex.I * (ρ : ℂ)) / jacobiTheta₂ 0 (Complex.I * (ρ : ℂ))‖ ^ 2 *
        torusCoulombGasWeight L₁ L₂ ![x] ![y] := by
  intro ρ z
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hη : dedekindEtaRect ρ ≠ 0 := (dedekindEtaRect_pos hρ).ne'
  have h1 := jacobiTheta1Rect_shift_half_eq_jacobiTheta₂ hρ z
  have h0 := jacobiTheta1Rect_shift_half_eq_jacobiTheta₂ hρ 0
  have hu : ((1 / 2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      1 / 2 + Complex.I * (ρ : ℂ) / 2 := by push_cast; ring
  have hK : twistedSzegoDimless ρ (1 / 2, 1 / 2) z =
      (dedekindEtaRect ρ : ℂ) * (jacobiTheta₂ z (Complex.I * (ρ : ℂ)) / jacobiTheta₂ 0 (Complex.I * (ρ : ℂ))) /
        jacobiTheta1Rect ρ z := by
    unfold twistedSzegoDimless cauchyThetaKernel
    rw [hu, show z + (1 / 2 + Complex.I * (ρ : ℂ) / 2) = z + 1 / 2 + Complex.I * (ρ : ℂ) / 2 by ring,
      h1, show (1 / 2 : ℂ) + Complex.I * (ρ : ℂ) / 2 = 0 + 1 / 2 + Complex.I * (ρ : ℂ) / 2 by ring, h0]
    have hphase : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * z) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * z) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
    have hexp_ne : ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    simp only [mul_zero, Complex.exp_zero, mul_one]
    calc Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * z) * (dedekindEtaRect ρ : ℂ) *
          (((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * z) *
            jacobiTheta₂ z (Complex.I * (ρ : ℂ)) /
          (((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) * jacobiTheta₂ 0 (Complex.I * (ρ : ℂ)) *
            jacobiTheta1Rect ρ z))
        = (Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * z) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * z)) *
          (((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) / ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ)) *
          ((dedekindEtaRect ρ : ℂ) * (jacobiTheta₂ z (Complex.I * (ρ : ℂ)) / jacobiTheta₂ 0 (Complex.I * (ρ : ℂ))) /
            jacobiTheta1Rect ρ z) := by ring
      _ = _ := by rw [hphase, div_self hexp_ne, one_mul, one_mul]
  have hgas : torusCoulombGasWeight L₁ L₂ ![x] ![y] =
      Real.exp (2 * Real.pi * ρ * ((x - y).2 / L₂) ^ 2) *
        (dedekindEtaRect ρ ^ 2 / ‖jacobiTheta1Rect ρ z‖ ^ 2) := by
    have h1n := torusCoulombGasWeight_eq_theta hL₁ hL₂ ![x] ![y]
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun i j => by simpa [Fin.eq_zero i, Fin.eq_zero j] using hxy)
    have hlt : ∀ i : Fin 1, Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := fun i => by
      ext j; simp [Subsingleton.elim i j]
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero, hlt, Finset.prod_empty,
      one_div] at h1n
    rw [h1n, ← torusComplexCoord_sub]; simp [z]; ring
  rw [hK, hgas, norm_div, norm_mul, div_pow, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (dedekindEtaRect_pos hρ).le]
  have hcancel : Real.exp (-2 * Real.pi * ρ * ((x - y).2 / L₂) ^ 2) *
      Real.exp (2 * Real.pi * ρ * ((x - y).2 / L₂) ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  calc dedekindEtaRect ρ ^ 2 * ‖jacobiTheta₂ z (Complex.I * (ρ : ℂ)) / jacobiTheta₂ 0 (Complex.I * (ρ : ℂ))‖ ^ 2 /
        ‖jacobiTheta1Rect ρ z‖ ^ 2
      = 1 * (‖jacobiTheta₂ z (Complex.I * (ρ : ℂ)) / jacobiTheta₂ 0 (Complex.I * (ρ : ℂ))‖ ^ 2 *
          (dedekindEtaRect ρ ^ 2 / ‖jacobiTheta1Rect ρ z‖ ^ 2)) := by ring
    _ = _ := by rw [← hcancel]; ring

/-- **Half-Period Vanishing of Single Antiperiodic Kernel vs. Strict Positivity of Twist Average:**
at `x - y = (L₁ / 2, L₂ / 2)`, the single antiperiodic Szegő kernel vanishes identically while
the twist-averaged / neutral bosonic Coulomb-gas weight is strictly positive. -/
theorem antiperiodic_szego_halfPeriod_eq_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    ‖twistedSzegoDimless (L₂ / L₁) (1 / 2, 1 / 2) (torusComplexCoord L₁ (L₁ / 2, L₂ / 2))‖ ^ 2 = 0 ∧
    0 < torusCoulombGasWeight L₁ L₂ ![(L₁ / 2, L₂ / 2)] ![(0, 0)] := by
  have hρ : 0 < L₂ / L₁ := div_pos hL₂ hL₁
  refine ⟨?_, torusCoulombGasWeight_pos L₁ L₂ _ _⟩
  have hz : torusComplexCoord L₁ (L₁ / 2, L₂ / 2) = 1 / 2 + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) / 2 := by
    rw [torusComplexCoord_eq_rect hL₁ hL₂]
    rw [show (L₁ / 2) / L₁ = (1 / 2 : ℝ) by field_simp [hL₁.ne'],
      show (L₂ / 2) / L₂ = (1 / 2 : ℝ) by field_simp [hL₂.ne']]
    push_cast; ring
  unfold twistedSzegoDimless cauchyThetaKernel
  rw [hz]
  have hsum : (1 / 2 + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) / 2) +
      (((1 / 2 : ℝ) : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      (1 : ℤ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * (1 : ℤ) := by push_cast; ring
  rw [hsum, (jacobiTheta1Rect_eq_zero_iff hρ _).mpr ⟨1, 1, rfl⟩]
  simp

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
