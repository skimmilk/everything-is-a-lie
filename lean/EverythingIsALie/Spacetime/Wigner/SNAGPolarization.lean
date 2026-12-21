/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.BochnerTheoremR4
import EverythingIsALie.Spacetime.Wigner.TranslationSpectralMeasure
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Diagonal Bochner Measures and Polarized Spectral Operators for SNAG

Supporting Hilbert-space construction for the SNAG theorem on `ℝ^{1,3}`:

1. **Diagonal Bochner measures (`snagDiagMeasure`):** For any unitary Poincaré representation
   `U : PoincareCover →* (H →ₗᵢ[ℂ] H)` with strongly continuous translations, `bochner_momentum`
   assigns to each `ψ : H` the unique finite Borel measure `μ_ψ` whose Minkowski Fourier transform
   is `a ↦ ⟪ψ, U (poincareTrans a) ψ⟫_ℂ`.
2. **Polarized sesquilinear form (`snagPolarForm`):** Complex polarization of `μ_ψ.real s`
   yields a Hermitian positive-semidefinite bounded sesquilinear form (`‖B s ψ φ‖ ≤ ‖ψ‖ * ‖φ‖`),
   with linearity in both slots proved directly via `measure_eq_of_minkFourier_eq`.
3. **Spectral operators (`snagProj`):** Riesz representation (`InnerProductSpace.toDual`) produces
   self-adjoint contractions `snagProj U hcont s : H →L[ℂ] H` satisfying `univ`, `empty`,
   translation commutation (`snagProj_comm_trans`), and `SL(2, ℂ)` covariance (`snagProj_covariant`).
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Poincaré Group & Hilbert Space Helpers -/

lemma poincareTrans_add (a b : Momentum) :
    poincareTrans a * poincareTrans b = poincareTrans (a + b) :=
  PoincareCover.ext (one_mul 1) (by change a + sl2Act 1 b = a + b; rw [sl2Act_one])

lemma poincareTrans_zero : poincareTrans 0 = 1 := rfl

lemma poincareTrans_inv (a : Momentum) : (poincareTrans a)⁻¹ = poincareTrans (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [poincareTrans_add, add_neg_cancel, poincareTrans_zero])

lemma poincareRot_inv (A : SL2C) : (poincareRot A)⁻¹ = poincareRot A⁻¹ :=
  inv_eq_of_mul_eq_one_right (PoincareCover.ext (mul_inv_cancel A)
    (by change 0 + sl2Act A 0 = 0; rw [sl2Act_zero, add_zero]))

lemma continuous_cexp_minkDot (a : Momentum) :
    Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by
  have hmd : Continuous fun p : Momentum => minkDot a p := by unfold minkDot; fun_prop
  fun_prop

lemma integrable_cexp_minkDot (a : Momentum) (μ : Measure Momentum) [IsFiniteMeasure μ] :
    Integrable (fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_cexp_minkDot a).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]

lemma clm_eq_of_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T₁ T₂ : H →L[ℂ] H} (h : ∀ ψ : H, ⟪ψ, T₁ ψ⟫_ℂ = ⟪ψ, T₂ ψ⟫_ℂ) : T₁ = T₂ := by
  have h0 : ∀ ψ : H, ⟪(T₁ - T₂).toLinearMap ψ, ψ⟫_ℂ = 0 := fun ψ => by
    rw [← inner_conj_symm]
    change starRingEnd ℂ ⟪ψ, T₁ ψ - T₂ ψ⟫_ℂ = 0
    rw [inner_sub_right, h ψ, sub_self, map_zero]
  have hlin : (T₁ - T₂).toLinearMap = 0 := (inner_map_self_eq_zero _).mp h0
  exact sub_eq_zero.mp (ContinuousLinearMap.ext fun ψ =>
    congr_arg (fun L : H →ₗ[ℂ] H => L ψ) hlin)

section SNAGPolarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : PoincareCover →* (H →ₗᵢ[ℂ] H))

/-! ### Section 2: Diagonal Spectral Measures via Bochner's Theorem -/

lemma unitary_mul_apply (g h : PoincareCover) (ψ : H) : U g (U h ψ) = U (g * h) ψ :=
  congr_arg (fun L : H →ₗᵢ[ℂ] H => L ψ) (map_mul U g h).symm

lemma unitary_inner_inv_mul (g h : PoincareCover) (ψ φ : H) :
    ⟪U g ψ, U h φ⟫_ℂ = ⟪ψ, U (g⁻¹ * h) φ⟫_ℂ := by
  have h1 := (U g).inner_map_map ψ (U (g⁻¹ * h) φ)
  rw [unitary_mul_apply, mul_inv_cancel_left] at h1
  exact h1

lemma unitary_inner_inv_left (g : PoincareCover) (ψ φ : H) :
    ⟪ψ, U g φ⟫_ℂ = ⟪U g⁻¹ ψ, φ⟫_ℂ := by
  have h := unitary_inner_inv_mul U g⁻¹ 1 ψ φ
  simpa [map_one] using h.symm

lemma matrixElement_isPosDef (ψ : H) :
    IsPosDefMomentum (fun a => ⟪ψ, U (poincareTrans a) ψ⟫_ℂ) := by
  intro n a c
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      star (c i) * c j * ⟪ψ, U (poincareTrans (a j - a i)) ψ⟫_ℂ) =
      ((‖∑ i : Fin n, c i • U (poincareTrans (a i)) ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((‖∑ i : Fin n, c i • U (poincareTrans (a i)) ψ‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ i : Fin n, c i • U (poincareTrans (a i)) ψ,
          ∑ j : Fin n, c j • U (poincareTrans (a j)) ψ⟫_ℂ by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, unitary_inner_inv_mul, poincareTrans_inv,
      poincareTrans_add, neg_add_eq_sub, Complex.star_def, mul_assoc]
  rw [hsum, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

variable (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
include hcont

private lemma snagDiagMeasure_exists (ψ : H) :
    ∃! μ : Measure Momentum, IsFiniteMeasure μ ∧
      ∀ a : Momentum, ⟪ψ, U (poincareTrans a) ψ⟫_ℂ =
        ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂μ :=
  bochner_momentum (continuous_const.inner (hcont ψ)) (matrixElement_isPosDef U ψ)

/-- The unique finite Borel spectral measure `μ_ψ` assigned to `ψ : H` by Bochner's theorem. -/
def snagDiagMeasure (ψ : H) : Measure Momentum :=
  (snagDiagMeasure_exists U hcont ψ).choose

instance snagDiagMeasure_isFinite (ψ : H) : IsFiniteMeasure (snagDiagMeasure U hcont ψ) :=
  (snagDiagMeasure_exists U hcont ψ).choose_spec.1.1

lemma snagDiagMeasure_fourier (ψ : H) (a : Momentum) :
    ⟪ψ, U (poincareTrans a) ψ⟫_ℂ =
      ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂(snagDiagMeasure U hcont ψ) :=
  (snagDiagMeasure_exists U hcont ψ).choose_spec.1.2 a

lemma snagDiagMeasure_univ_real (ψ : H) :
    (snagDiagMeasure U hcont ψ).real Set.univ = ‖ψ‖ ^ 2 := by
  have h0 := congr_arg Complex.re (snagDiagMeasure_fourier U hcont ψ 0)
  have hL : (⟪ψ, U (poincareTrans 0) ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    rw [poincareTrans_zero, map_one]; exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  have hR : (∫ p : Momentum, Complex.exp (I * (minkDot 0 p : ℂ)) ∂(snagDiagMeasure U hcont ψ)).re =
      (snagDiagMeasure U hcont ψ).real Set.univ := by
    simp [minkDot]
  linarith

lemma snagDiagMeasure_smul (c : ℂ) (ψ : H) :
    snagDiagMeasure U hcont (c • ψ) = ENNReal.ofReal (‖c‖ ^ 2) • snagDiagMeasure U hcont ψ := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖c‖ ^ 2) • snagDiagMeasure U hcont ψ) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine measure_eq_of_minkFourier_eq fun a => ?_
  rw [← snagDiagMeasure_fourier U hcont (c • ψ) a, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← snagDiagMeasure_fourier U hcont ψ a]
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    Complex.ofReal_pow]

lemma snagDiagMeasure_zero : snagDiagMeasure U hcont 0 = 0 := by
  have h := snagDiagMeasure_smul U hcont 0 0
  simpa using h

lemma snagDiagMeasure_neg (ψ : H) : snagDiagMeasure U hcont (-ψ) = snagDiagMeasure U hcont ψ := by
  simpa using snagDiagMeasure_smul U hcont (-1) ψ

lemma snagDiagMeasure_I_smul (ψ : H) :
    snagDiagMeasure U hcont (I • ψ) = snagDiagMeasure U hcont ψ := by
  simpa using snagDiagMeasure_smul U hcont I ψ

lemma snagDiagMeasure_real_le_norm_sq (ψ : H) (s : Set Momentum) :
    (snagDiagMeasure U hcont ψ).real s ≤ ‖ψ‖ ^ 2 := by
  rw [← snagDiagMeasure_univ_real U hcont ψ]
  exact measureReal_mono (Set.subset_univ s)

/-! ### Section 3: Polarized Sesquilinear Form & Self-Adjoint Contractions -/

/-- Complex sesquilinear polarization of `snagDiagMeasure` on a momentum subset `s`. -/
def snagPolarForm (s : Set Momentum) (ψ φ : H) : ℂ :=
  (1 / 4 : ℂ) * ((((snagDiagMeasure U hcont (ψ + φ)).real s : ℝ) : ℂ) -
      (((snagDiagMeasure U hcont (ψ - φ)).real s : ℝ) : ℂ) -
    I * ((((snagDiagMeasure U hcont (ψ + I • φ)).real s : ℝ) : ℂ) -
      (((snagDiagMeasure U hcont (ψ - I • φ)).real s : ℝ) : ℂ)))

lemma snagPolarForm_self (s : Set Momentum) (ψ : H) :
    snagPolarForm U hcont s ψ ψ = (((snagDiagMeasure U hcont ψ).real s : ℝ) : ℂ) := by
  dsimp only [snagPolarForm]
  have h2 : snagDiagMeasure U hcont (ψ + ψ) = (4 : ℝ≥0∞) • snagDiagMeasure U hcont ψ := by
    have h := snagDiagMeasure_smul U hcont 2 ψ
    rw [show (2 : ℂ) • ψ = ψ + ψ from two_smul ℂ ψ, Complex.norm_ofNat] at h
    norm_num at h; exact h
  have h0 : snagDiagMeasure U hcont (ψ - ψ) = 0 := by
    rw [sub_self]; exact snagDiagMeasure_zero U hcont
  have hI1 : snagDiagMeasure U hcont (ψ + I • ψ) = (2 : ℝ≥0∞) • snagDiagMeasure U hcont ψ := by
    have h := snagDiagMeasure_smul U hcont (1 + I) ψ
    rw [add_smul, one_smul] at h
    have hn : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    rw [hn] at h; norm_num at h; exact h
  have hI2 : snagDiagMeasure U hcont (ψ - I • ψ) = (2 : ℝ≥0∞) • snagDiagMeasure U hcont ψ := by
    have h := snagDiagMeasure_smul U hcont (1 - I) ψ
    rw [sub_smul, one_smul] at h
    have hn : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    rw [hn] at h; norm_num at h; exact h
  rw [h2, h0, hI1, hI2]
  simp only [Measure.real, Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply,
    ENNReal.toReal_zero, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  push_cast; ring

lemma snagPolarForm_hermitian (s : Set Momentum) (ψ φ : H) :
    snagPolarForm U hcont s φ ψ = star (snagPolarForm U hcont s ψ φ) := by
  dsimp only [snagPolarForm]
  have h1 : snagDiagMeasure U hcont (φ + ψ) = snagDiagMeasure U hcont (ψ + φ) := by rw [add_comm]
  have h2 : snagDiagMeasure U hcont (φ - ψ) = snagDiagMeasure U hcont (ψ - φ) := by
    rw [← neg_sub ψ φ, snagDiagMeasure_neg]
  have h3 : snagDiagMeasure U hcont (φ + I • ψ) = snagDiagMeasure U hcont (ψ - I • φ) := by
    rw [← snagDiagMeasure_I_smul U hcont (ψ - I • φ), smul_sub, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add, add_comm]
  have h4 : snagDiagMeasure U hcont (φ - I • ψ) = snagDiagMeasure U hcont (ψ + I • φ) := by
    rw [← snagDiagMeasure_I_smul U hcont (ψ + I • φ), smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul, ← snagDiagMeasure_neg]
    congr 1; abel
  rw [h1, h2, h3, h4]
  simp [Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma snagDiagMeasure_diff_add (ψ φ₁ φ₂ : H) :
    snagDiagMeasure U hcont (ψ + (φ₁ + φ₂)) + snagDiagMeasure U hcont (ψ - φ₁) +
      snagDiagMeasure U hcont (ψ - φ₂) =
    snagDiagMeasure U hcont (ψ - (φ₁ + φ₂)) + snagDiagMeasure U hcont (ψ + φ₁) +
      snagDiagMeasure U hcont (ψ + φ₂) := by
  refine measure_eq_of_minkFourier_eq fun a => ?_
  have hint (χ : H) := integrable_cexp_minkDot a (snagDiagMeasure U hcont χ)
  rw [integral_add_measure ((hint _).add_measure (hint _)) (hint _),
    integral_add_measure (hint _) (hint _),
    integral_add_measure ((hint _).add_measure (hint _)) (hint _),
    integral_add_measure (hint _) (hint _)]
  simp_rw [← snagDiagMeasure_fourier U hcont _ a]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

private lemma snagPolarForm_add_right (s : Set Momentum) (ψ φ₁ φ₂ : H) :
    snagPolarForm U hcont s ψ (φ₁ + φ₂) =
      snagPolarForm U hcont s ψ φ₁ + snagPolarForm U hcont s ψ φ₂ := by
  have hreal (x₁ x₂ : H) :
      (snagDiagMeasure U hcont (ψ + (x₁ + x₂))).real s -
        (snagDiagMeasure U hcont (ψ - (x₁ + x₂))).real s =
      ((snagDiagMeasure U hcont (ψ + x₁)).real s - (snagDiagMeasure U hcont (ψ - x₁)).real s) +
      ((snagDiagMeasure U hcont (ψ + x₂)).real s - (snagDiagMeasure U hcont (ψ - x₂)).real s) := by
    have hm := congr_arg (fun μ : Measure Momentum => μ.real s)
      (snagDiagMeasure_diff_add U hcont ψ x₁ x₂)
    simp only [Measure.real, Measure.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _)] at hm
    simp only [Measure.real]; linarith
  have hR := hreal φ₁ φ₂
  have hI := hreal (I • φ₁) (I • φ₂)
  rw [← smul_add] at hI
  dsimp only [snagPolarForm]
  have hRc : (((snagDiagMeasure U hcont (ψ + (φ₁ + φ₂))).real s : ℝ) : ℂ) -
      (((snagDiagMeasure U hcont (ψ - (φ₁ + φ₂))).real s : ℝ) : ℂ) =
      ((((snagDiagMeasure U hcont (ψ + φ₁)).real s : ℝ) : ℂ) -
        (((snagDiagMeasure U hcont (ψ - φ₁)).real s : ℝ) : ℂ)) +
      ((((snagDiagMeasure U hcont (ψ + φ₂)).real s : ℝ) : ℂ) -
        (((snagDiagMeasure U hcont (ψ - φ₂)).real s : ℝ) : ℂ)) := by exact_mod_cast hR
  have hIc : (((snagDiagMeasure U hcont (ψ + I • (φ₁ + φ₂))).real s : ℝ) : ℂ) -
      (((snagDiagMeasure U hcont (ψ - I • (φ₁ + φ₂))).real s : ℝ) : ℂ) =
      ((((snagDiagMeasure U hcont (ψ + I • φ₁)).real s : ℝ) : ℂ) -
        (((snagDiagMeasure U hcont (ψ - I • φ₁)).real s : ℝ) : ℂ)) +
      ((((snagDiagMeasure U hcont (ψ + I • φ₂)).real s : ℝ) : ℂ) -
        (((snagDiagMeasure U hcont (ψ - I • φ₂)).real s : ℝ) : ℂ)) := by exact_mod_cast hI
  rw [hRc, hIc]; ring

private lemma snagDiagMeasure_diff_real_smul (ψ φ : H) {r : ℝ} (hr : 0 ≤ r) :
    snagDiagMeasure U hcont (ψ + (r : ℂ) • φ) + ENNReal.ofReal r • snagDiagMeasure U hcont (ψ - φ) =
    snagDiagMeasure U hcont (ψ - (r : ℂ) • φ) + ENNReal.ofReal r • snagDiagMeasure U hcont (ψ + φ) := by
  have : IsFiniteMeasure (ENNReal.ofReal r • snagDiagMeasure U hcont (ψ - φ)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (ENNReal.ofReal r • snagDiagMeasure U hcont (ψ + φ)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine measure_eq_of_minkFourier_eq fun a => ?_
  have hint (χ : H) := integrable_cexp_minkDot a (snagDiagMeasure U hcont χ)
  rw [integral_add_measure (hint _) (Integrable.smul_measure (hint _) ENNReal.ofReal_ne_top),
    integral_add_measure (hint _) (Integrable.smul_measure (hint _) ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hr, Complex.real_smul,
    Complex.real_smul]
  simp_rw [← snagDiagMeasure_fourier U hcont _ a]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

private lemma snagPolarForm_neg_right (s : Set Momentum) (ψ φ : H) :
    snagPolarForm U hcont s ψ (-φ) = -snagPolarForm U hcont s ψ φ := by
  dsimp only [snagPolarForm]
  rw [smul_neg, sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
  ring

private lemma snagPolarForm_I_smul_right (s : Set Momentum) (ψ φ : H) :
    snagPolarForm U hcont s ψ (I • φ) = I * snagPolarForm U hcont s ψ φ := by
  dsimp only [snagPolarForm]
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  ring_nf
  rw [Complex.I_sq]; ring

private lemma snagPolarForm_real_smul_right (s : Set Momentum) (ψ φ : H) (r : ℝ) :
    snagPolarForm U hcont s ψ ((r : ℂ) • φ) = (r : ℂ) * snagPolarForm U hcont s ψ φ := by
  have hnonneg {t : ℝ} (ht : 0 ≤ t) :
      snagPolarForm U hcont s ψ ((t : ℂ) • φ) = (t : ℂ) * snagPolarForm U hcont s ψ φ := by
    have hdiff (x : H) :
        (snagDiagMeasure U hcont (ψ + (t : ℂ) • x)).real s -
          (snagDiagMeasure U hcont (ψ - (t : ℂ) • x)).real s =
        t * ((snagDiagMeasure U hcont (ψ + x)).real s -
          (snagDiagMeasure U hcont (ψ - x)).real s) := by
      have hm := congr_arg (fun μ : Measure Momentum => μ.real s)
        (snagDiagMeasure_diff_real_smul U hcont ψ x ht)
      simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
        ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at hm
      simp only [Measure.real]; linarith
    have hR : (((snagDiagMeasure U hcont (ψ + (t : ℂ) • φ)).real s : ℝ) : ℂ) -
        (((snagDiagMeasure U hcont (ψ - (t : ℂ) • φ)).real s : ℝ) : ℂ) =
        (t : ℂ) * ((((snagDiagMeasure U hcont (ψ + φ)).real s : ℝ) : ℂ) -
          (((snagDiagMeasure U hcont (ψ - φ)).real s : ℝ) : ℂ)) := by exact_mod_cast hdiff φ
    have hI : (((snagDiagMeasure U hcont (ψ + I • ((t : ℂ) • φ))).real s : ℝ) : ℂ) -
        (((snagDiagMeasure U hcont (ψ - I • ((t : ℂ) • φ))).real s : ℝ) : ℂ) =
        (t : ℂ) * ((((snagDiagMeasure U hcont (ψ + I • φ)).real s : ℝ) : ℂ) -
          (((snagDiagMeasure U hcont (ψ - I • φ)).real s : ℝ) : ℂ)) := by
      rw [smul_comm]; exact_mod_cast hdiff (I • φ)
    dsimp only [snagPolarForm]; rw [hR, hI]; ring
  rcases le_total 0 r with hr | hr
  · exact hnonneg hr
  · have h := hnonneg (neg_nonneg.mpr hr)
    rw [Complex.ofReal_neg, neg_smul, snagPolarForm_neg_right] at h
    simpa [neg_mul] using congr_arg Neg.neg h

private lemma snagPolarForm_smul_right (s : Set Momentum) (ψ φ : H) (c : ℂ) :
    snagPolarForm U hcont s ψ (c • φ) = c * snagPolarForm U hcont s ψ φ := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  conv_lhs => rw [hc, add_smul, mul_smul]
  rw [snagPolarForm_add_right, snagPolarForm_real_smul_right, snagPolarForm_real_smul_right,
    snagPolarForm_I_smul_right]
  conv_rhs => rw [hc]
  ring

private lemma snagPolarForm_add_left (s : Set Momentum) (ψ₁ ψ₂ φ : H) :
    snagPolarForm U hcont s (ψ₁ + ψ₂) φ =
      snagPolarForm U hcont s ψ₁ φ + snagPolarForm U hcont s ψ₂ φ := by
  rw [← star_star (snagPolarForm U hcont s (ψ₁ + ψ₂) φ), ← snagPolarForm_hermitian,
    snagPolarForm_add_right, star_add, ← snagPolarForm_hermitian, ← snagPolarForm_hermitian]

private lemma snagPolarForm_smul_left (s : Set Momentum) (ψ φ : H) (c : ℂ) :
    snagPolarForm U hcont s (c • ψ) φ = star c * snagPolarForm U hcont s ψ φ := by
  rw [← star_star (snagPolarForm U hcont s (c • ψ) φ), ← snagPolarForm_hermitian,
    snagPolarForm_smul_right, star_mul', ← snagPolarForm_hermitian, mul_comm]

private lemma snagPolarForm_norm_le (s : Set Momentum) (ψ φ : H) :
    ‖snagPolarForm U hcont s ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := by
  by_cases h0 : snagPolarForm U hcont s ψ φ = 0
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖snagPolarForm U hcont s ψ φ‖ := norm_pos_iff.mpr h0
    let u : ℂ := star (snagPolarForm U hcont s ψ φ) / (‖snagPolarForm U hcont s ψ φ‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    have hu_mul : u * snagPolarForm U hcont s ψ φ = ((‖snagPolarForm U hcont s ψ φ‖ : ℝ) : ℂ) := by
      dsimp only [u]
      rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
    have hquad (t : ℝ) :
        0 ≤ t ^ 2 * ‖ψ‖ ^ 2 - 2 * t * ‖snagPolarForm U hcont s ψ φ‖ + ‖φ‖ ^ 2 := by
      have hnn : 0 ≤ (snagPolarForm U hcont s ((t : ℂ) • ψ - u • φ) ((t : ℂ) • ψ - u • φ)).re := by
        rw [snagPolarForm_self, Complex.ofReal_re]; exact ENNReal.toReal_nonneg
      have hexp : snagPolarForm U hcont s ((t : ℂ) • ψ - u • φ) ((t : ℂ) • ψ - u • φ) =
          (((t ^ 2 * (snagDiagMeasure U hcont ψ).real s - 2 * t * ‖snagPolarForm U hcont s ψ φ‖ +
            (snagDiagMeasure U hcont φ).real s) : ℝ) : ℂ) := by
        rw [sub_eq_add_neg, snagPolarForm_add_left, snagPolarForm_add_right, snagPolarForm_add_right,
          snagPolarForm_smul_left, snagPolarForm_smul_right, snagPolarForm_smul_left,
          snagPolarForm_smul_right, snagPolarForm_neg_right, snagPolarForm_smul_right,
          show snagPolarForm U hcont s (-(u • φ)) ψ = -(star u * snagPolarForm U hcont s φ ψ) by
            rw [← neg_one_smul ℂ, snagPolarForm_smul_left, snagPolarForm_smul_left]; simp,
          show snagPolarForm U hcont s (-(u • φ)) (-(u • φ)) =
              star u * u * snagPolarForm U hcont s φ φ by
            rw [← neg_one_smul ℂ, snagPolarForm_smul_left, snagPolarForm_smul_right,
              snagPolarForm_smul_left, snagPolarForm_smul_right]; simp [mul_assoc]]
        have huu : star u * u = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
          norm_num
        have hcross : star u * snagPolarForm U hcont s φ ψ =
            ((‖snagPolarForm U hcont s ψ φ‖ : ℝ) : ℂ) := by
          rw [snagPolarForm_hermitian, ← star_mul', hu_mul]; simp
        rw [snagPolarForm_self, snagPolarForm_self, huu, one_mul, hu_mul, hcross, Complex.star_def,
          Complex.conj_ofReal]
        push_cast; ring
      rw [hexp, Complex.ofReal_re] at hnn
      have hψ := snagDiagMeasure_real_le_norm_sq U hcont ψ s
      have hφ := snagDiagMeasure_real_le_norm_sq U hcont φ s
      nlinarith [sq_nonneg t]
    by_cases hψ0 : ‖ψ‖ = 0
    · have := hquad (‖φ‖ ^ 2 / (2 * ‖snagPolarForm U hcont s ψ φ‖) + 1)
      rw [hψ0] at this
      have hmul : 2 * (‖φ‖ ^ 2 / (2 * ‖snagPolarForm U hcont s ψ φ‖) + 1) *
          ‖snagPolarForm U hcont s ψ φ‖ = ‖φ‖ ^ 2 + 2 * ‖snagPolarForm U hcont s ψ φ‖ := by
        field_simp [hpos.ne']
      nlinarith
    · have hψpos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ0)
      have hdisc := hquad (‖snagPolarForm U hcont s ψ φ‖ / ‖ψ‖ ^ 2)
      have hsimp : (‖snagPolarForm U hcont s ψ φ‖ / ‖ψ‖ ^ 2) ^ 2 * ‖ψ‖ ^ 2 -
          2 * (‖snagPolarForm U hcont s ψ φ‖ / ‖ψ‖ ^ 2) * ‖snagPolarForm U hcont s ψ φ‖ + ‖φ‖ ^ 2 =
          ‖φ‖ ^ 2 - ‖snagPolarForm U hcont s ψ φ‖ ^ 2 / ‖ψ‖ ^ 2 := by
        field_simp [hψpos.ne']; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ (sq_pos_of_pos hψpos)] at hdisc
      nlinarith [mul_nonneg (norm_nonneg ψ) (norm_nonneg φ), hpos]

private def snagPolarDual (s : Set Momentum) (φ : H) : StrongDual ℂ H :=
  LinearMap.mkContinuous
    { toFun := fun ψ => snagPolarForm U hcont s φ ψ
      map_add' := fun ψ₁ ψ₂ => snagPolarForm_add_right U hcont s φ ψ₁ ψ₂
      map_smul' := fun c ψ => snagPolarForm_smul_right U hcont s φ ψ c }
    ‖φ‖ (fun ψ => snagPolarForm_norm_le U hcont s φ ψ)

variable [CompleteSpace H]

/-- The spectral projection operator `E(s) : H →L[ℂ] H` constructed via Riesz representation. -/
def snagProj (s : Set Momentum) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℂ H).symm (snagPolarDual U hcont s φ)
      map_add' := fun φ₁ φ₂ => ext_inner_left ℂ fun ψ => by
        rw [inner_add_right, ← inner_conj_symm, ← inner_conj_symm (x := ψ),
          ← inner_conj_symm (x := ψ), InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        change starRingEnd ℂ (snagPolarForm U hcont s (φ₁ + φ₂) ψ) =
          starRingEnd ℂ (snagPolarForm U hcont s φ₁ ψ) +
          starRingEnd ℂ (snagPolarForm U hcont s φ₂ ψ)
        rw [snagPolarForm_add_left, map_add]
      map_smul' := fun c φ => ext_inner_left ℂ fun ψ => by
        rw [RingHom.id_apply, inner_smul_right, ← inner_conj_symm, ← inner_conj_symm (x := ψ),
          InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        change starRingEnd ℂ (snagPolarForm U hcont s (c • φ) ψ) =
          c * starRingEnd ℂ (snagPolarForm U hcont s φ ψ)
        rw [snagPolarForm_smul_left, map_mul, Complex.star_def, starRingEnd_self_apply] }
    1 (fun φ => by
      rw [one_mul]
      change ‖(InnerProductSpace.toDual ℂ H).symm (snagPolarDual U hcont s φ)‖ ≤ ‖φ‖
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun ψ =>
        snagPolarForm_norm_le U hcont s φ ψ)

lemma inner_snagProj (s : Set Momentum) (ψ φ : H) :
    ⟪ψ, snagProj U hcont s φ⟫_ℂ = snagPolarForm U hcont s ψ φ := by
  rw [← inner_conj_symm]
  change starRingEnd ℂ ⟪(InnerProductSpace.toDual ℂ H).symm (snagPolarDual U hcont s φ), ψ⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]
  change star (snagPolarForm U hcont s φ ψ) = snagPolarForm U hcont s ψ φ
  rw [snagPolarForm_hermitian, star_star]

lemma inner_snagProj_self (s : Set Momentum) (ψ : H) :
    ⟪ψ, snagProj U hcont s ψ⟫_ℂ = (((snagDiagMeasure U hcont ψ).real s : ℝ) : ℂ) := by
  rw [inner_snagProj, snagPolarForm_self]

lemma snagProj_selfAdj (s : Set Momentum) :
    ContinuousLinearMap.adjoint (snagProj U hcont s) = snagProj U hcont s :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ψ φ => by
    rw [← inner_conj_symm, inner_snagProj, inner_snagProj]
    change star (snagPolarForm U hcont s φ ψ) = snagPolarForm U hcont s ψ φ
    rw [snagPolarForm_hermitian, star_star]).symm

lemma snagProj_univ : snagProj U hcont Set.univ = 1 :=
  clm_eq_of_inner_self fun ψ => by
    rw [inner_snagProj_self, snagDiagMeasure_univ_real]
    change ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma snagProj_empty : snagProj U hcont ∅ = 0 :=
  clm_eq_of_inner_self fun ψ => by
    rw [inner_snagProj_self]; simp

/-! ### Section 4: Translation Commutation & `SL(2, ℂ)` Covariance -/

omit [CompleteSpace H] in
lemma snagDiagMeasure_trans (a : Momentum) (ψ : H) :
    snagDiagMeasure U hcont (U (poincareTrans a) ψ) = snagDiagMeasure U hcont ψ := by
  refine measure_eq_of_minkFourier_eq fun b => ?_
  rw [← snagDiagMeasure_fourier U hcont _ b, ← snagDiagMeasure_fourier U hcont ψ b,
    unitary_inner_inv_mul, unitary_mul_apply, poincareTrans_inv, poincareTrans_add,
    poincareTrans_add]
  have hcomm : -a + b + a = b := by abel
  rw [hcomm]

lemma snagProj_comm_trans (s : Set Momentum) (a : Momentum) :
    snagProj U hcont s ∘L (U (poincareTrans a)).toContinuousLinearMap =
    (U (poincareTrans a)).toContinuousLinearMap ∘L snagProj U hcont s :=
  ContinuousLinearMap.ext fun φ => ext_inner_left ℂ fun ψ => by
    have hinv : ⟪ψ, U (poincareTrans a) (snagProj U hcont s φ)⟫_ℂ =
        ⟪U (poincareTrans (-a)) ψ, snagProj U hcont s φ⟫_ℂ := by
      rw [unitary_inner_inv_left, poincareTrans_inv]
    change ⟪ψ, snagProj U hcont s (U (poincareTrans a) φ)⟫_ℂ =
      ⟪ψ, U (poincareTrans a) (snagProj U hcont s φ)⟫_ℂ
    rw [hinv, inner_snagProj, inner_snagProj]
    have hpair (χ₁ χ₂ : H) (c : ℂ) :
        snagDiagMeasure U hcont (χ₁ + c • U (poincareTrans a) χ₂) =
        snagDiagMeasure U hcont (U (poincareTrans (-a)) χ₁ + c • χ₂) := by
      rw [← snagDiagMeasure_trans U hcont (-a) (χ₁ + c • U (poincareTrans a) χ₂), map_add,
        map_smul, unitary_mul_apply, poincareTrans_add, neg_add_cancel, poincareTrans_zero, map_one]
      rfl
    dsimp only [snagPolarForm]
    have h1 := hpair ψ φ 1
    have h2 := hpair ψ φ (-1)
    have h3 := hpair ψ φ I
    have h4 := hpair ψ φ (-I)
    simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]

omit [CompleteSpace H] in
lemma snagDiagMeasure_rot (A : SL2C) (ψ : H) :
    snagDiagMeasure U hcont (U (poincareRot A) ψ) = (snagDiagMeasure U hcont ψ).map (sl2Act A) := by
  refine measure_eq_of_minkFourier_eq fun a => ?_
  rw [← snagDiagMeasure_fourier U hcont _ a,
    integral_map (continuous_sl2Act_right A).measurable.aemeasurable
      (continuous_cexp_minkDot a).aestronglyMeasurable,
    unitary_inner_inv_mul, unitary_mul_apply, poincareRot_inv]
  have hconj : poincareRot A⁻¹ * poincareTrans a * poincareRot A =
      poincareTrans (sl2Act A⁻¹ a) := by
    have h := poincare_conj_trans (poincareRot A⁻¹) a
    rw [poincareRot_inv, inv_inv] at h
    exact h
  rw [hconj, snagDiagMeasure_fourier U hcont ψ (sl2Act A⁻¹ a)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; rw [minkDot_sl2Act_left, inv_inv]

lemma snagProj_covariant (A : SL2C) {s : Set Momentum} (hs : MeasurableSet s) :
    (U (poincareRot A)).toContinuousLinearMap ∘L snagProj U hcont s ∘L
      (U (poincareRot A⁻¹)).toContinuousLinearMap = snagProj U hcont (sl2Act A '' s) :=
  ContinuousLinearMap.ext fun φ => ext_inner_left ℂ fun ψ => by
    change ⟪ψ, U (poincareRot A) (snagProj U hcont s (U (poincareRot A⁻¹) φ))⟫_ℂ =
      ⟪ψ, snagProj U hcont (sl2Act A '' s) φ⟫_ℂ
    rw [unitary_inner_inv_left, poincareRot_inv, inner_snagProj, inner_snagProj]
    have hmap (χ : H) : (snagDiagMeasure U hcont (U (poincareRot A⁻¹) χ)).real s =
        (snagDiagMeasure U hcont χ).real (sl2Act A '' s) := by
      rw [snagDiagMeasure_rot, Measure.real,
        Measure.map_apply (continuous_sl2Act_right A⁻¹).measurable hs,
        ← sl2Act_image_eq_preimage]; rfl
    dsimp only [snagPolarForm]
    simp only [← map_add, ← map_sub, ← map_smul, hmap]

end SNAGPolarization

end
end EverythingIsALie.Spacetime.Wigner