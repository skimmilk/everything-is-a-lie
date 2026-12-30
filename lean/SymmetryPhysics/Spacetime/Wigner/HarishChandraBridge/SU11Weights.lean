/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.CommutativeSchur
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11IrredCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `SU(1, 1)` Cartan `KAK` Decomposition, Transpose Anti-Automorphism & `U(1)` Weight Projections

Provides the structural foundation for `SU(1, 1)` multiplicity-one and smooth `K`-finite modules:
1. Matrix transpose `su11Transpose : SU11 → SU11`, an involutive anti-automorphism fixing
   `su11Rot θ` and `su11Boost t` pointwise.
2. Exact Cartan `KAK` decomposition `su11_exists_KAK`: every `A : SU11` factors as
   `su11Rot θ₁ * su11Boost t * su11Rot θ₂`.
3. `U(1)` weight spaces `su11WeightSpace U k` (`k : ℤ`, half-integer weight `k / 2`) and their
   bounded orthogonal projections `su11WeightProj U hU k : H →L[ℂ] H`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter
open scoped Matrix InnerProductSpace Topology Real
noncomputable section

/-! ### Section 1: Transpose Anti-Automorphism & Cartan `KAK` Decomposition of `SU(1, 1)` -/

lemma su11_ext_top_row {A B : SU11}
    (h00 : A.1.1 0 0 = B.1.1 0 0) (h01 : A.1.1 0 1 = B.1.1 0 1) : A = B := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · change A.1.1 1 0 = B.1.1 1 0; rw [(su11_entries_eq A).2, (su11_entries_eq B).2, h01]
  · change A.1.1 1 1 = B.1.1 1 1; rw [(su11_entries_eq A).1, (su11_entries_eq B).1, h00]

/-- Matrix transpose `g ↦ gᵀ` as an involutive anti-automorphism of `SU(1, 1)`. -/
def su11Transpose (A : SU11) : SU11 :=
  ⟨⟨A.1.1ᵀ, by rw [Matrix.det_transpose]; exact A.1.2⟩, by
    obtain ⟨h11, h10⟩ := su11_entries_eq A
    have hsub : A.1.1 0 0 * star (A.1.1 0 0) - A.1.1 0 1 * star (A.1.1 0 1) = 1 := by
      have h := su11_norm_sq_sub A
      have h1 (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h1, h1, ← Complex.ofReal_sub, h, Complex.ofReal_one]
    ext i j; fin_cases i <;> fin_cases j
    · change (A.1.1ᵀ * etaSU11 * A.1.1ᵀᴴ) 0 0 = etaSU11 0 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        etaSU11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        h10, star_star, mul_one, mul_neg, mul_zero, add_zero, zero_add]
      linear_combination hsub
    · change (A.1.1ᵀ * etaSU11 * A.1.1ᵀᴴ) 0 1 = etaSU11 0 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        etaSU11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        h11, h10, star_star, mul_one, mul_neg, mul_zero, add_zero, zero_add]
      ring
    · change (A.1.1ᵀ * etaSU11 * A.1.1ᵀᴴ) 1 0 = etaSU11 1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        etaSU11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        h11, h10, star_star, mul_one, mul_neg, mul_zero, add_zero, zero_add]
      ring
    · change (A.1.1ᵀ * etaSU11 * A.1.1ᵀᴴ) 1 1 = etaSU11 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        etaSU11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        h11, star_star, mul_one, mul_neg, mul_zero, add_zero, zero_add]
      linear_combination -hsub⟩

lemma su11Transpose_mul (A B : SU11) :
    su11Transpose (A * B) = su11Transpose B * su11Transpose A := by
  apply Subtype.ext; apply Subtype.ext
  exact Matrix.transpose_mul A.1.1 B.1.1

lemma su11Transpose_invol (A : SU11) : su11Transpose (su11Transpose A) = A := by
  apply Subtype.ext; apply Subtype.ext
  exact Matrix.transpose_transpose A.1.1

lemma su11Transpose_rot (θ : ℝ) : su11Transpose (su11Rot θ) = su11Rot θ := by
  apply su11_ext_top_row <;> simp [su11Transpose, su11Rot]

lemma su11Transpose_boost (t : ℝ) : su11Transpose (su11Boost t) = su11Boost t := by
  apply su11_ext_top_row <;> simp [su11Transpose, su11Boost]

lemma su11Rot_zero : su11Rot 0 = 1 := by
  apply su11_ext_top_row <;> simp [su11Rot]

lemma su11Rot_add (θ₁ θ₂ : ℝ) : su11Rot (θ₁ + θ₂) = su11Rot θ₁ * su11Rot θ₂ := by
  apply su11_ext_top_row
  · change Complex.exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I) = ((su11Rot θ₁).1.1 * (su11Rot θ₂).1.1) 0 0
    simp only [su11Rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, ← Complex.exp_add]
    congr 1; push_cast; ring
  · change 0 = ((su11Rot θ₁).1.1 * (su11Rot θ₂).1.1) 0 1
    simp [su11Rot, Matrix.mul_apply, Fin.sum_univ_two]

lemma su11Rot_add_four_pi (θ : ℝ) : su11Rot (θ + 4 * Real.pi) = su11Rot θ := by
  apply su11_ext_top_row
  · change Complex.exp ((((θ + 4 * Real.pi) / 2 : ℝ) : ℂ) * I) = Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
    rw [show (((θ + 4 * Real.pi) / 2 : ℝ) : ℂ) * I = ((θ / 2 : ℝ) : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rfl

/-- **Cartan `KAK` Decomposition of `SU(1, 1)`:** every element factors as
`su11Rot θ₁ * su11Boost t * su11Rot θ₂`. -/
theorem su11_exists_KAK (A : SU11) :
    ∃ θ₁ t θ₂ : ℝ, A = su11Rot θ₁ * su11Boost t * su11Rot θ₂ := by
  set α : ℂ := A.1.1 0 0
  set β : ℂ := A.1.1 0 1
  have hsub : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := su11_norm_sq_sub A
  have hα_ge : 1 ≤ ‖α‖ := su11_one_le_norm_00 A
  have hsum_pos : 0 < ‖α‖ + ‖β‖ := by linarith [norm_nonneg β]
  have hprod : (‖α‖ + ‖β‖) * (‖α‖ - ‖β‖) = 1 := by linear_combination hsub
  have hinv : (‖α‖ + ‖β‖)⁻¹ = ‖α‖ - ‖β‖ := by
    apply inv_eq_of_mul_eq_one_right; exact hprod
  set t : ℝ := Real.log (‖α‖ + ‖β‖)
  have hcosh : Real.cosh t = ‖α‖ := by
    rw [Real.cosh_eq, Real.exp_log hsum_pos, Real.exp_neg, Real.exp_log hsum_pos, hinv]; ring
  have hsinh : Real.sinh t = ‖β‖ := by
    rw [Real.sinh_eq, Real.exp_log hsum_pos, Real.exp_neg, Real.exp_log hsum_pos, hinv]; ring
  set φ : ℝ := Complex.arg α
  have hα_polar : (‖α‖ : ℂ) * Complex.exp ((φ : ℂ) * I) = α := Complex.norm_mul_exp_arg_mul_I α
  by_cases hβ : β = 0
  · refine ⟨2 * φ, t, 0, su11_ext_top_row ?_ ?_⟩
    · change α = (((su11Rot (2 * φ)).1.1 * (su11Boost t).1.1) * (su11Rot 0).1.1) 0 0
      simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcosh,
        zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_zero, add_zero]
      rw [show (((2 * φ) / 2 : ℝ) : ℂ) = (φ : ℂ) by push_cast; ring, mul_comm, hα_polar]
    · change β = (((su11Rot (2 * φ)).1.1 * (su11Boost t).1.1) * (su11Rot 0).1.1) 0 1
      simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsinh, hβ,
        norm_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  · set ψ : ℝ := Complex.arg β
    have hβ_polar : (‖β‖ : ℂ) * Complex.exp ((ψ : ℂ) * I) = β := Complex.norm_mul_exp_arg_mul_I β
    refine ⟨φ + ψ, t, φ - ψ, su11_ext_top_row ?_ ?_⟩
    · change α = (((su11Rot (φ + ψ)).1.1 * (su11Boost t).1.1) * (su11Rot (φ - ψ)).1.1) 0 0
      simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcosh,
        mul_zero, zero_mul, add_zero]
      calc α = (‖α‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := hα_polar.symm
        _ = (‖α‖ : ℂ) * (Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * I) *
              Complex.exp ((((φ - ψ) / 2 : ℝ) : ℂ) * I)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * I) * (‖α‖ : ℂ) *
              Complex.exp ((((φ - ψ) / 2 : ℝ) : ℂ) * I) := by ring
    · change β = (((su11Rot (φ + ψ)).1.1 * (su11Boost t).1.1) * (su11Rot (φ - ψ)).1.1) 0 1
      simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsinh,
        mul_zero, zero_mul, add_zero, zero_add]
      calc β = (‖β‖ : ℂ) * Complex.exp ((ψ : ℂ) * I) := hβ_polar.symm
        _ = (‖β‖ : ℂ) * (Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * I) *
              Complex.exp (((-((φ - ψ) / 2) : ℝ) : ℂ) * I)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * I) * (‖β‖ : ℂ) *
              Complex.exp (((-((φ - ψ) / 2) : ℝ) : ℂ) * I) := by ring

/-! ### Section 2: `U(1)` Weight Spaces & Bounded Orthogonal Projections -/

section WeightSpaces
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `U(1)` weight space `H(k)` of half-integer weight `k / 2` (`k : ℤ`):
`{v : H | ∀ θ : ℝ, U (su11Rot θ) v = exp(i (k/2) θ) • v}`. -/
def su11WeightSpace (U : SU11 →* (H →ₗᵢ[ℂ] H)) (k : ℤ) : Submodule ℂ H where
  carrier := {v : H | ∀ θ : ℝ, U (su11Rot θ) v = Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • v}
  add_mem' {u v} hu hv θ := by rw [map_add, hu θ, hv θ, smul_add]
  zero_mem' θ := by simp
  smul_mem' c {v} hv θ := by rw [map_smul, hv θ, smul_comm]

omit [CompleteSpace H] in
lemma mem_su11WeightSpace {U : SU11 →* (H →ₗᵢ[ℂ] H)} {k : ℤ} {v : H} :
    v ∈ su11WeightSpace U k ↔ ∀ θ : ℝ, U (su11Rot θ) v = Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • v :=
  Iff.rfl

omit [CompleteSpace H] in
lemma su11WeightSpace_isClosed (U : SU11 →* (H →ₗᵢ[ℂ] H)) (k : ℤ) :
    IsClosed (su11WeightSpace U k : Set H) := by
  have heq : (su11WeightSpace U k : Set H) =
      ⋂ θ : ℝ, {v : H | U (su11Rot θ) v = Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • v} := by
    ext v; simp [su11WeightSpace]
  rw [heq]
  exact isClosed_iInter fun θ => isClosed_eq (U (su11Rot θ)).continuous (continuous_const.smul continuous_id)

instance su11WeightSpace_complete (U : SU11 →* (H →ₗᵢ[ℂ] H)) (k : ℤ) :
    CompleteSpace (su11WeightSpace U k) :=
  (su11WeightSpace_isClosed U k).completeSpace_coe

omit [CompleteSpace H] in
lemma su11WeightSpace_orth {U : SU11 →* (H →ₗᵢ[ℂ] H)} {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂)
    {u v : H} (hu : u ∈ su11WeightSpace U k₁) (hv : v ∈ su11WeightSpace U k₂) :
    ⟪u, v⟫_ℂ = 0 := by
  let θ : ℝ := 2 * Real.pi / ((k₂ - k₁ : ℤ) : ℝ)
  have hd_ne : ((k₂ - k₁ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
  have h1 : ⟪u, v⟫_ℂ = ⟪U (su11Rot θ) u, U (su11Rot θ) v⟫_ℂ := ((U (su11Rot θ)).inner_map_map u v).symm
  rw [hu θ, hv θ, inner_smul_left, inner_smul_right] at h1
  have hphase : starRingEnd ℂ (Complex.exp (I * (((k₁ : ℝ) / 2 * θ : ℝ) : ℂ))) *
      Complex.exp (I * (((k₂ : ℝ) / 2 * θ : ℝ) : ℂ)) = -1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hexp : -(I * (((k₁ : ℝ) / 2 * θ : ℝ) : ℂ)) + I * (((k₂ : ℝ) / 2 * θ : ℝ) : ℂ) = Real.pi * I := by
      have hmul : (((k₂ : ℝ) - (k₁ : ℝ)) / 2) * θ = Real.pi := by
        dsimp [θ]; push_cast at hd_ne ⊢; field_simp [hd_ne]
      calc -(I * (((k₁ : ℝ) / 2 * θ : ℝ) : ℂ)) + I * (((k₂ : ℝ) / 2 * θ : ℝ) : ℂ)
          = ((((k₂ : ℝ) - (k₁ : ℝ)) / 2 * θ : ℝ) : ℂ) * I := by push_cast; ring
        _ = Real.pi * I := by rw [hmul]
    have hexp' : -I * (((k₁ : ℝ) / 2 * θ : ℝ) : ℂ) + I * (((k₂ : ℝ) / 2 * θ : ℝ) : ℂ) = Real.pi * I := by
      linear_combination hexp
    rw [hexp', Complex.exp_pi_mul_I]
  have hneg : ⟪u, v⟫_ℂ = -⟪u, v⟫_ℂ := by
    calc ⟪u, v⟫_ℂ = starRingEnd ℂ (Complex.exp (I * (((k₁ : ℝ) / 2 * θ : ℝ) : ℂ))) *
            (Complex.exp (I * (((k₂ : ℝ) / 2 * θ : ℝ) : ℂ)) * ⟪u, v⟫_ℂ) := h1
      _ = (starRingEnd ℂ (Complex.exp (I * (((k₁ : ℝ) / 2 * θ : ℝ) : ℂ))) *
            Complex.exp (I * (((k₂ : ℝ) / 2 * θ : ℝ) : ℂ))) * ⟪u, v⟫_ℂ := by ring
      _ = -⟪u, v⟫_ℂ := by rw [hphase]; ring
  have h2 : (2 : ℂ) * ⟪u, v⟫_ℂ = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

omit [CompleteSpace H] in
lemma continuous_su11WeightIntegrand (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) (k : ℤ) (v : H) :
    Continuous fun θ : ℝ => Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v :=
  (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id))).neg).smul ((hU v).comp continuous_su11Rot)

omit [CompleteSpace H] in
lemma periodic_su11WeightIntegrand (U : SU11 →* (H →ₗᵢ[ℂ] H)) (k : ℤ) (v : H) :
    Function.Periodic (fun θ : ℝ => Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v)
      (4 * Real.pi) := fun θ => by
  dsimp only
  rw [su11Rot_add_four_pi]
  congr 1
  rw [show -(I * (((k : ℝ) / 2 * (θ + 4 * Real.pi) : ℝ) : ℂ)) =
      -(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) + (((-k : ℤ) : ℂ)) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one]

/-- Orthogonal projection `P_k : H →L[ℂ] H` onto the `U(1)` weight space `su11WeightSpace U k`. -/
def su11WeightProj (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (k : ℤ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => (((4 * Real.pi : ℝ) : ℂ)⁻¹) •
        ∫ θ in (0 : ℝ)..(4 * Real.pi), Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v
      map_add' := fun u v => by
        simp_rw [map_add, smul_add]
        rw [intervalIntegral.integral_add ((continuous_su11WeightIntegrand U hU k u).intervalIntegrable _ _)
          ((continuous_su11WeightIntegrand U hU k v).intervalIntegrable _ _), smul_add]
      map_smul' := fun c v => by
        simp_rw [map_smul]
        rw [show (fun θ : ℝ => Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • c • U (su11Rot θ) v) =
            fun θ : ℝ => c • Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v from
          funext fun θ => smul_comm _ c _,
          intervalIntegral.integral_smul, RingHom.id_apply, smul_smul, smul_smul, mul_comm] }
    1 fun v => by
      change ‖(((4 * Real.pi : ℝ) : ℂ)⁻¹) •
        (∫ θ in (0 : ℝ)..(4 * Real.pi),
          Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v)‖ ≤ 1 * ‖v‖
      rw [one_mul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbound : ‖∫ θ in (0 : ℝ)..(4 * Real.pi),
          Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v‖ ≤ ‖v‖ * |4 * Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
          rw [norm_smul, (U (su11Rot θ)).norm_map,
            show -(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) = (((-((k : ℝ) / 2 * θ) : ℝ) : ℂ) * I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [sub_zero, abs_of_pos (by positivity)] at hbound
      calc (4 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(4 * Real.pi), _‖
          ≤ (4 * Real.pi)⁻¹ * (‖v‖ * (4 * Real.pi)) := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = ‖v‖ := by field_simp [Real.pi_ne_zero]

lemma su11WeightProj_rot_left (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) (k : ℤ) (φ : ℝ) (v : H) :
    U (su11Rot φ) (su11WeightProj U hU k v) =
      Complex.exp (I * (((k : ℝ) / 2 * φ : ℝ) : ℂ)) • su11WeightProj U hU k v := by
  change U (su11Rot φ) ((((4 * Real.pi : ℝ) : ℂ)⁻¹) • _) = _
  rw [map_smul]
  have hcomm := (U (su11Rot φ)).toContinuousLinearMap.intervalIntegral_comp_comm
    ((continuous_su11WeightIntegrand U hU k v).intervalIntegrable (μ := volume) 0 (4 * Real.pi))
  change (((4 * Real.pi : ℝ) : ℂ)⁻¹) • (U (su11Rot φ)).toContinuousLinearMap (∫ θ in (0 : ℝ)..(4 * Real.pi), _) = _
  rw [← hcomm]
  let F : ℝ → H := fun s => Complex.exp (-(I * (((k : ℝ) / 2 * s : ℝ) : ℂ))) • U (su11Rot s) v
  have hcongr : ∫ θ in (0 : ℝ)..(4 * Real.pi),
      (U (su11Rot φ)).toContinuousLinearMap (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v) =
      Complex.exp (I * (((k : ℝ) / 2 * φ : ℝ) : ℂ)) • ∫ θ in (0 : ℝ)..(4 * Real.pi), F (θ + φ) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change U (su11Rot φ) (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v) = _
    rw [map_smul, show U (su11Rot φ) (U (su11Rot θ) v) = U (su11Rot (θ + φ)) v by
      rw [add_comm, su11Rot_add, map_mul]; rfl]
    simp only [F, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hcongr, intervalIntegral.integral_comp_add_right F φ, zero_add, add_comm (4 * Real.pi) φ,
    (periodic_su11WeightIntegrand U k v).intervalIntegral_add_eq φ 0, zero_add, smul_comm]
  rfl

lemma su11WeightProj_rot_right (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) (k : ℤ) (φ : ℝ) (v : H) :
    su11WeightProj U hU k (U (su11Rot φ) v) =
      Complex.exp (I * (((k : ℝ) / 2 * φ : ℝ) : ℂ)) • su11WeightProj U hU k v := by
  have hcomm : su11WeightProj U hU k (U (su11Rot φ) v) = U (su11Rot φ) (su11WeightProj U hU k v) := by
    change (((4 * Real.pi : ℝ) : ℂ)⁻¹) • _ = U (su11Rot φ) ((((4 * Real.pi : ℝ) : ℂ)⁻¹) • _)
    rw [map_smul]
    change (((4 * Real.pi : ℝ) : ℂ)⁻¹) • _ =
      (((4 * Real.pi : ℝ) : ℂ)⁻¹) • (U (su11Rot φ)).toContinuousLinearMap (∫ θ in (0 : ℝ)..(4 * Real.pi), _)
    rw [← (U (su11Rot φ)).toContinuousLinearMap.intervalIntegral_comp_comm
      ((continuous_su11WeightIntegrand U hU k v).intervalIntegrable (μ := volume) 0 (4 * Real.pi))]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    change _ = U (su11Rot φ) (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v)
    rw [map_smul, show U (su11Rot θ) (U (su11Rot φ) v) = U (su11Rot φ) (U (su11Rot θ) v) by
      change (U (su11Rot θ) * U (su11Rot φ)) v = (U (su11Rot φ) * U (su11Rot θ)) v
      rw [← map_mul, ← map_mul, ← su11Rot_add, ← su11Rot_add, add_comm]]
  rw [hcomm, su11WeightProj_rot_left]

lemma su11WeightProj_mem (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) (k : ℤ) (v : H) :
    su11WeightProj U hU k v ∈ su11WeightSpace U k :=
  fun φ => su11WeightProj_rot_left U hU k φ v

lemma su11WeightProj_eq_self (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) {k : ℤ} {v : H}
    (hv : v ∈ su11WeightSpace U k) : su11WeightProj U hU k v = v := by
  change (((4 * Real.pi : ℝ) : ℂ)⁻¹) • _ = v
  have hcongr : ∫ θ in (0 : ℝ)..(4 * Real.pi),
      Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v =
      ∫ _θ in (0 : ℝ)..(4 * Real.pi), v :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [hv θ, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, ← Complex.coe_smul, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_smul]

lemma su11WeightProj_idem (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) (k : ℤ) (v : H) :
    su11WeightProj U hU k (su11WeightProj U hU k v) = su11WeightProj U hU k v :=
  su11WeightProj_eq_self U hU (su11WeightProj_mem U hU k v)

lemma su11WeightProj_selfAdj (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) (k : ℤ) (u v : H) :
    ⟪u, su11WeightProj U hU k v⟫_ℂ = ⟪su11WeightProj U hU k u, v⟫_ℂ := by
  change ⟪u, (((4 * Real.pi : ℝ) : ℂ)⁻¹) • _⟫_ℂ = ⟪(((4 * Real.pi : ℝ) : ℂ)⁻¹) • _, v⟫_ℂ
  rw [inner_smul_right, inner_smul_left, map_inv₀, Complex.conj_ofReal]
  congr 1
  have hL := (innerSL ℂ u).intervalIntegral_comp_comm
    ((continuous_su11WeightIntegrand U hU k v).intervalIntegrable (μ := volume) 0 (4 * Real.pi))
  have hR := (innerSL ℂ v).intervalIntegral_comp_comm
    ((continuous_su11WeightIntegrand U hU k u).intervalIntegrable (μ := volume) 0 (4 * Real.pi))
  rw [← inner_conj_symm (y := v)]
  change (innerSL ℂ u) (∫ θ in (0 : ℝ)..(4 * Real.pi), _) =
    starRingEnd ℂ ((innerSL ℂ v) (∫ θ in (0 : ℝ)..(4 * Real.pi), _))
  rw [← hL, ← hR]
  have hconj : starRingEnd ℂ (∫ θ in (0 : ℝ)..(4 * Real.pi),
      (innerSL ℂ v) (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) u)) =
      ∫ θ in (0 : ℝ)..(4 * Real.pi),
        Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) * ⟪U (su11Rot θ) u, v⟫_ℂ := by
    have hint : IntervalIntegrable
        (fun θ : ℝ => (innerSL ℂ v) (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) u))
        volume 0 (4 * Real.pi) :=
      ((innerSL ℂ v).continuous.comp (continuous_su11WeightIntegrand U hU k u)).intervalIntegrable _ _
    change Complex.conjCLE.toContinuousLinearMap (∫ θ in (0 : ℝ)..(4 * Real.pi),
      (innerSL ℂ v) (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) u)) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change starRingEnd ℂ (⟪v, Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) u⟫_ℂ) = _
    rw [inner_smul_right, map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg, inner_conj_symm]
  rw [hconj]
  let g : ℝ → ℂ := fun θ => Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) * ⟪U (su11Rot θ) u, v⟫_ℂ
  have hg_per : Function.Periodic g (4 * Real.pi) := fun θ => by
    dsimp [g]; rw [su11Rot_add_four_pi]; congr 1
    rw [show I * (((k : ℝ) / 2 * (θ + 4 * Real.pi) : ℝ) : ℂ) =
        I * (((k : ℝ) / 2 * θ : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one]
  have hL_eq : ∫ θ in (0 : ℝ)..(4 * Real.pi),
      (innerSL ℂ u) (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v) =
      ∫ θ in (0 : ℝ)..(4 * Real.pi), g (-θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change ⟪u, Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v⟫_ℂ = g (-θ)
    rw [inner_smul_right]
    have hinv : ⟪u, U (su11Rot θ) v⟫_ℂ = ⟪U (su11Rot (-θ)) u, v⟫_ℂ := by
      have h1 : U (su11Rot θ) (U (su11Rot (-θ)) u) = u := by
        change (U (su11Rot θ) * U (su11Rot (-θ))) u = u
        rw [← map_mul, ← su11Rot_add, add_neg_cancel, su11Rot_zero, map_one]; rfl
      conv_lhs => rw [← h1]
      exact (U (su11Rot θ)).inner_map_map _ _
    rw [hinv]; simp only [g]; congr 2; push_cast; ring
  rw [hL_eq, intervalIntegral.integral_comp_neg g, neg_zero,
    show ∫ x in (-(4 * Real.pi) : ℝ)..0, g x = ∫ x in (-(4 * Real.pi) : ℝ)..(-(4 * Real.pi) + 4 * Real.pi), g x by ring_nf,
    hg_per.intervalIntegral_add_eq (-(4 * Real.pi)) 0, zero_add]

lemma su11WeightProj_orth {U : SU11 →* (H →ₗᵢ[ℂ] H)}
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) (v : H) :
    su11WeightProj U hU k₁ (su11WeightProj U hU k₂ v) = 0 := by
  refine inner_self_eq_zero (𝕜 := ℂ) |>.mp ?_
  rw [su11WeightProj_selfAdj, su11WeightProj_idem]
  exact su11WeightSpace_orth hne (su11WeightProj_mem U hU k₁ _) (su11WeightProj_mem U hU k₂ _)

end WeightSpaces

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
