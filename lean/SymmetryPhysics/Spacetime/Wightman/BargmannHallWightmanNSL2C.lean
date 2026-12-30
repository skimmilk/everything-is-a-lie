/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanTubeAndJost
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `SL(2, ℂ)` Jordan Normal Form, Real Tube Invariance, and Second-Derivative Concavity

Auxiliary algebraic and real-analytic lemmas for the `n`-point Bargmann–Hall–Wightman theorem:

1. **Real Forward-Tube Invariance & Path-Connectedness of `SL(2, ℂ)`:** Continuity of `sl2cConj`
   and `sl2cPairToComplexLorentz`, invariance of `WightmanTube.ForwardTube m` under real
   `SL(2, ℂ)`, and elementary path-connectedness `sl2c_joined_one`.
2. **`SL(2, ℂ)` Jordan Normal Form (`sl2c_jordan_normal_form`):** Every `M ∈ SL(2, ℂ)` is
   conjugate in `SL(2, ℂ)` to `diag(λ, λ⁻¹)`, `!![1, 2i; 0, 1]`, or `!![-1, c; 0, -1]`.
3. **Second-Derivative Concavity & Convexity Bounds:** Mean-value-theorem secant bounds for
   `t ↦ √(sin(α + t θ) sin(β - t θ))` and `t ↦ √(A e^{2 a t} + B e^{-2 a t} - 2 C + ε)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix Filter Topology
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Real Forward-Tube Invariance and `SL(2, ℂ)` Path Helpers -/

lemma sl2cConj_involutive (A : SL2C) : sl2cConj (sl2cConj A) = A :=
  Subtype.ext (by ext i j; change ((A.1.map (starRingEnd ℂ)).map (starRingEnd ℂ)) i j = A.1 i j; simp)

lemma continuous_sl2cConj : Continuous sl2cConj :=
  Continuous.subtype_mk (continuous_matrix fun i j =>
    Complex.continuous_conj.comp ((continuous_apply_apply i j).comp continuous_subtype_val)) _

lemma imVec_ofRealLorentz (Λ : RestrictedLorentzGroup) (z : Fin 4 → ℂ) :
    imVec ((ofRealLorentz Λ).val *ᵥ z) = Λ.val *ᵥ imVec z := by
  ext μ; simp [imVec, ofRealLorentz, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem forwardTube_n_ofRealLorentz_invariant {m : ℕ} (Λ : RestrictedLorentzGroup)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    complexLorentzActConfig (ofRealLorentz Λ) z ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
  change imVec ((ofRealLorentz Λ).val *ᵥ z k) ∈ ForwardCone
  rw [imVec_ofRealLorentz]; exact forwardCone_restrictedLorentz_invariant Λ (hz k)

theorem forwardTube_n_real_sl2c_invariant {m : ℕ} (A : SL2C) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z ∈
      Spacetime.WightmanTube.ForwardTube m := by
  rw [sl2cPairToComplexLorentz_real]; exact forwardTube_n_ofRealLorentz_invariant (sl2cToLorentz A) hz

lemma continuous_sl2cPairToComplexLorentz : Continuous sl2cPairToComplexLorentz := by
  rw [continuous_induced_rng]
  refine continuous_matrix fun μ ν => ?_
  change Continuous fun p : SL2C × SL2C => uncomplexMat (p.1.1 * pauliSigma ν * p.2.1ᵀ) μ
  have hmul : Continuous fun p : SL2C × SL2C => p.1.1 * pauliSigma ν * p.2.1ᵀ :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_transpose)
  unfold uncomplexMat; fin_cases μ
  · exact (((continuous_apply_apply 0 0).comp hmul).add ((continuous_apply_apply 1 1).comp hmul)).div_const 2
  · exact (((continuous_apply_apply 0 1).comp hmul).add ((continuous_apply_apply 1 0).comp hmul)).div_const 2
  · exact (continuous_const.mul (((continuous_apply_apply 0 1).comp hmul).sub
      ((continuous_apply_apply 1 0).comp hmul))).div_const 2
  · exact (((continuous_apply_apply 0 0).comp hmul).sub ((continuous_apply_apply 1 1).comp hmul)).div_const 2

private def sl2cUpperN (c : ℂ) : SL2C := ⟨!![1, c; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
private def sl2cLowerN (c : ℂ) : SL2C := ⟨!![1, 0; c, 1], by rw [Matrix.det_fin_two]; simp⟩
private def sl2cRotN (θ : ℝ) : SL2C :=
  ⟨!![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)], by
    rw [Matrix.det_fin_two]; simp; exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq θ] :
      Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)⟩

private lemma sl2c_path_mul {A B : SL2C} (hA : Nonempty (Path (1 : SL2C) A)) (hB : Nonempty (Path (1 : SL2C) B)) :
    Nonempty (Path (1 : SL2C) (A * B)) := by
  rcases hA with ⟨γ₁⟩; rcases hB with ⟨γ₂⟩
  exact ⟨⟨⟨fun t => γ₁ t * γ₂ t, Continuous.subtype_mk
    ((continuous_subtype_val.comp γ₁.continuous).mul (continuous_subtype_val.comp γ₂.continuous)) _⟩,
    by simp, by simp⟩⟩

private lemma sl2c_path_of_ne0 {A : SL2C} (h00 : A.1 0 0 ≠ 0) : Nonempty (Path (1 : SL2C) A) := by
  let w : ℂ := Complex.log (A.1 0 0)
  have ha : Complex.exp w = A.1 0 0 := Complex.exp_log h00
  have ha_inv : Complex.exp (-w) = (A.1 0 0)⁻¹ := by rw [Complex.exp_neg, ha]
  have hfac : A = sl2cLowerN (A.1 1 0 / A.1 0 0) * sl2cDiagExp w * sl2cUpperN (A.1 0 1 / A.1 0 0) := by
    apply Subtype.ext
    change A.1 = (sl2cLowerN _).1 * (sl2cDiagExp w).1 * (sl2cUpperN _).1
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have := A.2; rwa [Matrix.det_fin_two] at this
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2cLowerN, sl2cDiagExp, sl2cUpperN, ha, ha_inv, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [h00]
    · field_simp [h00]
    · field_simp [h00]; linear_combination hdet
  rw [hfac]
  have hL : Nonempty (Path (1 : SL2C) (sl2cLowerN (A.1 1 0 / A.1 0 0))) :=
    ⟨⟨⟨fun t => sl2cLowerN ((t : ℝ) * (A.1 1 0 / A.1 0 0)), Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
      Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cLowerN]),
      Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩⟩
  have hD : Nonempty (Path (1 : SL2C) (sl2cDiagExp w)) :=
    ⟨⟨⟨fun t => sl2cDiagExp ((t : ℝ) * w), Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
      by simp [sl2cDiagExp_zero], by simp⟩⟩
  have hU : Nonempty (Path (1 : SL2C) (sl2cUpperN (A.1 0 1 / A.1 0 0))) :=
    ⟨⟨⟨fun t => sl2cUpperN ((t : ℝ) * (A.1 0 1 / A.1 0 0)), Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
      Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cUpperN]),
      Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩⟩
  exact sl2c_path_mul (sl2c_path_mul hL hD) hU

lemma sl2c_path_from_one (A : SL2C) : Nonempty (Path (1 : SL2C) A) := by
  by_cases h00 : A.1 0 0 ≠ 0
  · exact sl2c_path_of_ne0 h00
  · push Not at h00
    have h10 : A.1 1 0 ≠ 0 := fun h10 => by have hd := A.2; rw [Matrix.det_fin_two, h00, h10] at hd; simp at hd
    let S : SL2C := sl2cRotN (Real.pi / 2)
    have hSA00 : (S * A).1 0 0 ≠ 0 := by
      change (S.1 * A.1) 0 0 ≠ 0; simp [S, sl2cRotN, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
    have hSinv : sl2cRotN (-(Real.pi / 2)) * S = 1 := Subtype.ext (by
      change (sl2cRotN (-(Real.pi / 2))).1 * S.1 = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, sl2cRotN, Matrix.mul_apply, Fin.sum_univ_two])
    have hR : Nonempty (Path (1 : SL2C) (sl2cRotN (-(Real.pi / 2)))) :=
      ⟨⟨⟨fun t => sl2cRotN ((t : ℝ) * (-(Real.pi / 2))), Continuous.subtype_mk (continuous_matrix fun i j => by
        fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _⟩,
        Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cRotN]),
        Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩⟩
    rw [show A = sl2cRotN (-(Real.pi / 2)) * (S * A) by rw [← mul_assoc, hSinv, one_mul]]
    exact sl2c_path_mul hR (sl2c_path_of_ne0 hSA00)

/-! ### Section 2: `SL(2, ℂ)` Jordan Normal Form -/

private lemma complex_exists_sq (c : ℂ) : ∃ w : ℂ, w ^ 2 = c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · exact ⟨Complex.exp (Complex.log c / 2), by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hc]⟩

private lemma sl2c_exists_eigenvector {M : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ}
    (hchar : (M 0 0 - lam) * (M 1 1 - lam) - M 0 1 * M 1 0 = 0) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ M 0 0 * a + M 0 1 * b = lam * a ∧ M 1 0 * a + M 1 1 * b = lam * b := by
  by_cases h01 : M 0 1 ≠ 0
  · exact ⟨M 0 1, lam - M 0 0, Or.inl h01, by ring, by linear_combination -hchar⟩
  · push Not at h01; rw [h01, zero_mul, sub_zero] at hchar
    by_cases h11 : M 1 1 = lam
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h01], by simp [h11]⟩
    · have h00 : M 0 0 = lam := (mul_eq_zero.mp hchar).elim sub_eq_zero.mp (fun h => absurd (sub_eq_zero.mp h) h11)
      exact ⟨M 0 0 - M 1 1, M 1 0, Or.inl (sub_ne_zero.mpr (h00 ▸ Ne.symm h11)),
        by simp [h01, h00], by rw [h00]; ring⟩

private lemma sl2c_conj_of_mul_eq {M S : SL2C} {D : Matrix (Fin 2) (Fin 2) ℂ} (h : M.1 * S.1 = S.1 * D) :
    (S⁻¹ * M * S).1 = D := by
  calc (S⁻¹ * M * S).1 = (S⁻¹).1 * (M.1 * S.1) := by simp [Matrix.mul_assoc]
    _ = (S⁻¹).1 * (S.1 * D) := by rw [h]
    _ = D := by rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

private lemma sl2c_jordan_distinct (M : SL2C) {l1 l2 : ℂ} (hl_prod : l1 * l2 = 1) (hne : l1 ≠ l2)
    (hchar1 : (M.1 0 0 - l1) * (M.1 1 1 - l1) - M.1 0 1 * M.1 1 0 = 0)
    (hchar2 : (M.1 0 0 - l2) * (M.1 1 1 - l2) - M.1 0 1 * M.1 1 0 = 0) :
    ∃ (S : SL2C) (lam : ℂ), lam ≠ 0 ∧ (S⁻¹ * M * S).1 = !![lam, 0; 0, lam⁻¹] := by
  have hl1_ne : l1 ≠ 0 := left_ne_zero_of_mul_eq_one hl_prod
  have hl2_eq : l2 = l1⁻¹ := eq_inv_of_mul_eq_one_right hl_prod
  obtain ⟨a, b, hab, ha1, hb1⟩ := sl2c_exists_eigenvector hchar1
  obtain ⟨c, d, hcd, hc2, hd2⟩ := sl2c_exists_eigenvector hchar2
  have hΔ : a * d - b * c ≠ 0 := by
    intro h0; have hsub : l1 - l2 ≠ 0 := sub_ne_zero.mpr hne
    have kill (x : ℂ) (hx1 : x * (l1 - l2) * a = 0) (hx2 : x * (l1 - l2) * b = 0) : x = 0 :=
      hab.elim (fun ha0 => ((mul_eq_zero.mp ((mul_eq_zero.mp hx1).resolve_right ha0)).resolve_right hsub))
        (fun hb0 => ((mul_eq_zero.mp ((mul_eq_zero.mp hx2).resolve_right hb0)).resolve_right hsub))
    have hc0 : c = 0 := kill c (by linear_combination -(c * ha1 - a * hc2 + M.1 0 1 * h0))
      (by linear_combination -(c * hb1 - a * hd2 + (M.1 1 1 - l2) * h0))
    have hd0 : d = 0 := kill d (by linear_combination -(d * ha1 - b * hc2 - (M.1 0 0 - l2) * h0))
      (by linear_combination -(d * hb1 - b * hd2 - M.1 1 0 * h0))
    exact hcd.elim (· hc0) (· hd0)
  obtain ⟨μ, hμ⟩ := complex_exists_sq (a * d - b * c)
  have hμ0 : μ ≠ 0 := fun h => hΔ (by rw [← hμ, h]; ring)
  let S : SL2C := ⟨!![a / μ, c / μ; b / μ, d / μ], by rw [Matrix.det_fin_two]; simp; field_simp [hμ0]; linear_combination -hμ⟩
  refine ⟨S, l1, hl1_ne, sl2c_conj_of_mul_eq (by
    rw [← hl2_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hμ0]
    exacts [by linear_combination ha1, by linear_combination hc2, by linear_combination hb1, by linear_combination hd2])⟩

private lemma sl2c_jordan_repeated (M : SL2C) {l1 : ℂ} (hl1_sq : l1 ^ 2 = 1) (htr : M.1 0 0 + M.1 1 1 = 2 * l1) :
    (∃ (S : SL2C) (lam : ℂ), lam ≠ 0 ∧ (S⁻¹ * M * S).1 = !![lam, 0; 0, lam⁻¹]) ∨
    (∃ S : SL2C, (S⁻¹ * M * S).1 = !![1, 2 * I; 0, 1]) ∨
    (∃ (S : SL2C) (c : ℂ), (S⁻¹ * M * S).1 = !![-1, c; 0, -1]) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by have := M.2; rwa [Matrix.det_fin_two] at this
  have hl1_ne : l1 ≠ 0 := fun h => by rw [h] at hl1_sq; norm_num at hl1_sq
  set N : Matrix (Fin 2) (Fin 2) ℂ := M.1 - l1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hNsq : N * N = 0 := by
    have htrN : N 0 0 + N 1 1 = 0 := by simp [N]; linear_combination htr
    have hdetN : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by simp [N]; linear_combination hdet - l1 * htr - hl1_sq
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exacts [by linear_combination N 0 0 * htrN - hdetN, by linear_combination N 0 1 * htrN,
      by linear_combination N 1 0 * htrN, by linear_combination N 1 1 * htrN - hdetN]
  by_cases hN0 : N = 0
  · left; refine ⟨1, l1, hl1_ne, ?_⟩
    have hM : M.1 = l1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.mp hN0
    have hl1_inv : l1⁻¹ = l1 := (eq_inv_of_mul_eq_one_right (by simpa [sq] using hl1_sq)).symm
    simp only [inv_one, one_mul, mul_one, hM, hl1_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hex_col : ∃ w₀ w₁ : ℂ, N 0 0 * w₀ + N 0 1 * w₁ ≠ 0 ∨ N 1 0 * w₀ + N 1 1 * w₁ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hall 1 0; have h1 := hall 0 1
      apply hN0; ext i j; fin_cases i <;> fin_cases j
      · simpa using h0.1
      · simpa using h1.1
      · simpa using h0.2
      · simpa using h1.2
    obtain ⟨w₀, w₁, hw⟩ := hex_col
    set v₀ := N 0 0 * w₀ + N 0 1 * w₁; set v₁ := N 1 0 * w₀ + N 1 1 * w₁
    have hNv0 : N 0 0 * v₀ + N 0 1 * v₁ = 0 := by
      have h00 := congr_fun (congr_fun hNsq 0) 0; have h01 := congr_fun (congr_fun hNsq 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01; dsimp only [v₀, v₁]; linear_combination w₀ * h00 + w₁ * h01
    have hNv1 : N 1 0 * v₀ + N 1 1 * v₁ = 0 := by
      have h10 := congr_fun (congr_fun hNsq 1) 0; have h11 := congr_fun (congr_fun hNsq 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h10 h11; dsimp only [v₀, v₁]; linear_combination w₀ * h10 + w₁ * h11
    have hΔ : v₀ * w₁ - v₁ * w₀ ≠ 0 := fun h0 =>
      hw.elim (· (mul_self_eq_zero.mp (by dsimp only [v₀, v₁] at hNv0 ⊢; linear_combination w₀ * hNv0 + N 0 1 * h0)))
        (· (mul_self_eq_zero.mp (by dsimp only [v₀, v₁] at hNv1 ⊢; linear_combination w₁ * hNv1 - N 1 0 * h0)))
    have hMv0 : M.1 0 0 * v₀ + M.1 0 1 * v₁ = l1 * v₀ := by simp [N] at hNv0; linear_combination hNv0
    have hMv1 : M.1 1 0 * v₀ + M.1 1 1 * v₁ = l1 * v₁ := by simp [N] at hNv1; linear_combination hNv1
    have hMw0 : M.1 0 0 * w₀ + M.1 0 1 * w₁ = l1 * w₀ + v₀ := by dsimp only [v₀]; simp [N]; ring
    have hMw1 : M.1 1 0 * w₀ + M.1 1 1 * w₁ = l1 * w₁ + v₁ := by dsimp only [v₁]; simp [N]; ring
    rcases sq_eq_one_iff.mp hl1_sq with hl1_1 | hl1_m1
    · right; left
      rw [hl1_1, one_mul] at hMv0 hMv1 hMw0 hMw1
      have hden : 2 * I * (v₀ * w₁ - v₁ * w₀) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hΔ
      obtain ⟨α, hα⟩ := complex_exists_sq ((2 * I * (v₀ * w₁ - v₁ * w₀))⁻¹)
      let S : SL2C := ⟨!![α * v₀, 2 * I * α * w₀; α * v₁, 2 * I * α * w₁], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc α * v₀ * (2 * I * α * w₁) - 2 * I * α * w₀ * (α * v₁) = α ^ 2 * (2 * I * (v₀ * w₁ - v₁ * w₀)) := by ring
          _ = 1 := by rw [hα, inv_mul_cancel₀ hden]⟩
      exact ⟨S, sl2c_conj_of_mul_eq (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
        exacts [by linear_combination α * hMv0, by linear_combination (2 * I * α) * hMw0,
          by linear_combination α * hMv1, by linear_combination (2 * I * α) * hMw1])⟩
    · right; right
      rw [hl1_m1] at hMv0 hMv1 hMw0 hMw1
      let Δ : ℂ := v₀ * w₁ - v₁ * w₀
      let S : SL2C := ⟨!![v₀, w₀ / Δ; v₁, w₁ / Δ], by
        rw [Matrix.det_fin_two]; simp
        rw [show v₀ * (w₁ / Δ) - w₀ / Δ * v₁ = Δ / Δ by dsimp only [Δ]; ring, div_self hΔ]⟩
      exact ⟨S, Δ⁻¹, sl2c_conj_of_mul_eq (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination hMv0
        · rw [show M.1 0 0 * (w₀ / Δ) + M.1 0 1 * (w₁ / Δ) = (M.1 0 0 * w₀ + M.1 0 1 * w₁) / Δ by ring, hMw0]; ring
        · linear_combination hMv1
        · rw [show M.1 1 0 * (w₀ / Δ) + M.1 1 1 * (w₁ / Δ) = (M.1 1 0 * w₀ + M.1 1 1 * w₁) / Δ by ring, hMw1]; ring)⟩

/-- Jordan normal form in `SL(2, ℂ)`: every matrix is `SL(2, ℂ)`-conjugate to a diagonal matrix,
the standard parabolic `+1` shear `!![1, 2i; 0, 1]`, or a parabolic `-1` shear `!![-1, c; 0, -1]`. -/
theorem sl2c_jordan_normal_form (M : SL2C) :
    (∃ (S : SL2C) (lam : ℂ), lam ≠ 0 ∧ (S⁻¹ * M * S).1 = !![lam, 0; 0, lam⁻¹]) ∨
    (∃ S : SL2C, (S⁻¹ * M * S).1 = !![1, 2 * I; 0, 1]) ∨
    (∃ (S : SL2C) (c : ℂ), (S⁻¹ * M * S).1 = !![-1, c; 0, -1]) := by
  set tr := M.1 0 0 + M.1 1 1
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by have := M.2; rwa [Matrix.det_fin_two] at this
  obtain ⟨δ, hδ⟩ := complex_exists_sq (tr ^ 2 - 4)
  set l1 : ℂ := (tr + δ) / 2; set l2 : ℂ := (tr - δ) / 2
  have hl_prod : l1 * l2 = 1 := mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by dsimp only [l1, l2]; linear_combination -hδ)
  have hchar (l : ℂ) (hl : l ^ 2 - tr * l + 1 = 0) : (M.1 0 0 - l) * (M.1 1 1 - l) - M.1 0 1 * M.1 1 0 = 0 := by
    dsimp only [tr] at hl; linear_combination hl + hdet
  by_cases hne : l1 ≠ l2
  · exact Or.inl (sl2c_jordan_distinct M hl_prod hne
      (hchar l1 (by dsimp only [l1]; linear_combination hδ / 4))
      (hchar l2 (by dsimp only [l2]; linear_combination hδ / 4)))
  · push Not at hne
    have hl1_sq : l1 ^ 2 = 1 := calc l1 ^ 2 = l1 * l1 := sq l1
      _ = l1 * l2 := by rw [hne]
      _ = 1 := hl_prod
    have htr : M.1 0 0 + M.1 1 1 = 2 * l1 := by
      have hsum : l1 + l2 = M.1 0 0 + M.1 1 1 := by dsimp only [l1, l2, tr]; ring
      rw [← hsum, ← hne]; ring
    exact sl2c_jordan_repeated M hl1_sq htr

/-! ### Section 3: Second-Derivative Secant Bounds via Mean Value Theorem -/

/-- Secant concavity bound on `[0, 1]` from a nonpositive second derivative. -/
lemma secant_le_of_hasDerivAt2_nonpos {g g' g'' : ℝ → ℝ}
    (hg1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, g'' x ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 - t) * g 0 + t * g 1 ≤ g t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp
  let h : ℝ → ℝ := fun x => g x - ((1 - x) * g 0 + x * g 1)
  let h' : ℝ → ℝ := fun x => g' x - (g 1 - g 0)
  have hh1 (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt h (h' x) x := by
    have hlin : HasDerivAt (fun u : ℝ => (1 - u) * g 0 + u * g 1) (g 1 - g 0) x := by
      refine ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const (g 0)).add
        ((hasDerivAt_id x).mul_const (g 1))).congr_deriv ?_; ring
    exact (hg1 x hx).sub hlin
  have hh2 (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt h' (g'' x) x :=
    ((hg2 x hx).sub (hasDerivAt_const x (g 1 - g 0))).congr_deriv (sub_zero _)
  obtain ⟨c₁, ⟨hc1_0, hc1_t⟩, hc1⟩ := exists_hasDerivAt_eq_slope h h' ht0
    (fun x hx => (hh1 x ⟨hx.1, hx.2.trans ht1.le⟩).continuousAt.continuousWithinAt)
    (fun x hx => hh1 x ⟨hx.1.le, hx.2.le.trans ht1.le⟩)
  obtain ⟨c₂, ⟨hc2_t, hc2_1⟩, hc2⟩ := exists_hasDerivAt_eq_slope h h' ht1
    (fun x hx => (hh1 x ⟨ht0.le.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => hh1 x ⟨ht0.le.trans hx.1.le, hx.2.le⟩)
  have hc12 : c₁ < c₂ := lt_trans hc1_t hc2_t
  obtain ⟨c₃, ⟨hc3_1, hc3_2⟩, hc3⟩ := exists_hasDerivAt_eq_slope h' g'' hc12
    (fun x hx => (hh2 x ⟨hc1_0.le.trans hx.1, hx.2.trans hc2_1.le⟩).continuousAt.continuousWithinAt)
    (fun x hx => hh2 x ⟨hc1_0.le.trans hx.1.le, hx.2.le.trans hc2_1.le⟩)
  have hle : h' c₂ ≤ h' c₁ := by
    have h3 : g'' c₃ ≤ 0 := hnonpos c₃ ⟨hc1_0.le.trans hc3_1.le, hc3_2.le.trans hc2_1.le⟩
    have hdiv : (h' c₂ - h' c₁) / (c₂ - c₁) ≤ 0 := hc3 ▸ h3
    have hsub : h' c₂ - h' c₁ ≤ 0 := by nlinarith [div_mul_cancel₀ (h' c₂ - h' c₁) (sub_pos.mpr hc12).ne']
    linarith
  have hh0 : h 0 = 0 := by simp [h]
  have hh1_val : h 1 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero] at hc1
  rw [hh1_val, zero_sub] at hc2
  have hht_nn : 0 ≤ h t := by
    have h1 : -h t / (1 - t) ≤ h t / t := hc2 ▸ hc1 ▸ hle
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos ht0 (sub_pos.mpr ht1)).le
    have hL : (-h t / (1 - t)) * (t * (1 - t)) = -t * h t := by field_simp [(sub_pos.mpr ht1).ne']
    have hR : (h t / t) * (t * (1 - t)) = (1 - t) * h t := by field_simp [ht0.ne']
    linarith
  dsimp only [h] at hht_nn; linarith

/-- Secant concavity bound for `t ↦ √(sin(α + t θ) * sin(β - t θ))` on `[0, 1]`. -/
lemma sqrt_sin_mul_sin_secant_le {α β θ : ℝ}
    (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α + t * θ ∈ Set.Ioo 0 Real.pi)
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, β - t * θ ∈ Set.Ioo 0 Real.pi)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * Real.sqrt (Real.sin α * Real.sin β) +
      t * Real.sqrt (Real.sin (α + θ) * Real.sin (β - θ)) ≤
      Real.sqrt (Real.sin (α + t * θ) * Real.sin (β - t * θ)) := by
  let f : ℝ → ℝ := fun x => Real.sin (α + x * θ) * Real.sin (β - x * θ)
  let f' : ℝ → ℝ := fun x => θ * Real.sin ((β - x * θ) - (α + x * θ))
  let f'' : ℝ → ℝ := fun x => -2 * θ ^ 2 * Real.cos ((β - x * θ) - (α + x * θ))
  have hf_pos (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < f x :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi (hα x hx).1 (hα x hx).2)
      (Real.sin_pos_of_pos_of_lt_pi (hβ x hx).1 (hβ x hx).2)
  have hf1 (x : ℝ) : HasDerivAt f (f' x) x := by
    have h1 : HasDerivAt (fun u => Real.sin (α + u * θ)) (Real.cos (α + x * θ) * θ) x :=
      (((hasDerivAt_const x α).add ((hasDerivAt_id' x).mul_const θ)).sin).congr_deriv (by simp)
    have h2 : HasDerivAt (fun u => Real.sin (β - u * θ)) (Real.cos (β - x * θ) * (-θ)) x :=
      (((hasDerivAt_const x β).sub ((hasDerivAt_id' x).mul_const θ)).sin).congr_deriv (by simp)
    exact (h1.mul h2).congr_deriv (by simp only [f', Real.sin_sub]; ring)
  have hf2 (x : ℝ) : HasDerivAt f' (f'' x) x := by
    have h1 : HasDerivAt (fun u => (β - u * θ) - (α + u * θ)) (-2 * θ) x :=
      (((hasDerivAt_const x β).sub ((hasDerivAt_id' x).mul_const θ)).sub
        ((hasDerivAt_const x α).add ((hasDerivAt_id' x).mul_const θ))).congr_deriv (by ring)
    exact (((Real.hasDerivAt_sin _).comp x h1).const_mul θ).congr_deriv (by simp only [f'']; ring)
  let s : ℝ → ℝ := fun x => Real.sqrt (f x); let s' : ℝ → ℝ := fun x => f' x / (2 * s x)
  have hs1 (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt s (s' x) x :=
    ((Real.hasDerivAt_sqrt (hf_pos x hx).ne').comp x (hf1 x)).congr_deriv (by simp only [s', s]; ring)
  have hs2 (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt s' ((2 * f x * f'' x - f' x ^ 2) / (4 * (s x) ^ 3)) x := by
    have hsp : 0 < s x := Real.sqrt_pos.mpr (hf_pos x hx)
    refine ((hf2 x).div ((hs1 x hx).const_mul 2) (mul_ne_zero two_ne_zero hsp.ne')).congr_deriv ?_
    have hsq : s x ^ 2 = f x := Real.sq_sqrt (hf_pos x hx).le
    rw [← hsq]; simp only [s']; field_simp [hsp.ne']; ring
  have hbound := secant_le_of_hasDerivAt2_nonpos hs1 hs2 (fun x hx => by
    have hnum : 2 * f x * f'' x - f' x ^ 2 =
        -θ ^ 2 * ((2 * Real.sin (α + x * θ) * Real.sin (β - x * θ)) ^ 2 +
          (Real.sin ((α + x * θ) + (β - x * θ))) ^ 2) := by
      simp only [f, f', f'', Real.cos_sub, Real.sin_sub, Real.sin_add]; ring
    have hpos_sq : 0 ≤ θ ^ 2 * ((2 * Real.sin (α + x * θ) * Real.sin (β - x * θ)) ^ 2 +
        (Real.sin ((α + x * θ) + (β - x * θ))) ^ 2) := by positivity
    rw [hnum]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) ht
  simpa [s, f] using hbound

/-- Secant convexity bound for `t ↦ √(A e^{2 a t} + B e^{-2 a t} - 2 C + ε)` on `[0, 1]`. -/
lemma sqrt_cosh_eps_le_secant {a A B C ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCS : C ^ 2 ≤ A * B) (hε : 0 < ε) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (A * Real.exp (2 * a * t) + B * Real.exp (-2 * a * t) - 2 * C + ε) ≤
      (1 - t) * Real.sqrt (A + B - 2 * C + ε) +
        t * Real.sqrt (A * Real.exp (2 * a) + B * Real.exp (-2 * a) - 2 * C + ε) := by
  let h : ℝ → ℝ := fun x => A * Real.exp (2 * a * x) + B * Real.exp (-2 * a * x) - 2 * C
  let h' : ℝ → ℝ := fun x => 2 * a * (A * Real.exp (2 * a * x) - B * Real.exp (-2 * a * x))
  let h'' : ℝ → ℝ := fun x => 4 * a ^ 2 * (A * Real.exp (2 * a * x) + B * Real.exp (-2 * a * x))
  have hh_nn (x : ℝ) : 0 ≤ h x := by
    have hprod : (A * Real.exp (2 * a * x)) * (B * Real.exp (-2 * a * x)) = A * B := by
      rw [show (A * Real.exp (2 * a * x)) * (B * Real.exp (-2 * a * x)) =
        (A * B) * (Real.exp (2 * a * x) * Real.exp (-2 * a * x)) by ring, ← Real.exp_add]; simp
    have hsum_nn : 0 ≤ A * Real.exp (2 * a * x) + B * Real.exp (-2 * a * x) := by positivity
    have hsq : (2 * C) ^ 2 ≤ (A * Real.exp (2 * a * x) + B * Real.exp (-2 * a * x)) ^ 2 := by
      nlinarith [sq_nonneg (A * Real.exp (2 * a * x) - B * Real.exp (-2 * a * x)), hprod, hCS]
    dsimp only [h]; nlinarith [sq_nonneg (A * Real.exp (2 * a * x) + B * Real.exp (-2 * a * x) - 2 * C)]
  have hh1 (x : ℝ) : HasDerivAt (fun u => h u + ε) (h' x) x := by
    have e1 := ((Real.hasDerivAt_exp (2 * a * x)).comp x ((hasDerivAt_id' x).const_mul (2 * a))).const_mul A
    have e2 := ((Real.hasDerivAt_exp (-2 * a * x)).comp x ((hasDerivAt_id' x).const_mul (-2 * a))).const_mul B
    exact (((e1.add e2).sub (hasDerivAt_const x (2 * C))).add (hasDerivAt_const x ε)).congr_deriv (by simp only [h']; ring)
  have hh2 (x : ℝ) : HasDerivAt h' (h'' x) x := by
    have e1 := ((Real.hasDerivAt_exp (2 * a * x)).comp x ((hasDerivAt_id' x).const_mul (2 * a))).const_mul A
    have e2 := ((Real.hasDerivAt_exp (-2 * a * x)).comp x ((hasDerivAt_id' x).const_mul (-2 * a))).const_mul B
    exact ((e1.sub e2).const_mul (2 * a)).congr_deriv (by simp only [h'']; ring)
  let g : ℝ → ℝ := fun x => Real.sqrt (h x + ε); let g' : ℝ → ℝ := fun x => h' x / (2 * g x)
  have hg_pos (x : ℝ) : 0 < g x := Real.sqrt_pos.mpr (by linarith [hh_nn x])
  have hg1 (x : ℝ) : HasDerivAt g (g' x) x :=
    ((Real.hasDerivAt_sqrt (by linarith [hh_nn x] : h x + ε ≠ 0)).comp x (hh1 x)).congr_deriv (by simp only [g', g]; ring)
  have hg2 (x : ℝ) : HasDerivAt g' ((2 * (h x + ε) * h'' x - h' x ^ 2) / (4 * (g x) ^ 3)) x := by
    refine ((hh2 x).div ((hg1 x).const_mul 2) (mul_ne_zero two_ne_zero (hg_pos x).ne')).congr_deriv ?_
    have hsq : g x ^ 2 = h x + ε := Real.sq_sqrt (by linarith [hh_nn x])
    rw [← hsq]; simp only [g']; field_simp [(hg_pos x).ne']; ring
  have hbound := secant_le_of_hasDerivAt2_nonpos
    (g := fun x => -g x) (g' := fun x => -g' x)
    (g'' := fun x => -((2 * (h x + ε) * h'' x - h' x ^ 2) / (4 * (g x) ^ 3)))
    (fun x _ => (hg1 x).neg) (fun x _ => (hg2 x).neg) (fun x _ => by
      have hexp : Real.exp (2 * a * x) * Real.exp (-2 * a * x) = 1 := by rw [← Real.exp_add]; simp
      have hnum : 2 * (h x + ε) * h'' x - h' x ^ 2 = 4 * a ^ 2 * ((h x) ^ 2 + 4 * (A * B - C ^ 2)) + 2 * ε * h'' x := by
        dsimp only [h, h', h'']; linear_combination (16 * a ^ 2 * A * B) * hexp
      have hh2_nn : 0 ≤ h'' x := by dsimp only [h'']; positivity
      have hnn : 0 ≤ (2 * (h x + ε) * h'' x - h' x ^ 2) / (4 * (g x) ^ 3) := by
        rw [hnum]; exact div_nonneg (by nlinarith [sq_nonneg a, sq_nonneg (h x), hCS, hh2_nn, hε]) (by positivity)
      linarith) ht
  have h0 : g 0 = Real.sqrt (A + B - 2 * C + ε) := by simp [g, h]
  have h1 : g 1 = Real.sqrt (A * Real.exp (2 * a) + B * Real.exp (-2 * a) - 2 * C + ε) := by simp [g, h]
  change g t ≤ _; rw [h0, h1] at hbound; linarith

end
end SymmetryPhysics.Spacetime.Wightman
