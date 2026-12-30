/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Predictivity.CKMAndQuarkJacobianRank
import EverythingIsALie.Predictivity.DataCompatibleA1Witness

/-!
# Quark Weak-Basis Transformations and the Branco–Lavoura–Mota NNI Theorem (`Obs 10`)

Proves directly at the `3 × 3` complex matrix level that texture zeros removable by a weak-basis
bi-unitary transformation (`M_u ↦ U_Lᴴ M_u V_u`, `M_d ↦ U_Lᴴ M_d V_d`) carry **zero physical
predictions** on `Obs 10` = `(m_u, m_c, m_t, m_d, m_s, m_b, |V_us|², |V_cb|², |V_ub|², J_CP)`:

1. **Exact Weak-Basis Invariance (`weakBasis_preserves_masses_and_ckm`):**
   Every weak-basis transformation `(U_L, V_u, V_d) ∈ U(3)³` preserves `M_u M_uᴴ` and `M_d M_dᴴ`
   up to common left conjugation by `U_L`, leaving all 6 quark masses and the entire `3 × 3` CKM
   matrix `V_CKM = U_uᴴ U_d` strictly invariant.
2. **Branco–Lavoura–Mota (1988) NNI Weak-Basis Theorem (`branco_lavoura_mota_nni_theorem`):**
   Every pair `(M_u, M_d)` of nonsingular `3 × 3` complex quark mass matrices can be transformed
   by unitary `(U_L, V_u, V_d)` into **Nearest-Neighbor Interaction (NNI)** form
   (`M 0 0 = M 0 2 = M 2 0 = M 1 1 = 0` in both `M_u'` and `M_d'`, 8 texture zeros total),
   preserving all 6 quark masses and the entire CKM matrix.
3. **Output-Side Parameter Count on `Obs 10` (`nni_quark_obs10_zero_predictions`):**
   The set `NNIRealizableObs10 ⊆ Obs 10` of mass-and-CKM vectors realized by NNI pairs contains
   the full unconstrained SM quark image `smQuark10Map '' D_Quark10`, proving
   `paramDim NNIRealizableObs10 = 10`, `10 - paramDim = 0`, and `volume NNIRealizableObs10 ≠ 0`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped Matrix
open EverythingIsALie.Data EverythingIsALie.Parameters EverythingIsALie.Predictivity

namespace EverythingIsALie.Occam.FlavorNeutrinoOccam
noncomputable section

/-! ## 1. Unitarity, Positive-Definiteness, Weak-Basis Invariance, and NNI Form -/

/-- A `3 × 3` complex matrix is unitary (`Uᴴ U = 1 ∧ U Uᴴ = 1`). -/
def IsUnitary3 (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1

/-- Hermitian positive-definiteness on `Fin 3 → ℂ`. -/
def IsPosDef3 (H : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  H.IsHermitian ∧ ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ H *ᵥ v).re

/-- Nearest-Neighbor Interaction (NNI) texture: four zeros at `(0,0), (0,2), (2,0), (1,1)`. -/
def IsNNIMatrix (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 1 1 = 0

/-- **Weak-Basis Transformation Invariance:**
Transforming `(M_u, M_d) ↦ (U_Lᴴ M_u V_u, U_Lᴴ M_d V_d)` with unitary `(U_L, V_u, V_d)` preserves
all 6 quark squared masses `(D_u, D_d)` and the entire CKM matrix `V_CKM = U_uᴴ U_d`. -/
theorem weakBasis_preserves_masses_and_ckm
    (Mu Md UL Vu Vd Uu Ud Du Dd : Matrix (Fin 3) (Fin 3) ℂ)
    (hUL : IsUnitary3 UL) (hVu : IsUnitary3 Vu) (hVd : IsUnitary3 Vd)
    (hUu : IsUnitary3 Uu) (hUd : IsUnitary3 Ud)
    (hDiagU : Uu.conjTranspose * (Mu * Mu.conjTranspose) * Uu = Du)
    (hDiagD : Ud.conjTranspose * (Md * Md.conjTranspose) * Ud = Dd) :
    let Mu' := UL.conjTranspose * Mu * Vu
    let Md' := UL.conjTranspose * Md * Vd
    let Uu' := UL.conjTranspose * Uu
    let Ud' := UL.conjTranspose * Ud
    IsUnitary3 Uu' ∧ IsUnitary3 Ud' ∧
    Mu' * Mu'.conjTranspose = UL.conjTranspose * (Mu * Mu.conjTranspose) * UL ∧
    Md' * Md'.conjTranspose = UL.conjTranspose * (Md * Md.conjTranspose) * UL ∧
    Uu'.conjTranspose * (Mu' * Mu'.conjTranspose) * Uu' = Du ∧
    Ud'.conjTranspose * (Md' * Md'.conjTranspose) * Ud' = Dd ∧
    Uu'.conjTranspose * Ud' = Uu.conjTranspose * Ud := by
  dsimp only
  have hUu' : IsUnitary3 (UL.conjTranspose * Uu) :=
    ⟨by calc (UL.conjTranspose * Uu).conjTranspose * (UL.conjTranspose * Uu)
          = Uu.conjTranspose * (UL * UL.conjTranspose) * Uu := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUL.2, Matrix.mul_one, hUu.1],
     by calc (UL.conjTranspose * Uu) * (UL.conjTranspose * Uu).conjTranspose
          = UL.conjTranspose * (Uu * Uu.conjTranspose) * UL := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUu.2, Matrix.mul_one, hUL.1]⟩
  have hUd' : IsUnitary3 (UL.conjTranspose * Ud) :=
    ⟨by calc (UL.conjTranspose * Ud).conjTranspose * (UL.conjTranspose * Ud)
          = Ud.conjTranspose * (UL * UL.conjTranspose) * Ud := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUL.2, Matrix.mul_one, hUd.1],
     by calc (UL.conjTranspose * Ud) * (UL.conjTranspose * Ud).conjTranspose
          = UL.conjTranspose * (Ud * Ud.conjTranspose) * UL := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUd.2, Matrix.mul_one, hUL.1]⟩
  have hHu : (UL.conjTranspose * Mu * Vu) * (UL.conjTranspose * Mu * Vu).conjTranspose =
      UL.conjTranspose * (Mu * Mu.conjTranspose) * UL := by
    calc (UL.conjTranspose * Mu * Vu) * (UL.conjTranspose * Mu * Vu).conjTranspose
        = UL.conjTranspose * Mu * (Vu * Vu.conjTranspose) * Mu.conjTranspose * UL := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = UL.conjTranspose * (Mu * Mu.conjTranspose) * UL := by rw [hVu.2]; simp [Matrix.mul_assoc]
  have hHd : (UL.conjTranspose * Md * Vd) * (UL.conjTranspose * Md * Vd).conjTranspose =
      UL.conjTranspose * (Md * Md.conjTranspose) * UL := by
    calc (UL.conjTranspose * Md * Vd) * (UL.conjTranspose * Md * Vd).conjTranspose
        = UL.conjTranspose * Md * (Vd * Vd.conjTranspose) * Md.conjTranspose * UL := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = UL.conjTranspose * (Md * Md.conjTranspose) * UL := by rw [hVd.2]; simp [Matrix.mul_assoc]
  refine ⟨hUu', hUd', hHu, hHd, ?_, ?_, ?_⟩
  · calc (UL.conjTranspose * Uu).conjTranspose *
          ((UL.conjTranspose * Mu * Vu) * (UL.conjTranspose * Mu * Vu).conjTranspose) *
          (UL.conjTranspose * Uu)
        = Uu.conjTranspose * (UL * UL.conjTranspose) * (Mu * Mu.conjTranspose) *
            (UL * UL.conjTranspose) * Uu := by rw [hHu]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Du := by rw [hUL.2]; simp [hDiagU]
  · calc (UL.conjTranspose * Ud).conjTranspose *
          ((UL.conjTranspose * Md * Vd) * (UL.conjTranspose * Md * Vd).conjTranspose) *
          (UL.conjTranspose * Ud)
        = Ud.conjTranspose * (UL * UL.conjTranspose) * (Md * Md.conjTranspose) *
            (UL * UL.conjTranspose) * Ud := by rw [hHd]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dd := by rw [hUL.2]; simp [hDiagD]
  · calc (UL.conjTranspose * Uu).conjTranspose * (UL.conjTranspose * Ud)
        = Uu.conjTranspose * (UL * UL.conjTranspose) * Ud := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uu.conjTranspose * Ud := by rw [hUL.2, Matrix.mul_one]

/-! ## 2. Constructive NNI Cholesky Factorization & Block-Unitary Rotation -/

private lemma herm_diag_real {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (i : Fin 3) :
    (H i i).im = 0 ∧ ((H i i).re : ℂ) = H i i := by
  have h := congrFun (congrFun hH i) i
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  have him : (H i i).im = 0 := by have := congrArg Complex.im h; simp at this; linarith
  exact ⟨him, Complex.ext rfl (by simp [him])⟩

private lemma herm_offdiag {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (i j : Fin 3) :
    H j i = star (H i j) := by
  simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH j) i).symm

/-- **Exact NNI Factorization of Any Positive-Definite Hermitian Matrix with `H 0 1 = 0`:**
Constructs `M = !![0, a, 0; b, 0, c; 0, d, e]` (`IsNNIMatrix M`) such that `M * Mᴴ = H`. -/
theorem nni_factor_of_posDef_zero01 {H : Matrix (Fin 3) (Fin 3) ℂ}
    (hPos : IsPosDef3 H) (h01 : H 0 1 = 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, IsNNIMatrix M ∧ M * M.conjTranspose = H := by
  have hH : H.IsHermitian := hPos.1
  have h10 : H 1 0 = 0 := by rw [herm_offdiag hH 0 1, h01, star_zero]
  have h20 : H 2 0 = star (H 0 2) := herm_offdiag hH 0 2
  have h21 : H 2 1 = star (H 1 2) := herm_offdiag hH 1 2
  have h00_r := herm_diag_real hH 0; have h11_r := herm_diag_real hH 1; have h22_r := herm_diag_real hH 2
  have h00_pos : 0 < (H 0 0).re := by
    have hq := hPos.2 ![1, 0, 0] (fun h => by have := congrFun h 0; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hq
  set P : ℝ := (H 0 0).re * (H 2 2).re - Complex.normSq (H 0 2)
  have hP_pos : 0 < P := by
    have hv : (![-H 0 2, 0, H 0 0] : Fin 3 → ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re (congrFun h 2); simp at this; linarith
    have hq := hPos.2 ![-H 0 2, 0, H 0 0] hv
    have hval : star (![-H 0 2, 0, H 0 0] : Fin 3 → ℂ) ⬝ᵥ H *ᵥ ![-H 0 2, 0, H 0 0] =
        (((H 0 0).re * P : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h20,
        star_neg, star_zero, mul_zero, zero_mul, add_zero]
      rw [← h00_r.2, ← h22_r.2]
      apply Complex.ext <;>
        simp [P, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
    rw [hval, Complex.ofReal_re] at hq; nlinarith
  set Q : ℝ := (H 1 1).re * P - (H 0 0).re * Complex.normSq (H 1 2)
  have hQ_pos : 0 < Q := by
    let w : Fin 3 → ℂ := ![H 0 2 * H 2 1, (P : ℂ), -H 0 0 * H 2 1]
    have hw : w ≠ 0 := fun h => by
      have := congrArg Complex.re (congrFun h 1); simp [w] at this; linarith
    have hq := hPos.2 w hw
    have hval : star w ⬝ᵥ H *ᵥ w = (((P * Q : ℝ) : ℂ)) := by
      simp only [w, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h01, h10, h20, h21]
      rw [← h00_r.2, ← h11_r.2, ← h22_r.2]
      apply Complex.ext <;>
        simp [P, Q, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
    rw [hval, Complex.ofReal_re] at hq; nlinarith
  let a : ℂ := ((Real.sqrt (H 0 0).re : ℝ) : ℂ)
  let e : ℂ := ((Real.sqrt (P / (H 0 0).re) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt (Q / P) : ℝ) : ℂ)
  let d : ℂ := H 2 0 / a; let c : ℂ := H 1 2 / e
  have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h00_pos).ne'
  have he_ne : e ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hP_pos h00_pos)).ne'
  have ha_c : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
  have he_c : (starRingEnd ℂ) e = e := Complex.conj_ofReal _
  have hb_c : (starRingEnd ℂ) b = b := Complex.conj_ofReal _
  have ha_sq : a * (starRingEnd ℂ) a = H 0 0 := by
    rw [← h00_r.2]; apply Complex.ext <;> simp [a, Real.mul_self_sqrt h00_pos.le]
  have he_sq : e * (starRingEnd ℂ) e = ((P / (H 0 0).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [e, Real.mul_self_sqrt (div_pos hP_pos h00_pos).le]
  have hb_sq : b * (starRingEnd ℂ) b = ((Q / P : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [b, Real.mul_self_sqrt (div_pos hQ_pos hP_pos).le]
  let M : Matrix (Fin 3) (Fin 3) ℂ := !![0, a, 0; b, 0, c; 0, d, e]
  refine ⟨M, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  · exact ha_sq
  · exact h01.symm
  · simp [d, ha_c, mul_div_cancel₀ _ ha_ne, h20]
  · exact h10.symm
  · rw [hb_sq]
    have hcc : c * (starRingEnd ℂ) c = ((Complex.normSq (H 1 2) : ℝ) : ℂ) / (e * (starRingEnd ℂ) e) := by
      simp only [c, map_div₀, he_c, div_mul_div_comm, Complex.mul_conj]
    rw [hcc, he_sq, ← h11_r.2]
    have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_pos.ne'
    have h0ne : ((H 0 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h00_pos.ne'
    simp only [Q, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
    field_simp [hPne, h0ne]; ring
  · simp [c, he_c, div_mul_cancel₀ _ he_ne]
  · simp [d, ha_c, div_mul_cancel₀ _ ha_ne]
  · simp [c, he_c, mul_div_cancel₀ _ he_ne, h21]
  · rw [he_sq]
    have hdd : d * (starRingEnd ℂ) d = ((Complex.normSq (H 0 2) : ℝ) : ℂ) / (a * (starRingEnd ℂ) a) := by
      simp only [d, map_div₀, ha_c, div_mul_div_comm, h20, Complex.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm ((starRingEnd ℂ) (H 0 2)) (H 0 2),
        Complex.mul_conj]
    rw [hdd, ha_sq, ← h00_r.2, ← h22_r.2]
    have h0ne : ((H 0 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h00_pos.ne'
    simp only [P, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [h0ne]; ring

private def blockZero01Unitary (p q : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℝ := Real.sqrt (Complex.normSq p + Complex.normSq q)
  if r = 0 then 1
  else !![1, 0, 0; 0, star q / (r : ℂ), p / (r : ℂ); 0, -(star p) / (r : ℂ), q / (r : ℂ)]

private lemma blockZero01Unitary_unitary (p q : ℂ) : IsUnitary3 (blockZero01Unitary p q) := by
  unfold blockZero01Unitary
  set r : ℝ := Real.sqrt (Complex.normSq p + Complex.normSq q)
  by_cases hr : r = 0
  · simp [hr, IsUnitary3]
  · simp only [hr, ↓reduceIte]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hnorm : Complex.normSq p + Complex.normSq q = r ^ 2 :=
      (Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg p) (Complex.normSq_nonneg q))).symm
    have hCnorm : p * (starRingEnd ℂ) p + q * (starRingEnd ℂ) q = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast hnorm
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Complex.conj_ofReal] <;>
      try (field_simp [hrc]; first | ring1 | linear_combination hCnorm))

private lemma right_unitary_of_gram_eq {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hDetA : A.det ≠ 0) (hEq : B * B.conjTranspose = A * A.conjTranspose) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℂ, IsUnitary3 V ∧ A * V = B := by
  let V : Matrix (Fin 3) (Fin 3) ℂ := A⁻¹ * B
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hDetA
  have hAV : A * V = B := by simp only [V, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAu, Matrix.one_mul]
  have hAHT : A.conjTranspose.det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hDetA
  have hVVH : V * V.conjTranspose = 1 := by
    calc V * V.conjTranspose = A⁻¹ * (B * B.conjTranspose) * (A⁻¹).conjTranspose := by
          simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = A⁻¹ * (A * A.conjTranspose) * (A.conjTranspose)⁻¹ := by
          rw [hEq, Matrix.conjTranspose_nonsing_inv]
      _ = (A⁻¹ * A) * (A.conjTranspose * (A.conjTranspose)⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul A hAu,
            Matrix.mul_nonsing_inv A.conjTranspose (isUnit_iff_ne_zero.mpr hAHT), Matrix.one_mul]
  have hVdet : V.det ≠ 0 := fun h => by
    have h1 := congrArg Matrix.det hVVH; rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at h1
    exact zero_ne_one h1
  have hVHV : V.conjTranspose * V = 1 := by
    have hinv : V.conjTranspose = V⁻¹ := by
      calc V.conjTranspose = (V⁻¹ * V) * V.conjTranspose := by
            rw [Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet), Matrix.one_mul]
        _ = V⁻¹ * (V * V.conjTranspose) := Matrix.mul_assoc _ _ _
        _ = V⁻¹ := by rw [hVVH, Matrix.mul_one]
    rw [hinv]; exact Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet)
  exact ⟨V, ⟨hVHV, hVVH⟩, hAV⟩

private lemma star_dot_mulVec (A : Matrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3 → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (A.conjTranspose *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, star_add, star_mul', star_star]; ring

private lemma posDef3_mul_conjTranspose {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hDet : M.det ≠ 0) : IsPosDef3 (M * M.conjTranspose) := by
  refine ⟨Matrix.isHermitian_mul_conjTranspose_self M, fun x hx => ?_⟩
  have hMHT : M.conjTranspose.det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hDet
  have hMx : M.conjTranspose *ᵥ x ≠ 0 := fun h0 => hx (by
    have := congrArg ((M.conjTranspose)⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMHT),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this)
  have hEq : star x ⬝ᵥ (M * M.conjTranspose) *ᵥ x =
      star (M.conjTranspose *ᵥ x) ⬝ᵥ (M.conjTranspose *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, star_dot_mulVec]
  rw [hEq]
  obtain ⟨i, hi⟩ : ∃ i, (M.conjTranspose *ᵥ x) i ≠ 0 := Function.ne_iff.mp hMx
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  refine Finset.sum_pos' (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨i, Finset.mem_univ i, ?_⟩
  simpa [Complex.normSq_apply] using Complex.normSq_pos.mpr hi

private lemma posDef3_conj_unitary {H U : Matrix (Fin 3) (Fin 3) ℂ}
    (hPos : IsPosDef3 H) (hU : IsUnitary3 U) : IsPosDef3 (U.conjTranspose * H * U) := by
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc, hPos.1.eq],
    fun x hx => ?_⟩
  have hUx : U *ᵥ x ≠ 0 := fun h0 => hx (by
    have := congrArg (U.conjTranspose *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this)
  have hEq : star x ⬝ᵥ (U.conjTranspose * H * U) *ᵥ x = star (U *ᵥ x) ⬝ᵥ H *ᵥ (U *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, star_dot_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mulVec_mulVec]
  rw [hEq]; exact hPos.2 (U *ᵥ x) hUx

/-- **Branco–Lavoura–Mota (1988) NNI Weak-Basis Reduction Theorem:**
For EVERY pair `(Mu, Md)` of nonsingular `3 × 3` complex quark mass matrices, there exist unitary
`UL, Vu, Vd ∈ U(3)` such that BOTH `Mu' = ULᴴ Mu Vu` and `Md' = ULᴴ Md Vd` are in Nearest-Neighbor
Interaction form (`8` texture zeros: `(0,0) = (0,2) = (2,0) = (1,1) = 0` in both `Mu'` and `Md'`). -/
theorem branco_lavoura_mota_nni_theorem (Mu Md : Matrix (Fin 3) (Fin 3) ℂ)
    (hMu : Mu.det ≠ 0) (hMd : Md.det ≠ 0) :
    ∃ UL Vu Vd : Matrix (Fin 3) (Fin 3) ℂ,
      IsUnitary3 UL ∧ IsUnitary3 Vu ∧ IsUnitary3 Vd ∧
      IsNNIMatrix (UL.conjTranspose * Mu * Vu) ∧
      IsNNIMatrix (UL.conjTranspose * Md * Vd) := by
  have hHuPos : IsPosDef3 (Mu * Mu.conjTranspose) := posDef3_mul_conjTranspose hMu
  have hHdPos : IsPosDef3 (Md * Md.conjTranspose) := posDef3_mul_conjTranspose hMd
  let Uu : Matrix (Fin 3) (Fin 3) ℂ := (hHuPos.1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  have hUu : IsUnitary3 Uu :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp hHuPos.1.eigenvectorUnitary.2,
     Matrix.mem_unitaryGroup_iff.mp hHuPos.1.eigenvectorUnitary.2⟩
  have hDiagU : Uu.conjTranspose * (Mu * Mu.conjTranspose) * Uu =
      Matrix.diagonal (RCLike.ofReal ∘ hHuPos.1.eigenvalues) := by
    have hMuEq : Mu * Mu.conjTranspose =
        Uu * Matrix.diagonal (RCLike.ofReal ∘ hHuPos.1.eigenvalues) * Uu.conjTranspose := by
      simpa [Uu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
        hHuPos.1.spectral_theorem
    have hCong := congrArg (fun X => Uu.conjTranspose * X * Uu) hMuEq
    calc Uu.conjTranspose * (Mu * Mu.conjTranspose) * Uu
        = Uu.conjTranspose * (Uu * Matrix.diagonal (RCLike.ofReal ∘ hHuPos.1.eigenvalues) *
            Uu.conjTranspose) * Uu := hCong
      _ = (Uu.conjTranspose * Uu) * Matrix.diagonal (RCLike.ofReal ∘ hHuPos.1.eigenvalues) *
            (Uu.conjTranspose * Uu) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hHuPos.1.eigenvalues) := by rw [hUu.1]; simp
  let Kd : Matrix (Fin 3) (Fin 3) ℂ := Uu.conjTranspose * (Md * Md.conjTranspose) * Uu
  have hKdPos : IsPosDef3 Kd := posDef3_conj_unitary hHdPos hUu
  let W : Matrix (Fin 3) (Fin 3) ℂ := blockZero01Unitary (Kd 1 0) (Kd 2 0)
  have hW : IsUnitary3 W := blockZero01Unitary_unitary (Kd 1 0) (Kd 2 0)
  let UL : Matrix (Fin 3) (Fin 3) ℂ := Uu * W
  have hUL : IsUnitary3 UL :=
    ⟨by calc (Uu * W).conjTranspose * (Uu * W) = W.conjTranspose * (Uu.conjTranspose * Uu) * W := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hUu.1, Matrix.mul_one, hW.1],
     by calc (Uu * W) * (Uu * W).conjTranspose = Uu * (W * W.conjTranspose) * Uu.conjTranspose := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hW.2, Matrix.mul_one, hUu.2]⟩
  have hHu'01 : (UL.conjTranspose * (Mu * Mu.conjTranspose) * UL) 0 1 = 0 := by
    have hrew : UL.conjTranspose * (Mu * Mu.conjTranspose) * UL =
        W.conjTranspose * Matrix.diagonal (RCLike.ofReal ∘ hHuPos.1.eigenvalues) * W := by
      calc UL.conjTranspose * (Mu * Mu.conjTranspose) * UL
          = W.conjTranspose * (Uu.conjTranspose * (Mu * Mu.conjTranspose) * Uu) * W := by
              simp [UL, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W.conjTranspose * Matrix.diagonal (RCLike.ofReal ∘ hHuPos.1.eigenvalues) * W := by rw [hDiagU]
    rw [hrew]; simp only [W, blockZero01Unitary]
    split_ifs <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hHd'01 : (UL.conjTranspose * (Md * Md.conjTranspose) * UL) 0 1 = 0 := by
    have hrew : UL.conjTranspose * (Md * Md.conjTranspose) * UL = W.conjTranspose * Kd * W := by
      simp [UL, Kd, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hrew]
    have hKd01 : Kd 0 1 = star (Kd 1 0) := herm_offdiag hKdPos.1 1 0
    have hKd02 : Kd 0 2 = star (Kd 2 0) := herm_offdiag hKdPos.1 2 0
    simp only [W, blockZero01Unitary]
    split_ifs with hr
    · have hsq0 : Complex.normSq (Kd 1 0) + Complex.normSq (Kd 2 0) = 0 := by
        have h0 := Real.sqrt_eq_zero'.mp hr
        linarith [Complex.normSq_nonneg (Kd 1 0), Complex.normSq_nonneg (Kd 2 0)]
      have h10 : Kd 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (Kd 1 0), Complex.normSq_nonneg (Kd 2 0)])
      simp [hKd01, h10]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        star_one, star_zero, mul_zero, zero_mul, add_zero, zero_add, one_mul, hKd01, hKd02]; ring
  obtain ⟨Mu', hNNIu, hMu'Eq⟩ := nni_factor_of_posDef_zero01 (posDef3_conj_unitary hHuPos hUL) hHu'01
  obtain ⟨Md', hNNId, hMd'Eq⟩ := nni_factor_of_posDef_zero01 (posDef3_conj_unitary hHdPos hUL) hHd'01
  have hDetUL : UL.det ≠ 0 := fun h0 => by
    have h1 := congrArg Matrix.det hUL.1; rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1; exact zero_ne_one h1
  have hGramU : Mu' * Mu'.conjTranspose = (UL.conjTranspose * Mu) * (UL.conjTranspose * Mu).conjTranspose := by
    rw [hMu'Eq]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hGramD : Md' * Md'.conjTranspose = (UL.conjTranspose * Md) * (UL.conjTranspose * Md).conjTranspose := by
    rw [hMd'Eq]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hDetULMu : (UL.conjTranspose * Mu).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]; exact mul_ne_zero (star_ne_zero.mpr hDetUL) hMu
  have hDetULMd : (UL.conjTranspose * Md).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]; exact mul_ne_zero (star_ne_zero.mpr hDetUL) hMd
  obtain ⟨Vu, hVu, hAVu⟩ := right_unitary_of_gram_eq hDetULMu hGramU
  obtain ⟨Vd, hVd, hAVd⟩ := right_unitary_of_gram_eq hDetULMd hGramD
  exact ⟨UL, Vu, Vd, hUL, hVu, hVd, by rwa [hAVu], by rwa [hAVd]⟩

/-! ## 3. Output-Side Parameter Dimension of NNI on `Obs 10` (`params = 10`, `predictions = 0`) -/

/-- Named coordinates for the 10 physical quark-flavor observables `Obs 10`:
6 quark masses `(m_u, m_c, m_t, m_d, m_s, m_b)` plus 4 CKM observables `(|V_us|², |V_cb|², |V_ub|², J_CP)`. -/
def quarkObs10Names : Fin 10 → String :=
  !["m_u_GeV", "m_c_GeV", "m_t_GeV", "m_d_GeV", "m_s_GeV", "m_b_GeV",
    "V_us_sq", "V_cb_sq", "V_ub_sq", "J_CP"]

/-- Physical open domain for unconstrained SM quark masses + CKM inputs `(m_u..m_b, s₁₂, s₂₃, s₁₃, s_δ)`. -/
def D_Quark10 : Set (Fin 10 → ℝ) :=
  {x | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ 0 < x 3 ∧ x 3 < x 4 ∧ x 4 < x 5 ∧
    0 < x 6 ∧ x 6 < 1 ∧ 0 < x 7 ∧ x 7 < 1 ∧ 0 < x 8 ∧ x 8 < 1 ∧ 0 < x 9 ∧ x 9 < 1}

/-- Unconstrained SM quark-sector observable map into `Obs 10` (reusing `smQuarkSectorObsMap`). -/
abbrev smQuark10Map : (Fin 10 → ℝ) → Obs 10 := smQuarkSectorObsMap

/-- Set of observable outcomes `y ∈ Obs 10` realizable by an actual pair `(Mu, Md)` of `3 × 3`
complex NNI quark mass matrices (`8` texture zeros total). -/
def NNIRealizableObs10 : Set (Obs 10) :=
  {y | ∃ Mu Md Uu Ud : Matrix (Fin 3) (Fin 3) ℂ,
    IsNNIMatrix Mu ∧ IsNNIMatrix Md ∧ IsUnitary3 Uu ∧ IsUnitary3 Ud ∧
    Uu.conjTranspose * (Mu * Mu.conjTranspose) * Uu =
      Matrix.diagonal ![((y 0 ^ 2 : ℝ) : ℂ), ((y 1 ^ 2 : ℝ) : ℂ), ((y 2 ^ 2 : ℝ) : ℂ)] ∧
    Ud.conjTranspose * (Md * Md.conjTranspose) * Ud =
      Matrix.diagonal ![((y 3 ^ 2 : ℝ) : ℂ), ((y 4 ^ 2 : ℝ) : ℂ), ((y 5 ^ 2 : ℝ) : ℂ)] ∧
    let V := Uu.conjTranspose * Ud
    Complex.normSq (V 0 1) = y 6 ∧ Complex.normSq (V 1 2) = y 7 ∧
    Complex.normSq (V 0 2) = y 8 ∧
    (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im = y 9}

/-- Every unconstrained SM quark mass-and-CKM outcome on `D_Quark10` is realized by an actual
8-zero NNI quark mass-matrix pair `(Mu', Md')`. -/
theorem smQuark10Map_subset_NNIRealizableObs10 :
    smQuark10Map '' D_Quark10 ⊆ NNIRealizableObs10 := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨h0, h01, h12, h3, h34, h45, h6a, h6b, h7a, h7b, h8a, h8b, h9a, h9b⟩
  set s12 := x 6; set c12 := Real.sqrt (1 - s12 ^ 2)
  set s23 := x 7; set c23 := Real.sqrt (1 - s23 ^ 2)
  set s13 := x 8; set c13 := Real.sqrt (1 - s13 ^ 2)
  set sd := x 9; set cd := Real.sqrt (1 - sd ^ 2)
  have hpy12 : c12 ^ 2 + s12 ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hpy23 : c23 ^ 2 + s23 ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hpy13 : c13 ^ 2 + s13 ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hpyd : cd ^ 2 + sd ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  let V : Matrix (Fin 3) (Fin 3) ℂ := stdPMNS c12 s12 c23 s23 c13 s13 cd sd
  have hV_unit := stdPMNS_unitary_det c12 s12 c23 s23 c13 s13 cd sd hpy12 hpy23 hpy13 hpyd
  have hV : IsUnitary3 V := ⟨hV_unit.1, hV_unit.2.1⟩
  let Du_s : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ)]
  let Dd_s : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(x 3 : ℂ), (x 4 : ℂ), (x 5 : ℂ)]
  let Mu0 : Matrix (Fin 3) (Fin 3) ℂ := Du_s; let Md0 : Matrix (Fin 3) (Fin 3) ℂ := V * Dd_s
  have hMu0_det : Mu0.det ≠ 0 := by
    simp only [Mu0, Du_s, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne')
      (Complex.ofReal_ne_zero.mpr (lt_trans h0 h01).ne'))
      (Complex.ofReal_ne_zero.mpr (lt_trans (lt_trans h0 h01) h12).ne')
  have hMd0_det : Md0.det ≠ 0 := by
    rw [Matrix.det_mul, hV_unit.2.2, one_mul]
    simp only [Dd_s, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h3.ne')
      (Complex.ofReal_ne_zero.mpr (lt_trans h3 h34).ne'))
      (Complex.ofReal_ne_zero.mpr (lt_trans (lt_trans h3 h34) h45).ne')
  obtain ⟨UL, Vu, Vd, hUL, hVu, hVd, hNNIu, hNNId⟩ :=
    branco_lavoura_mota_nni_theorem Mu0 Md0 hMu0_det hMd0_det
  have hDiagU0 : (1 : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose * (Mu0 * Mu0.conjTranspose) * 1 =
      Matrix.diagonal ![((x 0 ^ 2 : ℝ) : ℂ), ((x 1 ^ 2 : ℝ) : ℂ), ((x 2 ^ 2 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Mu0, Du_s, Matrix.mul_apply, Fin.sum_univ_three, sq]
  have hDiagD0 : V.conjTranspose * (Md0 * Md0.conjTranspose) * V =
      Matrix.diagonal ![((x 3 ^ 2 : ℝ) : ℂ), ((x 4 ^ 2 : ℝ) : ℂ), ((x 5 ^ 2 : ℝ) : ℂ)] := by
    have hstep : V.conjTranspose * (Md0 * Md0.conjTranspose) * V = Dd_s * Dd_s.conjTranspose := by
      calc V.conjTranspose * ((V * Dd_s) * (V * Dd_s).conjTranspose) * V
          = (V.conjTranspose * V) * (Dd_s * Dd_s.conjTranspose) * (V.conjTranspose * V) := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Dd_s * Dd_s.conjTranspose := by rw [hV.1]; simp
    rw [hstep]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Dd_s, Matrix.mul_apply, Fin.sum_univ_three, sq]
  have hWB := weakBasis_preserves_masses_and_ckm Mu0 Md0 UL Vu Vd 1 V
    (Matrix.diagonal ![((x 0 ^ 2 : ℝ) : ℂ), ((x 1 ^ 2 : ℝ) : ℂ), ((x 2 ^ 2 : ℝ) : ℂ)])
    (Matrix.diagonal ![((x 3 ^ 2 : ℝ) : ℂ), ((x 4 ^ 2 : ℝ) : ℂ), ((x 5 ^ 2 : ℝ) : ℂ)])
    hUL hVu hVd ⟨by simp, by simp⟩ hV hDiagU0 hDiagD0
  refine ⟨UL.conjTranspose * Mu0 * Vu, UL.conjTranspose * Md0 * Vd,
    UL.conjTranspose * 1, UL.conjTranspose * V, hNNIu, hNNId, hWB.1, hWB.2.1,
    hWB.2.2.2.2.1, hWB.2.2.2.2.2.1, ?_⟩
  dsimp only; rw [hWB.2.2.2.2.2.2, Matrix.conjTranspose_one, Matrix.one_mul]
  have hVexp := stdPMNS_explicit c12 s12 c23 s23 c13 s13 cd sd
  have hc13sq : c13 ^ 2 = 1 - s13 ^ 2 := by linarith [hpy13]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Complex.normSq (V 0 1) = s12 ^ 2 * (1 - s13 ^ 2)
    simp only [V, hVexp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    linear_combination s12 ^ 2 * hc13sq
  · change Complex.normSq (V 1 2) = s23 ^ 2 * (1 - s13 ^ 2)
    simp only [V, hVexp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    linear_combination s23 ^ 2 * hc13sq
  · change Complex.normSq (V 0 2) = s13 ^ 2
    simp only [V, hVexp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val,
      Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.sub_im]
    linear_combination s13 ^ 2 * hpyd
  · change (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im =
      s12 * c12 * s23 * c23 * s13 * (1 - s13 ^ 2) * sd
    simp only [V, hVexp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    linear_combination (c12 * s12 * c23 * s23 * s13 * sd) * hc13sq

/-- **Output-Side NNI & Unconstrained SM Quark Theorem on `Obs 10`:**
Both unconstrained `SM₃` (`smQuark10Map '' D_Quark10`) and the 8-zero NNI matrix-realizable locus
`NNIRealizableObs10` have `paramDim = 10`, **`0` predictions**, and nonzero Lebesgue volume. -/
theorem nni_quark_obs10_zero_predictions :
    (paramsOn smQuark10Map D_Quark10 = 10 ∧ predictionsOn smQuark10Map D_Quark10 = 0 ∧
      volume (smQuark10Map '' D_Quark10) ≠ 0) ∧
    (paramDim NNIRealizableObs10 = 10 ∧ 10 - paramDim NNIRealizableObs10 = 0 ∧
      volume NNIRealizableObs10 ≠ 0) := by
  have hx₀ : smQuarkWitness ∈ D_Quark10 := by
    simp [D_Quark10, smQuarkWitness, ckmWitness]; norm_num
  have hOpenD : IsOpen D_Quark10 := by
    have hc : ∀ i : Fin 10, Continuous (fun x : Fin 10 → ℝ => x i) := continuous_apply
    have hA : ∀ {P Q : (Fin 10 → ℝ) → Prop}, IsOpen {x | P x} → IsOpen {x | Q x} →
        IsOpen {x | P x ∧ Q x} := fun hP hQ => hP.inter hQ
    exact hA (isOpen_lt continuous_const (hc 0)) <| hA (isOpen_lt (hc 0) (hc 1)) <|
      hA (isOpen_lt (hc 1) (hc 2)) <| hA (isOpen_lt continuous_const (hc 3)) <|
      hA (isOpen_lt (hc 3) (hc 4)) <| hA (isOpen_lt (hc 4) (hc 5)) <|
      hA (isOpen_lt continuous_const (hc 6)) <| hA (isOpen_lt (hc 6) continuous_const) <|
      hA (isOpen_lt continuous_const (hc 7)) <| hA (isOpen_lt (hc 7) continuous_const) <|
      hA (isOpen_lt continuous_const (hc 8)) <| hA (isOpen_lt (hc 8) continuous_const) <|
      hA (isOpen_lt continuous_const (hc 9)) (isOpen_lt (hc 9) continuous_const)
  have hCD : ContDiffAt ℝ 1 smQuark10Map smQuarkWitness := by
    have hp : ∀ k : Fin 10, ContDiffAt ℝ 1 (fun x : Fin 10 → ℝ => x k) smQuarkWitness := fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) k).contDiff.contDiffAt
    have h1m6 : (1 : ℝ) - smQuarkWitness 6 ^ 2 ≠ 0 := by simp [smQuarkWitness, ckmWitness]; norm_num
    have h1m7 : (1 : ℝ) - smQuarkWitness 7 ^ 2 ≠ 0 := by simp [smQuarkWitness, ckmWitness]; norm_num
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hp 0
    · exact hp 1
    · exact hp 2
    · exact hp 3
    · exact hp 4
    · exact hp 5
    · exact ((hp 6).pow 2).mul (contDiffAt_const.sub ((hp 8).pow 2))
    · exact ((hp 7).pow 2).mul (contDiffAt_const.sub ((hp 8).pow 2))
    · exact (hp 8).pow 2
    · exact (((((((hp 6).mul ((Real.contDiffAt_sqrt h1m6).comp smQuarkWitness
        (contDiffAt_const.sub ((hp 6).pow 2)))).mul (hp 7)).mul
        ((Real.contDiffAt_sqrt h1m7).comp smQuarkWitness
          (contDiffAt_const.sub ((hp 7).pow 2)))).mul (hp 8)).mul
        (contDiffAt_const.sub ((hp 8).pow 2))).mul (hp 9))
  have hSM := smQuarkSector_jacobian_rank_eq_ten
  have hStrict : HasStrictFDerivAt smQuark10Map (ratJacobianCLM smQuarkJacobian) smQuarkWitness := by
    have hS := hCD.hasStrictFDerivAt one_ne_zero; rwa [hS.hasFDerivAt.unique hSM.1] at hS
  have hSurj : LinearMap.range (ratJacobianCLM smQuarkJacobian : (Fin 10 → ℝ) →ₗ[ℝ] Obs 10) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro w
    let Jreal : Matrix (Fin 10) (Fin 10) ℝ := smQuarkJacobian.map (Rat.cast : ℚ → ℝ)
    have hdetR : Jreal.det ≠ 0 := by
      have : Jreal.det = (smQuarkJacobian.det : ℝ) := by
        simpa [Jreal] using (RingHom.map_det (Rat.castHom ℝ) smQuarkJacobian).symm
      rw [this]; exact Rat.cast_ne_zero.mpr hSM.2.2.1
    refine ⟨Jreal⁻¹ *ᵥ w, ?_⟩; change Jreal *ᵥ (Jreal⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Jreal (isUnit_iff_ne_zero.mpr hdetR), Matrix.one_mulVec]
  have hNhds : smQuark10Map '' D_Quark10 ∈ 𝓝 (smQuark10Map smQuarkWitness) :=
    (hStrict.map_nhds_eq_of_surj hSurj) ▸ image_mem_map (hOpenD.mem_nhds hx₀)
  have hNNINhds : NNIRealizableObs10 ∈ 𝓝 (smQuark10Map smQuarkWitness) :=
    Filter.mem_of_superset hNhds smQuark10Map_subset_NNIRealizableObs10
  have hParSM : paramsOn smQuark10Map D_Quark10 = 10 := paramDim_eq_of_mem_nhds hNhds
  have hParNNI : paramDim NNIRealizableObs10 = 10 := paramDim_eq_of_mem_nhds hNNINhds
  exact ⟨⟨hParSM, by unfold predictionsOn; omega, (Measure.measure_pos_of_mem_nhds volume hNhds).ne'⟩,
    ⟨hParNNI, by omega, (Measure.measure_pos_of_mem_nhds volume hNNINhds).ne'⟩⟩

end
end EverythingIsALie.Occam.FlavorNeutrinoOccam
