/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.VanDerBlijTheorem
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# 4D Spinᶜ Dirac Index Integrality and Concrete 4-Manifold Intersection Forms

This module derives exact integrality of the 4D `Spinᶜ` Dirac index `(cᵀ Q c - σ(Q)) / 8` from
Van der Blij's theorem (`VanDerBlijTheorem.lean`), verifies concrete 4-manifold intersection forms
(`ℂℙ²`, `S² × S²`, `E₈ = CartanMatrix.E₈`, and `K3 = (-E₈)⊕² ⊕ H⊕³`), and packages all results in
`van_der_blij_spinc_index_master`.
-/

namespace EverythingIsALie.Topology.VanDerBlij

open Matrix
open scoped Matrix BigOperators

noncomputable section

/-- The 4D `Spinᶜ` Dirac index `(cᵀ Q c - σ(Q)) / 8` for a lattice `Q` and characteristic vector `c`. -/
def spinCIndex {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) : ℤ :=
  (c ⬝ᵥ (Q *ᵥ c) - latticeSignature Q) / 8

/-- **Exact Integrality of the 4D `Spinᶜ` Dirac Index:** `8 * spinCIndex Q c = cᵀ Q c - σ(Q)`. -/
theorem eight_mul_spinCIndex {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) {c : Fin n → ℤ} (hChar : IsCharacteristic Q c) :
    8 * spinCIndex Q c = c ⬝ᵥ (Q *ᵥ c) - latticeSignature Q :=
  Int.mul_ediv_cancel' (van_der_blij hSymm hUnim hChar)

/-- Intersection form `⟨1⟩` of `ℂℙ²`. -/
def cp2Form : Matrix (Fin 1) (Fin 1) ℤ := ![![1]]

/-- Hyperbolic intersection form `H = ![![0, 1], ![1, 0]]` of `S² × S²`. -/
def s2xs2Form : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]

/-- Positive-definite even unimodular `E₈` intersection form (`CartanMatrix.E₈`). -/
def e8Form : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E₈

/-- `K3` intersection form `(-E₈) ⊕ (-E₈) ⊕ H ⊕ H ⊕ H` of rank `22`. -/
def k3Form : Matrix (Fin 22) (Fin 22) ℤ :=
  latticeBlockSum (latticeBlockSum (-e8Form) (-e8Form))
    (latticeBlockSum (latticeBlockSum s2xs2Form s2xs2Form) s2xs2Form)

theorem cp2Form_isSymm : cp2Form.IsSymm := by decide
theorem cp2Form_det : cp2Form.det = 1 := by decide
theorem cp2Form_isUnit_det : IsUnit cp2Form.det := by rw [cp2Form_det]; exact isUnit_one

theorem cp2Form_posDef : (latticeReal cp2Form).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_latticeReal cp2Form_isSymm, fun x hx => ?_⟩
  have h0 : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i; exact h)
  have hval : x ⬝ᵥ (latticeReal cp2Form *ᵥ x) = x 0 * x 0 := by
    have h1 : latticeReal cp2Form 0 0 = 1 := by
      show ((cp2Form 0 0 : ℤ) : ℝ) = 1; norm_num [cp2Form]
    simp [dotProduct, Matrix.mulVec, h1]
  rw [star_trivial, hval]
  exact mul_self_pos.mpr h0

theorem cp2Form_signature : latticeSignature cp2Form = 1 := by
  simpa using latticeSignature_posDef cp2Form_posDef

theorem cp2Form_char : IsCharacteristic cp2Form ![1] := fun x => by
  simp only [dotProduct, Matrix.mulVec, cp2Form, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
  have : (2 : ℤ) ∣ (x 0 * x 0 - x 0) := by
    rcases Int.even_or_odd (x 0) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (x 0 - 1), by rw [hk]; ring⟩
    · exact ⟨x 0 * k, by rw [hk]; ring⟩
  omega

theorem cp2Form_odd : ¬ (∀ x : Fin 1 → ℤ, (2 : ℤ) ∣ x ⬝ᵥ (cp2Form *ᵥ x)) := by
  intro h; have h1 := h ![1]; simp [dotProduct, Matrix.mulVec, cp2Form] at h1

theorem cp2Form_spinCIndex : spinCIndex cp2Form ![1] = 0 := by
  rw [spinCIndex, cp2Form_signature]; simp [dotProduct, Matrix.mulVec, cp2Form]

theorem s2xs2Form_isSymm : s2xs2Form.IsSymm := by decide
theorem s2xs2Form_det : s2xs2Form.det = -1 := by decide
theorem s2xs2Form_isUnit_det : IsUnit s2xs2Form.det := by rw [s2xs2Form_det]; exact isUnit_one.neg

theorem s2xs2Form_even (x : Fin 2 → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ (s2xs2Form *ᵥ x) :=
  ⟨x 0 * x 1, by simp [dotProduct, Matrix.mulVec, s2xs2Form, Fin.sum_univ_two]; ring⟩

theorem s2xs2Form_signature : latticeSignature s2xs2Form = 0 := by
  classical
  rw [latticeSignature_eq_charpoly_roots s2xs2Form_isSymm]
  have hm00 : latticeReal s2xs2Form 0 0 = 0 := by show ((s2xs2Form 0 0 : ℤ) : ℝ) = 0; norm_num [s2xs2Form]
  have hm01 : latticeReal s2xs2Form 0 1 = 1 := by show ((s2xs2Form 0 1 : ℤ) : ℝ) = 1; norm_num [s2xs2Form]
  have hm10 : latticeReal s2xs2Form 1 0 = 1 := by show ((s2xs2Form 1 0 : ℤ) : ℝ) = 1; norm_num [s2xs2Form]
  have hm11 : latticeReal s2xs2Form 1 1 = 0 := by show ((s2xs2Form 1 1 : ℤ) : ℝ) = 0; norm_num [s2xs2Form]
  have hcp : (latticeReal s2xs2Form).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hm00, hm01, hm10, hm11]
    simp; ring
  have hne : (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (-1))
  rw [hcp, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hf1 : (Multiset.filter (fun x : ℝ => 0 < x) ({1} + {-1})).card = 1 := by
    change (Multiset.filter (fun x : ℝ => 0 < x) (1 ::ₘ -1 ::ₘ 0)).card = 1
    simp
  have hf2 : (Multiset.filter (fun x : ℝ => x < 0) ({1} + {-1})).card = 1 := by
    change (Multiset.filter (fun x : ℝ => x < 0) (1 ::ₘ -1 ::ₘ 0)).card = 1
    rw [Multiset.filter_cons, if_neg (by norm_num), Multiset.filter_cons, if_pos (by norm_num),
      Multiset.filter_zero]
    simp
  rw [hf1, hf2]; norm_num

/-- Explicit integer inverse of `CartanMatrix.E₈` witnessing unimodularity. -/
private def e8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![4, 5, 7, 10, 8, 6, 4, 2], ![5, 8, 10, 15, 12, 9, 6, 3], ![7, 10, 14, 20, 16, 12, 8, 4],
    ![10, 15, 20, 30, 24, 18, 12, 6], ![8, 12, 16, 24, 20, 15, 10, 5], ![6, 9, 12, 18, 15, 12, 8, 4],
    ![4, 6, 8, 12, 10, 8, 6, 3], ![2, 3, 4, 6, 5, 4, 3, 2]]

theorem e8Form_isSymm : e8Form.IsSymm := by decide
theorem e8Form_mul_e8Inv : e8Form * e8Inv = (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide

theorem e8Form_isUnit_det : IsUnit e8Form.det := by
  have hmul : e8Form.det * e8Inv.det = 1 := by
    rw [← Matrix.det_mul, e8Form_mul_e8Inv, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨e8Inv.det, hmul⟩

theorem e8Form_even (x : Fin 8 → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ (e8Form *ᵥ x) := by
  refine ⟨x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7, ?_⟩
  simp [e8Form, CartanMatrix.E₈, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

theorem e8Form_posDef : (latticeReal e8Form).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_latticeReal e8Form_isSymm, fun x hx => ?_⟩
  simp only [star_trivial]
  have hcholesky : x ⬝ᵥ (latticeReal e8Form *ᵥ x) =
      2 * (x 0 - x 2 / 2) ^ 2 + 2 * (x 1 - x 3 / 2) ^ 2 +
      (3 / 2 : ℝ) * (x 2 - 2 * x 3 / 3) ^ 2 + (5 / 6 : ℝ) * (x 3 - 6 * x 4 / 5) ^ 2 +
      (4 / 5 : ℝ) * (x 4 - 5 * x 5 / 4) ^ 2 + (3 / 4 : ℝ) * (x 5 - 4 * x 6 / 3) ^ 2 +
      (2 / 3 : ℝ) * (x 6 - 3 * x 7 / 2) ^ 2 + (1 / 2 : ℝ) * (x 7) ^ 2 := by
    simp [latticeReal, e8Form, CartanMatrix.E₈, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  rw [hcholesky]
  by_contra hle
  push Not at hle
  have s0 := sq_nonneg (x 0 - x 2 / 2)
  have s1 := sq_nonneg (x 1 - x 3 / 2)
  have s2 := sq_nonneg (x 2 - 2 * x 3 / 3)
  have s3 := sq_nonneg (x 3 - 6 * x 4 / 5)
  have s4 := sq_nonneg (x 4 - 5 * x 5 / 4)
  have s5 := sq_nonneg (x 5 - 4 * x 6 / 3)
  have s6 := sq_nonneg (x 6 - 3 * x 7 / 2)
  have s7 := sq_nonneg (x 7)
  have z7 : (x 7) ^ 2 = 0 := by linarith
  have h7 : x 7 = 0 := sq_eq_zero_iff.mp z7
  have z6 : (x 6 - 3 * x 7 / 2) ^ 2 = 0 := by linarith
  have h6 : x 6 = 0 := by linarith [sq_eq_zero_iff.mp z6]
  have z5 : (x 5 - 4 * x 6 / 3) ^ 2 = 0 := by linarith
  have h5 : x 5 = 0 := by linarith [sq_eq_zero_iff.mp z5]
  have z4 : (x 4 - 5 * x 5 / 4) ^ 2 = 0 := by linarith
  have h4 : x 4 = 0 := by linarith [sq_eq_zero_iff.mp z4]
  have z3 : (x 3 - 6 * x 4 / 5) ^ 2 = 0 := by linarith
  have h3 : x 3 = 0 := by linarith [sq_eq_zero_iff.mp z3]
  have z2 : (x 2 - 2 * x 3 / 3) ^ 2 = 0 := by linarith
  have h2 : x 2 = 0 := by linarith [sq_eq_zero_iff.mp z2]
  have z1 : (x 1 - x 3 / 2) ^ 2 = 0 := by linarith
  have h1 : x 1 = 0 := by linarith [sq_eq_zero_iff.mp z1]
  have z0 : (x 0 - x 2 / 2) ^ 2 = 0 := by linarith
  have h0 : x 0 = 0 := by linarith [sq_eq_zero_iff.mp z0]
  apply hx; ext i; fin_cases i <;> assumption

theorem e8Form_det : e8Form.det = 1 := by
  have hpos_det : 0 < (latticeReal e8Form).det := e8Form_posDef.det_pos
  have hmap : (latticeReal e8Form).det = (e8Form.det : ℝ) := by
    simpa [latticeReal] using (Int.castRingHom ℝ).map_det e8Form |>.symm
  rw [hmap] at hpos_det
  rcases Int.isUnit_iff.mp e8Form_isUnit_det with h | h
  · exact h
  · rw [h] at hpos_det; norm_num at hpos_det

theorem e8Form_signature : latticeSignature e8Form = 8 := by
  simpa using latticeSignature_posDef e8Form_posDef

theorem e8Form_not_rokhlin : ¬ ((16 : ℤ) ∣ latticeSignature e8Form) := by
  rw [e8Form_signature]; norm_num

theorem k3Form_isSymm : k3Form.IsSymm := by
  have hneg : (-e8Form).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_neg, e8Form_isSymm.eq]
  exact latticeBlockSum_isSymm (latticeBlockSum_isSymm hneg hneg)
    (latticeBlockSum_isSymm (latticeBlockSum_isSymm s2xs2Form_isSymm s2xs2Form_isSymm) s2xs2Form_isSymm)

theorem k3Form_det : k3Form.det = -1 := by
  unfold k3Form
  rw [latticeBlockSum_det, latticeBlockSum_det, latticeBlockSum_det, latticeBlockSum_det,
    Matrix.det_neg, Fintype.card_fin, e8Form_det, s2xs2Form_det]
  norm_num

theorem k3Form_isUnit_det : IsUnit k3Form.det := by rw [k3Form_det]; exact isUnit_one.neg

theorem k3Form_even (z : Fin 22 → ℤ) : (2 : ℤ) ∣ z ⬝ᵥ (k3Form *ᵥ z) := by
  have hneg_even : ∀ x : Fin 8 → ℤ, (2 : ℤ) ∣ x ⬝ᵥ ((-e8Form) *ᵥ x) := fun x => by
    simpa [Matrix.neg_mulVec, dotProduct_neg, dvd_neg] using e8Form_even x
  exact latticeBlockSum_even (latticeBlockSum_even hneg_even hneg_even)
    (latticeBlockSum_even (latticeBlockSum_even s2xs2Form_even s2xs2Form_even) s2xs2Form_even) z

theorem k3Form_signature : latticeSignature k3Form = -16 := by
  have hneg : (-e8Form).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_neg, e8Form_isSymm.eq]
  simp only [k3Form,
    latticeSignature_blockSum (latticeBlockSum_isSymm hneg hneg)
      (latticeBlockSum_isSymm (latticeBlockSum_isSymm s2xs2Form_isSymm s2xs2Form_isSymm) s2xs2Form_isSymm),
    latticeSignature_blockSum hneg hneg,
    latticeSignature_blockSum (latticeBlockSum_isSymm s2xs2Form_isSymm s2xs2Form_isSymm) s2xs2Form_isSymm,
    latticeSignature_blockSum s2xs2Form_isSymm s2xs2Form_isSymm,
    latticeSignature_neg e8Form_isSymm, e8Form_signature, s2xs2Form_signature]
  norm_num

theorem k3Form_rokhlin : (16 : ℤ) ∣ latticeSignature k3Form := by
  rw [k3Form_signature]; exact ⟨-1, by norm_num⟩

theorem k3Form_aHat : -latticeSignature k3Form / 8 = 2 ∧ spinCIndex k3Form 0 = 2 := by
  simp [spinCIndex, k3Form_signature, Matrix.mulVec_zero, dotProduct_zero]

/-- **Master Summary Theorem:** Combines Van der Blij's theorem, even-unimodular mod-8 signature
divisibility, exact 4D `Spinᶜ` Dirac index integrality, and concrete 4-manifold benchmarks
(`ℂℙ²`, `S² × S²`, `E₈`, `K3`). -/
theorem van_der_blij_spinc_index_master :
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}, Q.IsSymm → IsUnit Q.det →
      ∃ w : Fin n → ℤ, IsCharacteristic Q w) ∧
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℤ},
      Q.IsSymm → IsUnit Q.det → IsCharacteristic Q w →
      (8 : ℤ) ∣ (w ⬝ᵥ (Q *ᵥ w) - latticeSignature Q) ∧
      8 * spinCIndex Q w = w ⬝ᵥ (Q *ᵥ w) - latticeSignature Q) ∧
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}, Q.IsSymm → IsUnit Q.det →
      (∀ x, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x)) → (8 : ℤ) ∣ latticeSignature Q) ∧
    (latticeSignature cp2Form = 1 ∧ latticeSignature s2xs2Form = 0 ∧
      latticeSignature e8Form = 8 ∧ ¬ ((16 : ℤ) ∣ latticeSignature e8Form) ∧
      latticeSignature k3Form = -16 ∧ (16 : ℤ) ∣ latticeSignature k3Form ∧
      spinCIndex k3Form 0 = 2) :=
  ⟨fun hS hU => exists_characteristic hS hU,
   fun hS hU hC => ⟨van_der_blij hS hU hC, eight_mul_spinCIndex hS hU hC⟩,
   fun hS hU hE => even_unimodular_signature_dvd_eight hS hU hE,
   ⟨cp2Form_signature, s2xs2Form_signature, e8Form_signature, e8Form_not_rokhlin,
    k3Form_signature, k3Form_rokhlin, k3Form_aHat.2⟩⟩

end

end EverythingIsALie.Topology.VanDerBlij
