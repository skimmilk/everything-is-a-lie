/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.SO10SpinorClifford
import EverythingIsALie.Lie.Representations.E6TrinificationRepBridge
import EverythingIsALie.Foundations.Translators.GeneralYukawaFlavorCompiler

/-!
# Explicit GUT & Adjoint Trilinear Yukawa Invariants

Real-module Lie-algebra-invariant trilinear Yukawa tensors beyond Pieri/bilinear screening:
`SU(3)` `8 ⊗ 8 ⊗ 8 ⊃ 1` (`su3AdjF`, `su3AdjD`), `SO(10)` `16_+ ⊗ 16_+ → 10_H, 120_H, 126̄_H`
(`so10Yukawa10`, `so10Yukawa120`, `so10Yukawa126` with full `so(5, 5)` invariance), `E₆`
`27 ⊗ 27 ⊗ 27 ⊃ 1` (`e6Trilinear`), and the formally sound 5-channel GUT extension
`factorHasTrilinearSingletGUT` (`factorHasTrilinearSingletGUT_extension_sound`).
-/

namespace EverythingIsALie.Foundations.GUTTrilinearYukawaInvariants
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.E6TrinificationRepBridge
open EverythingIsALie.Gauge.CertifiedReductive

/-! ### 1. `SU(3)` Adjoint Trilinear `8 ⊗ 8 ⊗ 8 ⊃ 1` (`f` and `d` Invariants) -/

def su3AdjF (X Y Z : SL3) : ℂ := Matrix.trace ((X.1 * Y.1 - Y.1 * X.1) * Z.1)
def su3AdjD (X Y Z : SL3) : ℂ := Matrix.trace ((X.1 * Y.1 + Y.1 * X.1) * Z.1)
private lemma su3AdjF_eq (X Y Z : SL3) : su3AdjF X Y Z = Matrix.trace (X.1 * Y.1 * Z.1) - Matrix.trace (Y.1 * X.1 * Z.1) := by simp [su3AdjF, Matrix.sub_mul, Matrix.trace_sub]
private lemma su3AdjD_eq (X Y Z : SL3) : su3AdjD X Y Z = Matrix.trace (X.1 * Y.1 * Z.1) + Matrix.trace (Y.1 * X.1 * Z.1) := by simp [su3AdjD, Matrix.add_mul, Matrix.trace_add]
private lemma trace_comm_deriv3 (W A B C : Mat3) :
    Matrix.trace ((W * A - A * W) * B * C) + Matrix.trace (A * (W * B - B * W) * C) + Matrix.trace (A * B * (W * C - C * W)) = 0 := by
  rw [← Matrix.trace_add, ← Matrix.trace_add, show (W * A - A * W) * B * C + A * (W * B - B * W) * C + A * B * (W * C - C * W) = W * (A * B * C) - (A * B * C) * W by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel, Matrix.trace_sub, Matrix.trace_mul_comm W _, sub_self]
theorem su3AdjF_invariant (W X Y Z : SL3) : su3AdjF ⁅W, X⁆ Y Z + su3AdjF X ⁅W, Y⁆ Z + su3AdjF X Y ⁅W, Z⁆ = 0 := by
  have h1 := trace_comm_deriv3 W.1 X.1 Y.1 Z.1; have h2 := trace_comm_deriv3 W.1 Y.1 X.1 Z.1; simp only [su3AdjF_eq, SpecialLinear.sl_bracket]; linear_combination h1 - h2
theorem su3AdjD_invariant (W X Y Z : SL3) : su3AdjD ⁅W, X⁆ Y Z + su3AdjD X ⁅W, Y⁆ Z + su3AdjD X Y ⁅W, Z⁆ = 0 := by
  have h1 := trace_comm_deriv3 W.1 X.1 Y.1 Z.1; have h2 := trace_comm_deriv3 W.1 Y.1 X.1 Z.1; simp only [su3AdjD_eq, SpecialLinear.sl_bracket]; linear_combination h1 + h2
theorem su3AdjF_antisymm (X Y Z : SL3) : su3AdjF Y X Z = -su3AdjF X Y Z := by simp only [su3AdjF_eq]; ring
theorem su3AdjD_symm (X Y Z : SL3) : su3AdjD Y X Z = su3AdjD X Y Z := by rw [su3AdjD, su3AdjD, add_comm]
private def sl3H12 : SL3 := ⟨Matrix.diagonal ![1, -1, 0], by change Matrix.trace (Matrix.diagonal ![1, -1, 0]) = 0; simp [Matrix.trace, Fin.sum_univ_three]⟩
private def sl3H8 : SL3 := ⟨Matrix.diagonal ![1, 1, -2], by change Matrix.trace (Matrix.diagonal ![1, 1, -2]) = 0; simp [Matrix.trace, Fin.sum_univ_three]; norm_num⟩
private def sl3E12 : SL3 := ⟨Matrix.single (0 : Fin 3) 1 (1 : ℂ), by change Matrix.trace (Matrix.single (0 : Fin 3) 1 (1 : ℂ)) = 0; simp [Matrix.trace, Matrix.single]⟩
private def sl3E21 : SL3 := ⟨Matrix.single (1 : Fin 3) 0 (1 : ℂ), by change Matrix.trace (Matrix.single (1 : Fin 3) 0 (1 : ℂ)) = 0; simp [Matrix.trace, Matrix.single]⟩
private lemma su3AdjF_witness_val : su3AdjF sl3H12 sl3E12 sl3E21 = 2 := by simp [su3AdjF, sl3H12, sl3E12, sl3E21, Matrix.trace, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]; norm_num
private lemma su3AdjD_witnessF_val : su3AdjD sl3H12 sl3E12 sl3E21 = 0 := by simp [su3AdjD, sl3H12, sl3E12, sl3E21, Matrix.trace, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
private lemma su3AdjF_witnessD_val : su3AdjF sl3H8 sl3H8 sl3H8 = 0 := by simp [su3AdjF]
private lemma su3AdjD_witness_val : su3AdjD sl3H8 sl3H8 sl3H8 = -12 := by simp [su3AdjD, sl3H8, Matrix.trace, Fin.sum_univ_three]; norm_num
theorem su3AdjF_ne_zero : ∃ X Y Z : SL3, su3AdjF X Y Z ≠ 0 := ⟨sl3H12, sl3E12, sl3E21, by rw [su3AdjF_witness_val]; norm_num⟩
theorem su3AdjD_ne_zero : ∃ X Y Z : SL3, su3AdjD X Y Z ≠ 0 := ⟨sl3H8, sl3H8, sl3H8, by rw [su3AdjD_witness_val]; norm_num⟩
theorem su3Adj_f_d_linearly_independent (a b : ℂ) (h : ∀ X Y Z : SL3, a * su3AdjF X Y Z + b * su3AdjD X Y Z = 0) : a = 0 ∧ b = 0 := by
  have h1 := h sl3H12 sl3E12 sl3E21; rw [su3AdjF_witness_val, su3AdjD_witnessF_val] at h1
  have h2 := h sl3H8 sl3H8 sl3H8; rw [su3AdjF_witnessD_val, su3AdjD_witness_val] at h2; exact ⟨by linear_combination h1 / 2, by linear_combination -h2 / 12⟩

/-! ### 2. `SO(10)` Spinor–Spinor–Higgs Yukawa Invariants (`16_+ ⊗ 16_+ → 10_H, 120_H, 126̄_H`) -/

def idx10 : Fin 10 ≃ Fin 5 ⊕ Fin 5 := (finCongr (by decide : 10 = 5 + 5)).trans finSumFinEquiv.symm
def cliffordGamma (μ : Fin 10) : Matrix Fock5 Fock5 ℚ := gammaMat (idx10 μ)
def eta10 (μ : Fin 10) : ℚ := eta55 (idx10 μ)
def eta10Bilin (μ ν : Fin 10) : ℚ := eta55Bilin (idx10 μ) (idx10 ν)
def so55SpinGen (μ ν : Fin 10) : Matrix Fock5 Fock5 ℚ := spinGen (idx10 μ) (idx10 ν)
def so55SpinGenWeyl16 (μ ν : Fin 10) : Matrix PosChiral5 PosChiral5 ℚ := spinGenWeyl16 (idx10 μ) (idx10 ν)
def so55VecGen (μ ν : Fin 10) : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of fun ρ σ => (if ρ = μ then (1 : ℚ) else 0) * eta10Bilin ν σ - (if ρ = ν then (1 : ℚ) else 0) * eta10Bilin μ σ

private lemma eta10Bilin_eq (μ ν : Fin 10) : eta10Bilin μ ν = if μ = ν then eta10 μ else 0 := by simp [eta10Bilin, eta55Bilin, eta10, idx10.injective.eq_iff]
private lemma eta10Bilin_symm (μ ν : Fin 10) : eta10Bilin μ ν = eta10Bilin ν μ := by simp only [eta10Bilin_eq]; split_ifs <;> simp_all [eq_comm]

theorem so55VecGen_metric_inv (μ ν : Fin 10) : (so55VecGen μ ν)ᵀ * Matrix.diagonal eta10 + Matrix.diagonal eta10 * so55VecGen μ ν = 0 := by
  ext α β; simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, so55VecGen, Matrix.of_apply, eta10Bilin_eq]; split_ifs <;> subst_vars <;> simp_all

theorem so55VecGen_bracket (μ ν ρ σ : Fin 10) :
    so55VecGen μ ν * so55VecGen ρ σ - so55VecGen ρ σ * so55VecGen μ ν =
      eta10Bilin ν ρ • so55VecGen μ σ - eta10Bilin μ ρ • so55VecGen ν σ - eta10Bilin ν σ • so55VecGen μ ρ + eta10Bilin μ σ • so55VecGen ν ρ := by
  have hmul : ∀ a b c d α β : Fin 10, (so55VecGen a b * so55VecGen c d) α β =
      (if α = a then (1 : ℚ) else 0) * (eta10Bilin b c * eta10Bilin d β - eta10Bilin b d * eta10Bilin c β) -
      (if α = b then (1 : ℚ) else 0) * (eta10Bilin a c * eta10Bilin d β - eta10Bilin a d * eta10Bilin c β) := fun a b c d α β => by
    simp only [Matrix.mul_apply, so55VecGen, Matrix.of_apply]
    have hs : ∀ x y : Fin 10, (∑ γ : Fin 10, eta10Bilin x γ * (if γ = y then (1 : ℚ) else 0)) = eta10Bilin x y := fun x y => by
      rw [Finset.sum_eq_single y (fun _ _ hγ => by simp [hγ]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have ht : ∀ γ : Fin 10, ((if α = a then (1 : ℚ) else 0) * eta10Bilin b γ - (if α = b then (1 : ℚ) else 0) * eta10Bilin a γ) *
        ((if γ = c then (1 : ℚ) else 0) * eta10Bilin d β - (if γ = d then (1 : ℚ) else 0) * eta10Bilin c β) =
        (if α = a then (1 : ℚ) else 0) * eta10Bilin d β * (eta10Bilin b γ * (if γ = c then (1 : ℚ) else 0)) -
        (if α = a then (1 : ℚ) else 0) * eta10Bilin c β * (eta10Bilin b γ * (if γ = d then (1 : ℚ) else 0)) -
        (if α = b then (1 : ℚ) else 0) * eta10Bilin d β * (eta10Bilin a γ * (if γ = c then (1 : ℚ) else 0)) +
        (if α = b then (1 : ℚ) else 0) * eta10Bilin c β * (eta10Bilin a γ * (if γ = d then (1 : ℚ) else 0)) := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]; ring
  ext α β; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; rw [hmul, hmul]
  simp only [so55VecGen, Matrix.of_apply]; rw [eta10Bilin_symm ρ μ, eta10Bilin_symm ρ ν, eta10Bilin_symm σ μ, eta10Bilin_symm σ ν]; ring

private lemma cliffordGamma_mul_anticomm {μ ν : Fin 10} (h : μ ≠ ν) : cliffordGamma μ * cliffordGamma ν = -(cliffordGamma ν * cliffordGamma μ) :=
  eq_neg_of_add_eq_zero_left (by simpa [cliffordGamma, idx10.injective.eq_iff, h] using clifford_cl55_anticomm (idx10 μ) (idx10 ν))
private lemma gammaP_transpose (j : Fin 5) : (gammaP j)ᵀ = gammaP j := by simp [gammaP, Matrix.transpose_add, fAnnih_eq_transpose, add_comm]
private lemma gammaM_transpose (j : Fin 5) : (gammaM j)ᵀ = -gammaM j := by simp [gammaM, Matrix.transpose_sub, fAnnih_eq_transpose]
private lemma gammaM_anticomm {j k : Fin 5} (h : j ≠ k) : gammaM j * gammaM k = -(gammaM k * gammaM j) :=
  eq_neg_of_add_eq_zero_left (by simpa [gammaMat, h] using clifford_cl55_anticomm (Sum.inr j) (Sum.inr k))
private lemma gammaM_gammaP_anticomm (j k : Fin 5) : gammaM k * gammaP j = -(gammaP j * gammaM k) :=
  eq_neg_of_add_eq_zero_left (by simpa [gammaMat] using clifford_cl55_anticomm (Sum.inr k) (Sum.inl j))
private lemma gammaM_sq (j : Fin 5) : gammaM j * gammaM j = -(1 : Matrix Fock5 Fock5 ℚ) := by
  have h := clifford_cl55_anticomm (Sum.inr j) (Sum.inr j); simp only [gammaMat, ↓reduceIte, eta55, Sum.elim_inr] at h
  ext a b; have hab := congrFun (congrFun h a) b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at hab ⊢; linarith

private lemma ac_push2 {A B C : Matrix Fock5 Fock5 ℚ} (hB : B * A = -(A * B)) (hC : C * A = -(A * C)) : C * B * A = A * (C * B) := by
  rw [Matrix.mul_assoc, hB, Matrix.mul_neg, ← Matrix.mul_assoc, hC, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
private lemma ac_push3 {A B C D : Matrix Fock5 Fock5 ℚ} (hB : B * A = -(A * B)) (hC : C * A = -(A * C)) (hD : D * A = -(A * D)) :
    D * C * B * A = -(A * (D * C * B)) := by
  rw [show D * C * B * A = D * (C * B * A) by simp only [Matrix.mul_assoc], ac_push2 hB hC,
    show D * (A * (C * B)) = (D * A) * (C * B) by simp only [Matrix.mul_assoc], hD, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
private lemma ac_push4 {A B C D E : Matrix Fock5 Fock5 ℚ} (hB : B * A = -(A * B)) (hC : C * A = -(A * C)) (hD : D * A = -(A * D))
    (hE : E * A = -(A * E)) : E * D * C * B * A = A * (E * D * C * B) := by
  rw [show E * D * C * B * A = E * (D * C * B * A) by simp only [Matrix.mul_assoc], ac_push3 hB hC hD, Matrix.mul_neg,
    show E * (A * (D * C * B)) = (E * A) * (D * C * B) by simp only [Matrix.mul_assoc], hE, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
private lemma ac_push5 {A B C D E F : Matrix Fock5 Fock5 ℚ} (hB : B * A = -(A * B)) (hC : C * A = -(A * C)) (hD : D * A = -(A * D))
    (hE : E * A = -(A * E)) (hF : F * A = -(A * F)) : F * E * D * C * B * A = -(A * (F * E * D * C * B)) := by
  rw [show F * E * D * C * B * A = F * (E * D * C * B * A) by simp only [Matrix.mul_assoc], ac_push4 hB hC hD hE,
    show F * (A * (E * D * C * B)) = (F * A) * (E * D * C * B) by simp only [Matrix.mul_assoc], hF, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
private lemma ac_rev3 {A B C : Matrix Fock5 Fock5 ℚ} (hAB : B * A = -(A * B)) (hAC : C * A = -(A * C)) (hBC : C * B = -(B * C)) :
    C * B * A = -(A * B * C) := by rw [ac_push2 hAB hAC, hBC, Matrix.mul_neg, Matrix.mul_assoc]
private lemma ac_rev5 {A B C D E : Matrix Fock5 Fock5 ℚ} (hAB : B * A = -(A * B)) (hAC : C * A = -(A * C)) (hAD : D * A = -(A * D))
    (hAE : E * A = -(A * E)) (hBC : C * B = -(B * C)) (hBD : D * B = -(B * D)) (hBE : E * B = -(B * E))
    (hCD : D * C = -(C * D)) (hCE : E * C = -(C * E)) (hDE : E * D = -(D * E)) : E * D * C * B * A = A * B * C * D * E := by
  calc E * D * C * B * A = A * (E * D * C * B) := ac_push4 hAB hAC hAD hAE
    _ = -(A * B * (E * D * C)) := by rw [ac_push3 hBC hBD hBE, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
    _ = -(A * B * C * (E * D)) := by rw [ac_push2 hCD hCE]; simp only [Matrix.mul_assoc]
    _ = A * B * C * D * E := by rw [hDE, Matrix.mul_neg, neg_neg]; simp only [Matrix.mul_assoc]

/-- Explicit `SO(10)` charge-conjugation matrix `C = Γ_5 Γ_6 Γ_7 Γ_8 Γ_9` on `Fock5`. -/
def so10ChargeConj : Matrix Fock5 Fock5 ℚ := gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4

theorem so10ChargeConj_trans : so10ChargeConjᵀ = -so10ChargeConj := by
  unfold so10ChargeConj; simp only [Matrix.transpose_mul, gammaM_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have s : ∀ {a b : Fin 5}, a ≠ b → gammaM a * gammaM b = -(gammaM b * gammaM a) := gammaM_anticomm
  rw [show gammaM 4 * (gammaM 3 * (gammaM 2 * (gammaM 1 * gammaM 0))) = gammaM 4 * gammaM 3 * gammaM 2 * gammaM 1 * gammaM 0 by simp only [Matrix.mul_assoc],
    ac_rev5 (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide))]

theorem so10ChargeConj_gamma (μ : Fin 10) : so10ChargeConj * cliffordGamma μ = -(cliffordGamma μ)ᵀ * so10ChargeConj := by
  unfold cliffordGamma so10ChargeConj; cases h : idx10 μ with
  | inl j => simp only [gammaMat, gammaP_transpose, Matrix.neg_mul]; exact ac_push5 (gammaM_gammaP_anticomm j 4) (gammaM_gammaP_anticomm j 3) (gammaM_gammaP_anticomm j 2) (gammaM_gammaP_anticomm j 1) (gammaM_gammaP_anticomm j 0)
  | inr j =>
    simp only [gammaMat, gammaM_transpose, neg_neg]; have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> simp
    have s : ∀ {a b : Fin 5}, a ≠ b → gammaM a * gammaM b = -(gammaM b * gammaM a) := gammaM_anticomm
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · rw [show gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4 * gammaM 0 = gammaM 0 * (gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4 * gammaM 0) by simp only [Matrix.mul_assoc], ac_push4 (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide))]; simp only [Matrix.mul_assoc]
    · rw [show gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4 * gammaM 1 = (gammaM 0 * gammaM 1) * (gammaM 2 * gammaM 3 * gammaM 4 * gammaM 1) by simp only [Matrix.mul_assoc], ac_push3 (s (by decide)) (s (by decide)) (s (by decide)), Matrix.mul_neg]
      have h01 : gammaM 0 * gammaM 1 = -(gammaM 1 * gammaM 0) := s (by decide); (conv_lhs => rw [h01]); simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    · rw [show gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4 * gammaM 2 = (gammaM 0 * gammaM 1 * gammaM 2) * (gammaM 3 * gammaM 4 * gammaM 2) by simp only [Matrix.mul_assoc], ac_push2 (s (by decide : (4 : Fin 5) ≠ 2)) (s (by decide : (3 : Fin 5) ≠ 2))]
      have h012 : gammaM 0 * gammaM 1 * gammaM 2 = gammaM 2 * (gammaM 0 * gammaM 1) := ac_push2 (s (by decide)) (s (by decide)); (conv_lhs => rw [h012]); simp only [Matrix.mul_assoc]
    · rw [show gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4 * gammaM 3 = (gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3) * (gammaM 4 * gammaM 3) by simp only [Matrix.mul_assoc], s (by decide : (4 : Fin 5) ≠ 3), Matrix.mul_neg]
      have h0123 : gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 = -(gammaM 3 * (gammaM 0 * gammaM 1 * gammaM 2)) := ac_push3 (s (by decide)) (s (by decide)) (s (by decide)); (conv_lhs => rw [h0123]); simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    · have h01234 : gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4 = gammaM 4 * (gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3) := ac_push4 (s (by decide)) (s (by decide)) (s (by decide)) (s (by decide)); (conv_lhs => rw [h01234]); simp only [Matrix.mul_assoc]

theorem so10ChargeConj_sq : so10ChargeConj * so10ChargeConj = -(1 : Matrix Fock5 Fock5 ℚ) := by
  have hT : so10ChargeConjᵀ * so10ChargeConj = (1 : Matrix Fock5 Fock5 ℚ) := by
    unfold so10ChargeConj; simp only [Matrix.transpose_mul, gammaM_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc -(gammaM 4 * (gammaM 3 * (gammaM 2 * (gammaM 1 * gammaM 0))) * (gammaM 0 * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4))
        = -(gammaM 4 * gammaM 3 * gammaM 2 * gammaM 1 * (gammaM 0 * gammaM 0) * gammaM 1 * gammaM 2 * gammaM 3 * gammaM 4) := by simp only [Matrix.mul_assoc]
      _ = gammaM 4 * gammaM 3 * gammaM 2 * (gammaM 1 * gammaM 1) * gammaM 2 * gammaM 3 * gammaM 4 := by rw [gammaM_sq 0]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, Matrix.mul_assoc]
      _ = -(gammaM 4 * gammaM 3 * (gammaM 2 * gammaM 2) * gammaM 3 * gammaM 4) := by rw [gammaM_sq 1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = gammaM 4 * (gammaM 3 * gammaM 3) * gammaM 4 := by rw [gammaM_sq 2]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [gammaM_sq 3]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, gammaM_sq 4, neg_neg]
  rw [so10ChargeConj_trans, Matrix.neg_mul] at hT; exact neg_eq_iff_eq_neg.mp hT

private lemma gamma_transpose_mul_C (μ : Fin 10) : (cliffordGamma μ)ᵀ * so10ChargeConj = -(so10ChargeConj * cliffordGamma μ) := by
  have h := so10ChargeConj_gamma μ; rw [Matrix.neg_mul] at h; rw [h, neg_neg]
private lemma gamma_transpose_push_C (μ : Fin 10) (X : Matrix Fock5 Fock5 ℚ) : (cliffordGamma μ)ᵀ * (so10ChargeConj * X) = -(so10ChargeConj * (cliffordGamma μ * X)) := by
  rw [← Matrix.mul_assoc, gamma_transpose_mul_C, Matrix.neg_mul, Matrix.mul_assoc]

theorem so10ChargeConj_spinGen_inv (μ ν : Fin 10) : so10ChargeConj * so55SpinGen μ ν + (so55SpinGen μ ν)ᵀ * so10ChargeConj = 0 := by
  have hpair : ∀ α β : Fin 10, (cliffordGamma β)ᵀ * (cliffordGamma α)ᵀ * so10ChargeConj = so10ChargeConj * (cliffordGamma β * cliffordGamma α) :=
    fun α β => by rw [Matrix.mul_assoc, gamma_transpose_mul_C α, Matrix.mul_neg, gamma_transpose_push_C β, neg_neg]
  simp only [so55SpinGen, spinGen, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  change (1 / 4 : ℚ) • (so10ChargeConj * (cliffordGamma μ * cliffordGamma ν) - so10ChargeConj * (cliffordGamma ν * cliffordGamma μ)) +
    (1 / 4 : ℚ) • ((cliffordGamma ν)ᵀ * (cliffordGamma μ)ᵀ * so10ChargeConj - (cliffordGamma μ)ᵀ * (cliffordGamma ν)ᵀ * so10ChargeConj) = 0
  rw [hpair μ ν, hpair ν μ, ← smul_add, show so10ChargeConj * (cliffordGamma μ * cliffordGamma ν) - so10ChargeConj * (cliffordGamma ν * cliffordGamma μ) +
      (so10ChargeConj * (cliffordGamma ν * cliffordGamma μ) - so10ChargeConj * (cliffordGamma μ * cliffordGamma ν)) = 0 by abel, smul_zero]

private lemma chiralityOp_anticomm_C : chiralityOp * so10ChargeConj = -(so10ChargeConj * chiralityOp) := by
  have hM : ∀ j : Fin 5, gammaM j * chiralityOp = -(chiralityOp * gammaM j) := fun j => eq_neg_of_add_eq_zero_right (by simpa [gammaMat] using chiralityOp_anticomm_gamma (Sum.inr j))
  have h5 := ac_push5 (hM 4) (hM 3) (hM 2) (hM 1) (hM 0); unfold so10ChargeConj; rw [h5, neg_neg]
private lemma chiralityOp_comm_C_gamma (μ : Fin 10) : chiralityOp * (so10ChargeConj * cliffordGamma μ) = (so10ChargeConj * cliffordGamma μ) * chiralityOp := by
  have hμ : chiralityOp * cliffordGamma μ = -(cliffordGamma μ * chiralityOp) := eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma (idx10 μ))
  rw [← Matrix.mul_assoc, chiralityOp_anticomm_C, Matrix.neg_mul, Matrix.mul_assoc, hμ, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
private lemma chiralityOp_comm_pair {A : Matrix Fock5 Fock5 ℚ} (hA : chiralityOp * A = A * chiralityOp) (α β : Fin 10) :
    chiralityOp * (A * cliffordGamma α * cliffordGamma β) = (A * cliffordGamma α * cliffordGamma β) * chiralityOp := by
  have hα : chiralityOp * cliffordGamma α = -(cliffordGamma α * chiralityOp) := eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma (idx10 α))
  have hβ : chiralityOp * cliffordGamma β = -(cliffordGamma β * chiralityOp) := eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma (idx10 β))
  calc chiralityOp * (A * cliffordGamma α * cliffordGamma β) = (chiralityOp * A) * cliffordGamma α * cliffordGamma β := by simp only [Matrix.mul_assoc]
    _ = A * (chiralityOp * cliffordGamma α) * cliffordGamma β := by rw [hA]; simp only [Matrix.mul_assoc]
    _ = -(A * cliffordGamma α * (chiralityOp * cliffordGamma β)) := by rw [hα, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
    _ = (A * cliffordGamma α * cliffordGamma β) * chiralityOp := by rw [hβ, Matrix.mul_neg, neg_neg]; simp only [Matrix.mul_assoc]
private lemma restrictPosChiral_transpose (M : Matrix Fock5 Fock5 ℚ) : (restrictPosChiral M)ᵀ = restrictPosChiral Mᵀ := rfl
private lemma restrictPosChiral_neg (M : Matrix Fock5 Fock5 ℚ) : restrictPosChiral (-M) = -restrictPosChiral M := rfl
private lemma restrictPosChiral_add (M N : Matrix Fock5 Fock5 ℚ) : restrictPosChiral (M + N) = restrictPosChiral M + restrictPosChiral N := rfl
private lemma restrictPosChiral_smul (c : ℚ) (M : Matrix Fock5 Fock5 ℚ) : restrictPosChiral (c • M) = c • restrictPosChiral M := rfl
private lemma restrictPosChiral_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix Fock5 Fock5 ℚ) :
    restrictPosChiral (∑ i ∈ s, f i) = ∑ i ∈ s, restrictPosChiral (f i) := by ext a b; simp [restrictPosChiral, Matrix.sum_apply]
private lemma restrictPosChiral_mul_of_comm {M N : Matrix Fock5 Fock5 ℚ} (hM : chiralityOp * M = M * chiralityOp) :
    restrictPosChiral (M * N) = restrictPosChiral M * restrictPosChiral N := by
  ext a b; simp only [restrictPosChiral, Matrix.submatrix_apply, Matrix.mul_apply]
  change ∑ c : Fock5, M a.val c * N c b.val = ∑ c : PosChiral5, M a.val c.val * N c.val b.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Fock5 => Even (hammingWeight c))) (fun _ => by simp) (fun c => M a.val c * N c b.val)]
  symm; rw [← Finset.sum_subset (Finset.filter_subset (fun c : Fock5 => Even (hammingWeight c)) Finset.univ)]
  intro c _ hc; have hE := congrFun (congrFun hM a.val) c; simp only [chiralityOp, Matrix.diagonal_mul, Matrix.mul_diagonal, chiralitySign] at hE
  rw [a.property.neg_one_pow, (Nat.not_even_iff_odd.mp (by simpa using hc)).neg_one_pow] at hE; rw [show M a.val c = 0 by linarith, zero_mul]
private lemma dotProduct_mulVec_transpose {ι : Type*} [Fintype ι] (M : Matrix ι ι ℚ) (u v : ι → ℚ) : dotProduct u (M.mulVec v) = dotProduct v (Mᵀ.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Unified `so(5, 5)` spinor variation of any chirality-preserving bilinear `(C * P)|_{16_+}`. -/
private lemma so10_spinor_bilin_var (μ ν : Fin 10) (P : Matrix Fock5 Fock5 ℚ) (hcomm : chiralityOp * (so10ChargeConj * P) = (so10ChargeConj * P) * chiralityOp) (ψ χ : PosChiral5 → ℚ) :
    dotProduct ((so55SpinGenWeyl16 μ ν).mulVec ψ) ((restrictPosChiral (so10ChargeConj * P)).mulVec χ) +
    dotProduct ψ ((restrictPosChiral (so10ChargeConj * P)).mulVec ((so55SpinGenWeyl16 μ ν).mulVec χ)) =
    -dotProduct ψ ((restrictPosChiral (so10ChargeConj * (so55SpinGen μ ν * P - P * so55SpinGen μ ν))).mulVec χ) := by
  have hcommT : chiralityOp * (so55SpinGen μ ν)ᵀ = (so55SpinGen μ ν)ᵀ * chiralityOp := by
    have h := congrArg Matrix.transpose (chiralityOp_comm_spinGen (idx10 μ) (idx10 ν)); simpa [so55SpinGen, chiralityOp, Matrix.transpose_mul, Matrix.diagonal_transpose] using h.symm
  have h1 : (so55SpinGenWeyl16 μ ν)ᵀ * restrictPosChiral (so10ChargeConj * P) = restrictPosChiral ((so55SpinGen μ ν)ᵀ * (so10ChargeConj * P)) := by
    change (restrictPosChiral (so55SpinGen μ ν))ᵀ * _ = _; rw [restrictPosChiral_transpose, ← restrictPosChiral_mul_of_comm hcommT]
  have h2 : restrictPosChiral (so10ChargeConj * P) * so55SpinGenWeyl16 μ ν = restrictPosChiral ((so10ChargeConj * P) * so55SpinGen μ ν) := (restrictPosChiral_mul_of_comm hcomm).symm
  have hmat : (so55SpinGen μ ν)ᵀ * (so10ChargeConj * P) + (so10ChargeConj * P) * so55SpinGen μ ν = -(so10ChargeConj * (so55SpinGen μ ν * P - P * so55SpinGen μ ν)) := by
    have hC := eq_neg_of_add_eq_zero_right (so10ChargeConj_spinGen_inv μ ν)
    calc (so55SpinGen μ ν)ᵀ * (so10ChargeConj * P) + (so10ChargeConj * P) * so55SpinGen μ ν
        = ((so55SpinGen μ ν)ᵀ * so10ChargeConj) * P + so10ChargeConj * (P * so55SpinGen μ ν) := by simp only [Matrix.mul_assoc]
      _ = -(so10ChargeConj * (so55SpinGen μ ν * P - P * so55SpinGen μ ν)) := by rw [hC, Matrix.neg_mul, mul_sub, Matrix.mul_assoc]; abel
  have hL : dotProduct ((so55SpinGenWeyl16 μ ν).mulVec ψ) ((restrictPosChiral (so10ChargeConj * P)).mulVec χ) =
      dotProduct ψ (((so55SpinGenWeyl16 μ ν)ᵀ * restrictPosChiral (so10ChargeConj * P)).mulVec χ) := by rw [dotProduct_comm, dotProduct_mulVec_transpose, Matrix.mulVec_mulVec]
  rw [hL, Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, h1, h2, ← restrictPosChiral_add, hmat, restrictPosChiral_neg, Matrix.neg_mulVec, dotProduct_neg]

private lemma spinGen_comm_gamma_vec (μ ν ρ : Fin 10) : so55SpinGen μ ν * cliffordGamma ρ - cliffordGamma ρ * so55SpinGen μ ν = ∑ α : Fin 10, so55VecGen μ ν α ρ • cliffordGamma α := by
  have h : so55SpinGen μ ν * cliffordGamma ρ - cliffordGamma ρ * so55SpinGen μ ν = eta10Bilin ν ρ • cliffordGamma μ - eta10Bilin μ ρ • cliffordGamma ν :=
    spinGen_comm_gammaMat (idx10 μ) (idx10 ν) (idx10 ρ)
  rw [h]; simp only [so55VecGen, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma comm_mul_leibniz (S A B : Matrix Fock5 Fock5 ℚ) : S * (A * B) - A * B * S = (S * A - A * S) * B + A * (S * B - B * S) := by simp only [mul_sub, sub_mul, Matrix.mul_assoc]; abel
private lemma dotProduct_sum_mulVec {ι : Type*} (s : Finset ι) (f : ι → Matrix PosChiral5 PosChiral5 ℚ) (ψ χ : PosChiral5 → ℚ) :
    dotProduct ψ ((∑ i ∈ s, f i).mulVec χ) = ∑ i ∈ s, dotProduct ψ ((f i).mulVec χ) := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih, Finset.sum_insert ha]
private lemma svc0 {α : Type*} [Fintype α] (V : Matrix α α ℚ) (f g : α → ℚ) : (∑ a, f a * ∑ x, V x a * g x) = ∑ a, (∑ x, V a x * f x) * g a := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma svc1 {α β : Type*} [Fintype α] [Fintype β] (V : Matrix α α ℚ) (f g : α → β → ℚ) :
    (∑ a, ∑ b, f a b * ∑ x, V x a * g x b) = ∑ a, ∑ b, (∑ x, V a x * f x b) * g a b := by
  rw [Finset.sum_comm]; (conv_rhs => rw [Finset.sum_comm]); exact Finset.sum_congr rfl fun b _ => svc0 V (fun a => f a b) (fun x => g x b)
private lemma svc2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (V : Matrix α α ℚ) (f g : α → β → γ → ℚ) :
    (∑ a, ∑ b, ∑ c, f a b c * ∑ x, V x a * g x b c) = ∑ a, ∑ b, ∑ c, (∑ x, V a x * f x b c) * g a b c := by
  rw [Finset.sum_comm]; (conv_rhs => rw [Finset.sum_comm]); exact Finset.sum_congr rfl fun b _ => svc1 V (fun a c => f a b c) (fun x c => g x b c)
private lemma svc3 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (V : Matrix α α ℚ) (f g : α → β → γ → δ → ℚ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d * ∑ x, V x a * g x b c d) = ∑ a, ∑ b, ∑ c, ∑ d, (∑ x, V a x * f x b c d) * g a b c d := by
  rw [Finset.sum_comm]; (conv_rhs => rw [Finset.sum_comm]); exact Finset.sum_congr rfl fun b _ => svc2 V (fun a c d => f a b c d) (fun x c d => g x b c d)
private lemma svc4 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] (V : Matrix α α ℚ) (f g : α → β → γ → δ → ε → ℚ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e * ∑ x, V x a * g x b c d e) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, (∑ x, V a x * f x b c d e) * g a b c d e := by
  rw [Finset.sum_comm]; (conv_rhs => rw [Finset.sum_comm]); exact Finset.sum_congr rfl fun b _ => svc3 V (fun a c d e => f a b c d e) (fun x c d e => g x b c d e)

/-- Explicit `SO(10)` Yukawa matrices, bilinears, and `10_H / 120_H / 126̄_H` trilinear couplings on `16_+`. -/
def so10Yukawa10Mat (μ : Fin 10) : Matrix PosChiral5 PosChiral5 ℚ := restrictPosChiral (so10ChargeConj * cliffordGamma μ)
def so10Yukawa10 (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → ℚ) : ℚ := ∑ μ : Fin 10, φ μ * dotProduct ψ ((so10Yukawa10Mat μ).mulVec χ)
def so10Form3Mat (μ ν ρ : Fin 10) : Matrix PosChiral5 PosChiral5 ℚ := restrictPosChiral (so10ChargeConj * cliffordGamma μ * cliffordGamma ν * cliffordGamma ρ)
def so10Form3Bilin (μ ν ρ : Fin 10) (ψ χ : PosChiral5 → ℚ) : ℚ := dotProduct ψ ((so10Form3Mat μ ν ρ).mulVec χ)
def so10Yukawa120 (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → Fin 10 → Fin 10 → ℚ) : ℚ := ∑ a, ∑ b, ∑ c, φ a b c * so10Form3Bilin a b c ψ χ
def so55Form3Act (μ ν : Fin 10) (φ : Fin 10 → Fin 10 → Fin 10 → ℚ) (a b c : Fin 10) : ℚ :=
  (∑ d, so55VecGen μ ν a d * φ d b c) + (∑ d, so55VecGen μ ν b d * φ a d c) + (∑ d, so55VecGen μ ν c d * φ a b d)
def so10Form5Mat (a b c d e : Fin 10) : Matrix PosChiral5 PosChiral5 ℚ :=
  restrictPosChiral (so10ChargeConj * cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e)
def so10Form5Bilin (a b c d e : Fin 10) (ψ χ : PosChiral5 → ℚ) : ℚ := dotProduct ψ ((so10Form5Mat a b c d e).mulVec χ)
def so10Yukawa126 (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℚ) : ℚ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, φ a b c d e * so10Form5Bilin a b c d e ψ χ
def so55Form5Act (μ ν : Fin 10) (φ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℚ) (a b c d e : Fin 10) : ℚ :=
  (∑ x, so55VecGen μ ν a x * φ x b c d e) + (∑ x, so55VecGen μ ν b x * φ a x c d e) + (∑ x, so55VecGen μ ν c x * φ a b x d e) +
  (∑ x, so55VecGen μ ν d x * φ a b c x e) + (∑ x, so55VecGen μ ν e x * φ a b c d x)

theorem so10Yukawa10Mat_transpose (μ : Fin 10) : (so10Yukawa10Mat μ)ᵀ = so10Yukawa10Mat μ := by
  have h : (so10ChargeConj * cliffordGamma μ)ᵀ = so10ChargeConj * cliffordGamma μ := by rw [Matrix.transpose_mul, so10ChargeConj_trans, Matrix.mul_neg, gamma_transpose_mul_C, neg_neg]
  rw [so10Yukawa10Mat, restrictPosChiral_transpose, h]
theorem so10Yukawa10_symm (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → ℚ) : so10Yukawa10 ψ χ φ = so10Yukawa10 χ ψ φ :=
  Finset.sum_congr rfl fun _ _ => by rw [dotProduct_mulVec_transpose, so10Yukawa10Mat_transpose]

/-- Exact `so(5, 5)` invariance of the `16_+ × 16_+ × 10_H`, `120_H`, and `126̄_H` Yukawa couplings. -/
theorem so10Yukawa10_so55_invariant (μ ν : Fin 10) (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → ℚ) :
    so10Yukawa10 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa10 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ +
    so10Yukawa10 ψ χ ((so55VecGen μ ν).mulVec φ) = 0 := by
  have hspin : so10Yukawa10 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa10 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ =
      -(∑ ρ, φ ρ * ∑ α, so55VecGen μ ν α ρ * dotProduct ψ ((so10Yukawa10Mat α).mulVec χ)) := by
    unfold so10Yukawa10; rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← mul_add]; change φ ρ * (dotProduct _ ((restrictPosChiral (so10ChargeConj * cliffordGamma ρ)).mulVec _) + dotProduct _ ((restrictPosChiral (so10ChargeConj * cliffordGamma ρ)).mulVec _)) = _
    rw [so10_spinor_bilin_var μ ν (cliffordGamma ρ) (chiralityOp_comm_C_gamma ρ), spinGen_comm_gamma_vec, Matrix.mul_sum, restrictPosChiral_sum, dotProduct_sum_mulVec]
    simp only [Matrix.mul_smul, restrictPosChiral_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_neg]; rfl
  rw [hspin, svc0 (so55VecGen μ ν) φ (fun α => dotProduct ψ ((so10Yukawa10Mat α).mulVec χ))]; exact neg_add_cancel _

theorem so10Form3_so55_invariant (μ ν : Fin 10) (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → Fin 10 → Fin 10 → ℚ) :
    so10Yukawa120 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa120 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + so10Yukawa120 ψ χ (so55Form3Act μ ν φ) = 0 := by
  have hvar3 : ∀ a b c : Fin 10, so10Form3Bilin a b c ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ + so10Form3Bilin a b c ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) =
      -((∑ d, so55VecGen μ ν d a * so10Form3Bilin d b c ψ χ) + (∑ d, so55VecGen μ ν d b * so10Form3Bilin a d c ψ χ) + (∑ d, so55VecGen μ ν d c * so10Form3Bilin a b d ψ χ)) := fun a b c => by
    have hch : chiralityOp * (so10ChargeConj * (cliffordGamma a * cliffordGamma b * cliffordGamma c)) = (so10ChargeConj * (cliffordGamma a * cliffordGamma b * cliffordGamma c)) * chiralityOp := by
      simpa only [Matrix.mul_assoc] using chiralityOp_comm_pair (chiralityOp_comm_C_gamma a) b c
    have hcomm : so55SpinGen μ ν * (cliffordGamma a * cliffordGamma b * cliffordGamma c) - (cliffordGamma a * cliffordGamma b * cliffordGamma c) * so55SpinGen μ ν =
        (∑ d, so55VecGen μ ν d a • (cliffordGamma d * cliffordGamma b * cliffordGamma c)) + (∑ d, so55VecGen μ ν d b • (cliffordGamma a * cliffordGamma d * cliffordGamma c)) +
        (∑ d, so55VecGen μ ν d c • (cliffordGamma a * cliffordGamma b * cliffordGamma d)) := by
      rw [comm_mul_leibniz, comm_mul_leibniz, spinGen_comm_gamma_vec, spinGen_comm_gamma_vec, spinGen_comm_gamma_vec]
      simp only [Finset.sum_mul, Matrix.mul_sum, add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    change dotProduct _ ((so10Form3Mat a b c).mulVec _) + dotProduct _ ((so10Form3Mat a b c).mulVec _) = _
    rw [show so10Form3Mat a b c = restrictPosChiral (so10ChargeConj * (cliffordGamma a * cliffordGamma b * cliffordGamma c)) by simp only [so10Form3Mat, Matrix.mul_assoc],
      so10_spinor_bilin_var μ ν _ hch ψ χ, hcomm]
    simp only [mul_add, Matrix.mul_sum, restrictPosChiral_add, restrictPosChiral_sum, Matrix.add_mulVec, dotProduct_add,
      dotProduct_sum_mulVec, Matrix.mul_smul, restrictPosChiral_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mul_assoc]; rfl
  have hspin : so10Yukawa120 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa120 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ =
      ∑ a, ∑ b, ∑ c, φ a b c * (so10Form3Bilin a b c ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ + so10Form3Bilin a b c ψ ((so55SpinGenWeyl16 μ ν).mulVec χ)) := by unfold so10Yukawa120; simp only [← Finset.sum_add_distrib, ← mul_add]
  rw [hspin]; simp_rw [hvar3, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  unfold so10Yukawa120 so55Form3Act; simp_rw [add_mul, Finset.sum_add_distrib]
  rw [svc2 (so55VecGen μ ν) φ (fun a b c => so10Form3Bilin a b c ψ χ)]
  simp_rw [svc1 (so55VecGen μ ν) (fun b c => φ _ b c) (fun b c => so10Form3Bilin _ b c ψ χ), svc0 (so55VecGen μ ν) (fun c => φ _ _ c) (fun c => so10Form3Bilin _ _ c ψ χ)]; ring

theorem so10Form5_so55_invariant (μ ν : Fin 10) (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℚ) :
    so10Yukawa126 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa126 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + so10Yukawa126 ψ χ (so55Form5Act μ ν φ) = 0 := by
  have hvar5 : ∀ a b c d e : Fin 10, so10Form5Bilin a b c d e ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ + so10Form5Bilin a b c d e ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) =
      -((∑ x, so55VecGen μ ν x a * so10Form5Bilin x b c d e ψ χ) + (∑ x, so55VecGen μ ν x b * so10Form5Bilin a x c d e ψ χ) +
        (∑ x, so55VecGen μ ν x c * so10Form5Bilin a b x d e ψ χ) + (∑ x, so55VecGen μ ν x d * so10Form5Bilin a b c x e ψ χ) + (∑ x, so55VecGen μ ν x e * so10Form5Bilin a b c d x ψ χ)) := fun a b c d e => by
    have hch : chiralityOp * (so10ChargeConj * (cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e)) = (so10ChargeConj * (cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e)) * chiralityOp := by
      simpa only [Matrix.mul_assoc] using chiralityOp_comm_pair (chiralityOp_comm_pair (chiralityOp_comm_C_gamma a) b c) d e
    have hcomm : so55SpinGen μ ν * (cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e) - (cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e) * so55SpinGen μ ν =
        (∑ x, so55VecGen μ ν x a • (cliffordGamma x * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e)) + (∑ x, so55VecGen μ ν x b • (cliffordGamma a * cliffordGamma x * cliffordGamma c * cliffordGamma d * cliffordGamma e)) +
        (∑ x, so55VecGen μ ν x c • (cliffordGamma a * cliffordGamma b * cliffordGamma x * cliffordGamma d * cliffordGamma e)) + (∑ x, so55VecGen μ ν x d • (cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma x * cliffordGamma e)) +
        (∑ x, so55VecGen μ ν x e • (cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma x)) := by
      rw [comm_mul_leibniz, comm_mul_leibniz, comm_mul_leibniz, comm_mul_leibniz, spinGen_comm_gamma_vec, spinGen_comm_gamma_vec, spinGen_comm_gamma_vec, spinGen_comm_gamma_vec, spinGen_comm_gamma_vec]
      simp only [Finset.sum_mul, Matrix.mul_sum, add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    change dotProduct _ ((so10Form5Mat a b c d e).mulVec _) + dotProduct _ ((so10Form5Mat a b c d e).mulVec _) = _
    rw [show so10Form5Mat a b c d e = restrictPosChiral (so10ChargeConj * (cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e)) by simp only [so10Form5Mat, Matrix.mul_assoc], so10_spinor_bilin_var μ ν _ hch ψ χ, hcomm]
    simp only [mul_add, Matrix.mul_sum, restrictPosChiral_add, restrictPosChiral_sum, Matrix.add_mulVec, dotProduct_add, dotProduct_sum_mulVec, Matrix.mul_smul, restrictPosChiral_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mul_assoc]; rfl
  have hspin : so10Yukawa126 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa126 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, φ a b c d e * (so10Form5Bilin a b c d e ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ + so10Form5Bilin a b c d e ψ ((so55SpinGenWeyl16 μ ν).mulVec χ)) := by unfold so10Yukawa126; simp only [← Finset.sum_add_distrib, ← mul_add]
  rw [hspin]; simp_rw [hvar5, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]; unfold so10Yukawa126 so55Form5Act; simp_rw [add_mul, Finset.sum_add_distrib]
  rw [svc4 (so55VecGen μ ν) φ (fun a b c d e => so10Form5Bilin a b c d e ψ χ)]
  simp_rw [svc3 (so55VecGen μ ν) (fun b c d e => φ _ b c d e) (fun b c d e => so10Form5Bilin _ b c d e ψ χ), svc2 (so55VecGen μ ν) (fun c d e => φ _ _ c d e) (fun c d e => so10Form5Bilin _ _ c d e ψ χ),
    svc1 (so55VecGen μ ν) (fun d e => φ _ _ _ d e) (fun d e => so10Form5Bilin _ _ _ d e ψ χ), svc0 (so55VecGen μ ν) (fun e => φ _ _ _ _ e) (fun e => so10Form5Bilin _ _ _ _ e ψ χ)]; ring

/-- Antisymmetry of the `SO(10)` 3-form (`120_H`) and symmetry of the 5-form (`126̄_H`) on `16_+`. -/
theorem so10Form3Mat_transpose {μ ν ρ : Fin 10} (h12 : μ ≠ ν) (h13 : μ ≠ ρ) (h23 : ν ≠ ρ) : (so10Form3Mat μ ν ρ)ᵀ = -(so10Form3Mat μ ν ρ) := by
  have h : (so10ChargeConj * cliffordGamma μ * cliffordGamma ν * cliffordGamma ρ)ᵀ = -(so10ChargeConj * cliffordGamma μ * cliffordGamma ν * cliffordGamma ρ) := by
    simp only [Matrix.transpose_mul, so10ChargeConj_trans, gamma_transpose_mul_C, gamma_transpose_push_C, Matrix.mul_neg, neg_neg]
    rw [show cliffordGamma ρ * (cliffordGamma ν * cliffordGamma μ) = cliffordGamma ρ * cliffordGamma ν * cliffordGamma μ by simp only [Matrix.mul_assoc],
      ac_rev3 (cliffordGamma_mul_anticomm h12.symm) (cliffordGamma_mul_anticomm h13.symm) (cliffordGamma_mul_anticomm h23.symm), Matrix.mul_neg]; simp only [Matrix.mul_assoc]
  rw [so10Form3Mat, restrictPosChiral_transpose, h, restrictPosChiral_neg]
theorem so10Form3Bilin_antisymm {μ ν ρ : Fin 10} (h12 : μ ≠ ν) (h13 : μ ≠ ρ) (h23 : ν ≠ ρ) (ψ χ : PosChiral5 → ℚ) :
    so10Form3Bilin μ ν ρ χ ψ = -so10Form3Bilin μ ν ρ ψ χ := by rw [so10Form3Bilin, dotProduct_mulVec_transpose, so10Form3Mat_transpose h12 h13 h23, Matrix.neg_mulVec, dotProduct_neg]; rfl
theorem so10Yukawa120_antisymm {φ : Fin 10 → Fin 10 → Fin 10 → ℚ} (hφ : ∀ a b c, a = b ∨ a = c ∨ b = c → φ a b c = 0) (ψ χ : PosChiral5 → ℚ) :
    so10Yukawa120 χ ψ φ = -so10Yukawa120 ψ χ φ := by
  unfold so10Yukawa120; simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h : a = b ∨ a = c ∨ b = c
  · simp [hφ a b c h]
  · rcases not_or.mp h with ⟨h12, h2⟩; rcases not_or.mp h2 with ⟨h13, h23⟩; rw [so10Form3Bilin_antisymm h12 h13 h23, mul_neg]

theorem so10Form5Mat_transpose {a b c d e : Fin 10} (hdist : List.Pairwise (· ≠ ·) [a, b, c, d, e]) : (so10Form5Mat a b c d e)ᵀ = so10Form5Mat a b c d e := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hdist
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde, _⟩ := hdist
  have h : (so10ChargeConj * cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e)ᵀ =
      so10ChargeConj * cliffordGamma a * cliffordGamma b * cliffordGamma c * cliffordGamma d * cliffordGamma e := by
    simp only [Matrix.transpose_mul, so10ChargeConj_trans, gamma_transpose_mul_C, gamma_transpose_push_C, Matrix.mul_neg, neg_neg]
    rw [show cliffordGamma e * (cliffordGamma d * (cliffordGamma c * (cliffordGamma b * cliffordGamma a))) =
        cliffordGamma e * cliffordGamma d * cliffordGamma c * cliffordGamma b * cliffordGamma a by simp only [Matrix.mul_assoc],
      ac_rev5 (cliffordGamma_mul_anticomm hab.symm) (cliffordGamma_mul_anticomm hac.symm) (cliffordGamma_mul_anticomm had.symm) (cliffordGamma_mul_anticomm hae.symm)
        (cliffordGamma_mul_anticomm hbc.symm) (cliffordGamma_mul_anticomm hbd.symm) (cliffordGamma_mul_anticomm hbe.symm) (cliffordGamma_mul_anticomm hcd.symm)
        (cliffordGamma_mul_anticomm hce.symm) (cliffordGamma_mul_anticomm hde.symm)]; simp only [Matrix.mul_assoc]
  rw [so10Form5Mat, restrictPosChiral_transpose, h]
theorem so10Form5Bilin_symm {a b c d e : Fin 10} (hdist : List.Pairwise (· ≠ ·) [a, b, c, d, e]) (ψ χ : PosChiral5 → ℚ) :
    so10Form5Bilin a b c d e χ ψ = so10Form5Bilin a b c d e ψ χ := by rw [so10Form5Bilin, dotProduct_mulVec_transpose, so10Form5Mat_transpose hdist]; rfl
theorem so10Yukawa126_symm {φ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℚ}
    (hφ : ∀ a b c d e, ¬ List.Pairwise (· ≠ ·) [a, b, c, d, e] → φ a b c d e = 0) (ψ χ : PosChiral5 → ℚ) : so10Yukawa126 χ ψ φ = so10Yukawa126 ψ χ φ := by
  unfold so10Yukawa126; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases h : List.Pairwise (· ≠ ·) [a, b, c, d, e]
  · rw [so10Form5Bilin_symm h]
  · simp [hφ a b c d e h]

/-! #### Explicit Non-Vanishing Witnesses on `16_+` for `10_H`, `120_H`, and `126̄_H` -/

private def flipBit5 (j : Fin 5) (b : Fock5) : Fock5 := Function.update b j (!b j)
private lemma jwSign_ne_zero (j : Fin 5) (b : Fock5) : jwSign j b ≠ 0 := by unfold jwSign; exact pow_ne_zero _ (by norm_num)
private lemma mulVec_single_comp {M N : Matrix Fock5 Fock5 ℚ} {b b' b'' : Fock5} {s t : ℚ}
    (hs : s ≠ 0) (hM : M.mulVec (Pi.single b (1 : ℚ)) = s • Pi.single b' (1 : ℚ)) (ht : t ≠ 0) (hN : N.mulVec (Pi.single b' (1 : ℚ)) = t • Pi.single b'' (1 : ℚ)) :
    ∃ u : ℚ, u ≠ 0 ∧ (N * M).mulVec (Pi.single b (1 : ℚ)) = u • Pi.single b'' (1 : ℚ) :=
  ⟨s * t, mul_ne_zero hs ht, by rw [← Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul, hN, smul_smul]⟩
private lemma pm_mulVec_single (j : Fin 5) (c : ℚ) (hc : c ≠ 0) (b : Fock5) :
    ∃ s : ℚ, s ≠ 0 ∧ (fCreate j + c • fAnnih j).mulVec (Pi.single b (1 : ℚ)) = s • Pi.single (flipBit5 j b) (1 : ℚ) := by
  refine ⟨if b j then c * jwSign j b else jwSign j b, by split_ifs <;> [exact mul_ne_zero hc (jwSign_ne_zero j b); exact jwSign_ne_zero j b], ?_⟩
  ext a; have hL : (fCreate j + c • fAnnih j).mulVec (Pi.single b (1 : ℚ)) a = (fCreate j + c • fAnnih j) a b := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hL, Pi.smul_apply, smul_eq_mul, Pi.single_apply, flipBit5]
  change (if b j = false ∧ a = Function.update b j true then jwSign j b else 0) + c * (if b j = true ∧ a = Function.update b j false then jwSign j b else 0) = _
  cases hbj : b j <;> [by_cases ha : a = Function.update b j true; by_cases ha : a = Function.update b j false] <;> simp [ha]
private lemma gammaP_mulVec_single (j : Fin 5) (b : Fock5) : ∃ s : ℚ, s ≠ 0 ∧ (gammaP j).mulVec (Pi.single b (1 : ℚ)) = s • Pi.single (flipBit5 j b) (1 : ℚ) := by
  simpa [gammaP] using pm_mulVec_single j 1 (by norm_num) b
private lemma gammaM_mulVec_single (j : Fin 5) (b : Fock5) : ∃ s : ℚ, s ≠ 0 ∧ (gammaM j).mulVec (Pi.single b (1 : ℚ)) = s • Pi.single (flipBit5 j b) (1 : ℚ) := by
  simpa [gammaM, sub_eq_add_neg] using pm_mulVec_single j (-1) (by norm_num) b
private lemma so10ChargeConj_mulVec_single (b : Fock5) : ∃ s : ℚ, s ≠ 0 ∧ so10ChargeConj.mulVec (Pi.single b (1 : ℚ)) = s • Pi.single (fun k => !b k) (1 : ℚ) := by
  obtain ⟨s4, hs4, h4⟩ := gammaM_mulVec_single 4 b
  obtain ⟨s3, hs3, h3⟩ := gammaM_mulVec_single 3 _; obtain ⟨s34, hs34, h34⟩ := mulVec_single_comp hs4 h4 hs3 h3
  obtain ⟨s2, hs2, h2⟩ := gammaM_mulVec_single 2 _; obtain ⟨s234, hs234, h234⟩ := mulVec_single_comp hs34 h34 hs2 h2
  obtain ⟨s1, hs1, h1⟩ := gammaM_mulVec_single 1 _; obtain ⟨s1234, hs1234, h1234⟩ := mulVec_single_comp hs234 h234 hs1 h1
  obtain ⟨s0, hs0, h0⟩ := gammaM_mulVec_single 0 _; obtain ⟨s, hs, hall⟩ := mulVec_single_comp hs1234 h1234 hs0 h0
  have hfn : flipBit5 0 (flipBit5 1 (flipBit5 2 (flipBit5 3 (flipBit5 4 b)))) = fun k => !b k := by funext k; fin_cases k <;> simp [flipBit5, Function.update]
  exact ⟨s, hs, by rw [show so10ChargeConj = gammaM 0 * (gammaM 1 * (gammaM 2 * (gammaM 3 * gammaM 4))) by simp only [so10ChargeConj, Matrix.mul_assoc], hall, hfn]⟩

private def posState0 : PosChiral5 := ⟨fun _ => false, by decide⟩
private def posState01111 : PosChiral5 := ⟨fun k => decide (k ≠ 0), by decide⟩
private def posState00011 : PosChiral5 := ⟨fun k => decide (k = 3 ∨ k = 4), by decide⟩

theorem so10Yukawa10_ne_zero : ∃ (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → ℚ), so10Yukawa10 ψ χ φ ≠ 0 := by
  have h0' : idx10 0 = Sum.inl 0 := by decide
  obtain ⟨s0, hs0, h0⟩ := gammaP_mulVec_single 0 posState0.1
  obtain ⟨sC, hsC, hC⟩ := so10ChargeConj_mulVec_single _; obtain ⟨u, hu, hall⟩ := mulVec_single_comp hs0 h0 hsC hC
  have hcomp : (fun k => !flipBit5 0 posState0.1 k) = posState01111.1 := by funext k; fin_cases k <;> decide
  have hentry : so10Yukawa10Mat 0 posState01111 posState0 ≠ 0 := by
    have hv : (so10ChargeConj * cliffordGamma 0).mulVec (Pi.single posState0.1 (1 : ℚ)) posState01111.1 = so10Yukawa10Mat 0 posState01111 posState0 := by
      simp [so10Yukawa10Mat, restrictPosChiral, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hv, show cliffordGamma 0 = gammaP 0 by simp [cliffordGamma, h0', gammaMat], hall, hcomp]; simpa [Pi.smul_apply, smul_eq_mul] using hu
  refine ⟨Pi.single posState01111 1, Pi.single posState0 1, Pi.single 0 1, ?_⟩; unfold so10Yukawa10
  rw [Finset.sum_eq_single (0 : Fin 10) (fun _ _ hμ => by simp [Pi.single_eq_of_ne hμ]) (fun h => absurd (Finset.mem_univ _) h)]
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hentry

private lemma so10Form3Bilin_012_ne_zero : so10Form3Bilin 0 1 2 (Pi.single posState00011 1) (Pi.single posState0 1) ≠ 0 := by
  have ⟨h0', h1', h2'⟩ : idx10 0 = Sum.inl 0 ∧ idx10 1 = Sum.inl 1 ∧ idx10 2 = Sum.inl 2 := by decide
  obtain ⟨s2, hs2, h2⟩ := gammaP_mulVec_single 2 posState0.1
  obtain ⟨s1, hs1, h1⟩ := gammaP_mulVec_single 1 _; obtain ⟨s12, hs12, h12⟩ := mulVec_single_comp hs2 h2 hs1 h1
  obtain ⟨s0, hs0, h0⟩ := gammaP_mulVec_single 0 _; obtain ⟨s012, hs012, h012⟩ := mulVec_single_comp hs12 h12 hs0 h0
  obtain ⟨sC, hsC, hC⟩ := so10ChargeConj_mulVec_single _; obtain ⟨u, hu, hall⟩ := mulVec_single_comp hs012 h012 hsC hC
  have hcomp : (fun k => !flipBit5 0 (flipBit5 1 (flipBit5 2 posState0.1)) k) = posState00011.1 := by funext k; fin_cases k <;> decide
  have hentry : so10Form3Mat 0 1 2 posState00011 posState0 ≠ 0 := by
    have hv : (so10ChargeConj * cliffordGamma 0 * cliffordGamma 1 * cliffordGamma 2).mulVec (Pi.single posState0.1 (1 : ℚ)) posState00011.1 =
        so10Form3Mat 0 1 2 posState00011 posState0 := by simp [so10Form3Mat, restrictPosChiral, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hv, show so10ChargeConj * cliffordGamma 0 * cliffordGamma 1 * cliffordGamma 2 = so10ChargeConj * (gammaP 0 * (gammaP 1 * gammaP 2)) by
      simp only [cliffordGamma, h0', h1', h2', gammaMat, Matrix.mul_assoc], hall, hcomp]; simpa [Pi.smul_apply, smul_eq_mul] using hu
  simpa [so10Form3Bilin, dotProduct, Matrix.mulVec, Pi.single_apply] using hentry

theorem so10Form3Mat_ne_zero : ∃ (μ ν ρ : Fin 10) (_ : μ ≠ ν) (_ : μ ≠ ρ) (_ : ν ≠ ρ) (ψ χ : PosChiral5 → ℚ), so10Form3Bilin μ ν ρ ψ χ ≠ 0 :=
  ⟨0, 1, 2, by decide, by decide, by decide, Pi.single posState00011 1, Pi.single posState0 1, so10Form3Bilin_012_ne_zero⟩
theorem so10Yukawa120_ne_zero :
    ∃ (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → Fin 10 → Fin 10 → ℚ), (∀ a b c, a = b ∨ a = c ∨ b = c → φ a b c = 0) ∧ so10Yukawa120 ψ χ φ ≠ 0 := by
  let φ : Fin 10 → Fin 10 → Fin 10 → ℚ := fun a b c => if a = 0 ∧ b = 1 ∧ c = 2 then 1 else 0
  refine ⟨Pi.single posState00011 1, Pi.single posState0 1, φ, ?_, ?_⟩
  · intro a b c h; dsimp [φ]; split_ifs with h0
    · rcases h0 with ⟨rfl, rfl, rfl⟩; simp at h
    · rfl
  · unfold so10Yukawa120; dsimp [φ]
    rw [Finset.sum_eq_single (0 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single (1 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (2 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]; simpa using so10Form3Bilin_012_ne_zero

private lemma so10Form5Mat_56789 : so10Form5Mat 5 6 7 8 9 = -(1 : Matrix PosChiral5 PosChiral5 ℚ) := by
  have ⟨h5, h6, h7, h8, h9⟩ : idx10 5 = Sum.inr 0 ∧ idx10 6 = Sum.inr 1 ∧ idx10 7 = Sum.inr 2 ∧ idx10 8 = Sum.inr 3 ∧ idx10 9 = Sum.inr 4 := by decide
  have hprod : so10ChargeConj * cliffordGamma 5 * cliffordGamma 6 * cliffordGamma 7 * cliffordGamma 8 * cliffordGamma 9 = -(1 : Matrix Fock5 Fock5 ℚ) := by
    rw [show so10ChargeConj * cliffordGamma 5 * cliffordGamma 6 * cliffordGamma 7 * cliffordGamma 8 * cliffordGamma 9 =
        so10ChargeConj * so10ChargeConj by simp only [cliffordGamma, so10ChargeConj, h5, h6, h7, h8, h9, gammaMat, Matrix.mul_assoc], so10ChargeConj_sq]
  unfold so10Form5Mat; rw [hprod]; ext x y; simp only [restrictPosChiral, Matrix.submatrix_apply, Matrix.neg_apply, Matrix.one_apply, Subtype.ext_iff]

theorem so10Form5Mat_ne_zero : ∃ (a b c d e : Fin 10) (_ : List.Pairwise (· ≠ ·) [a, b, c, d, e]) (ψ χ : PosChiral5 → ℚ), so10Form5Bilin a b c d e ψ χ ≠ 0 :=
  ⟨5, 6, 7, 8, 9, by decide, Pi.single posState0 1, Pi.single posState0 1, by simp [so10Form5Bilin, so10Form5Mat_56789, dotProduct, Matrix.mulVec, Pi.single_apply]⟩
theorem so10Yukawa126_ne_zero :
    ∃ (ψ χ : PosChiral5 → ℚ) (φ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℚ), (∀ a b c d e, ¬ List.Pairwise (· ≠ ·) [a, b, c, d, e] → φ a b c d e = 0) ∧ so10Yukawa126 ψ χ φ ≠ 0 := by
  let φ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℚ := fun a b c d e => if a = 5 ∧ b = 6 ∧ c = 7 ∧ d = 8 ∧ e = 9 then 1 else 0
  refine ⟨Pi.single posState0 1, Pi.single posState0 1, φ, ?_, ?_⟩
  · intro a b c d e h; dsimp [φ]; split_ifs with h0
    · rcases h0 with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact absurd (by decide) h
    · rfl
  · unfold so10Yukawa126; dsimp [φ]
    rw [Finset.sum_eq_single (5 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single (6 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (7 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single (8 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (9 : Fin 10) (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [so10Form5Bilin, so10Form5Mat_56789, dotProduct, Matrix.mulVec, Pi.single_apply]
theorem so10_16x16_decomp_arithmetic : 16 * 16 = 10 + 120 + 126 ∧ 16 * 17 / 2 = 10 + 126 ∧ 16 * 15 / 2 = 120 ∧ Nat.choose 10 1 = 10 ∧ Nat.choose 10 3 = 120 ∧ Nat.choose 10 5 / 2 = 126 := by decide

/-! ### 3. `E₆` Cubic Yukawa Invariant `27 ⊗ 27 ⊗ 27 ⊃ 1` -/

theorem e6Trilinear_symm (u v w : V27) :
    e6Trilinear v u w = e6Trilinear u v w ∧ e6Trilinear u w v = e6Trilinear u v w ∧
    e6Trilinear w v u = e6Trilinear u v w ∧ e6Trilinear v w u = e6Trilinear u v w ∧ e6Trilinear w u v = e6Trilinear u v w := by
  have h12 := e6Trilinear_symm12 u v w; have h23 := e6Trilinear_symm23 u v w; have hvwu := (e6Trilinear_symm23 v u w).trans h12
  exact ⟨h12, h23, (e6Trilinear_symm12 v w u).trans hvwu, hvwu, (e6Trilinear_symm12 u w v).trans h23⟩
theorem e6Trilinear_ne_zero : ∃ u v w : V27, e6Trilinear u v w ≠ 0 := by refine ⟨(1, 0, 0), (1, 0, 0), (1, 0, 0), ?_⟩; rw [e6Trilinear_diag]; simp [e6CubicForm]
theorem e6Trilinear_e6Subalg_invariant (X : e6Subalg) (u v w : V27) : e6Trilinear (X.1 u) v w + e6Trilinear u (X.1 v) w + e6Trilinear u v (X.1 w) = 0 := e6Subalg_le_e6Lie X.2 u v w

/-! ### 4. Finite 5-Channel GUT Extension, Formal Soundness & Master Theorem -/

def hwSU3Adj : HighestWeight := [2, 1, 0]
def hwSO10_16p : HighestWeight := WeylDimension.toRatVec 2 [1, 1, 1, 1, 1]
def hwSO10_10 : HighestWeight := [1, 0, 0, 0, 0]
def hwSO10_120 : HighestWeight := [1, 1, 1, 0, 0]
def hwSO10_126bar : HighestWeight := [1, 1, 1, 1, -1]
private def hasUnorderedTriple {α : Type*} [BEq α] (a b c x y z : α) : Bool :=
  (a == x && ((b == y && c == z) || (b == z && c == y))) || (a == y && ((b == x && c == z) || (b == z && c == x))) || (a == z && ((b == x && c == y) || (b == y && c == x)))
private def so10Match (r1 r2 r3 h : HighestWeight) : Bool :=
  let pos := posRootsOf (.so 10)
  hasUnorderedTriple (normWeight pos r1) (normWeight pos r2) (normWeight pos r3) (normWeight pos hwSO10_16p) (normWeight pos hwSO10_16p) (normWeight pos h)

/-- Finite 5-channel GUT extension of `factorHasTrilinearSinglet` adding only the five explicitly
constructed real-module channels (`SU(3)` `8·8·8`, `SO(10)` `16_+·16_+·{10_H, 120_H, 126̄_H}`, `E₆` `27·27·27`). -/
def factorHasTrilinearSingletGUT (F : SimpleFactor) (r1 r2 r3 : HighestWeight) : Bool :=
  factorHasTrilinearSinglet F r1 r2 r3 ||
  if F = .su 3 then let adj := suNormPart 3 hwSU3Adj; suNormPart 3 r1 == adj && suNormPart 3 r2 == adj && suNormPart 3 r3 == adj
  else if F = .so 10 then so10Match r1 r2 r3 hwSO10_10 || so10Match r1 r2 r3 hwSO10_120 || so10Match r1 r2 r3 hwSO10_126bar
  else if F = .e6 then let pos := posRootsOf .e6; let w27 := normWeight pos hwE6_27; normWeight pos r1 == w27 && normWeight pos r2 == w27 && normWeight pos r3 == w27
  else false

/-- Explicit witness specification pairing each of the 5 extension channels with its nonzero Lie-invariant tensor. -/
def HasExplicitGUTInvariantTensor (F : SimpleFactor) (r1 r2 r3 : HighestWeight) : Prop :=
  (F = .su 3 ∧ suNormPart 3 r1 = suNormPart 3 hwSU3Adj ∧ suNormPart 3 r2 = suNormPart 3 hwSU3Adj ∧ suNormPart 3 r3 = suNormPart 3 hwSU3Adj ∧
    ∃ T₁ T₂ : SL3 → SL3 → SL3 → ℂ, (∀ W X Y Z : SL3, T₁ ⁅W, X⁆ Y Z + T₁ X ⁅W, Y⁆ Z + T₁ X Y ⁅W, Z⁆ = 0) ∧
      (∀ W X Y Z : SL3, T₂ ⁅W, X⁆ Y Z + T₂ X ⁅W, Y⁆ Z + T₂ X Y ⁅W, Z⁆ = 0) ∧ (∀ a b : ℂ, (∀ X Y Z : SL3, a * T₁ X Y Z + b * T₂ X Y Z = 0) → a = 0 ∧ b = 0)) ∨
  (F = .so 10 ∧ so10Match r1 r2 r3 hwSO10_10 = true ∧
    ∃ T : (PosChiral5 → ℚ) → (PosChiral5 → ℚ) → (Fin 10 → ℚ) → ℚ, (∀ ψ χ φ, T ψ χ φ = T χ ψ φ) ∧
      (∀ μ ν ψ χ φ, T ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + T ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + T ψ χ ((so55VecGen μ ν).mulVec φ) = 0) ∧ (∃ ψ χ φ, T ψ χ φ ≠ 0)) ∨
  (F = .so 10 ∧ so10Match r1 r2 r3 hwSO10_120 = true ∧
    ∃ T : (PosChiral5 → ℚ) → (PosChiral5 → ℚ) → (Fin 10 → Fin 10 → Fin 10 → ℚ) → ℚ,
      (∀ μ ν ψ χ φ, T ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + T ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + T ψ χ (so55Form3Act μ ν φ) = 0) ∧
      (∃ ψ χ φ, (∀ a b c, a = b ∨ a = c ∨ b = c → φ a b c = 0) ∧ T ψ χ φ ≠ 0)) ∨
  (F = .so 10 ∧ so10Match r1 r2 r3 hwSO10_126bar = true ∧
    ∃ T : (PosChiral5 → ℚ) → (PosChiral5 → ℚ) → (Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℚ) → ℚ,
      (∀ μ ν ψ χ φ, T ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + T ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + T ψ χ (so55Form5Act μ ν φ) = 0) ∧
      (∃ ψ χ φ, (∀ a b c d e, ¬ List.Pairwise (· ≠ ·) [a, b, c, d, e] → φ a b c d e = 0) ∧ T ψ χ φ ≠ 0)) ∨
  (F = .e6 ∧ normWeight (posRootsOf .e6) r1 = normWeight (posRootsOf .e6) hwE6_27 ∧ normWeight (posRootsOf .e6) r2 = normWeight (posRootsOf .e6) hwE6_27 ∧
      normWeight (posRootsOf .e6) r3 = normWeight (posRootsOf .e6) hwE6_27 ∧
    ∃ T : V27 → V27 → V27 → ℂ, (∀ u v w, T v u w = T u v w ∧ T u w v = T u v w) ∧
      (∀ (X : e6Subalg) u v w, T (X.1 u) v w + T u (X.1 v) w + T u v (X.1 w) = 0) ∧ (∃ u v w, T u v w ≠ 0))

theorem factorHasTrilinearSinglet_imp_GUT (F : SimpleFactor) (r1 r2 r3 : HighestWeight)
    (h : factorHasTrilinearSinglet F r1 r2 r3 = true) : factorHasTrilinearSingletGUT F r1 r2 r3 = true := by simp [factorHasTrilinearSingletGUT, h]

/-- **Formal Soundness of the Finite 5-Channel GUT Extension:** every triple accepted beyond
`factorHasTrilinearSinglet` admits a constructed nonzero Lie-algebra-invariant trilinear tensor. -/
theorem factorHasTrilinearSingletGUT_extension_sound (F : SimpleFactor) (r1 r2 r3 : HighestWeight)
    (hGUT : factorHasTrilinearSingletGUT F r1 r2 r3 = true) (hBase : factorHasTrilinearSinglet F r1 r2 r3 = false) :
    HasExplicitGUTInvariantTensor F r1 r2 r3 := by
  unfold factorHasTrilinearSingletGUT at hGUT; rw [hBase, Bool.false_or] at hGUT
  split_ifs at hGUT with hsu hso he6
  · simp only [Bool.and_eq_true, beq_iff_eq] at hGUT
    exact Or.inl ⟨hsu, hGUT.1.1, hGUT.1.2, hGUT.2, su3AdjF, su3AdjD, su3AdjF_invariant, su3AdjD_invariant, su3Adj_f_d_linearly_independent⟩
  · simp only [Bool.or_eq_true] at hGUT; rcases hGUT with (h1 | h2) | h3
    · exact Or.inr (Or.inl ⟨hso, h1, so10Yukawa10, so10Yukawa10_symm, so10Yukawa10_so55_invariant, so10Yukawa10_ne_zero⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hso, h2, so10Yukawa120, so10Form3_so55_invariant, so10Yukawa120_ne_zero⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hso, h3, so10Yukawa126, so10Form5_so55_invariant, so10Yukawa126_ne_zero⟩)))
  · simp only [Bool.and_eq_true, beq_iff_eq] at hGUT
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨he6, hGUT.1.1, hGUT.1.2, hGUT.2, e6Trilinear,
      fun u v w => ⟨(e6Trilinear_symm u v w).1, (e6Trilinear_symm u v w).2.1⟩, e6Trilinear_e6Subalg_invariant, e6Trilinear_ne_zero⟩)))

theorem factorHasTrilinearSingletGUT_gut_cases :
    factorHasTrilinearSingletGUT (.su 3) hwSU3Adj hwSU3Adj hwSU3Adj = true ∧ factorHasTrilinearSingletGUT (.so 10) hwSO10_16p hwSO10_16p hwSO10_10 = true ∧
    factorHasTrilinearSingletGUT (.so 10) hwSO10_16p hwSO10_16p hwSO10_120 = true ∧ factorHasTrilinearSingletGUT (.so 10) hwSO10_16p hwSO10_16p hwSO10_126bar = true ∧
    factorHasTrilinearSingletGUT .e6 hwE6_27 hwE6_27 hwE6_27 = true ∧ factorHasTrilinearSinglet (.su 3) hwSU3Adj hwSU3Adj hwSU3Adj = false ∧
    factorHasTrilinearSinglet (.so 10) hwSO10_16p hwSO10_16p hwSO10_10 = false ∧ factorHasTrilinearSinglet (.so 10) hwSO10_16p hwSO10_16p hwSO10_120 = false ∧
    factorHasTrilinearSinglet (.so 10) hwSO10_16p hwSO10_16p hwSO10_126bar = false ∧ factorHasTrilinearSinglet .e6 hwE6_27 hwE6_27 hwE6_27 = false := by
  have hd10 : ambientDim (posRootsOf (.so 10)) = 5 := by decide
  have hdE6 : ambientDim (posRootsOf .e6) = 8 := by decide
  have hnz : ∀ (F : SimpleFactor) (d : ℕ) (r : HighestWeight), 0 < d → ambientDim (posRootsOf F) = d → r.length = d → r.getD 0 0 ≠ 0 →
      (normWeight (posRootsOf F) r == List.replicate (ambientDim (posRootsOf F)) (0 : ℚ)) = false := fun F d r hdpos hd hlen hr0 =>
    beq_false_of_ne fun heq => hr0 <| by
      have h0 := congrArg (fun l => l.getD 0 0) heq; rw [normWeight, hd, hlen, if_pos rfl] at h0; simpa [List.getD_eq_getElem?_getD, List.getElem?_replicate, hdpos] using h0
  have h16 := hnz (.so 10) 5 hwSO10_16p (by decide) hd10 rfl (by simp [hwSO10_16p, WeylDimension.toRatVec])
  have h10 := hnz (.so 10) 5 hwSO10_10 (by decide) hd10 rfl (by simp [hwSO10_10])
  have h120 := hnz (.so 10) 5 hwSO10_120 (by decide) hd10 rfl (by simp [hwSO10_120])
  have h126 := hnz (.so 10) 5 hwSO10_126bar (by decide) hd10 rfl (by simp [hwSO10_126bar])
  have h27 := hnz .e6 8 hwE6_27 (by decide) hdE6 rfl (by simp [hwE6_27, WeylDimension.toRatVec])
  exact ⟨rfl, by simp [factorHasTrilinearSingletGUT, so10Match, hasUnorderedTriple], by simp [factorHasTrilinearSingletGUT, so10Match, hasUnorderedTriple],
    by simp [factorHasTrilinearSingletGUT, so10Match, hasUnorderedTriple], by simp [factorHasTrilinearSingletGUT], rfl,
    by simp [factorHasTrilinearSinglet, h16, h10], by simp [factorHasTrilinearSinglet, h16, h120],
    by simp [factorHasTrilinearSinglet, h16, h126], by simp [factorHasTrilinearSinglet, h27]⟩

/-- **Master Theorem for Explicit GUT & Adjoint Trilinear Yukawa Invariants:**
Bundles all five concrete real-module Lie-algebra-invariant trilinear tensors (`SU(3)` `8·8·8`,
`SO(10)` `16_+·16_+·{10_H, 120_H, 126̄_H}`, and `E₆` `27·27·27`) with `factorHasTrilinearSingletGUT_extension_sound`. -/
theorem gut_trilinear_yukawa_invariants_master :
    (Module.finrank ℂ SL3 = 8 ∧
      (∀ W X Y Z : SL3, su3AdjF ⁅W, X⁆ Y Z + su3AdjF X ⁅W, Y⁆ Z + su3AdjF X Y ⁅W, Z⁆ = 0) ∧
      (∀ W X Y Z : SL3, su3AdjD ⁅W, X⁆ Y Z + su3AdjD X ⁅W, Y⁆ Z + su3AdjD X Y ⁅W, Z⁆ = 0) ∧
      (∀ a b : ℂ, (∀ X Y Z : SL3, a * su3AdjF X Y Z + b * su3AdjD X Y Z = 0) → a = 0 ∧ b = 0)) ∧
    (Fintype.card PosChiral5 = 16 ∧ (∀ ψ χ φ, so10Yukawa10 ψ χ φ = so10Yukawa10 χ ψ φ) ∧
      (∀ μ ν ψ χ φ, so10Yukawa10 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa10 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + so10Yukawa10 ψ χ ((so55VecGen μ ν).mulVec φ) = 0) ∧
      (∀ μ ν ψ χ φ, so10Yukawa120 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa120 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + so10Yukawa120 ψ χ (so55Form3Act μ ν φ) = 0) ∧
      (∀ μ ν ψ χ φ, so10Yukawa126 ((so55SpinGenWeyl16 μ ν).mulVec ψ) χ φ + so10Yukawa126 ψ ((so55SpinGenWeyl16 μ ν).mulVec χ) φ + so10Yukawa126 ψ χ (so55Form5Act μ ν φ) = 0) ∧
      (∃ ψ χ φ, so10Yukawa10 ψ χ φ ≠ 0) ∧ (∃ ψ χ φ, (∀ a b c, a = b ∨ a = c ∨ b = c → φ a b c = 0) ∧ so10Yukawa120 ψ χ φ ≠ 0) ∧
      (∃ ψ χ φ, (∀ a b c d e, ¬ List.Pairwise (· ≠ ·) [a, b, c, d, e] → φ a b c d e = 0) ∧ so10Yukawa126 ψ χ φ ≠ 0) ∧
      (16 * 16 = 10 + 120 + 126 ∧ 16 * 17 / 2 = 10 + 126 ∧ 16 * 15 / 2 = 120)) ∧
    (Module.finrank ℂ V27 = 27 ∧ Module.finrank ℂ e6Subalg = 78 ∧
      (∀ u v w : V27, e6Trilinear v u w = e6Trilinear u v w ∧ e6Trilinear u w v = e6Trilinear u v w) ∧
      (∀ (X : e6Subalg) (u v w : V27), e6Trilinear (X.1 u) v w + e6Trilinear u (X.1 v) w + e6Trilinear u v (X.1 w) = 0) ∧ (∃ u v w : V27, e6Trilinear u v w ≠ 0)) ∧
    (∀ F r1 r2 r3, factorHasTrilinearSingletGUT F r1 r2 r3 = true → factorHasTrilinearSinglet F r1 r2 r3 = false → HasExplicitGUTInvariantTensor F r1 r2 r3) :=
  ⟨⟨finrank_SL3, su3AdjF_invariant, su3AdjD_invariant, su3Adj_f_d_linearly_independent⟩,
   ⟨posChiral5_card, so10Yukawa10_symm, so10Yukawa10_so55_invariant, so10Form3_so55_invariant, so10Form5_so55_invariant,
    so10Yukawa10_ne_zero, so10Yukawa120_ne_zero, so10Yukawa126_ne_zero, so10_16x16_decomp_arithmetic.1, so10_16x16_decomp_arithmetic.2.1, so10_16x16_decomp_arithmetic.2.2.1⟩,
   ⟨finrank_V27, finrank_e6Subalg, fun u v w => ⟨(e6Trilinear_symm u v w).1, (e6Trilinear_symm u v w).2.1⟩, e6Trilinear_e6Subalg_invariant, e6Trilinear_ne_zero⟩,
   factorHasTrilinearSingletGUT_extension_sound⟩

/-- Concrete witness sanity check verifying non-vanishing of all five trilinear Yukawa tensors. -/
example : su3AdjF sl3H12 sl3E12 sl3E21 = 2 ∧ su3AdjD sl3H8 sl3H8 sl3H8 = -12 ∧ (∃ ψ χ φ, so10Yukawa10 ψ χ φ ≠ 0) ∧
    so10Form3Bilin 0 1 2 (Pi.single posState00011 1) (Pi.single posState0 1) ≠ 0 ∧
    so10Form5Bilin 5 6 7 8 9 (Pi.single posState0 1) (Pi.single posState0 1) = -1 ∧ e6Trilinear (1, 0, 0) (1, 0, 0) (1, 0, 0) = 1 :=
  ⟨su3AdjF_witness_val, su3AdjD_witness_val, so10Yukawa10_ne_zero, so10Form3Bilin_012_ne_zero,
   by simp [so10Form5Bilin, so10Form5Mat_56789, dotProduct, Matrix.mulVec, Pi.single_apply], by rw [e6Trilinear_diag]; simp [e6CubicForm]⟩

end EverythingIsALie.Foundations.GUTTrilinearYukawaInvariants
