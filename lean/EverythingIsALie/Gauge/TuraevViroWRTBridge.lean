/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# General Modular Tensor Category WRT Surgery & Drinfeld-Center Factorization (`Z(C) = C ⊠ C̄`)

Establishes the general Witten–Reshetikhin–Turaev (WRT) linear-plumbing surgery calculus and
exact Drinfeld-center factorization for any self-dual modular tensor category with real symmetric
unitary modular `S`-matrix:

1. **Modular Data (`MTCModularData`) & Surgery Calculus:**
   Defines `TPow`, `surgeryTail`, `surgeryMatrix`, `wrt`, and genus-`g` `verlindeDim`. Proves
   exact `+1` Kirby stabilization `wrt [1] = chiralPhase * wrt []`, single-framing lens-space
   evaluation `wrt [p] = ∑_a S_{0,a}² θ_a^p`, `wrt [] = S_{0,0}`, and `wrt [0] = 1`.
2. **Drinfeld Center `Z(M) = M ⊠ M̄` (`drinfeldDouble`):**
   Constructs `drinfeldDouble M` with `chiralPhase = 1` (`c_- = 0`), proving:
   - `wrt_drinfeldDouble_eq_normSq`: `Z_WRT(Z(M); w) = ‖Z_WRT(M; w)‖²` for every surgery chain `w`,
   - `wrt_drinfeldDouble_framing_independent`: exact framing-phase cancellation `Z_WRT(Z(M); [1]) = Z_WRT(Z(M); S³)`,
   - `verlindeDim_drinfeldDouble`: `Z_WRT(Z(M); Σ_g × S¹) = (Z_WRT(M; Σ_g × S¹))²` for all `g`.
-/

namespace EverythingIsALie.Gauge.TuraevViro3D

open scoped Matrix BigOperators

/-- Modular data `(S, T)` of a self-dual modular tensor category with real symmetric unitary `S`. -/
structure MTCModularData (I : Type*) [Fintype I] [DecidableEq I] where
  unit : I
  S : Matrix I I ℂ
  twist : I → ℂ
  chiralPhase : ℂ
  S_symm : S.transpose = S
  S_star : ∀ a b : I, star (S a b) = S a b
  S_sq : S * S = 1
  twist_unit : twist unit = 1
  twist_unitary : ∀ a : I, twist a * star (twist a) = 1
  chiralPhase_unitary : chiralPhase * star chiralPhase = 1
  modular_ST3 : (S * Matrix.diagonal twist) ^ 3 = chiralPhase • (S * S)

namespace MTCModularData

/-- Kronecker product of two `I × I` complex matrices. -/
def kron {I : Type*} (A B : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun x y => A x.1 y.1 * B x.2 y.2

private lemma kron_mul {I : Type*} [Fintype I] (A₁ B₁ A₂ B₂ : Matrix I I ℂ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext x y; simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma kron_one {I : Type*} [DecidableEq I] : kron (1 : Matrix I I ℂ) 1 = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp only [kron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

private lemma map_star_mul {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

/-- Integer power `T^n = diag(θ_a^n)` of the modular `T`-matrix. -/
noncomputable def TPow {I : Type*} [Fintype I] [DecidableEq I] (M : MTCModularData I) (n : ℤ) :
    Matrix I I ℂ :=
  Matrix.diagonal fun a => M.twist a ^ n

/-- Tail factor `T^{w₁} S ⋯ T^{w_r} S` of a linear plumbing surgery matrix. -/
noncomputable def surgeryTail {I : Type*} [Fintype I] [DecidableEq I] (M : MTCModularData I) :
    List ℤ → Matrix I I ℂ
  | [] => 1
  | n :: ns => M.TPow n * M.S * surgeryTail M ns

/-- Continued-fraction surgery matrix `S T^{w₁} S ⋯ T^{w_r} S`. -/
noncomputable def surgeryMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (M : MTCModularData I) (w : List ℤ) : Matrix I I ℂ :=
  M.S * M.surgeryTail w

/-- Witten–Reshetikhin–Turaev invariant `Z_WRT(M; w) = (S T^{w₁} S ⋯ T^{w_r} S)_{0,0}`. -/
noncomputable def wrt {I : Type*} [Fintype I] [DecidableEq I]
    (M : MTCModularData I) (w : List ℤ) : ℂ :=
  M.surgeryMatrix w M.unit M.unit

/-- Genus-`g` Verlinde conformal-block dimension `Z_WRT(M; Σ_g × S¹) = ∑_a S_{0,a}^{2 - 2g}`. -/
noncomputable def verlindeDim {I : Type*} [Fintype I] [DecidableEq I]
    (M : MTCModularData I) (g : ℕ) : ℂ :=
  ∑ a : I, (M.S M.unit a) ^ (2 - 2 * (g : ℤ))

section Properties
variable {I : Type*} [Fintype I] [DecidableEq I] (M : MTCModularData I)

lemma twist_ne_zero (a : I) : M.twist a ≠ 0 := by
  intro h; have h1 := M.twist_unitary a; rw [h, zero_mul] at h1; exact zero_ne_one h1

lemma TPow_zero : M.TPow 0 = 1 := by ext a b; simp [TPow, Matrix.diagonal_apply, Matrix.one_apply]
lemma TPow_one : M.TPow 1 = Matrix.diagonal M.twist := by ext a b; simp [TPow, Matrix.diagonal_apply]

lemma TPow_add (m n : ℤ) : M.TPow (m + n) = M.TPow m * M.TPow n := by
  ext a b; simp only [TPow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · rw [zpow_add₀ (M.twist_ne_zero a)]
  · simp

lemma STS_pos : M.S * M.TPow 1 * M.S = M.chiralPhase • (M.TPow (-1) * M.S * M.TPow (-1)) := by
  have h1 := M.modular_ST3
  rw [M.S_sq, ← M.TPow_one, pow_succ, pow_two] at h1
  have hTmul : ∀ n : ℤ, M.TPow n * M.TPow (-n) = 1 := fun n => by
    rw [← M.TPow_add, add_neg_cancel, M.TPow_zero]
  have hinvT : M.TPow (-1) * M.TPow 1 = 1 := by simpa using hTmul (-1)
  calc M.S * M.TPow 1 * M.S
      = M.TPow (-1) * (M.TPow 1 * (M.S * M.TPow 1 * M.S)) * (M.TPow 1 * M.TPow (-1)) := by
          rw [hTmul 1, Matrix.mul_one, ← Matrix.mul_assoc, hinvT, Matrix.one_mul]
    _ = M.TPow (-1) * (M.S * ((M.S * M.TPow 1) * (M.S * M.TPow 1) * (M.S * M.TPow 1))) * M.TPow (-1) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc M.S M.S, M.S_sq, Matrix.one_mul]
    _ = M.TPow (-1) * (M.S * (M.chiralPhase • (1 : Matrix I I ℂ))) * M.TPow (-1) := by
          rw [h1]
    _ = M.chiralPhase • (M.TPow (-1) * M.S * M.TPow (-1)) := by
          simp [Matrix.mul_assoc]

/-- Exact `+1` Kirby stabilization `Z_WRT(M; [1]) = τ · Z_WRT(M; S³)` with framing phase `τ`. -/
theorem wrt_kirby_one : M.wrt [1] = M.chiralPhase * M.wrt [] := by
  unfold wrt surgeryMatrix
  simp only [surgeryTail, Matrix.mul_one]
  rw [← Matrix.mul_assoc, M.STS_pos, Matrix.smul_apply, smul_eq_mul]
  have hL : ∀ N : Matrix I I ℂ, (M.TPow (-1) * N) M.unit M.unit = N M.unit M.unit := fun N => by
    simp [TPow, Matrix.diagonal_mul, M.twist_unit]
  have hR : ∀ N : Matrix I I ℂ, (N * M.TPow (-1)) M.unit M.unit = N M.unit M.unit := fun N => by
    simp [TPow, Matrix.mul_diagonal, M.twist_unit]
  rw [Matrix.mul_assoc, hL, hR]

/-- Exact `-1` Kirby stabilization `Z_WRT(M; [-1]) = star τ · Z_WRT(M; S³)`. -/
theorem wrt_kirby_neg_one : M.wrt [-1] = star M.chiralPhase * M.wrt [] := by
  have hSstar : M.S.map star = M.S := by ext a b; exact M.S_star a b
  have hTstar : (M.TPow 1).map star = M.TPow (-1) := by
    ext a b; simp only [TPow, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs with h
    · simp [zpow_neg, inv_eq_of_mul_eq_one_right (M.twist_unitary a)]
    · simp
  have h1 : M.wrt [-1] = star (M.wrt [1]) := by
    unfold wrt surgeryMatrix
    simp only [surgeryTail, Matrix.mul_one, ← Matrix.mul_assoc]
    have hmat : M.S * M.TPow (-1) * M.S = (M.S * M.TPow 1 * M.S).map star := by
      rw [map_star_mul, map_star_mul, hSstar, hTstar]
    rw [hmat]; rfl
  rw [h1, M.wrt_kirby_one, star_mul']
  have h0 : star (M.wrt []) = M.wrt [] := by
    unfold wrt surgeryMatrix surgeryTail; simp [M.S_star]
  rw [h0]

/-- Single-framing lens-space formula `Z_WRT(M; L(p; 1)) = ∑_a S_{0,a}² θ_a^p`. -/
theorem wrt_lens_single (p : ℤ) : M.wrt [p] = ∑ a : I, (M.S M.unit a) ^ 2 * M.twist a ^ p := by
  unfold wrt surgeryMatrix
  simp only [surgeryTail, Matrix.mul_one, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsym : M.S a M.unit = M.S M.unit a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun M.S_symm M.unit) a
  have hdiag : (M.TPow p * M.S) a M.unit = M.twist a ^ p * M.S a M.unit := by
    simp [TPow, Matrix.diagonal_mul]
  rw [← Matrix.mul_apply, hdiag, hsym]; ring

theorem wrt_S3 : M.wrt [] = M.S M.unit M.unit := by simp [wrt, surgeryMatrix, surgeryTail]

theorem wrt_S1xS2 : M.wrt [0] = 1 := by
  unfold wrt surgeryMatrix
  simp only [surgeryTail, Matrix.mul_one]
  rw [M.TPow_zero, Matrix.one_mul, M.S_sq]; simp

/-- The non-anomalous Drinfeld center `Z(M) = M ⊠ M̄` (`chiralPhase = 1`, `c_- = 0`). -/
noncomputable def drinfeldDouble : MTCModularData (I × I) where
  unit := (M.unit, M.unit)
  S := kron M.S M.S
  twist := fun p => M.twist p.1 * star (M.twist p.2)
  chiralPhase := 1
  S_symm := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp only [Matrix.transpose_apply, kron, Matrix.of_apply]
    have h1 : M.S b₁ a₁ = M.S a₁ b₁ := by simpa [Matrix.transpose_apply] using congrFun (congrFun M.S_symm a₁) b₁
    have h2 : M.S b₂ a₂ = M.S a₂ b₂ := by simpa [Matrix.transpose_apply] using congrFun (congrFun M.S_symm a₂) b₂
    rw [h1, h2]
  S_star := fun a b => by simp only [kron, Matrix.of_apply, star_mul', M.S_star]
  S_sq := by rw [kron_mul, M.S_sq, kron_one]
  twist_unit := by simp [M.twist_unit]
  twist_unitary := fun ⟨a₁, a₂⟩ => by
    simp only [star_mul', star_star]
    calc M.twist a₁ * star (M.twist a₂) * (star (M.twist a₁) * M.twist a₂)
        = (M.twist a₁ * star (M.twist a₁)) * (M.twist a₂ * star (M.twist a₂)) := by ring
      _ = 1 := by rw [M.twist_unitary, M.twist_unitary, mul_one]
  chiralPhase_unitary := by simp
  modular_ST3 := by
    have hT : Matrix.diagonal (fun p : I × I => M.twist p.1 * star (M.twist p.2)) =
        kron (Matrix.diagonal M.twist) ((Matrix.diagonal M.twist).map star) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [kron, Matrix.of_apply, Matrix.diagonal_apply, Matrix.map_apply, Prod.mk.injEq]
      by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
    have hSstar : M.S.map star = M.S := by ext a b; exact M.S_star a b
    have hST3 : (M.S * Matrix.diagonal M.twist) ^ 3 = M.chiralPhase • (1 : Matrix I I ℂ) := by
      rw [M.modular_ST3, M.S_sq]
    have hST3c : (M.S * (Matrix.diagonal M.twist).map star) ^ 3 = star M.chiralPhase • (1 : Matrix I I ℂ) := by
      have hp := congrArg (fun N : Matrix I I ℂ => N.map star) hST3
      rw [pow_succ, pow_two, map_star_mul, map_star_mul, map_star_mul, hSstar] at hp
      rw [pow_succ, pow_two, hp]
      ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    rw [hT, kron_mul, pow_succ, pow_two, kron_mul, kron_mul, ← pow_two, ← pow_succ, ← pow_two, ← pow_succ,
      hST3, hST3c, kron_mul, M.S_sq, kron_one, one_smul]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [kron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
    · simp only [h1, h2, ↓reduceIte, mul_one, and_self]; exact M.chiralPhase_unitary
    all_goals simp [h1, h2]

/-- **Universal Drinfeld-Center Surgery Factorization:**
`Z_WRT(Z(M); w) = ‖Z_WRT(M; w)‖²` for every linear plumbing surgery chain `w : List ℤ`
(with exact cancellation of all chiral framing phases). -/
theorem wrt_drinfeldDouble_eq_normSq (w : List ℤ) :
    M.drinfeldDouble.wrt w = ((‖M.wrt w‖ ^ 2 : ℝ) : ℂ) := by
  have hSstar : M.S.map star = M.S := by ext a b; exact M.S_star a b
  have hTpow : ∀ n : ℤ, M.drinfeldDouble.TPow n = kron (M.TPow n) ((M.TPow n).map star) := fun n => by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [TPow, drinfeldDouble, kron, Matrix.of_apply, Matrix.diagonal_apply, Matrix.map_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
    · subst h1; subst h2; simp [mul_zpow, star_zpow₀]
    all_goals simp [h1, h2]
  have htail : ∀ l : List ℤ, M.drinfeldDouble.surgeryTail l = kron (M.surgeryTail l) ((M.surgeryTail l).map star) := by
    intro l
    induction l with
    | nil =>
      simp only [surgeryTail]
      have h1 : (1 : Matrix I I ℂ).map star = 1 := by
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [h1, kron_one]
    | cons n ns ih =>
      simp only [surgeryTail]
      rw [hTpow n, ih, show M.drinfeldDouble.S = kron M.S (M.S.map star) by rw [hSstar]; rfl,
        kron_mul, kron_mul, map_star_mul, map_star_mul]
  have hmat : M.drinfeldDouble.surgeryMatrix w = kron (M.surgeryMatrix w) ((M.surgeryMatrix w).map star) := by
    unfold surgeryMatrix
    rw [htail w, show M.drinfeldDouble.S = kron M.S (M.S.map star) by rw [hSstar]; rfl,
      kron_mul, map_star_mul]
  have hval : M.drinfeldDouble.wrt w = M.wrt w * star (M.wrt w) := by
    unfold wrt; rw [hmat]; rfl
  rw [hval, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Universal Drinfeld-Center Framing Independence:** `Z_WRT(Z(M); [±1]) = Z_WRT(Z(M); S³)`. -/
theorem wrt_drinfeldDouble_framing_independent :
    M.drinfeldDouble.wrt [1] = M.drinfeldDouble.wrt [] ∧
    M.drinfeldDouble.wrt [-1] = M.drinfeldDouble.wrt [] := by
  exact ⟨by rw [M.drinfeldDouble.wrt_kirby_one]; simp [drinfeldDouble],
         by rw [M.drinfeldDouble.wrt_kirby_neg_one]; simp [drinfeldDouble]⟩

/-- **Universal Drinfeld-Center Genus-`g` Verlinde Factorization:**
`Z_WRT(Z(M); Σ_g × S¹) = (Z_WRT(M; Σ_g × S¹))²` for every genus `g : ℕ`. -/
theorem verlindeDim_drinfeldDouble (g : ℕ) :
    M.drinfeldDouble.verlindeDim g = (M.verlindeDim g) ^ 2 := by
  unfold verlindeDim drinfeldDouble
  rw [sq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [kron, Matrix.of_apply, mul_zpow]

end Properties
end MTCModularData

end EverythingIsALie.Gauge.TuraevViro3D
