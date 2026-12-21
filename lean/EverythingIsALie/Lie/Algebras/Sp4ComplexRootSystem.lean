/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.Sp2Characters
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem
import Mathlib.Algebra.Lie.Classical

/-!
# Complex Symplectic Lie Algebra `sp(4, ℂ)`: Killing Form, Cartan Subalgebra, Root System, and `W(C₂)`

Establishes `Sp4C := LieAlgebra.Symplectic.sp (Fin 2) ℂ` as a Killing Lie algebra with diagonal
Cartan subalgebra `sp4CartanLie`, positive base `sp4PosBase = {ε₁ - ε₂, 2ε₂}`, half-sum
`weylRho sp4PosBase = 2ε₁ + ε₂`, and Weyl group identification `WeylC2 ≃ weylGroup`.
-/

namespace EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.CompactLie
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
noncomputable section

abbrev Sp4C := LieAlgebra.Symplectic.sp (Fin 2) ℂ
private abbrev Mat2S := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

/-! ### 1. Matrix Characterization, Chevalley Basis, and `[LieAlgebra.IsKilling ℂ Sp4C]` -/

private lemma sp4_mem_iff (M : Mat2S) : M ∈ Sp4C ↔ Mᵀ * Matrix.J (Fin 2) ℂ + Matrix.J (Fin 2) ℂ * M = 0 := by
  rw [Sp4C, Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]
private lemma sp4Mk_mem (A B C : Mat2C) (hB : Bᵀ = B) (hC : Cᵀ = C) : Matrix.fromBlocks A B C (-Aᵀ) ∈ Sp4C := by
  rw [sp4_mem_iff, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp [hB, hC, ← Matrix.fromBlocks_zero]
/-- Construct `fromBlocks A B C (-Aᵀ) ∈ sp(4, ℂ)` for symmetric `B, C`. -/
def sp4Mk (A B C : Mat2C) (hB : Bᵀ = B) (hC : Cᵀ = C) : Sp4C := ⟨Matrix.fromBlocks A B C (-Aᵀ), sp4Mk_mem A B C hB hC⟩
lemma sp4_entry_relations (X : Sp4C) :
    (∀ i j : Fin 2, X.val (Sum.inr i) (Sum.inr j) = -X.val (Sum.inl j) (Sum.inl i)) ∧
    (∀ i j : Fin 2, X.val (Sum.inl i) (Sum.inr j) = X.val (Sum.inl j) (Sum.inr i)) ∧
    (∀ i j : Fin 2, X.val (Sum.inr i) (Sum.inl j) = X.val (Sum.inr j) (Sum.inl i)) := by
  have h0 := (sp4_mem_iff X.val).mp X.2
  rw [← Matrix.fromBlocks_toBlocks X.val, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero] at h0
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero] at h0
  obtain ⟨hC, hAD, _, hB⟩ := Matrix.fromBlocks_inj.mp h0
  exact ⟨fun i j => by have h := congrFun (congrFun hAD i) j; simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] at h; linear_combination -h,
    fun i j => by have h := congrFun (congrFun hB j) i; simp [Matrix.toBlocks₁₂] at h; linear_combination -h,
    fun i j => by have h := congrFun (congrFun hC i) j; simp [Matrix.toBlocks₂₁] at h; linear_combination -h⟩
private def sp4Sym01 : Mat2C := Matrix.of ![![0, 1], ![1, 0]]
private lemma sp4Sym01_T : sp4Sym01ᵀ = sp4Sym01 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma single_diag_T (i : Fin 2) : (Matrix.single i i (1 : ℂ))ᵀ = Matrix.single i i 1 := by ext a b; simp [Matrix.single, and_comm]

/-- Standard 10 Chevalley basis elements of `Sp4C = sp(4, ℂ)`. -/
def sp4H (i : Fin 2) : Sp4C := sp4Mk (Matrix.single i i 1) 0 0 Matrix.transpose_zero Matrix.transpose_zero
def sp4E01 : Sp4C := sp4Mk (Matrix.single 0 1 1) 0 0 Matrix.transpose_zero Matrix.transpose_zero
def sp4E10 : Sp4C := sp4Mk (Matrix.single 1 0 1) 0 0 Matrix.transpose_zero Matrix.transpose_zero
def sp4B00 : Sp4C := sp4Mk 0 (Matrix.single 0 0 1) 0 (single_diag_T 0) Matrix.transpose_zero
def sp4C00 : Sp4C := sp4Mk 0 0 (Matrix.single 0 0 1) Matrix.transpose_zero (single_diag_T 0)
def sp4B11 : Sp4C := sp4Mk 0 (Matrix.single 1 1 1) 0 (single_diag_T 1) Matrix.transpose_zero
def sp4C11 : Sp4C := sp4Mk 0 0 (Matrix.single 1 1 1) Matrix.transpose_zero (single_diag_T 1)
def sp4B01 : Sp4C := sp4Mk 0 sp4Sym01 0 sp4Sym01_T Matrix.transpose_zero
def sp4C01 : Sp4C := sp4Mk 0 0 sp4Sym01 Matrix.transpose_zero sp4Sym01_T

lemma sp4_decomp (X : Sp4C) :
    X = X.val (Sum.inl 0) (Sum.inl 0) • sp4H 0 + X.val (Sum.inl 1) (Sum.inl 1) • sp4H 1 +
        X.val (Sum.inl 0) (Sum.inl 1) • sp4E01 + X.val (Sum.inl 1) (Sum.inl 0) • sp4E10 +
        X.val (Sum.inl 0) (Sum.inr 0) • sp4B00 + X.val (Sum.inr 0) (Sum.inl 0) • sp4C00 +
        X.val (Sum.inl 1) (Sum.inr 1) • sp4B11 + X.val (Sum.inr 1) (Sum.inl 1) • sp4C11 +
        X.val (Sum.inl 0) (Sum.inr 1) • sp4B01 + X.val (Sum.inr 0) (Sum.inl 1) • sp4C01 := by
  obtain ⟨hAD, hB, hC⟩ := sp4_entry_relations X
  apply Subtype.ext; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [sp4H, sp4E01, sp4E10, sp4B00, sp4C00, sp4B11, sp4C11, sp4B01, sp4C01, sp4Mk, sp4Sym01, Matrix.single, hAD, hB, hC]

private def sp4BasisVec : Fin 10 → Sp4C
  | ⟨0, _⟩ => sp4H 0 | ⟨1, _⟩ => sp4H 1 | ⟨2, _⟩ => sp4E01 | ⟨3, _⟩ => sp4E10 | ⟨4, _⟩ => sp4B00
  | ⟨5, _⟩ => sp4C00 | ⟨6, _⟩ => sp4B11 | ⟨7, _⟩ => sp4C11 | ⟨8, _⟩ => sp4B01 | ⟨9, _⟩ => sp4C01
private lemma sum_sp4BasisVec (c : Fin 10 → ℂ) : (∑ k : Fin 10, c k • sp4BasisVec k) =
    c 0 • sp4H 0 + c 1 • sp4H 1 + c 2 • sp4E01 + c 3 • sp4E10 + c 4 • sp4B00 +
    c 5 • sp4C00 + c 6 • sp4B11 + c 7 • sp4C11 + c 8 • sp4B01 + c 9 • sp4C01 := by
  simp [Fin.sum_univ_succ, sp4BasisVec, add_assoc]
private def sp4CoordEquiv : Sp4C ≃ₗ[ℂ] (Fin 10 → ℂ) where
  toFun X := ![X.val (Sum.inl 0) (Sum.inl 0), X.val (Sum.inl 1) (Sum.inl 1), X.val (Sum.inl 0) (Sum.inl 1),
    X.val (Sum.inl 1) (Sum.inl 0), X.val (Sum.inl 0) (Sum.inr 0), X.val (Sum.inr 0) (Sum.inl 0),
    X.val (Sum.inl 1) (Sum.inr 1), X.val (Sum.inr 1) (Sum.inl 1), X.val (Sum.inl 0) (Sum.inr 1), X.val (Sum.inr 0) (Sum.inl 1)]
  invFun c := ∑ k : Fin 10, c k • sp4BasisVec k
  left_inv X := by dsimp only; rw [sum_sp4BasisVec]; simpa using (sp4_decomp X).symm
  right_inv c := by
    dsimp only; rw [sum_sp4BasisVec]; ext k; fin_cases k <;>
      simp [sp4H, sp4E01, sp4E10, sp4B00, sp4C00, sp4B11, sp4C11, sp4B01, sp4C01, sp4Mk, sp4Sym01, Matrix.single]
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl

private def sp4Basis : Module.Basis (Fin 10) ℂ Sp4C := Basis.ofEquivFun sp4CoordEquiv
private lemma sp4Basis_eq (k : Fin 10) : sp4Basis k = sp4BasisVec k := by
  have hL : sp4Basis k = sp4CoordEquiv.symm (Pi.single k 1) := by
    apply sp4CoordEquiv.injective; rw [sp4CoordEquiv.apply_symm_apply]; ext j
    rw [sp4Basis, ← Basis.ofEquivFun_repr_apply, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]; simp [eq_comm]
  rw [hL]; change ∑ j : Fin 10, Pi.single (M := fun _ => ℂ) k (1 : ℂ) j • sp4BasisVec j = sp4BasisVec k
  rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne hjk]) (fun h => absurd (Finset.mem_univ _) h)]; simp
/-- Conjugate transpose preserves `Sp4C = sp(4, ℂ)`. -/
def sp4ConjTranspose (X : Sp4C) : Sp4C :=
  ⟨X.valᴴ, (sp4_mem_iff X.valᴴ).mpr <| by
    obtain ⟨hAD, hB, hC⟩ := sp4_entry_relations X
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two, hAD, hB, hC]⟩
private lemma sp4_ad_diag_entry (X Y Z : Sp4C) (r c : Fin 2 ⊕ Fin 2) :
    ⁅X, ⁅Y, Z⁆⁆.val r c =
      (∑ k, ∑ l, X.val r k * Y.val k l * Z.val l c) - (∑ k, ∑ l, X.val r k * Z.val k l * Y.val l c) -
      (∑ k, ∑ l, Y.val r k * Z.val k l * X.val l c) + (∑ k, ∑ l, Z.val r k * Y.val k l * X.val l c) := by
  change (X.val * (Y.val * Z.val - Z.val * Y.val) - (Y.val * Z.val - Z.val * Y.val) * X.val) r c = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, sub_mul, Finset.mul_sum, mul_assoc]; ring
private lemma sum_fin10 (f : Fin 10 → ℂ) :
    ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by simp [Fin.sum_univ_succ, add_assoc]

/-- Exact Killing form identity `killingForm ℂ Sp4C X Y = 6 * Tr(X * Y)`. -/
theorem sp4_killingForm_eq (X Y : Sp4C) : killingForm ℂ Sp4C X Y = 6 * Matrix.trace (X.val * Y.val) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ sp4Basis, Matrix.trace]
  obtain ⟨hXAD, hXB, hXC⟩ := sp4_entry_relations X; obtain ⟨hYAD, hYB, hYC⟩ := sp4_entry_relations Y
  have hdiag (k : Fin 10) : LinearMap.toMatrix sp4Basis sp4Basis (LieAlgebra.ad ℂ Sp4C X ∘ₗ LieAlgebra.ad ℂ Sp4C Y) k k =
      sp4CoordEquiv ⁅X, ⁅Y, sp4BasisVec k⁆⁆ k := by rw [LinearMap.toMatrix_apply, sp4Basis_eq, sp4Basis, Basis.ofEquivFun_repr_apply]; rfl
  simp_rw [Matrix.diag_apply, hdiag, sum_fin10]
  change ⁅X, ⁅Y, sp4H 0⁆⁆.val (Sum.inl 0) (Sum.inl 0) + ⁅X, ⁅Y, sp4H 1⁆⁆.val (Sum.inl 1) (Sum.inl 1) +
    ⁅X, ⁅Y, sp4E01⁆⁆.val (Sum.inl 0) (Sum.inl 1) + ⁅X, ⁅Y, sp4E10⁆⁆.val (Sum.inl 1) (Sum.inl 0) +
    ⁅X, ⁅Y, sp4B00⁆⁆.val (Sum.inl 0) (Sum.inr 0) + ⁅X, ⁅Y, sp4C00⁆⁆.val (Sum.inr 0) (Sum.inl 0) +
    ⁅X, ⁅Y, sp4B11⁆⁆.val (Sum.inl 1) (Sum.inr 1) + ⁅X, ⁅Y, sp4C11⁆⁆.val (Sum.inr 1) (Sum.inl 1) +
    ⁅X, ⁅Y, sp4B01⁆⁆.val (Sum.inl 0) (Sum.inr 1) + ⁅X, ⁅Y, sp4C01⁆⁆.val (Sum.inr 0) (Sum.inl 1) = _
  simp only [sp4_ad_diag_entry, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    sp4H, sp4E01, sp4E10, sp4B00, sp4C00, sp4B11, sp4C11, sp4B01, sp4C01, sp4Mk, sp4Sym01,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.single, Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_zero, mul_neg, neg_mul, hXAD, hXB, hXC, hYAD, hYB, hYC]
  ring

/-- `Sp4C = sp(4, ℂ)` satisfies Mathlib's `LieAlgebra.IsKilling ℂ Sp4C`. -/
instance sp4C_isKilling : LieAlgebra.IsKilling ℂ Sp4C := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have htr0 : Matrix.trace (A.val * A.valᴴ) = 0 := by
    have h0 := hA (sp4ConjTranspose A)
    rw [sp4_killingForm_eq, show (sp4ConjTranspose A).val = A.valᴴ from rfl, Matrix.trace_mul_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hre : ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin 2 ⊕ Fin 2, ‖A.val i j‖ ^ 2 = 0 := by
    have h0 : (Matrix.trace (A.val * A.valᴴ)).re = 0 := by rw [htr0]; rfl
    rw [Matrix.trace, Complex.re_sum] at h0; refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.conjTranspose_apply, show A.val i j * star (A.val i j) = ((‖A.val i j‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.mul_conj']; norm_cast]
      exact (Complex.ofReal_re _).symm
  apply Subtype.ext; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A.val a b‖).mp hre i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖A.val i b‖).mp hi j (Finset.mem_univ j)))

/-! ### 2. Diagonal Cartan Subalgebra, Eight Roots, Coroots, and Positive Base -/

/-- Diagonal Cartan subalgebra `sp4CartanLie ⊂ Sp4C`. -/
def sp4CartanLie : LieSubalgebra ℂ Sp4C where
  carrier := {H : Sp4C | ∀ a b : Fin 2 ⊕ Fin 2, a ≠ b → H.val a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy a b hab := by change x.val a b + y.val a b = 0; rw [hx a b hab, hy a b hab, add_zero]
  smul_mem' c {x} hx a b hab := by change c * x.val a b = 0; rw [hx a b hab, mul_zero]
  lie_mem' {x y} hx hy := by
    have h0 : ⁅x, y⁆ = 0 := Subtype.ext <| Matrix.ext fun a b => by
      change (x.val * y.val - y.val * x.val) a b = 0; simp only [Matrix.sub_apply, Matrix.mul_apply]
      by_cases hab : a = b
      · subst hab; rw [Finset.sum_eq_single a (fun k _ hka => by rw [hx a k hka.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single a (fun k _ hka => by rw [hy a k hka.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]; ring
      · rw [Finset.sum_eq_zero fun k _ => by by_cases hka : k = a <;> [ (subst hka; rw [hy k b hab, mul_zero]); rw [hx a k (Ne.symm hka), zero_mul] ],
          Finset.sum_eq_zero fun k _ => by by_cases hka : k = a <;> [ (subst hka; rw [hx k b hab, mul_zero]); rw [hy a k (Ne.symm hka), zero_mul] ], sub_self]
    rw [h0]; intro _ _ _; rfl

lemma sp4Cartan_decomp (H : sp4CartanLie) :
    (H : Sp4C) = H.1.val (Sum.inl 0) (Sum.inl 0) • sp4H 0 + H.1.val (Sum.inl 1) (Sum.inl 1) • sp4H 1 := by
  have h := sp4_decomp H.1; have hz := H.2
  rw [hz (Sum.inl 0) (Sum.inl 1) (by decide), hz (Sum.inl 1) (Sum.inl 0) (by decide),
    hz (Sum.inl 0) (Sum.inr 0) (by decide), hz (Sum.inr 0) (Sum.inl 0) (by decide),
    hz (Sum.inl 1) (Sum.inr 1) (by decide), hz (Sum.inr 1) (Sum.inl 1) (by decide),
    hz (Sum.inl 0) (Sum.inr 1) (by decide), hz (Sum.inr 0) (Sum.inl 1) (by decide)] at h; simpa using h
lemma sp4Cartan_val_eq_diagonal (H : sp4CartanLie) :
    H.1.val = Matrix.diagonal (Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i))) := by
  obtain ⟨hAD, _, _⟩ := sp4_entry_relations H.1
  ext a b; by_cases hab : a = b; · subst hab; rcases a with i | i <;> simp [hAD]
  · simp [H.2 a b hab, hab]
instance sp4CartanLie_isLieAbelian : IsLieAbelian sp4CartanLie :=
  ⟨fun x y => Subtype.ext <| Subtype.ext <| by
    change x.1.val * y.1.val - y.1.val * x.1.val = 0
    rw [sp4Cartan_val_eq_diagonal x, sp4Cartan_val_eq_diagonal y, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
    congr 1; ext a; ring⟩
def sp4CartanH (i : Fin 2) : sp4CartanLie :=
  ⟨sp4H i, fun a b hab => by rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all [sp4H, sp4Mk, Matrix.single]⟩
instance sp4CartanLie_isCartanSubalgebra : sp4CartanLie.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    let Hreg : sp4CartanLie := (2 : ℂ) • sp4CartanH 0 + sp4CartanH 1
    have hmem : ⁅z, (Hreg : Sp4C)⁆ ∈ sp4CartanLie := (LieSubalgebra.mem_normalizer_iff _ _).mp hz Hreg.1 Hreg.2
    have hreg_diag : Hreg.1.val = Matrix.diagonal (Sum.elim ![2, 1] ![-2, -1]) := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Hreg, sp4CartanH, sp4H, sp4Mk, Matrix.single]
    intro a b hab; have h0 : (z.val * Hreg.1.val - Hreg.1.val * z.val) a b = 0 := hmem a b hab
    rw [hreg_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h0
    have hne : Sum.elim (![2, 1] : Fin 2 → ℂ) ![-2, -1] b - Sum.elim (![2, 1] : Fin 2 → ℂ) ![-2, -1] a ≠ 0 := by
      rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp; try norm_num)
    exact (mul_eq_zero.mp (show (Sum.elim (![2, 1] : Fin 2 → ℂ) ![-2, -1] b - Sum.elim (![2, 1] : Fin 2 → ℂ) ![-2, -1] a) * z.val a b = 0 by linear_combination h0)).resolve_left hne
local instance sp4Root_decEq : DecidableEq sp4CartanLie.root := Classical.decEq _
/-- Weight functional `H ↦ c₁ * H_{inl 0, inl 0} + c₂ * H_{inl 1, inl 1}` on `sp4CartanLie`. -/
def sp4WtFun (c₁ c₂ : ℂ) : Module.Dual ℂ sp4CartanLie where
  toFun H := c₁ * H.1.val (Sum.inl 0) (Sum.inl 0) + c₂ * H.1.val (Sum.inl 1) (Sum.inl 1)
  map_add' _ _ := by change c₁ * (_ + _) + c₂ * (_ + _) = _; ring
  map_smul' _ _ := by simp only [RingHom.id_apply]; change c₁ * (_ * _) + c₂ * (_ * _) = _ * _; ring
@[simp] lemma sp4WtFun_H0 (c₁ c₂ : ℂ) : sp4WtFun c₁ c₂ (sp4CartanH 0) = c₁ := by simp [sp4WtFun, sp4CartanH, sp4H, sp4Mk, Matrix.single]
@[simp] lemma sp4WtFun_H1 (c₁ c₂ : ℂ) : sp4WtFun c₁ c₂ (sp4CartanH 1) = c₂ := by simp [sp4WtFun, sp4CartanH, sp4H, sp4Mk, Matrix.single]

private lemma sp4_cartan_bracket_aux (H : sp4CartanLie) (X : Sp4C) (c₁ c₂ : ℂ)
    (h : ∀ a b : Fin 2 ⊕ Fin 2,
      (Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i)) a -
       Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i)) b) * X.val a b =
      (c₁ * H.1.val (Sum.inl 0) (Sum.inl 0) + c₂ * H.1.val (Sum.inl 1) (Sum.inl 1)) * X.val a b) :
    ⁅(H : Sp4C), X⁆ = sp4WtFun c₁ c₂ H • X := by
  apply Subtype.ext; ext a b
  change (H.1.val * X.val - X.val * H.1.val) a b = (c₁ * H.1.val (Sum.inl 0) (Sum.inl 0) + c₂ * H.1.val (Sum.inl 1) (Sum.inl 1)) * X.val a b
  conv_lhs => rw [sp4Cartan_val_eq_diagonal H]
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; linear_combination h a b

lemma sp4_cartan_brackets (H : sp4CartanLie) :
    ⁅(H : Sp4C), sp4E01⁆ = sp4WtFun 1 (-1) H • sp4E01 ∧ ⁅(H : Sp4C), sp4E10⁆ = sp4WtFun (-1) 1 H • sp4E10 ∧
    ⁅(H : Sp4C), sp4B00⁆ = sp4WtFun 2 0 H • sp4B00 ∧ ⁅(H : Sp4C), sp4C00⁆ = sp4WtFun (-2) 0 H • sp4C00 ∧
    ⁅(H : Sp4C), sp4B11⁆ = sp4WtFun 0 2 H • sp4B11 ∧ ⁅(H : Sp4C), sp4C11⁆ = sp4WtFun 0 (-2) H • sp4C11 ∧
    ⁅(H : Sp4C), sp4B01⁆ = sp4WtFun 1 1 H • sp4B01 ∧ ⁅(H : Sp4C), sp4C01⁆ = sp4WtFun (-1) (-1) H • sp4C01 := by
  refine ⟨sp4_cartan_bracket_aux H sp4E01 1 (-1) ?_, sp4_cartan_bracket_aux H sp4E10 (-1) 1 ?_,
    sp4_cartan_bracket_aux H sp4B00 2 0 ?_, sp4_cartan_bracket_aux H sp4C00 (-2) 0 ?_,
    sp4_cartan_bracket_aux H sp4B11 0 2 ?_, sp4_cartan_bracket_aux H sp4C11 0 (-2) ?_,
    sp4_cartan_bracket_aux H sp4B01 1 1 ?_, sp4_cartan_bracket_aux H sp4C01 (-1) (-1) ?_⟩ <;>
    (intro a b; rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [sp4E01, sp4E10, sp4B00, sp4C00, sp4B11, sp4C11, sp4B01, sp4C01, sp4Mk, sp4Sym01, Matrix.single] <;> ring)

lemma sp4_mem_rootSpace {X : Sp4C} {c₁ c₂ : ℂ} (hbr : ∀ H : sp4CartanLie, ⁅(H : Sp4C), X⁆ = sp4WtFun c₁ c₂ H • X) :
    X ∈ rootSpace sp4CartanLie (⇑(sp4WtFun c₁ c₂)) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(H : Sp4C), X⁆ - sp4WtFun c₁ c₂ H • X = 0; rw [hbr H, sub_self]⟩

private def mkSp4Root (c₁ c₂ : ℂ) (X : Sp4C) (hX : X ≠ 0)
    (hbr : ∀ H : sp4CartanLie, ⁅(H : Sp4C), X⁆ = sp4WtFun c₁ c₂ H • X) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) : sp4CartanLie.root :=
  ⟨⟨⇑(sp4WtFun c₁ c₂), fun hbot => hX (by have hm := sp4_mem_rootSpace hbr; rw [rootSpace, hbot] at hm; simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; intro h0
      rcases hne with h1 | h2
      · have h := congrFun h0 (sp4CartanH 0); simp at h; exact h1 h
      · have h := congrFun h0 (sp4CartanH 1); simp at h; exact h2 h⟩

lemma sp4Gen_ne_zero :
    sp4E01 ≠ 0 ∧ sp4E10 ≠ 0 ∧ sp4B00 ≠ 0 ∧ sp4C00 ≠ 0 ∧ sp4B11 ≠ 0 ∧ sp4C11 ≠ 0 ∧ sp4B01 ≠ 0 ∧ sp4C01 ≠ 0 := by
  have nz (X : Sp4C) (i j : Fin 2 ⊕ Fin 2) (h : X.val i j ≠ 0) : X ≠ 0 := fun h0 => h (by rw [h0]; rfl)
  exact ⟨nz _ (Sum.inl 0) (Sum.inl 1) (by simp [sp4E01, sp4Mk, Matrix.single]),
    nz _ (Sum.inl 1) (Sum.inl 0) (by simp [sp4E10, sp4Mk, Matrix.single]),
    nz _ (Sum.inl 0) (Sum.inr 0) (by simp [sp4B00, sp4Mk, Matrix.single]),
    nz _ (Sum.inr 0) (Sum.inl 0) (by simp [sp4C00, sp4Mk, Matrix.single]),
    nz _ (Sum.inl 1) (Sum.inr 1) (by simp [sp4B11, sp4Mk, Matrix.single]),
    nz _ (Sum.inr 1) (Sum.inl 1) (by simp [sp4C11, sp4Mk, Matrix.single]),
    nz _ (Sum.inl 0) (Sum.inr 1) (by simp [sp4B01, sp4Mk, sp4Sym01]),
    nz _ (Sum.inr 0) (Sum.inl 1) (by simp [sp4C01, sp4Mk, sp4Sym01])⟩

/-- The eight roots of `sp(4, ℂ)`. -/
def sp4RtDiffPos : sp4CartanLie.root := mkSp4Root 1 (-1) sp4E01 sp4Gen_ne_zero.1 (fun H => (sp4_cartan_brackets H).1) (Or.inl one_ne_zero)
def sp4RtDiffNeg : sp4CartanLie.root := mkSp4Root (-1) 1 sp4E10 sp4Gen_ne_zero.2.1 (fun H => (sp4_cartan_brackets H).2.1) (Or.inl (by norm_num))
def sp4RtLong0Pos : sp4CartanLie.root := mkSp4Root 2 0 sp4B00 sp4Gen_ne_zero.2.2.1 (fun H => (sp4_cartan_brackets H).2.2.1) (Or.inl two_ne_zero)
def sp4RtLong0Neg : sp4CartanLie.root := mkSp4Root (-2) 0 sp4C00 sp4Gen_ne_zero.2.2.2.1 (fun H => (sp4_cartan_brackets H).2.2.2.1) (Or.inl (by norm_num))
def sp4RtLong1Pos : sp4CartanLie.root := mkSp4Root 0 2 sp4B11 sp4Gen_ne_zero.2.2.2.2.1 (fun H => (sp4_cartan_brackets H).2.2.2.2.1) (Or.inr two_ne_zero)
def sp4RtLong1Neg : sp4CartanLie.root := mkSp4Root 0 (-2) sp4C11 sp4Gen_ne_zero.2.2.2.2.2.1 (fun H => (sp4_cartan_brackets H).2.2.2.2.2.1) (Or.inr (by norm_num))
def sp4RtSumPos : sp4CartanLie.root := mkSp4Root 1 1 sp4B01 sp4Gen_ne_zero.2.2.2.2.2.2.1 (fun H => (sp4_cartan_brackets H).2.2.2.2.2.2.1) (Or.inl one_ne_zero)
def sp4RtSumNeg : sp4CartanLie.root := mkSp4Root (-1) (-1) sp4C01 sp4Gen_ne_zero.2.2.2.2.2.2.2 (fun H => (sp4_cartan_brackets H).2.2.2.2.2.2.2) (Or.inl (by norm_num))

private lemma sp4_triple_brackets :
    ⁅sp4E01, sp4E10⁆ = (sp4CartanH 0 - sp4CartanH 1 : Sp4C) ∧ ⁅sp4B00, sp4C00⁆ = (sp4CartanH 0 : Sp4C) ∧
    ⁅sp4B11, sp4C11⁆ = (sp4CartanH 1 : Sp4C) ∧ ⁅sp4B01, sp4C01⁆ = (sp4CartanH 0 + sp4CartanH 1 : Sp4C) := by
  have hb (B C : Mat2C) : Matrix.fromBlocks (0 : Mat2C) B 0 (-(0 : Mat2C)ᵀ) * Matrix.fromBlocks 0 0 C (-(0 : Mat2C)ᵀ) -
      Matrix.fromBlocks 0 0 C (-(0 : Mat2C)ᵀ) * Matrix.fromBlocks 0 B 0 (-(0 : Mat2C)ᵀ) = Matrix.fromBlocks (B * C) 0 0 (-(C * B)) := by
    rw [Matrix.transpose_zero, neg_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]; simp
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · dsimp only [sp4E01, sp4E10, sp4CartanH, sp4H, sp4Mk]; change _ * _ - _ * _ = _ - _
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single])
  · dsimp only [sp4B00, sp4C00, sp4CartanH, sp4H, sp4Mk]; change _ * _ - _ * _ = _
    rw [hb]; congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single])
  · dsimp only [sp4B11, sp4C11, sp4CartanH, sp4H, sp4Mk]; change _ * _ - _ * _ = _
    rw [hb]; congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single])
  · dsimp only [sp4B01, sp4C01, sp4CartanH, sp4H, sp4Mk]; change _ * _ - _ * _ = _ + _
    rw [hb, Matrix.fromBlocks_add]; congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sp4Sym01, Matrix.single])

private lemma sp4_coroot_pair {r₁ r₂ : sp4CartanLie.root} {h : sp4CartanLie} {e f : Sp4C}
    (he : e ∈ rootSpace sp4CartanLie r₁.1) (hf : f ∈ rootSpace sp4CartanLie r₂.1)
    (hr : (-(r₁.1 : sp4CartanLie → ℂ)) = r₂.1) (hne : (h : Sp4C) ≠ 0) (hef : ⁅e, f⁆ = (h : Sp4C))
    (hhe : ⁅(h : Sp4C), e⁆ = (2 : ℕ) • e) (hhf : ⁅(h : Sp4C), f⁆ = -((2 : ℕ) • f)) :
    IsKilling.coroot r₁.1 = h ∧ IsKilling.coroot r₂.1 = -h := by
  have ht1 : IsSl2Triple (h : Sp4C) e f := ⟨hne, hef, hhe, hhf⟩
  have ht2 : IsSl2Triple (-(h : Sp4C)) f e :=
    ⟨by simpa using hne, by rw [← lie_skew, hef], by rw [neg_lie, hhf, neg_neg], by rw [neg_lie, hhe]⟩
  exact ⟨Subtype.ext (ht1.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₁) he (hr ▸ hf)).symm,
    Subtype.ext (ht2.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₂) hf (by rw [← hr, neg_neg]; exact he)).symm⟩

private lemma sp4_neg_wt (c₁ c₂ : ℂ) : (-(⇑(sp4WtFun c₁ c₂) : sp4CartanLie → ℂ)) = ⇑(sp4WtFun (-c₁) (-c₂)) := by funext H; simp [sp4WtFun]; ring
private lemma sp4_coroot_diff : IsKilling.coroot sp4RtDiffPos.1 = sp4CartanH 0 - sp4CartanH 1 ∧ IsKilling.coroot sp4RtDiffNeg.1 = -(sp4CartanH 0 - sp4CartanH 1) :=
  sp4_coroot_pair (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).1) (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.1)
    (by simpa [sp4RtDiffPos, sp4RtDiffNeg, mkSp4Root] using sp4_neg_wt 1 (-1))
    (fun h => by have := congrArg (fun M : Sp4C => M.val (Sum.inl 0) (Sum.inl 0)) h; simp [sp4CartanH, sp4H, sp4Mk, Matrix.single] at this) sp4_triple_brackets.1
    (by rw [(sp4_cartan_brackets _).1, ← Nat.cast_smul_eq_nsmul ℂ, map_sub, sp4WtFun_H0, sp4WtFun_H1]; norm_num)
    (by rw [(sp4_cartan_brackets _).2.1, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_sub, sp4WtFun_H0, sp4WtFun_H1]; norm_num)
private lemma sp4_coroot_long0 : IsKilling.coroot sp4RtLong0Pos.1 = sp4CartanH 0 ∧ IsKilling.coroot sp4RtLong0Neg.1 = -sp4CartanH 0 :=
  sp4_coroot_pair (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.1) (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.1)
    (by simpa [sp4RtLong0Pos, sp4RtLong0Neg, mkSp4Root] using sp4_neg_wt 2 0)
    (fun h => by have := congrArg (fun M : Sp4C => M.val (Sum.inl 0) (Sum.inl 0)) h; simp [sp4CartanH, sp4H, sp4Mk, Matrix.single] at this) sp4_triple_brackets.2.1
    (by rw [(sp4_cartan_brackets _).2.2.1, ← Nat.cast_smul_eq_nsmul ℂ, sp4WtFun_H0]; norm_num)
    (by rw [(sp4_cartan_brackets _).2.2.2.1, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, sp4WtFun_H0]; norm_num)
private lemma sp4_coroot_long1 : IsKilling.coroot sp4RtLong1Pos.1 = sp4CartanH 1 ∧ IsKilling.coroot sp4RtLong1Neg.1 = -sp4CartanH 1 :=
  sp4_coroot_pair (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.1) (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.2.1)
    (by simpa [sp4RtLong1Pos, sp4RtLong1Neg, mkSp4Root] using sp4_neg_wt 0 2)
    (fun h => by have := congrArg (fun M : Sp4C => M.val (Sum.inl 1) (Sum.inl 1)) h; simp [sp4CartanH, sp4H, sp4Mk, Matrix.single] at this) sp4_triple_brackets.2.2.1
    (by rw [(sp4_cartan_brackets _).2.2.2.2.1, ← Nat.cast_smul_eq_nsmul ℂ, sp4WtFun_H1]; norm_num)
    (by rw [(sp4_cartan_brackets _).2.2.2.2.2.1, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, sp4WtFun_H1]; norm_num)
private lemma sp4_coroot_sum : IsKilling.coroot sp4RtSumPos.1 = sp4CartanH 0 + sp4CartanH 1 ∧ IsKilling.coroot sp4RtSumNeg.1 = -(sp4CartanH 0 + sp4CartanH 1) :=
  sp4_coroot_pair (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.2.2.1) (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.2.2.2)
    (by simpa [sp4RtSumPos, sp4RtSumNeg, mkSp4Root] using sp4_neg_wt 1 1)
    (fun h => by have := congrArg (fun M : Sp4C => M.val (Sum.inl 0) (Sum.inl 0)) h; simp [sp4CartanH, sp4H, sp4Mk, Matrix.single] at this) sp4_triple_brackets.2.2.2
    (by rw [(sp4_cartan_brackets _).2.2.2.2.2.2.1, ← Nat.cast_smul_eq_nsmul ℂ, map_add, sp4WtFun_H0, sp4WtFun_H1]; norm_num)
    (by rw [(sp4_cartan_brackets _).2.2.2.2.2.2.2, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_add, sp4WtFun_H0, sp4WtFun_H1]; norm_num)
private lemma sp4_rootSystem_coroot (x : sp4CartanLie.root) :
    (IsKilling.rootSystem sp4CartanLie).coroot x = IsKilling.coroot x.1 := rfl

lemma sp4Root_cases (α : sp4CartanLie.root) :
    α = sp4RtDiffPos ∨ α = sp4RtDiffNeg ∨ α = sp4RtLong0Pos ∨ α = sp4RtLong0Neg ∨
    α = sp4RtLong1Pos ∨ α = sp4RtLong1Neg ∨ α = sp4RtSumPos ∨ α = sp4RtSumNeg := by
  by_contra hnot; push Not at hnot; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hnot
  have hne (r : sp4CartanLie.root) (hr : α ≠ r) : (r.1 : sp4CartanLie → ℂ) ≠ (α.1 : sp4CartanLie → ℂ) :=
    fun heq => hr (Subtype.ext (by ext H; exact (congrFun heq H).symm))
  have h0ne : (0 : sp4CartanLie → ℂ) ≠ (α.1 : sp4CartanLie → ℂ) := fun heq => LieSubalgebra.isNonZero_coe_root α (by ext H; exact (congrFun heq H).symm)
  set U := ⨆ (χ : sp4CartanLie → ℂ) (_ : χ ≠ (α.1 : sp4CartanLie → ℂ)), genWeightSpace Sp4C χ
  have hHmem (i : Fin 2) : sp4H i ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne
    ((mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : Sp4C), sp4H i⁆ - (0 : ℂ) • sp4H i = 0; rw [zero_smul, sub_zero]
      exact congrArg Subtype.val (trivial_lie_zero sp4CartanLie sp4CartanLie H (sp4CartanH i))⟩))
  have hRmem {r : sp4CartanLie.root} {X : Sp4C} (hr : α ≠ r) (hX : X ∈ rootSpace sp4CartanLie r.1) : X ∈ U :=
    LieSubmodule.mem_iSup_of_mem r.1 (LieSubmodule.mem_iSup_of_mem (hne r hr) hX)
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => by
    rw [sp4_decomp X]
    exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem
      (U.smul_mem _ (hHmem 0)) (U.smul_mem _ (hHmem 1)))
      (U.smul_mem _ (hRmem h1 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).1))))
      (U.smul_mem _ (hRmem h2 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.1))))
      (U.smul_mem _ (hRmem h3 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.1))))
      (U.smul_mem _ (hRmem h4 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.1))))
      (U.smul_mem _ (hRmem h5 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.1))))
      (U.smul_mem _ (hRmem h6 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.2.1))))
      (U.smul_mem _ (hRmem h7 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.2.2.1))))
      (U.smul_mem _ (hRmem h8 (sp4_mem_rootSpace fun H => (sp4_cartan_brackets H).2.2.2.2.2.2.2)))
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ sp4CartanLie Sp4C (α.1 : sp4CartanLie → ℂ)
  change Disjoint (genWeightSpace Sp4C (α.1 : sp4CartanLie → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

private lemma sp4RtDiffPos_ne_Long1Pos : sp4RtDiffPos ≠ sp4RtLong1Pos := fun h => by
  have hv := congrFun (congrArg (fun x : sp4CartanLie.root => (x.1 : sp4CartanLie → ℂ)) h) (sp4CartanH 0)
  change sp4WtFun 1 (-1) (sp4CartanH 0) = sp4WtFun 0 2 (sp4CartanH 0) at hv; simp at hv

private lemma linearIndepOn_pair_of_dual {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℂ M]
    {a b : ι} (hab : a ≠ b) (v : ι → M) (f₀ f₁ : Module.Dual ℂ M)
    (h0a : f₀ (v a) = 1) (h0b : f₀ (v b) = 0) (h1b : f₁ (v b) ≠ 0) :
    LinearIndepOn ℂ v ({a, b} : Finset ι) := by
  rw [linearIndepOn_iff']; intro s c hs hsum r hr
  have hev (f : Module.Dual ℂ M) : (if a ∈ s then c a * f (v a) else 0) + (if b ∈ s then c b * f (v b) else 0) = 0 := by
    have h0 : ∑ x ∈ s, c x * f (v x) = 0 := by
      have := congrArg f hsum; rw [map_sum, map_zero] at this; simpa only [map_smul, smul_eq_mul] using this
    have hsub : ∑ x ∈ ({a, b} : Finset ι), (if x ∈ s then c x * f (v x) else 0) = 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]; exact h0
    rwa [Finset.sum_pair hab] at hsub
  have h0 := hev f₀; rw [h0a, h0b, mul_one, mul_zero, ite_self, add_zero] at h0
  have h1 := hev f₁
  rcases Finset.mem_insert.mp (hs hr) with rfl | hr2
  · rwa [if_pos hr] at h0
  · rw [Finset.mem_singleton.mp hr2] at hr ⊢; rw [if_pos hr] at h1
    by_cases ha : a ∈ s
    · rw [if_pos ha] at h0 h1; rw [h0, zero_mul, zero_add] at h1; exact (mul_eq_zero.mp h1).resolve_right h1b
    · rw [if_neg ha, zero_add] at h1; exact (mul_eq_zero.mp h1).resolve_right h1b

private lemma sp4PosBase_indep_root :
    LinearIndepOn ℂ (IsKilling.rootSystem sp4CartanLie).root ({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root) :=
  linearIndepOn_pair_of_dual sp4RtDiffPos_ne_Long1Pos _
    (Module.Dual.eval ℂ sp4CartanLie (sp4CartanH 0)) (Module.Dual.eval ℂ sp4CartanLie (sp4CartanH 1))
    (by change sp4WtFun 1 (-1) (sp4CartanH 0) = 1; simp)
    (by change sp4WtFun 0 2 (sp4CartanH 0) = 0; simp)
    (by change sp4WtFun 0 2 (sp4CartanH 1) ≠ 0; simp)

private lemma sp4PosBase_indep_coroot :
    LinearIndepOn ℂ (IsKilling.rootSystem sp4CartanLie).coroot ({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root) :=
  linearIndepOn_pair_of_dual sp4RtDiffPos_ne_Long1Pos _ (sp4WtFun 1 0) (sp4WtFun 0 1)
    (by rw [sp4_rootSystem_coroot, sp4_coroot_diff.1, map_sub, sp4WtFun_H0, sp4WtFun_H1]; norm_num)
    (by rw [sp4_rootSystem_coroot, sp4_coroot_long1.1, sp4WtFun_H1])
    (by rw [sp4_rootSystem_coroot, sp4_coroot_long1.1, sp4WtFun_H1]; exact one_ne_zero)

private lemma sp4PosBase_root_mem (α : sp4CartanLie.root) :
    (IsKilling.rootSystem sp4CartanLie).root α ∈ AddSubmonoid.closure ((IsKilling.rootSystem sp4CartanLie).root '' ↑({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root)) ∨
    -(IsKilling.rootSystem sp4CartanLie).root α ∈ AddSubmonoid.closure ((IsKilling.rootSystem sp4CartanLie).root '' ↑({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root)) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem sp4CartanLie).root '' ↑({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root))
  have h1 : (IsKilling.rootSystem sp4CartanLie).root sp4RtDiffPos ∈ S := AddSubmonoid.subset_closure ⟨sp4RtDiffPos, by simp, rfl⟩
  have h2 : (IsKilling.rootSystem sp4CartanLie).root sp4RtLong1Pos ∈ S := AddSubmonoid.subset_closure ⟨sp4RtLong1Pos, by simp, rfl⟩
  have hsum : (IsKilling.rootSystem sp4CartanLie).root sp4RtSumPos =
      (IsKilling.rootSystem sp4CartanLie).root sp4RtDiffPos + (IsKilling.rootSystem sp4CartanLie).root sp4RtLong1Pos :=
    LinearMap.ext fun H => by change sp4WtFun 1 1 H = sp4WtFun 1 (-1) H + sp4WtFun 0 2 H; simp [sp4WtFun]; ring
  have hlong0 : (IsKilling.rootSystem sp4CartanLie).root sp4RtLong0Pos =
      (IsKilling.rootSystem sp4CartanLie).root sp4RtDiffPos + (IsKilling.rootSystem sp4CartanLie).root sp4RtDiffPos +
      (IsKilling.rootSystem sp4CartanLie).root sp4RtLong1Pos :=
    LinearMap.ext fun H => by change sp4WtFun 2 0 H = sp4WtFun 1 (-1) H + sp4WtFun 1 (-1) H + sp4WtFun 0 2 H; simp [sp4WtFun]; ring
  rcases sp4Root_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl h1
  · exact Or.inr (by convert h1 using 1; exact LinearMap.ext fun H => by change -sp4WtFun (-1) 1 H = sp4WtFun 1 (-1) H; simp [sp4WtFun]; ring)
  · exact Or.inl (by rw [hlong0]; exact S.add_mem (S.add_mem h1 h1) h2)
  · exact Or.inr (by convert S.add_mem (S.add_mem h1 h1) h2 using 1; rw [← hlong0]; exact LinearMap.ext fun H => by change -sp4WtFun (-2) 0 H = sp4WtFun 2 0 H; simp [sp4WtFun])
  · exact Or.inl h2
  · exact Or.inr (by convert h2 using 1; exact LinearMap.ext fun H => by change -sp4WtFun 0 (-2) H = sp4WtFun 0 2 H; simp [sp4WtFun])
  · exact Or.inl (by rw [hsum]; exact S.add_mem h1 h2)
  · exact Or.inr (by convert S.add_mem h1 h2 using 1; rw [← hsum]; exact LinearMap.ext fun H => by change -sp4WtFun (-1) (-1) H = sp4WtFun 1 1 H; simp [sp4WtFun]; ring)

private lemma sp4PosBase_coroot_mem (α : sp4CartanLie.root) :
    (IsKilling.rootSystem sp4CartanLie).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem sp4CartanLie).coroot '' ↑({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root)) ∨
    -(IsKilling.rootSystem sp4CartanLie).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem sp4CartanLie).coroot '' ↑({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root)) := by
  set S := AddSubmonoid.closure ((IsKilling.rootSystem sp4CartanLie).coroot '' ↑({sp4RtDiffPos, sp4RtLong1Pos} : Finset sp4CartanLie.root))
  have h1 : sp4CartanH 0 - sp4CartanH 1 ∈ S := by
    have hm : IsKilling.coroot sp4RtDiffPos.1 ∈ S := AddSubmonoid.subset_closure ⟨sp4RtDiffPos, by simp, rfl⟩
    rwa [sp4_coroot_diff.1] at hm
  have h2 : sp4CartanH 1 ∈ S := by
    have hm : IsKilling.coroot sp4RtLong1Pos.1 ∈ S := AddSubmonoid.subset_closure ⟨sp4RtLong1Pos, by simp, rfl⟩
    rwa [sp4_coroot_long1.1] at hm
  have h0 : sp4CartanH 0 ∈ S := by simpa using S.add_mem h1 h2
  rcases sp4Root_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by change IsKilling.coroot sp4RtDiffPos.1 ∈ S; rw [sp4_coroot_diff.1]; exact h1)
  · exact Or.inr (by change -IsKilling.coroot sp4RtDiffNeg.1 ∈ S; rw [sp4_coroot_diff.2, neg_neg]; exact h1)
  · exact Or.inl (by change IsKilling.coroot sp4RtLong0Pos.1 ∈ S; rw [sp4_coroot_long0.1]; exact h0)
  · exact Or.inr (by change -IsKilling.coroot sp4RtLong0Neg.1 ∈ S; rw [sp4_coroot_long0.2, neg_neg]; exact h0)
  · exact Or.inl (by change IsKilling.coroot sp4RtLong1Pos.1 ∈ S; rw [sp4_coroot_long1.1]; exact h2)
  · exact Or.inr (by change -IsKilling.coroot sp4RtLong1Neg.1 ∈ S; rw [sp4_coroot_long1.2, neg_neg]; exact h2)
  · exact Or.inl (by change IsKilling.coroot sp4RtSumPos.1 ∈ S; rw [sp4_coroot_sum.1]; exact S.add_mem h0 h2)
  · exact Or.inr (by change -IsKilling.coroot sp4RtSumNeg.1 ∈ S; rw [sp4_coroot_sum.2, neg_neg]; exact S.add_mem h0 h2)

/-- Standard positive base `{ε₁ - ε₂, 2ε₂}` of `IsKilling.rootSystem sp4CartanLie`. -/
def sp4PosBase : (IsKilling.rootSystem sp4CartanLie).Base where
  support := {sp4RtDiffPos, sp4RtLong1Pos}
  linearIndepOn_root := sp4PosBase_indep_root
  linearIndepOn_coroot := sp4PosBase_indep_coroot
  root_mem_or_neg_mem := sp4PosBase_root_mem
  coroot_mem_or_neg_mem := sp4PosBase_coroot_mem

/-! ### 3. Half-Sum of Positive Roots `ρ = 2ε₁ + ε₂` and `W(C₂)` Weyl Group Identification -/

/-- Half-sum of positive roots of `sp(4, ℂ)` is `2ε₁ + ε₂`. -/
theorem weylRho_sp4_eq : weylRho sp4PosBase = sp4WtFun 2 1 := by
  refine sp4PosBase.flip.toWeightBasis.ext fun i => ?_
  rw [RootPairing.Base.toWeightBasis_apply]
  have hi : i.1 ∈ sp4PosBase.support := by simpa [RootPairing.Base.flip_support] using i.2
  change (IsKilling.rootSystem sp4CartanLie).toLinearMap (weylRho sp4PosBase) ((IsKilling.rootSystem sp4CartanLie).coroot i.1) = _
  rw [weylRho_pairing_simple (b := sp4PosBase) hi]
  rcases Finset.mem_insert.mp hi with h1 | h2
  · rw [h1]; change (1 : ℂ) = sp4WtFun 2 1 (IsKilling.coroot sp4RtDiffPos.1); rw [sp4_coroot_diff.1, map_sub, sp4WtFun_H0, sp4WtFun_H1]; norm_num
  · rw [Finset.mem_singleton.mp h2]; change (1 : ℂ) = sp4WtFun 2 1 (IsKilling.coroot sp4RtLong1Pos.1); rw [sp4_coroot_long1.1, sp4WtFun_H1]

private def sp4WeylToW : WeylC2 → (IsKilling.rootSystem sp4CartanLie).weylGroup
  | (false, false, false) => 1
  | (false, true, false) => weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos
  | (false, false, true) => weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos
  | (true, false, true) => weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos
  | (false, true, true) => weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos
  | (true, false, false) => weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos
  | (true, true, true) => weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos
  | (true, true, false) => weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos * weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos

private lemma sp4WeylToW_actC (w : WeylC2) (c₁ c₂ : ℂ) :
    (sp4WeylToW w) • sp4WtFun c₁ c₂ =
      sp4WtFun ((if w.1 then -1 else 1) * (if w.2.2 then c₂ else c₁)) ((if w.2.1 then -1 else 1) * (if w.2.2 then c₁ else c₂)) := by
  have hr₁ (a b : ℂ) : (weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtDiffPos) • sp4WtFun a b = sp4WtFun b a := LinearMap.ext fun H => by
    change (sp4WtFun a b - sp4WtFun a b (IsKilling.coroot sp4RtDiffPos.1) • sp4WtFun 1 (-1)) H = sp4WtFun b a H
    rw [sp4_coroot_diff.1, map_sub, sp4WtFun_H0, sp4WtFun_H1]; simp [sp4WtFun]; ring
  have hr₂ (a b : ℂ) : (weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) sp4RtLong1Pos) • sp4WtFun a b = sp4WtFun a (-b) := LinearMap.ext fun H => by
    change (sp4WtFun a b - sp4WtFun a b (IsKilling.coroot sp4RtLong1Pos.1) • sp4WtFun 0 2) H = sp4WtFun a (-b) H
    rw [sp4_coroot_long1.1, sp4WtFun_H1]; simp [sp4WtFun]; ring
  rcases w with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> simp [sp4WeylToW, mul_smul, hr₁, hr₂]

private lemma sp4Weyl_ext {u v : (IsKilling.rootSystem sp4CartanLie).weylGroup}
    (h : ∀ c₁ c₂ : ℂ, u • sp4WtFun c₁ c₂ = v • sp4WtFun c₁ c₂) : u = v :=
  Subtype.ext <| RootPairing.Equiv.weightHom_injective (IsKilling.rootSystem sp4CartanLie) <| LinearEquiv.ext fun μ => by
    have hspan : μ = sp4WtFun (μ (sp4CartanH 0)) (μ (sp4CartanH 1)) := LinearMap.ext fun H => by
      have hH : H = H.1.val (Sum.inl 0) (Sum.inl 0) • sp4CartanH 0 + H.1.val (Sum.inl 1) (Sum.inl 1) • sp4CartanH 1 := Subtype.ext (sp4Cartan_decomp H)
      conv_lhs => rw [hH, map_add, map_smul, map_smul]
      simp [sp4WtFun, mul_comm]
    rw [hspan]; exact h _ _

private lemma sp4WeylToW_mul_mem (u v : WeylC2) : ∃ w : WeylC2, sp4WeylToW w = sp4WeylToW u * sp4WeylToW v := by
  let c1 : Bool := if u.2.2 then xor u.1 v.2.1 else xor u.1 v.1
  let c2 : Bool := if u.2.2 then xor u.2.1 v.1 else xor u.2.1 v.2.1
  let c3 : Bool := xor u.2.2 v.2.2
  have hxor (p q : Bool) : (if xor p q then (-1 : ℂ) else 1) = (if p then -1 else 1) * (if q then -1 else 1) := by cases p <;> cases q <;> norm_num
  refine ⟨(c1, c2, c3), sp4Weyl_ext fun x y => ?_⟩
  refine (sp4WeylToW_actC (c1, c2, c3) x y).trans (Eq.trans ?_ ((mul_smul (sp4WeylToW u) (sp4WeylToW v) (sp4WtFun x y)).trans
    ((congrArg (sp4WeylToW u • ·) (sp4WeylToW_actC v x y)).trans (sp4WeylToW_actC u _ _))).symm)
  cases hu3 : u.2.2 <;> cases hv3 : v.2.2 <;>
    simp only [c1, c2, c3, hu3, hv3, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, hxor] <;>
    congr 1 <;> ring

private lemma sp4WeylToW_refl (α : sp4CartanLie.root) :
    ∃ w : WeylC2, sp4WeylToW w = weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) α := by
  have href (w : WeylC2) (h : ∀ c₁ c₂ : ℂ,
      sp4WtFun ((if w.1 then -1 else 1) * (if w.2.2 then c₂ else c₁)) ((if w.2.1 then -1 else 1) * (if w.2.2 then c₁ else c₂)) =
        (weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) α) • sp4WtFun c₁ c₂) :
      ∃ w' : WeylC2, sp4WeylToW w' = weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) α :=
    ⟨w, sp4Weyl_ext fun c₁ c₂ => (sp4WeylToW_actC w c₁ c₂).trans (h c₁ c₂)⟩
  have hof (β : sp4CartanLie.root) (c₁ c₂ : ℂ) (H : sp4CartanLie) :
      ((weylGroup.ofIdx (IsKilling.rootSystem sp4CartanLie) β) • sp4WtFun c₁ c₂) H =
        sp4WtFun c₁ c₂ H - sp4WtFun c₁ c₂ (IsKilling.coroot β.1) * (β.1 : sp4CartanLie → ℂ) H := rfl
  rcases sp4Root_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(false, false, true), rfl⟩
  · exact href (false, false, true) fun c₁ c₂ => LinearMap.ext fun H => by rw [hof, sp4_coroot_diff.2, map_neg, map_sub, sp4WtFun_H0, sp4WtFun_H1]; simp [sp4RtDiffNeg, mkSp4Root, sp4WtFun]; ring
  · exact href (true, false, false) fun c₁ c₂ => LinearMap.ext fun H => by rw [hof, sp4_coroot_long0.1, sp4WtFun_H0]; simp [sp4RtLong0Pos, mkSp4Root, sp4WtFun]; ring
  · exact href (true, false, false) fun c₁ c₂ => LinearMap.ext fun H => by rw [hof, sp4_coroot_long0.2, map_neg, sp4WtFun_H0]; simp [sp4RtLong0Neg, mkSp4Root, sp4WtFun]; ring
  · exact ⟨(false, true, false), rfl⟩
  · exact href (false, true, false) fun c₁ c₂ => LinearMap.ext fun H => by rw [hof, sp4_coroot_long1.2, map_neg, sp4WtFun_H1]; simp [sp4RtLong1Neg, mkSp4Root, sp4WtFun]; ring
  · exact href (true, true, true) fun c₁ c₂ => LinearMap.ext fun H => by rw [hof, sp4_coroot_sum.1, map_add, sp4WtFun_H0, sp4WtFun_H1]; simp [sp4RtSumPos, mkSp4Root, sp4WtFun]; ring
  · exact href (true, true, true) fun c₁ c₂ => LinearMap.ext fun H => by rw [hof, sp4_coroot_sum.2, map_neg, map_add, sp4WtFun_H0, sp4WtFun_H1]; simp [sp4RtSumNeg, mkSp4Root, sp4WtFun]; ring

private lemma sp4WeylToW_act (w : WeylC2) (m₁ m₂ : ℤ) :
    (sp4WeylToW w) • sp4WtFun (m₁ : ℂ) (m₂ : ℂ) = sp4WtFun (weylC2Act1 w m₁ m₂ : ℂ) (weylC2Act2 w m₁ m₂ : ℂ) := by
  rw [sp4WeylToW_actC]; rcases w with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> simp [weylC2Act1, weylC2Act2]
private lemma sp4WeylToW_sign (w : WeylC2) : weylSign (IsKilling.rootSystem sp4CartanLie) (sp4WeylToW w) = weylC2Sign w := by
  have hsign1 : weylSign (IsKilling.rootSystem sp4CartanLie) 1 = 1 := by
    unfold weylSign
    have hd : LinearMap.det (RootPairing.Equiv.weightHom (IsKilling.rootSystem sp4CartanLie) (1 : (IsKilling.rootSystem sp4CartanLie).weylGroup).1).toLinearMap = 1 := by
      change LinearMap.det (LinearMap.id (R := ℂ) (M := Module.Dual ℂ sp4CartanLie)) = 1; exact LinearMap.det_id
    rw [hd]; norm_num
  rcases w with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> simp [sp4WeylToW, weylC2Sign, hsign1, weylSign_mul, weylSign_ofIdx]
private lemma sp4WeylToW_inj : Function.Injective sp4WeylToW := fun u v huv => by
  have hwt_eq {c₁ c₂ d₁ d₂ : ℂ} (h : sp4WtFun c₁ c₂ = sp4WtFun d₁ d₂) : c₁ = d₁ ∧ c₂ = d₂ :=
    ⟨by simpa using LinearMap.congr_fun h (sp4CartanH 0), by simpa using LinearMap.congr_fun h (sp4CartanH 1)⟩
  have h21 : (weylC2Act1 u 2 1 : ℂ) = (weylC2Act1 v 2 1 : ℂ) ∧ (weylC2Act2 u 2 1 : ℂ) = (weylC2Act2 v 2 1 : ℂ) :=
    hwt_eq ((sp4WeylToW_act u 2 1).symm.trans ((congrArg (fun g : (IsKilling.rootSystem sp4CartanLie).weylGroup => g • sp4WtFun ((2 : ℤ) : ℂ) ((1 : ℤ) : ℂ)) huv).trans (sp4WeylToW_act v 2 1)))
  have h3 : u.2.2 = v.2.2 := by
    have hsq (w : WeylC2) : (weylC2Act1 w 2 1 : ℂ) ^ 2 = if w.2.2 then 1 else 4 := by rcases w with ⟨a1, a2, a3⟩; cases a1 <;> cases a3 <;> simp [weylC2Act1] <;> norm_num
    have hs := congrArg (fun z : ℂ => z ^ 2) h21.1; rw [hsq u, hsq v] at hs
    cases hu3 : u.2.2 <;> cases hv3 : v.2.2 <;> simp only [hu3, hv3, Bool.false_eq_true, ↓reduceIte] at hs <;> first | rfl | norm_num at hs
  have h1 : u.1 = v.1 := by
    have h := h21.1; unfold weylC2Act1 at h; rw [h3] at h
    cases hu1 : u.1 <;> cases hv1 : v.1 <;> cases hv3 : v.2.2 <;> simp [hu1, hv1, hv3] at h ⊢ <;> norm_num at h
  have h2 : u.2.1 = v.2.1 := by
    have h := h21.2; unfold weylC2Act2 at h; rw [h3] at h
    cases hu2 : u.2.1 <;> cases hv2 : v.2.1 <;> cases hv3 : v.2.2 <;> simp [hu2, hv2, hv3] at h ⊢ <;> norm_num at h
  exact Prod.ext h1 (Prod.ext h2 h3)
private lemma sp4WeylToW_surj : Function.Surjective sp4WeylToW := fun ⟨g, hg⟩ => by
  suffices h : ∃ w : WeylC2, (sp4WeylToW w).1 = g by obtain ⟨w, hw⟩ := h; exact ⟨w, Subtype.ext hw⟩
  induction hg using RootPairing.weylGroup.induction with
  | mem α => obtain ⟨w, hw⟩ := sp4WeylToW_refl α; exact ⟨w, congrArg Subtype.val hw⟩
  | one => exact ⟨(false, false, false), rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂; obtain ⟨w, hw⟩ := sp4WeylToW_mul_mem w₁ w₂
    exact ⟨w, (congrArg Subtype.val hw).trans (congrArg₂ (· * ·) hw₁ hw₂)⟩
/-- Explicit identification of `(IsKilling.rootSystem sp4CartanLie).weylGroup` with `WeylC2`. -/
theorem sp4WeylGroup_equiv_exists :
    ∃ e : WeylC2 ≃ (IsKilling.rootSystem sp4CartanLie).weylGroup,
      (∀ (w : WeylC2) (m₁ m₂ : ℤ), (e w) • sp4WtFun (m₁ : ℂ) (m₂ : ℂ) = sp4WtFun (weylC2Act1 w m₁ m₂ : ℂ) (weylC2Act2 w m₁ m₂ : ℂ)) ∧
      (∀ w : WeylC2, weylSign (IsKilling.rootSystem sp4CartanLie) (e w) = weylC2Sign w) :=
  ⟨Equiv.ofBijective sp4WeylToW ⟨sp4WeylToW_inj, sp4WeylToW_surj⟩, sp4WeylToW_act, sp4WeylToW_sign⟩
end
end EverythingIsALie.Lie.Algebras