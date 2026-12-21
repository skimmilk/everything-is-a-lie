/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.Spin6SU4
import EverythingIsALie.CompactLie.Classical.SpAndSOCharacters

/-!
# Compact Lie Group Double Cover `Spin(5) = Sp(2) → SO(5)`

Constructs the compact Lie group double cover `spin5ToSO5 : CompactSp 2 →* CompactSO 5`
by embedding `Sp(2) = U(4) ∩ Sp(4, ℂ)` into `SU(4)` via `sp2ToSU4` and restricting
`spin6ToSO6 : CompactSU 4 →* CompactSO6` to the orthogonal complement of the invariant
symplectic form `J`. Establishes:
- injectivity of `sp2ToSU4 : CompactSp 2 →* CompactSU 4` (with `det U = 1` via `pfaff4_conj`),
- the compact Lie group homomorphism `spin5ToSO5 : CompactSp 2 →* CompactSO 5`,
- the exact `ℤ₂` kernel `spin5ToSO5 U = 1 ↔ U = 1 ∨ U = -1` and a non-split order-4 lift,
- the exact compact-group character identity
  `χ₅(spin5ToSO5 U) = ((Tr U)² - Tr(U²)) / 2 - 1 = χ_{Λ²₀(4)}(U)` for every `U ∈ Sp(2)`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix

private abbrev Mat4C := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Mat5R := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Mat6R := Matrix (Fin 6) (Fin 6) ℝ
private abbrev Mat2Sum := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-! ### 1. Central Involution in `CompactSp k` and Natural Inclusion `Sp(2) ↪ SU(4)` -/

instance instNegCompactSp (k : ℕ) : Neg (CompactSp k) where
  neg U :=
    ⟨⟨-U.1.1, by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.1.2⟩,
     by simp [U.2]⟩

theorem sp2NegOne_ne_one : (-1 : CompactSp 2) ≠ 1 := fun h => by
  have h00 := congrFun (congrFun (congrArg (fun U : CompactSp 2 => U.1.1) h) (Sum.inl 0)) (Sum.inl 0)
  change (-(1 : Mat2Sum)) (Sum.inl 0) (Sum.inl 0) = (1 : Mat2Sum) (Sum.inl 0) (Sum.inl 0) at h00
  simp at h00
  norm_num at h00

theorem sp2NegOne_sq : (-1 : CompactSp 2) * (-1 : CompactSp 2) = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change (-(1 : Mat2Sum)) * (-(1 : Mat2Sum)) = 1
  simp

/-- Index equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 4` pairing `inr k` and `inl k` into adjacent
indices so that the reindexed symplectic matrix `J` equals `skew4Mat (Pi.single 0 1)` on the nose. -/
def fin2SumEquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inr ⟨0, _⟩ => 0
    | Sum.inl ⟨0, _⟩ => 1
    | Sum.inr ⟨1, _⟩ => 2
    | Sum.inl ⟨1, _⟩ => 3
  invFun
    | ⟨0, _⟩ => Sum.inr 0
    | ⟨1, _⟩ => Sum.inl 0
    | ⟨2, _⟩ => Sum.inr 1
    | ⟨3, _⟩ => Sum.inl 1
  left_inv
    | Sum.inl ⟨0, _⟩ => rfl
    | Sum.inr ⟨0, _⟩ => rfl
    | Sum.inl ⟨1, _⟩ => rfl
    | Sum.inr ⟨1, _⟩ => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

private lemma reindex_J_eq_skew4Mat_e0 :
    (Matrix.J (Fin 2) ℂ).reindex fin2SumEquivFin4 fin2SumEquivFin4 =
      skew4Mat (Pi.single 0 (1 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fin2SumEquivFin4, Matrix.J, skew4Mat]

private lemma unitary_reindex_fin4 {U : Mat2Sum}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) :
    U.reindex fin2SumEquivFin4 fin2SumEquivFin4 ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have h : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
  change Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4 U *
    Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4 Uᴴ = 1
  rw [← map_mul, h, map_one]

private lemma sp2_reindex_mul_e0_transpose (U : CompactSp 2) :
    U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4 * skew4Mat (Pi.single 0 (1 : ℝ)) *
      (U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4)ᵀ = skew4Mat (Pi.single 0 (1 : ℝ)) := by
  have hJ : Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4
      (U.1.1 * Matrix.J (Fin 2) ℂ * U.1.1ᵀ) =
      Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4 (Matrix.J (Fin 2) ℂ) :=
    congrArg (Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4) (compactSp_mul_J_transpose U)
  simp only [map_mul, Matrix.coe_reindexAlgEquiv] at hJ
  rw [← Matrix.transpose_reindex, reindex_J_eq_skew4Mat_e0] at hJ
  exact hJ

private lemma sp2_reindex_det_one (U : CompactSp 2) :
    (U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4).det = 1 := by
  have hpf := pfaff4_conj (U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4)
    (skew4Mat (Pi.single 0 (1 : ℝ))) (skew4Mat_transpose _)
  rw [sp2_reindex_mul_e0_transpose U, pfaff4_skew4Mat] at hpf
  have hsum : (∑ i : Fin 6, (Pi.single (0 : Fin 6) (1 : ℝ) i) ^ 2) = (1 : ℝ) := by
    simp [Fin.sum_univ_six]
  rw [hsum, Complex.ofReal_one, mul_one] at hpf
  exact hpf.symm

/-- Natural injective compact Lie group inclusion `Sp(2) ↪ SU(4)`. -/
def sp2ToSU4 : CompactSp 2 →* CompactSU 4 where
  toFun U :=
    ⟨U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4,
     ⟨unitary_reindex_fin4 U.1.2, sp2_reindex_det_one U⟩⟩
  map_one' := Subtype.ext (map_one (Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4))
  map_mul' U₁ U₂ :=
    Subtype.ext (map_mul (Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4) U₁.1.1 U₂.1.1)

theorem sp2ToSU4_injective : Function.Injective sp2ToSU4 := fun U V h => by
  have hmat : U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4 =
      V.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4 := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext ((Matrix.reindex fin2SumEquivFin4 fin2SumEquivFin4).injective hmat))

private lemma sp2ToSU4_neg_one : sp2ToSU4 (-1 : CompactSp 2) = su4NegOne := by
  apply Subtype.ext
  change (-(1 : Mat2Sum)).reindex fin2SumEquivFin4 fin2SumEquivFin4 = -(1 : Mat4C)
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-! ### 2. Restriction of `spin6ToSO6` to `Sp(2)` and Construction of `spin5ToSO5` -/

private lemma spin6Action_sp2_fixes_e0 (U : CompactSp 2) :
    spin6Action (sp2ToSU4 U) (Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
  change unskew4 (U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4 * skew4Mat (Pi.single 0 (1 : ℝ)) *
    (U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4)ᵀ) = _
  rw [sp2_reindex_mul_e0_transpose U, unskew4_skew4Mat]

private lemma spin6Mat_sp2_col_zero (U : CompactSp 2) (i : Fin 6) :
    spin6Mat (sp2ToSU4 U) i 0 = if i = 0 then 1 else 0 := by
  have hmv : spin6Mat (sp2ToSU4 U) *ᵥ Pi.single 0 (1 : ℝ) = Pi.single 0 (1 : ℝ) := by
    rw [spin6Mat, LinearMap.toMatrix'_mulVec]
    exact spin6Action_sp2_fixes_e0 U
  have hi := congrFun hmv i
  simpa [Matrix.mulVec_single, Pi.single_apply] using hi

private lemma spin6Mat_orth (U : CompactSU 4) :
    (spin6Mat U)ᵀ * spin6Mat U = 1 := by
  have h : spin6Mat U ∈ Matrix.orthogonalGroup (Fin 6) ℝ := (spin6ToSO6 U).1.2
  rw [Matrix.mem_orthogonalGroup_iff'] at h
  exact h

private lemma row_zero_of_orth_col_zero (R : Mat6R) (horth : Rᵀ * R = 1)
    (hcol : ∀ i : Fin 6, R i 0 = if i = 0 then 1 else 0) (j : Fin 6) :
    R 0 j = if j = 0 then 1 else 0 := by
  have h0j := congrFun (congrFun horth 0) j
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h0j
  simp only [Matrix.transpose_apply, hcol, ↓reduceIte, one_mul, Fin.succ_ne_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.one_apply] at h0j
  rw [h0j]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, Ne.symm hj]

private lemma spin6Mat_sp2_row_zero (U : CompactSp 2) (j : Fin 6) :
    spin6Mat (sp2ToSU4 U) 0 j = if j = 0 then 1 else 0 :=
  row_zero_of_orth_col_zero (spin6Mat (sp2ToSU4 U)) (spin6Mat_orth (sp2ToSU4 U))
    (spin6Mat_sp2_col_zero U) j

/-- Lower-right `5 × 5` real orthogonal block of `spin6Mat (sp2ToSU4 U)`. -/
noncomputable def spin5Mat (U : CompactSp 2) : Mat5R :=
  (spin6Mat (sp2ToSU4 U)).submatrix Fin.succ Fin.succ

private lemma submatrix_orth_of_row_zero (R : Mat6R) (horth : Rᵀ * R = 1)
    (hrow : ∀ j : Fin 6, R 0 j = if j = 0 then 1 else 0) :
    R.submatrix Fin.succ Fin.succ ∈ Matrix.orthogonalGroup (Fin 5) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have hij := congrFun (congrFun horth i.succ) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
  simp only [Matrix.transpose_apply, hrow, Fin.succ_ne_zero, ↓reduceIte,
    zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at hij
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij

private lemma spin5Mat_mem_orthogonalGroup (U : CompactSp 2) :
    spin5Mat U ∈ Matrix.orthogonalGroup (Fin 5) ℝ :=
  submatrix_orth_of_row_zero (spin6Mat (sp2ToSU4 U)) (spin6Mat_orth (sp2ToSU4 U))
    (spin6Mat_sp2_row_zero U)

private lemma submatrix_det_of_row_zero (R : Mat6R) (hdet : R.det = 1)
    (hrow : ∀ j : Fin 6, R 0 j = if j = 0 then 1 else 0) :
    (R.submatrix Fin.succ Fin.succ).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hdet
  simp only [Fin.val_zero, pow_zero, one_mul, hrow, ↓reduceIte,
    Fin.succAbove_zero, Fin.succ_ne_zero, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero] at hdet
  exact hdet

private lemma spin5Mat_det (U : CompactSp 2) : (spin5Mat U).det = 1 :=
  submatrix_det_of_row_zero (spin6Mat (sp2ToSU4 U)) (spin6ToSO6 (sp2ToSU4 U)).2
    (spin6Mat_sp2_row_zero U)

private lemma spin5Mat_one : spin5Mat 1 = 1 := by
  have h1 : spin6Mat 1 = 1 := congrArg (fun O : CompactSO6 => O.1.1) (map_one spin6ToSO6)
  ext i j
  simp [spin5Mat, h1, Matrix.one_apply]

private lemma spin5Mat_mul (U V : CompactSp 2) :
    spin5Mat (U * V) = spin5Mat U * spin5Mat V := by
  have hm : spin6Mat (sp2ToSU4 (U * V)) = spin6Mat (sp2ToSU4 U) * spin6Mat (sp2ToSU4 V) := by
    rw [map_mul]
    exact congrArg (fun O : CompactSO6 => O.1.1) (map_mul spin6ToSO6 (sp2ToSU4 U) (sp2ToSU4 V))
  ext i j
  change spin6Mat (sp2ToSU4 (U * V)) i.succ j.succ = _
  rw [hm, Matrix.mul_apply, Fin.sum_univ_succ, spin6Mat_sp2_col_zero]
  simp [spin5Mat, Matrix.mul_apply, Fin.succ_ne_zero]

/-- The compact Lie group double cover `Spin(5) = Sp(2) → SO(5)`. -/
noncomputable def spin5ToSO5 : CompactSp 2 →* CompactSO 5 where
  toFun U := ⟨⟨spin5Mat U, spin5Mat_mem_orthogonalGroup U⟩, spin5Mat_det U⟩
  map_one' := Subtype.ext (Subtype.ext spin5Mat_one)
  map_mul' U V := Subtype.ext (Subtype.ext (spin5Mat_mul U V))

/-! ### 3. Exact `ℤ₂` Kernel, Non-Split Order-4 Lift, and Compact Character Identity -/

/-- Exact double-cover kernel `ℤ₂`: `spin5ToSO5 U = 1 ↔ U = 1 ∨ U = -1`. -/
theorem spin5ToSO5_ker_iff (U : CompactSp 2) :
    spin5ToSO5 U = 1 ↔ U = 1 ∨ U = -1 := by
  have hlift : spin5ToSO5 U = 1 ↔ spin6ToSO6 (sp2ToSU4 U) = 1 := by
    constructor
    · intro h
      have h5 : spin5Mat U = 1 := congrArg (fun O : CompactSO 5 => O.1.1) h
      apply Subtype.ext; apply Subtype.ext
      change spin6Mat (sp2ToSU4 U) = 1
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [spin6Mat_sp2_col_zero]
      · simp [spin6Mat_sp2_row_zero, Fin.succ_ne_zero, Ne.symm]
      · simp [spin6Mat_sp2_col_zero, Fin.succ_ne_zero]
      · have hij := congrFun (congrFun h5 i') j'
        simpa [spin5Mat, Matrix.one_apply, Fin.succ_inj] using hij
    · intro h
      have h6 : spin6Mat (sp2ToSU4 U) = 1 := congrArg (fun O : CompactSO6 => O.1.1) h
      apply Subtype.ext; apply Subtype.ext
      change spin5Mat U = 1
      ext i j
      simp [spin5Mat, h6, Matrix.one_apply, Fin.succ_inj]
  rw [hlift, spin6ToSO6_ker_iff]
  constructor
  · rintro (h | h)
    · left; exact sp2ToSU4_injective (by rwa [map_one])
    · right; exact sp2ToSU4_injective (by rwa [sp2ToSU4_neg_one])
  · rintro (rfl | rfl)
    · left; exact map_one sp2ToSU4
    · right; exact sp2ToSU4_neg_one

private lemma reindex_trace_eq (M : Mat2Sum) :
    (M.reindex fin2SumEquivFin4 fin2SumEquivFin4).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp fin2SumEquivFin4.symm (fun x => M x x)

/-- Exact compact-group character formula on every `U ∈ Sp(2)`:
`χ₅(spin5ToSO5 U) = ((Tr U)² - Tr(U²)) / 2 - 1`. -/
theorem spin5ToSO5_trace_eq (U : CompactSp 2) :
    ((spin5ToSO5 U).1.1.trace : ℂ) =
      ((U.1.1.trace) ^ 2 - (U.1.1 * U.1.1).trace) / 2 - 1 := by
  have htr6 : (spin6ToSO6 (sp2ToSU4 U)).1.1.trace = 1 + (spin5ToSO5 U).1.1.trace := by
    change ∑ i : Fin 6, spin6Mat (sp2ToSU4 U) i i = 1 + ∑ i : Fin 5, spin5Mat U i i
    rw [Fin.sum_univ_succ, spin6Mat_sp2_col_zero]
    simp [spin5Mat]
  have htr5 : ((spin5ToSO5 U).1.1.trace : ℂ) = ((spin6ToSO6 (sp2ToSU4 U)).1.1.trace : ℂ) - 1 := by
    have h := congrArg Complex.ofReal htr6
    push_cast at h
    linear_combination -h
  have hsq : (sp2ToSU4 U).1 * (sp2ToSU4 U).1 =
      (U.1.1 * U.1.1).reindex fin2SumEquivFin4 fin2SumEquivFin4 :=
    (map_mul (Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4) U.1.1 U.1.1).symm
  rw [htr5, spin6ToSO6_trace_eq (sp2ToSU4 U), hsq, reindex_trace_eq]
  change (((U.1.1.reindex fin2SumEquivFin4 fin2SumEquivFin4).trace) ^ 2 -
    (U.1.1 * U.1.1).trace) / 2 - 1 = _
  rw [reindex_trace_eq]

/-- Direct bridge between the `SO(5)` vector character of `spin5ToSO5 U` and the primitive
antisymmetric representation character `χ_{Λ²₀(4)}(U)` of `CompactSp 2`. -/
theorem spin5ToSO5_trace_eq_antisym2Prim_char (U : CompactSp 2) :
    ((spin5ToSO5 U).1.1.trace : ℂ) =
      LinearMap.trace ℂ (spAntisym2PrimSpace 2) (spAntisym2PrimGroupRep 2 U) := by
  rw [spin5ToSO5_trace_eq U, char_spAntisym2PrimGroupRep 2 (by norm_num) U]

/-- Order-4 element `diag(i, i, -i, -i) ∈ Sp(2)` witnessing that the double cover is non-split:
it squares to `-1 ∈ ker(spin5ToSO5)` while mapping to a non-identity involution in `SO(5)`. -/
def sp2Order4 : CompactSp 2 :=
  ⟨⟨Matrix.diagonal (Sum.elim (fun _ => Complex.I) (fun _ => -Complex.I)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal, Complex.I_mul_I]⟩,
   by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.J, Matrix.diagonal, Complex.I_mul_I]⟩

theorem sp2Order4_sq : sp2Order4 ^ 2 = -1 := by
  rw [sq]; apply Subtype.ext; apply Subtype.ext
  change sp2Order4.1.1 * sp2Order4.1.1 = -(1 : Mat2Sum)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sp2Order4, Matrix.mul_apply, Matrix.diagonal, Complex.I_mul_I]

theorem spin5ToSO5_sp2Order4_trace : (spin5ToSO5 sp2Order4).1.1.trace = 1 := by
  apply Complex.ofReal_injective
  rw [spin5ToSO5_trace_eq sp2Order4]
  have htr1 : sp2Order4.1.1.trace = 0 := by
    simp [sp2Order4, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have htr2 : (sp2Order4.1.1 * sp2Order4.1.1).trace = -4 := by
    have hsq : sp2Order4.1.1 * sp2Order4.1.1 = -(1 : Mat2Sum) :=
      congrArg (fun U : CompactSp 2 => U.1.1) (by simpa [sq] using sp2Order4_sq)
    rw [hsq, Matrix.trace_neg, Matrix.trace_one, Fintype.card_sum, Fintype.card_fin]
    norm_num
  rw [htr1, htr2]
  norm_num

theorem spin5ToSO5_sp2Order4_ne_one : spin5ToSO5 sp2Order4 ≠ 1 := fun h => by
  have htr := congrArg (fun O : CompactSO 5 => O.1.1.trace) h
  rw [spin5ToSO5_sp2Order4_trace] at htr
  change (1 : ℝ) = (1 : Mat5R).trace at htr
  simp [Matrix.trace_one] at htr

theorem spin5ToSO5_sp2Order4_sq : (spin5ToSO5 sp2Order4) ^ 2 = 1 := by
  rw [← map_pow, sp2Order4_sq]
  exact (spin5ToSO5_ker_iff (-1)).mpr (Or.inr rfl)

/-- Master summary of the compact Lie group double cover `Spin(5) = Sp(2) → SO(5)`. -/
theorem compact_spin5_sp2_master :
    Function.Injective sp2ToSU4 ∧
    (∀ U : CompactSp 2, spin5ToSO5 U = 1 ↔ U = 1 ∨ U = -1) ∧
    (-1 : CompactSp 2) ≠ 1 ∧ (-1 : CompactSp 2) * (-1 : CompactSp 2) = 1 ∧
    sp2Order4 ^ 2 = -1 ∧ spin5ToSO5 sp2Order4 ≠ 1 ∧ (spin5ToSO5 sp2Order4) ^ 2 = 1 ∧
    (∀ U : CompactSp 2,
      ((spin5ToSO5 U).1.1.trace : ℂ) = ((U.1.1.trace) ^ 2 - (U.1.1 * U.1.1).trace) / 2 - 1 ∧
      ((spin5ToSO5 U).1.1.trace : ℂ) =
        LinearMap.trace ℂ (spAntisym2PrimSpace 2) (spAntisym2PrimGroupRep 2 U)) :=
  ⟨sp2ToSU4_injective, spin5ToSO5_ker_iff, sp2NegOne_ne_one, sp2NegOne_sq,
   sp2Order4_sq, spin5ToSO5_sp2Order4_ne_one, spin5ToSO5_sp2Order4_sq,
   fun U => ⟨spin5ToSO5_trace_eq U, spin5ToSO5_trace_eq_antisym2Prim_char U⟩⟩

end EverythingIsALie.CompactLie