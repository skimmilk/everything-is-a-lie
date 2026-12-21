/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SU4SO6Isomorphism

/-!
# Explicit Mathlib-Native `C₂ ≅ B₂` Lie Isomorphism (`sp(4, ℚ) ≃ₗ⁅ℚ⁆ so(5)`)

Constructs the rank-2 Lie algebra isomorphism `C₂ ≅ B₂` (the split rational form of
`sp(4) ≅ so(5)` underlying the Minimal Composite Higgs coset `SO(5)/SO(4) ≅ Sp(4)/(SU(2)_L × SU(2)_R)`)
directly on Mathlib's `Symplectic.sp (Fin 2) ℚ`, `Orthogonal.typeB (Fin 2) ℚ`, and
`Orthogonal.so' (Unit ⊕ Fin 2) (Fin 2) ℚ` via the `5`-dimensional primitive exterior square
`Λ²₀(ℚ⁴) ⊂ Λ²(ℚ⁴)`.

## Main results
1. **Primitive exterior square `Λ²₀(ℚ⁴)` (`6 = 1 ⊕ 5`, `Section 1`):**
   `sympContract_wedge2Vec`, `pfaffJ6_dotProduct_sympInvVec`, `primIncl_pfaffJ6_gram`,
   `sp4_wedge2Mat_annihilates_sympInv`, `sp4_wedge2Mat_preserves_prim`, `primWedge2Hom`.
2. **Exact Mathlib `LieEquiv`s (`Section 2`):**
   `typeBToSp4`, `c2_iso_b2_lieEquiv`, `c2_iso_mathlib_so32`.
3. **Dynkin index `T(5) = 2 T(4)` & cubic anomaly vanishing (`Section 3`):**
   `sp4_primWedge2_trace_mul`, `sp4_primWedge2_dynkin_index`, `sp4_and_so5_cubic_anomaly_zero_both_reps`.
4. **Custodial `SU(2)_L × SU(2)_R ⊂ Sp(4) ≅ SO(5)` stabilizer (`Section 4`):**
   `sp4EmbedSL2L`, `sp4EmbedSL2R`, `sp4_higgs_stabilizer_iff`, `sp4_custodial_su2_subalgebra_embed`.
-/

namespace EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Index type `Unit ⊕ (Fin 2 ⊕ Fin 2)` of Mathlib's `Orthogonal.typeB (Fin 2) ℚ` (`dim 5`). -/
abbrev B2Idx := Unit ⊕ (Fin 2 ⊕ Fin 2)

/-! ### 1. Primitive Exterior Square `Λ²₀(ℚ⁴) ⊂ Λ²(ℚ⁴)` (`6 = 1 ⊕ 5`) -/

/-- Canonical identification `Fin 4 ≃ Fin 2 ⊕ Fin 2`: `0 ↦ inl 0`, `1 ↦ inl 1`, `2 ↦ inr 0`, `3 ↦ inr 1`. -/
def fin4EquivSum2 : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
  invFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

/-- Algebra equivalence reindexing `(Fin 2 ⊕ Fin 2)` matrices to `Fin 4` matrices. -/
def sp4ToMat4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.reindexAlgEquiv ℚ ℚ fin4EquivSum2.symm

@[simp] private lemma sp4ToMat4_apply (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (i j : Fin 4) :
    sp4ToMat4 M i j = M (fin4EquivSum2 i) (fin4EquivSum2 j) := rfl

private lemma mem_skewAdj_iff_sp4 {ι : Type*} [Fintype ι] [DecidableEq ι] (J M : Matrix ι ι ℚ) :
    M ∈ skewAdjointMatricesLieSubalgebra J ↔ Mᵀ * J + J * M = 0 := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma sp4_entry_eqs (A : Symplectic.sp (Fin 2) ℚ) :
    (∀ i j : Fin 2, A.val (Sum.inr i) (Sum.inr j) = -A.val (Sum.inl j) (Sum.inl i)) ∧
    A.val (Sum.inl 1) (Sum.inr 0) = A.val (Sum.inl 0) (Sum.inr 1) ∧
    A.val (Sum.inr 1) (Sum.inl 0) = A.val (Sum.inr 0) (Sum.inl 1) := by
  have atE : ∀ p q, (A.valᵀ * Matrix.J (Fin 2) ℚ + Matrix.J (Fin 2) ℚ * A.val) p q = 0 :=
    fun p q => by rw [(mem_skewAdj_iff_sp4 _ _).mp A.property]; rfl
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · have h := atE (Sum.inl i) (Sum.inr j); fin_cases i <;> fin_cases j <;>
      (simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h;
        simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  · have h := atE (Sum.inr 1) (Sum.inr 0)
    simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h; linarith
  · have h := atE (Sum.inl 1) (Sum.inl 0)
    simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h; linarith

/-- Every symplectic matrix in `Symplectic.sp (Fin 2) ℚ` is traceless. -/
theorem sp4_trace_zero (A : Symplectic.sp (Fin 2) ℚ) : Matrix.trace A.val = 0 := by
  have ⟨hDD, _, _⟩ := sp4_entry_eqs A
  simp [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two, hDD]

private lemma sp4ToMat4_trace_eq (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) :
    Matrix.trace (sp4ToMat4 M) = Matrix.trace M := by
  simp [Matrix.trace, Fin.sum_univ_four, Fintype.sum_sum_type, Fin.sum_univ_two, fin4EquivSum2]; ring

/-- The `1`-dimensional symplectic-invariant bivector `ω_inv := e₀ ∧ e₂ + e₁ ∧ e₃ ∈ Λ²(ℚ⁴)`. -/
def sympInvVec : Fin 6 → ℚ := ![0, 1, 0, 0, 1, 0]

/-- Symplectic contraction linear functional `Λ²(ℚ⁴) → ℚ`, mapping `x ↦ x_{02} + x_{13}`. -/
def sympContract (x : Fin 6 → ℚ) : ℚ := x 1 + x 4

/-- Geometric certification: `sympContract (u ∧ v) = vᵀ J₂ u` (the canonical symplectic pairing). -/
theorem sympContract_wedge2Vec (u v : Fin 2 ⊕ Fin 2 → ℚ) :
    sympContract (wedge2Vec (u ∘ fin4EquivSum2) (v ∘ fin4EquivSum2)) =
      dotProduct v (Matrix.J (Fin 2) ℚ *ᵥ u) := by
  simp [sympContract, wedge2Vec, pairOf, fin4EquivSum2, dotProduct, Matrix.mulVec, Matrix.J,
    Fintype.sum_sum_type, Fin.sum_univ_two]; ring

/-- Pfaffian orthogonality `6 = 1 ⊕ 5`: `ω_invᵀ J₆ x = -sympContract x`. -/
theorem pfaffJ6_dotProduct_sympInvVec (x : Fin 6 → ℚ) :
    dotProduct sympInvVec (pfaffJ6 *ᵥ x) = -sympContract x := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_six, sympInvVec, pfaffJ6, sympContract]

/-- Inclusion `primIncl : ℚ⁵ ↪ Λ²(ℚ⁴)` whose columns form the primitive basis of `Λ²₀(ℚ⁴)`:
`inl () ↦ e₀∧e₂ - e₁∧e₃`, `inr (inl 0) ↦ e₀∧e₁`, `inr (inl 1) ↦ e₀∧e₃`,
`inr (inr 0) ↦ e₂∧e₃`, `inr (inr 1) ↦ e₁∧e₂`. -/
def primIncl : Matrix (Fin 6) B2Idx ℚ := Matrix.of fun p k => match k with
  | Sum.inl () => if p = 1 then 1 else if p = 4 then -1 else 0
  | Sum.inr (Sum.inl 0) => if p = 0 then 1 else 0 | Sum.inr (Sum.inl 1) => if p = 2 then 1 else 0
  | Sum.inr (Sum.inr 0) => if p = 5 then 1 else 0 | Sum.inr (Sum.inr 1) => if p = 3 then 1 else 0

/-- Projection `primProj : Λ²(ℚ⁴) ↠ ℚ⁵` along `ℚ · ω_inv` onto the `primIncl` basis. -/
def primProj : Matrix B2Idx (Fin 6) ℚ := Matrix.of fun k p => match k with
  | Sum.inl () => if p = 1 then (1 : ℚ) / 2 else if p = 4 then -(1 : ℚ) / 2 else 0
  | Sum.inr (Sum.inl 0) => if p = 0 then 1 else 0 | Sum.inr (Sum.inl 1) => if p = 2 then 1 else 0
  | Sum.inr (Sum.inr 0) => if p = 5 then 1 else 0 | Sum.inr (Sum.inr 1) => if p = 3 then 1 else 0

theorem sympContract_primIncl_col (k : B2Idx) : sympContract (fun p => primIncl p k) = 0 := by
  rcases k with ⟨⟩ | (i | i) <;> (try fin_cases i) <;> simp [sympContract, primIncl]

theorem primProj_mul_primIncl : primProj * primIncl = 1 := by
  ext a b; rcases a with ⟨⟩ | (i | i) <;> rcases b with ⟨⟩ | (j | j) <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_six, primProj, primIncl]; try norm_num)

/-- **Exact Pfaffian–`JB` Matching:** the Pfaffian pairing on `Λ²₀(ℚ⁴)` in the `primIncl` basis
is identically Mathlib's `Orthogonal.JB (Fin 2) ℚ` (`diag(2, JD₂)`). -/
theorem primIncl_pfaffJ6_gram : primInclᵀ * pfaffJ6 * primIncl = Orthogonal.JB (Fin 2) ℚ := by
  ext a b; rcases a with ⟨⟩ | (i | i) <;> rcases b with ⟨⟩ | (j | j) <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_six, primIncl, pfaffJ6, Orthogonal.JB, Orthogonal.JD];
      try norm_num)

private lemma sp4_wedge2Mat_row_sum_zero (A : Symplectic.sp (Fin 2) ℚ) (q : Fin 6) :
    wedge2Mat (sp4ToMat4 A.val) 1 q + wedge2Mat (sp4ToMat4 A.val) 4 q = 0 := by
  have ⟨hDD, hB10, hC10⟩ := sp4_entry_eqs A
  fin_cases q <;> simp [wedge2Mat, pairOf, fin4EquivSum2, hDD, hB10, hC10]

private lemma sp4_wedge2Mat_col_sum_zero (A : Symplectic.sp (Fin 2) ℚ) (p : Fin 6) :
    wedge2Mat (sp4ToMat4 A.val) p 1 + wedge2Mat (sp4ToMat4 A.val) p 4 = 0 := by
  have ⟨hDD, hB10, hC10⟩ := sp4_entry_eqs A
  fin_cases p <;> simp [wedge2Mat, pairOf, fin4EquivSum2, hDD, hB10, hC10]

/-- Every `A ∈ Symplectic.sp (Fin 2) ℚ` annihilates the `1`-dim symplectic invariant `e₀∧e₂ + e₁∧e₃`. -/
theorem sp4_wedge2Mat_annihilates_sympInv (A : Symplectic.sp (Fin 2) ℚ) :
    wedge2Mat (sp4ToMat4 A.val) *ᵥ sympInvVec = 0 := by
  funext p
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six, sympInvVec] using sp4_wedge2Mat_col_sum_zero A p

/-- Every `A ∈ Symplectic.sp (Fin 2) ℚ` maps `Λ²(ℚ⁴)` into `Λ²₀(ℚ⁴) = ker(sympContract)`. -/
theorem sp4_wedge2Mat_preserves_prim (A : Symplectic.sp (Fin 2) ℚ) (x : Fin 6 → ℚ) :
    sympContract (wedge2Mat (sp4ToMat4 A.val) *ᵥ x) = 0 := by
  simp only [sympContract, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  have h := sp4_wedge2Mat_row_sum_zero A q
  calc wedge2Mat (sp4ToMat4 A.val) 1 q * x q + wedge2Mat (sp4ToMat4 A.val) 4 q * x q
      = (wedge2Mat (sp4ToMat4 A.val) 1 q + wedge2Mat (sp4ToMat4 A.val) 4 q) * x q := by ring
    _ = 0 := by rw [h, zero_mul]

private lemma primIncl_mul_primProj_entry (p q : Fin 6) :
    (primIncl * primProj) p q =
      if p = 1 ∧ q = 1 then (1 : ℚ) / 2 else if p = 1 ∧ q = 4 then -(1 : ℚ) / 2
      else if p = 4 ∧ q = 1 then -(1 : ℚ) / 2 else if p = 4 ∧ q = 4 then (1 : ℚ) / 2
      else if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;>
    (simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, primIncl, primProj]; try norm_num)

private lemma sp4_wedge2Mat_left_proj (A : Symplectic.sp (Fin 2) ℚ) :
    primIncl * primProj * wedge2Mat (sp4ToMat4 A.val) = wedge2Mat (sp4ToMat4 A.val) := by
  ext p q; have hrow := sp4_wedge2Mat_row_sum_zero A q
  rw [Matrix.mul_apply, Fin.sum_univ_six]; simp only [primIncl_mul_primProj_entry]
  fin_cases p <;> simp <;> linarith

private lemma sp4_wedge2Mat_right_proj (A : Symplectic.sp (Fin 2) ℚ) :
    wedge2Mat (sp4ToMat4 A.val) * (primIncl * primProj) = wedge2Mat (sp4ToMat4 A.val) := by
  ext p q; have hcol := sp4_wedge2Mat_col_sum_zero A p
  rw [Matrix.mul_apply, Fin.sum_univ_six]; simp only [primIncl_mul_primProj_entry]
  fin_cases q <;> simp <;> linarith

/-- Explicit `5×5` matrix of the induced `sp(4)` action on `Λ²₀(ℚ⁴)` in the `primIncl` basis. -/
def primWedge2Mat (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) : Matrix B2Idx B2Idx ℚ :=
  primProj * wedge2Mat (sp4ToMat4 M) * primIncl

theorem primWedge2Mat_intertwine (A : Symplectic.sp (Fin 2) ℚ) :
    wedge2Mat (sp4ToMat4 A.val) * primIncl = primIncl * primWedge2Mat A.val := by
  calc wedge2Mat (sp4ToMat4 A.val) * primIncl
      = (primIncl * primProj * wedge2Mat (sp4ToMat4 A.val)) * primIncl := by rw [sp4_wedge2Mat_left_proj]
    _ = primIncl * primWedge2Mat A.val := by simp [primWedge2Mat, Matrix.mul_assoc]

theorem primWedge2Mat_mul (A B : Symplectic.sp (Fin 2) ℚ) :
    primWedge2Mat A.val * primWedge2Mat B.val =
      primProj * (wedge2Mat (sp4ToMat4 A.val) * wedge2Mat (sp4ToMat4 B.val)) * primIncl := by
  calc primWedge2Mat A.val * primWedge2Mat B.val
      = primProj * (wedge2Mat (sp4ToMat4 A.val) * (primIncl * primProj)) *
          wedge2Mat (sp4ToMat4 B.val) * primIncl := by simp [primWedge2Mat, Matrix.mul_assoc]
    _ = primProj * (wedge2Mat (sp4ToMat4 A.val) * wedge2Mat (sp4ToMat4 B.val)) * primIncl := by
          rw [sp4_wedge2Mat_right_proj]; simp [Matrix.mul_assoc]

theorem primWedge2Mat_bracket (A B : Symplectic.sp (Fin 2) ℚ) :
    primWedge2Mat (A.val * B.val - B.val * A.val) =
      primWedge2Mat A.val * primWedge2Mat B.val - primWedge2Mat B.val * primWedge2Mat A.val := by
  have hsub : sp4ToMat4 (A.val * B.val - B.val * A.val) =
      sp4ToMat4 A.val * sp4ToMat4 B.val - sp4ToMat4 B.val * sp4ToMat4 A.val := by simp [map_sub, map_mul]
  rw [primWedge2Mat_mul A B, primWedge2Mat_mul B A, primWedge2Mat, hsub, wedge2Mat_bracket,
    Matrix.mul_sub, Matrix.sub_mul]

/-- Every `A ∈ Symplectic.sp (Fin 2) ℚ` maps via `primWedge2Mat` into `Orthogonal.typeB (Fin 2) ℚ`. -/
theorem primWedge2Mat_preserves_JB (A : Symplectic.sp (Fin 2) ℚ) :
    primWedge2Mat A.val ∈ Orthogonal.typeB (Fin 2) ℚ := by
  rw [Orthogonal.typeB, mem_skewAdj_iff_sp4, ← primIncl_pfaffJ6_gram]
  have hP := wedge2Mat_preserves_pfaffJ6 (sp4ToMat4 A.val) (by rw [sp4ToMat4_trace_eq, sp4_trace_zero])
  have hI := primWedge2Mat_intertwine A
  have hIT : (primWedge2Mat A.val)ᵀ * primInclᵀ = primInclᵀ * (wedge2Mat (sp4ToMat4 A.val))ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hI]
  calc (primWedge2Mat A.val)ᵀ * (primInclᵀ * pfaffJ6 * primIncl) +
          (primInclᵀ * pfaffJ6 * primIncl) * primWedge2Mat A.val
      = ((primWedge2Mat A.val)ᵀ * primInclᵀ) * pfaffJ6 * primIncl +
          primInclᵀ * pfaffJ6 * (primIncl * primWedge2Mat A.val) := by simp [Matrix.mul_assoc]
    _ = primInclᵀ * ((wedge2Mat (sp4ToMat4 A.val))ᵀ * pfaffJ6 +
          pfaffJ6 * wedge2Mat (sp4ToMat4 A.val)) * primIncl := by
            rw [hIT, ← hI]; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hP, Matrix.mul_zero, Matrix.zero_mul]

/-- Primitive exterior-square Lie homomorphism `Symplectic.sp (Fin 2) ℚ →ₗ⁅ℚ⁆ Orthogonal.typeB (Fin 2) ℚ`. -/
def primWedge2Hom : Symplectic.sp (Fin 2) ℚ →ₗ⁅ℚ⁆ Orthogonal.typeB (Fin 2) ℚ where
  toFun A := ⟨primWedge2Mat A.val, primWedge2Mat_preserves_JB A⟩
  map_add' A B := Subtype.ext <| by simp [primWedge2Mat, map_add, wedge2Mat_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := Subtype.ext <| by simp [primWedge2Mat, map_smul, wedge2Mat_smul]
  map_lie' {A B} := Subtype.ext (primWedge2Mat_bracket A B)

/-! ### 2. Explicit Inverse & Full Mathlib `LieEquiv`s (`C₂ ≅ B₂ ≅ so(3, 2; ℚ)`) -/

private lemma primProj_mul_apply (W : Matrix (Fin 6) (Fin 6) ℚ) (a : B2Idx) (p : Fin 6) :
    (primProj * W) a p = match a with
      | Sum.inl () => (W 1 p - W 4 p) / 2
      | Sum.inr (Sum.inl 0) => W 0 p | Sum.inr (Sum.inl 1) => W 2 p
      | Sum.inr (Sum.inr 0) => W 5 p | Sum.inr (Sum.inr 1) => W 3 p := by
  rcases a with ⟨⟩ | (i | i) <;> (try fin_cases i) <;> (simp [Matrix.mul_apply, Fin.sum_univ_six, primProj]; try ring)

private lemma mul_primIncl_apply (V : Matrix B2Idx (Fin 6) ℚ) (a b : B2Idx) :
    (V * primIncl) a b = match b with
      | Sum.inl () => V a 1 - V a 4
      | Sum.inr (Sum.inl 0) => V a 0 | Sum.inr (Sum.inl 1) => V a 2
      | Sum.inr (Sum.inr 0) => V a 5 | Sum.inr (Sum.inr 1) => V a 3 := by
  rcases b with ⟨⟩ | (j | j) <;> (try fin_cases j) <;> (simp [Matrix.mul_apply, Fin.sum_univ_six, primIncl]; try ring)

/-- Explicit linear inverse `typeB (Fin 2) ℚ → sp(4, ℚ)` recovering all `10` entries of `A ∈ sp(4, ℚ)`. -/
def invPrimWedge2Mat (X : Matrix B2Idx B2Idx ℚ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  let u : B2Idx := Sum.inl (); let p0 : B2Idx := Sum.inr (Sum.inl 0); let p1 : B2Idx := Sum.inr (Sum.inl 1)
  let q0 : B2Idx := Sum.inr (Sum.inr 0); let q1 : B2Idx := Sum.inr (Sum.inr 1)
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![(X p0 p0 + X p1 p1) / 2, X u q1; -X u p1, (X p0 p0 - X p1 p1) / 2]
  Matrix.fromBlocks A !![X p1 q0, -X u q0; -X u q0, X p0 p1] !![X q0 p1, X u p0; X u p0, X p1 p0] (-Aᵀ)

theorem invPrimWedge2Mat_mem_sp4 (X : Matrix B2Idx B2Idx ℚ) :
    invPrimWedge2Mat X ∈ Symplectic.sp (Fin 2) ℚ := by
  rw [Symplectic.sp, mem_skewAdj_iff_sp4]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [invPrimWedge2Mat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Explicit linear inverse map `typeB (Fin 2) ℚ →ₗ[ℚ] Symplectic.sp (Fin 2) ℚ`. -/
def typeBToSp4 : Orthogonal.typeB (Fin 2) ℚ →ₗ[ℚ] Symplectic.sp (Fin 2) ℚ where
  toFun X := ⟨invPrimWedge2Mat X.val, invPrimWedge2Mat_mem_sp4 X.val⟩
  map_add' X Y := Subtype.ext <| by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [invPrimWedge2Mat] <;> ring
  map_smul' c X := Subtype.ext <| by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [invPrimWedge2Mat] <;> ring

theorem invPrimWedge2Mat_primWedge2Mat (A : Symplectic.sp (Fin 2) ℚ) :
    invPrimWedge2Mat (primWedge2Mat A.val) = A.val := by
  have ⟨hDD, hB10, hC10⟩ := sp4_entry_eqs A
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [invPrimWedge2Mat, primWedge2Mat, mul_primIncl_apply, primProj_mul_apply,
      wedge2Mat, pairOf, fin4EquivSum2, hDD, hB10, hC10] <;> ring

private lemma typeB_entry_eqs (X : Orthogonal.typeB (Fin 2) ℚ) :
    X.val (Sum.inl ()) (Sum.inl ()) = 0 ∧
    (∀ i, X.val (Sum.inr (Sum.inl i)) (Sum.inl ()) = -2 * X.val (Sum.inl ()) (Sum.inr (Sum.inr i))) ∧
    (∀ i, X.val (Sum.inr (Sum.inr i)) (Sum.inl ()) = -2 * X.val (Sum.inl ()) (Sum.inr (Sum.inl i))) ∧
    (∀ i j, X.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = -X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i))) ∧
    (∀ i j, X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = -X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i))) ∧
    (∀ i j, X.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = -X.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i))) := by
  have atE : ∀ p q : B2Idx, (X.valᵀ * Orthogonal.JB (Fin 2) ℚ + Orthogonal.JB (Fin 2) ℚ * X.val) p q = 0 :=
    fun p q => by rw [(mem_skewAdj_iff_sp4 _ _).mp X.property]; rfl
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have h := atE (Sum.inl ()) (Sum.inl ()); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type] at h; linarith
  · have h := atE (Sum.inl ()) (Sum.inr (Sum.inr i)); fin_cases i <;>
      (simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  · have h := atE (Sum.inl ()) (Sum.inr (Sum.inl i)); fin_cases i <;>
      (simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  · have h := atE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); fin_cases i <;> fin_cases j <;>
      (simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  · have h := atE (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)); fin_cases i <;> fin_cases j <;>
      (simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  · have h := atE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)); fin_cases i <;> fin_cases j <;>
      (simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)

theorem primWedge2Mat_invPrimWedge2Mat (X : Orthogonal.typeB (Fin 2) ℚ) :
    primWedge2Mat (invPrimWedge2Mat X.val) = X.val := by
  have ⟨hU, hC1, hC2, hDD, hBB, hCC⟩ := typeB_entry_eqs X
  have hB00 : X.val (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) = 0 := by linarith [hBB 0 0]
  have hB11 : X.val (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inr 1)) = 0 := by linarith [hBB 1 1]
  have hC00 : X.val (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 0)) = 0 := by linarith [hCC 0 0]
  have hC11 : X.val (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl 1)) = 0 := by linarith [hCC 1 1]
  ext (⟨⟩ | i | i) (⟨⟩ | j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    (simp [primWedge2Mat, mul_primIncl_apply, primProj_mul_apply, invPrimWedge2Mat,
      wedge2Mat, pairOf, fin4EquivSum2, hU, hC1, hC2, hDD, hBB 0 1, hCC 1 0,
      hB00, hB11, hC00, hC11]; try ring)

/-- **Mathlib Lie-Algebra Isomorphism `C₂ ≅ B₂` (`sp(4, ℚ) ≃ₗ⁅ℚ⁆ typeB (Fin 2) ℚ`).** -/
def c2_iso_b2_lieEquiv : Symplectic.sp (Fin 2) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.typeB (Fin 2) ℚ where
  toLieHom := primWedge2Hom
  invFun := typeBToSp4
  left_inv A := Subtype.ext (invPrimWedge2Mat_primWedge2Mat A)
  right_inv X := Subtype.ext (primWedge2Mat_invPrimWedge2Mat X)

@[simp] theorem c2_iso_b2_lieEquiv_val (A : Symplectic.sp (Fin 2) ℚ) :
    (c2_iso_b2_lieEquiv A).val = primWedge2Mat A.val := rfl

@[simp] theorem c2_iso_b2_lieEquiv_symm_val (X : Orthogonal.typeB (Fin 2) ℚ) :
    (c2_iso_b2_lieEquiv.symm X).val = invPrimWedge2Mat X.val := rfl

/-- **Mathlib `C₂ ≅ so(3, 2; ℚ)` onto `Orthogonal.so' (Unit ⊕ Fin 2) (Fin 2) ℚ`.** -/
noncomputable def c2_iso_mathlib_so32 :
    Symplectic.sp (Fin 2) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.so' (Unit ⊕ Fin 2) (Fin 2) ℚ :=
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  c2_iso_b2_lieEquiv.trans (Orthogonal.typeBEquivSo' (Fin 2) ℚ)

/-! ### 3. Exact Dynkin Index `T(5) = 2 T(4)` & Cubic Anomaly Vanishing on `4` and `5` -/

/-- Bilinear Dynkin-index ratio `T(5) / T(4) = 2`: `Tr(φ(A) * φ(B)) = 2 * Tr(A * B)`. -/
theorem sp4_primWedge2_trace_mul (A B : Symplectic.sp (Fin 2) ℚ) :
    Matrix.trace ((c2_iso_b2_lieEquiv A).val * (c2_iso_b2_lieEquiv B).val) =
      2 * Matrix.trace (A.val * B.val) := by
  rw [c2_iso_b2_lieEquiv_val, c2_iso_b2_lieEquiv_val, primWedge2Mat_mul,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc, sp4_wedge2Mat_left_proj A,
    wedge2Mat_trace_mul _ _ (by rw [sp4ToMat4_trace_eq, sp4_trace_zero])
      (by rw [sp4ToMat4_trace_eq, sp4_trace_zero]), ← map_mul, sp4ToMat4_trace_eq]

/-- **Exact Dynkin Index `T(5) = 2 T(4)` (`sp4_primWedge2_dynkin_index`):**
`Tr((c2_iso_b2_lieEquiv A)²) = 2 * Tr(A²)` for every `A : Symplectic.sp (Fin 2) ℚ`. -/
theorem sp4_primWedge2_dynkin_index (A : Symplectic.sp (Fin 2) ℚ) :
    Matrix.trace ((c2_iso_b2_lieEquiv A).val * (c2_iso_b2_lieEquiv A).val) =
      2 * Matrix.trace (A.val * A.val) :=
  sp4_primWedge2_trace_mul A A

private lemma skewAdj_sym_cubic_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J Jinv : Matrix ι ι ℚ) (hJR : J * Jinv = 1) (hJL : Jinv * J = 1)
    (X Y Z : skewAdjointMatricesLieSubalgebra J) :
    Matrix.trace (X.val * Y.val * Z.val + X.val * Z.val * Y.val) = 0 := by
  have toS : ∀ W : skewAdjointMatricesLieSubalgebra J, J * W.val = -W.valᵀ * J := fun W => by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_right ((mem_skewAdj_iff_sp4 J W.val).mp W.2)
  have hJ3 : J * (X.val * Y.val * Z.val) = -(Z.val * Y.val * X.val)ᵀ * J := by
    calc J * (X.val * Y.val * Z.val)
        = (J * X.val) * Y.val * Z.val := by simp [Matrix.mul_assoc]
      _ = -X.valᵀ * (J * Y.val) * Z.val := by rw [toS X]; simp [Matrix.mul_assoc]
      _ = X.valᵀ * Y.valᵀ * (J * Z.val) := by rw [toS Y]; simp [Matrix.mul_assoc]
      _ = -(X.valᵀ * Y.valᵀ * Z.valᵀ) * J := by rw [toS Z]; simp [Matrix.mul_assoc]
      _ = -(Z.val * Y.val * X.val)ᵀ * J := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have htr : Matrix.trace (X.val * Y.val * Z.val) = -Matrix.trace (X.val * Z.val * Y.val) := by
    calc Matrix.trace (X.val * Y.val * Z.val)
        = Matrix.trace ((Jinv * J) * (X.val * Y.val * Z.val)) := by rw [hJL, Matrix.one_mul]
      _ = Matrix.trace ((J * (X.val * Y.val * Z.val)) * Jinv) := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace (-((Z.val * Y.val * X.val)ᵀ * (J * Jinv))) := by rw [hJ3, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -Matrix.trace (Z.val * Y.val * X.val) := by rw [hJR, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_transpose]
      _ = -Matrix.trace (X.val * Z.val * Y.val) := by rw [Matrix.trace_mul_cycle]
  rw [Matrix.trace_add, htr, neg_add_cancel]

private def jbInv : Matrix B2Idx B2Idx ℚ :=
  Matrix.fromBlocks (((1 : ℚ) / 2) • (1 : Matrix Unit Unit ℚ)) 0 0 (Orthogonal.JD (Fin 2) ℚ)

/-- **Cubic Anomaly Vanishing on Both `4` (`sp(4)`) and `5` (`so(5)`):**
Both the `4`-dim spinor/fundamental rep of `sp(4)` and the `5`-dim vector rep of `so(5)` have
identically vanishing `Tr(X³) = 0` and symmetrized cubic trace `Tr(XYZ + XZY) = 0`. -/
theorem sp4_and_so5_cubic_anomaly_zero_both_reps :
    (∀ A : Symplectic.sp (Fin 2) ℚ, Matrix.trace (A.val * A.val * A.val) = 0) ∧
    (∀ A B C : Symplectic.sp (Fin 2) ℚ, Matrix.trace (A.val * B.val * C.val + A.val * C.val * B.val) = 0) ∧
    (∀ X : Orthogonal.typeB (Fin 2) ℚ, Matrix.trace (X.val * X.val * X.val) = 0) ∧
    (∀ X Y Z : Orthogonal.typeB (Fin 2) ℚ, Matrix.trace (X.val * Y.val * Z.val + X.val * Z.val * Y.val) = 0) := by
  have hSp := skewAdj_sym_cubic_trace_zero (Matrix.J (Fin 2) ℚ) (-Matrix.J (Fin 2) ℚ)
    (by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]) (by rw [Matrix.neg_mul, Matrix.J_squared, neg_neg])
  have hSo := skewAdj_sym_cubic_trace_zero (Orthogonal.JB (Fin 2) ℚ) jbInv
    (by ext (⟨⟩ | i | i) (⟨⟩ | j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
        (simp [Orthogonal.JB, Orthogonal.JD, jbInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; try norm_num))
    (by ext (⟨⟩ | i | i) (⟨⟩ | j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
        (simp [Orthogonal.JB, Orthogonal.JD, jbInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; try norm_num))
  refine ⟨fun A => ?_, hSp, fun X => ?_, hSo⟩
  · have h := hSp A A A; rw [Matrix.trace_add] at h; linarith
  · have h := hSo X X X; rw [Matrix.trace_add] at h; linarith

/-! ### 4. Custodial `SU(2)_L × SU(2)_R ⊂ Sp(4) ≅ SO(5)` Minimal Composite Higgs Stabilizer -/

private def embedSL2Mat (k : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  Matrix.of fun a b => match a, b with
    | Sum.inl i, Sum.inl j => if i = k ∧ j = k then X 0 0 else 0
    | Sum.inl i, Sum.inr j => if i = k ∧ j = k then X 0 1 else 0
    | Sum.inr i, Sum.inl j => if i = k ∧ j = k then X 1 0 else 0
    | Sum.inr i, Sum.inr j => if i = k ∧ j = k then X 1 1 else 0

private lemma sl2_diag_neg (X : SpecialLinear.sl (Fin 2) ℚ) : X.val 1 1 = -X.val 0 0 := by
  have h : Matrix.trace X.val = 0 := LinearMap.mem_ker.mp X.property
  simp [Matrix.trace, Fin.sum_univ_two] at h; linarith

private lemma embedSL2Mat_mem_sp4 (k : Fin 2) (X : SpecialLinear.sl (Fin 2) ℚ) :
    embedSL2Mat k X.val ∈ Symplectic.sp (Fin 2) ℚ := by
  rw [Symplectic.sp, mem_skewAdj_iff_sp4]; have htr := sl2_diag_neg X
  fin_cases k <;> ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [embedSL2Mat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, htr]

private lemma embedSL2Mat_mul (k : Fin 2) (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    embedSL2Mat k X * embedSL2Mat k Y = embedSL2Mat k (X * Y) := by
  fin_cases k <;> ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [embedSL2Mat, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Block-diagonal custodial embedding `sl(2, ℚ) ↪ sp(4, ℚ)` on the `(e_k, e_{k+2})` symplectic plane. -/
def sp4EmbedSL2 (k : Fin 2) : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Symplectic.sp (Fin 2) ℚ where
  toFun X := ⟨embedSL2Mat k X.val, embedSL2Mat_mem_sp4 k X⟩
  map_add' X Y := Subtype.ext <| by fin_cases k <;> ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embedSL2Mat]
  map_smul' c X := Subtype.ext <| by fin_cases k <;> ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embedSL2Mat]
  map_lie' {X Y} := Subtype.ext <| by
    change embedSL2Mat k (X.val * Y.val - Y.val * X.val) =
      embedSL2Mat k X.val * embedSL2Mat k Y.val - embedSL2Mat k Y.val * embedSL2Mat k X.val
    rw [embedSL2Mat_mul, embedSL2Mat_mul]
    fin_cases k <;> ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embedSL2Mat]

/-- Left (`sl₂_L` on `(e₀, e₂)`) and right (`sl₂_R` on `(e₁, e₃)`) custodial embeddings into `sp(4, ℚ)`. -/
abbrev sp4EmbedSL2L : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Symplectic.sp (Fin 2) ℚ := sp4EmbedSL2 0
abbrev sp4EmbedSL2R : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Symplectic.sp (Fin 2) ℚ := sp4EmbedSL2 1

/-- The `1`-dimensional composite-Higgs vacuum direction `v₀ = e₀ ∧ e₂ - e₁ ∧ e₃` in `B2Idx → ℚ`. -/
def higgsVacDir : B2Idx → ℚ := Pi.single (Sum.inl ()) (1 : ℚ)

/-- **Exact `SO(5)/SO(4) ≅ Sp(4)/(SU(2)_L × SU(2)_R)` Stabilizer Characterization:**
`M ∈ sp(4, ℚ)` annihilates the `1`-dim Higgs direction `v₀` in `Λ²₀(ℚ⁴)` iff
`M = sp4EmbedSL2L X + sp4EmbedSL2R Y` for some `X, Y ∈ sl(2, ℚ)`. -/
theorem sp4_higgs_stabilizer_iff (M : Symplectic.sp (Fin 2) ℚ) :
    (c2_iso_b2_lieEquiv M).val *ᵥ higgsVacDir = 0 ↔
      ∃ X Y : SpecialLinear.sl (Fin 2) ℚ, M = sp4EmbedSL2L X + sp4EmbedSL2R Y := by
  have ⟨hDD, hB10, hC10⟩ := sp4_entry_eqs M
  constructor
  · intro hFix
    have hcol : ∀ a : B2Idx, primWedge2Mat M.val a (Sum.inl ()) = 0 := fun a => by
      simpa [c2_iso_b2_lieEquiv_val, higgsVacDir, Matrix.mulVec_single_one] using congrFun hFix a
    have hb01 : M.val (Sum.inl 0) (Sum.inr 1) = 0 := by have h := hcol (Sum.inr (Sum.inl 0)); simp [primWedge2Mat, mul_primIncl_apply, primProj_mul_apply, wedge2Mat, pairOf, fin4EquivSum2, hB10] at h; linarith
    have ha01 : M.val (Sum.inl 0) (Sum.inl 1) = 0 := by have h := hcol (Sum.inr (Sum.inl 1)); simp [primWedge2Mat, mul_primIncl_apply, primProj_mul_apply, wedge2Mat, pairOf, fin4EquivSum2, hDD] at h; linarith
    have hc01 : M.val (Sum.inr 0) (Sum.inl 1) = 0 := by have h := hcol (Sum.inr (Sum.inr 0)); simp [primWedge2Mat, mul_primIncl_apply, primProj_mul_apply, wedge2Mat, pairOf, fin4EquivSum2, hC10] at h; linarith
    have ha10 : M.val (Sum.inl 1) (Sum.inl 0) = 0 := by have h := hcol (Sum.inr (Sum.inr 1)); simp [primWedge2Mat, mul_primIncl_apply, primProj_mul_apply, wedge2Mat, pairOf, fin4EquivSum2, hDD] at h; linarith
    refine ⟨⟨!![M.val (Sum.inl 0) (Sum.inl 0), M.val (Sum.inl 0) (Sum.inr 0); M.val (Sum.inr 0) (Sum.inl 0), -M.val (Sum.inl 0) (Sum.inl 0)],
        LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_two])⟩,
      ⟨!![M.val (Sum.inl 1) (Sum.inl 1), M.val (Sum.inl 1) (Sum.inr 1); M.val (Sum.inr 1) (Sum.inl 1), -M.val (Sum.inl 1) (Sum.inl 1)],
        LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_two])⟩, ?_⟩
    apply Subtype.ext; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [sp4EmbedSL2, embedSL2Mat, hDD, hB10, hC10, hb01, ha01, hc01, ha10]
  · rintro ⟨X, Y, rfl⟩
    have hX := sl2_diag_neg X; have hY := sl2_diag_neg Y
    funext a; rw [c2_iso_b2_lieEquiv_val, higgsVacDir, Matrix.mulVec_single_one]
    rcases a with ⟨⟩ | (i | i) <;> (try fin_cases i) <;>
      simp [primWedge2Mat, mul_primIncl_apply, primProj_mul_apply, wedge2Mat, pairOf,
        fin4EquivSum2, sp4EmbedSL2, embedSL2Mat, hX, hY]

private lemma sp4EmbedSL2_injective (k : Fin 2) : Function.Injective (sp4EmbedSL2 k) := by
  intro X₁ X₂ hEq; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
  · simpa [sp4EmbedSL2, embedSL2Mat] using congrArg (fun M : Symplectic.sp (Fin 2) ℚ => M.val (Sum.inl k) (Sum.inl k)) hEq
  · simpa [sp4EmbedSL2, embedSL2Mat] using congrArg (fun M : Symplectic.sp (Fin 2) ℚ => M.val (Sum.inl k) (Sum.inr k)) hEq
  · simpa [sp4EmbedSL2, embedSL2Mat] using congrArg (fun M : Symplectic.sp (Fin 2) ℚ => M.val (Sum.inr k) (Sum.inl k)) hEq
  · simpa [sp4EmbedSL2, embedSL2Mat] using congrArg (fun M : Symplectic.sp (Fin 2) ℚ => M.val (Sum.inr k) (Sum.inr k)) hEq

/-- **Custodial `SU(2)_L × SU(2)_R ⊂ Sp(4) ≅ SO(5)` Subalgebra Bridge:**
`sp4EmbedSL2L` and `sp4EmbedSL2R` are injective commuting Lie embeddings whose image fixes the
`1`-dim Higgs direction `v₀` (exact `SO(4) ≅ SU(2)_L × SU(2)_R` stabilizer of `SO(5)/SO(4)`). -/
theorem sp4_custodial_su2_subalgebra_embed :
    Function.Injective sp4EmbedSL2L ∧
    Function.Injective sp4EmbedSL2R ∧
    (∀ X Y : SpecialLinear.sl (Fin 2) ℚ, ⁅sp4EmbedSL2L X, sp4EmbedSL2R Y⁆ = 0) ∧
    (∀ X Y : SpecialLinear.sl (Fin 2) ℚ,
      (c2_iso_b2_lieEquiv (sp4EmbedSL2L X + sp4EmbedSL2R Y)).val *ᵥ higgsVacDir = 0) :=
  ⟨sp4EmbedSL2_injective 0, sp4EmbedSL2_injective 1, fun X Y => Subtype.ext <| by
      change embedSL2Mat 0 X.val * embedSL2Mat 1 Y.val - embedSL2Mat 1 Y.val * embedSL2Mat 0 X.val = 0
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [embedSL2Mat, Matrix.mul_apply, Fintype.sum_sum_type],
    fun X Y => (sp4_higgs_stabilizer_iff _).mpr ⟨X, Y, rfl⟩⟩

end EverythingIsALie.Lie.Algebras