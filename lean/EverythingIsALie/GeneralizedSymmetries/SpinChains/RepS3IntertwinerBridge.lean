/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepS3FusionCategory

/-!
# Concrete `S₃`-Equivariant Intertwiner Derivation of the `Rep(S₃)` 6j Symbols

Derives `RepS3FusionCategory.fSymbol` directly as the 6j recoupling matrix of explicit
`S₃`-equivariant orthonormal Clebsch–Gordan intertwiners built from `trivRep`, `signRep`, and
`stdRep` of `S₃ = Equiv.Perm (Fin 3)`:
1. **Orthonormal Realization (`stdOrthRep`) and `repMat`:** Conjugates `stdRep` via an explicit
   invertible `2 × 2` matrix `stdBasisP` mapping `(e₁, e₂)` on the zero-sum hyperplane to the
   orthonormal basis `u₀ = (1, 1, -2)/√6`, `u₁ = (1, -1, 0)/√2`.
2. **Orthonormal `S₃`-Equivariant Intertwiners (`cgIntertwiner`):** Proves bilinearity, exact
   `S₃`-equivariance, and full channel/basis orthonormality (`cgIntertwiner_isometry`).
3. **Exact 6j Recoupling and Symmetric Braiding:** Proves `cgIntertwiner_recoupling_eq_fSymbol`,
   extracts `fSymbol` directly as the intertwiner overlap (`fSymbol_eq_intertwiner_overlap`), and
   verifies the symmetric braiding `rSymbol` (`R^{a,b}_c R^{b,a}_c = 1`).
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepS3

open scoped Matrix

/-! ### 1. Orthonormal Realization of `stdRep` and Unified `repMat` -/

private lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Invertible change-of-basis matrix from `(e₁, e₂)` on the zero-sum hyperplane in `ℝ³`
to the orthonormal basis `u₀ = (1, 1, -2)/√6`, `u₁ = (1, -1, 0)/√2`. -/
noncomputable def stdBasisP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, Real.sqrt 3 / Real.sqrt 2], ![Real.sqrt 2, -(1 / Real.sqrt 2)]]

/-- Explicit inverse of `stdBasisP`, mapping orthonormal coordinates back to `(e₁, e₂)`. -/
noncomputable def stdBasisPInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / (Real.sqrt 2 * Real.sqrt 3), 1 / Real.sqrt 2], ![2 / (Real.sqrt 2 * Real.sqrt 3), 0]]

theorem stdBasisP_mul_inv : stdBasisP * stdBasisPInv = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    simp only [stdBasisP, stdBasisPInv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false]
  all_goals field_simp [sqrt2_ne_zero, sqrt3_ne_zero]; try rw [sqrt2_sq]
  all_goals ring
theorem stdBasisP_inv_mul : stdBasisPInv * stdBasisP = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    simp only [stdBasisP, stdBasisPInv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false]
  all_goals field_simp [sqrt2_ne_zero, sqrt3_ne_zero]; try rw [sqrt2_sq]
  all_goals ring
theorem stdBasisP_inv_eq : stdBasisP⁻¹ = stdBasisPInv := Matrix.inv_eq_right_inv stdBasisP_mul_inv

/-- `stdBasisP⁻¹` embeds `ℝ²` isometrically onto the zero-sum hyperplane in `ℝ³`. -/
theorem stdOrthEmbed_isometry (x : Fin 2 → ℝ) :
    ∑ i : Fin 3, (stdEmbed (stdBasisP⁻¹ *ᵥ x) i) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [stdBasisP_inv_eq]
  simp only [Fin.sum_univ_three, stdEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdBasisPInv,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, zero_mul, add_zero]
  field_simp [sqrt2_ne_zero, sqrt3_ne_zero]; ring_nf; simp only [sqrt2_sq, sqrt3_sq]; ring

/-- Orthogonal 2D standard representation of `S₃` obtained by conjugating `stdRep` by `stdBasisP`. -/
noncomputable def stdOrthRep : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun g := stdBasisP * stdRep g * stdBasisP⁻¹
  map_one' := by simp [stdBasisP_inv_eq, stdBasisP_mul_inv]
  map_mul' g h := by
    rw [map_mul, stdBasisP_inv_eq]
    calc stdBasisP * (stdRep g * stdRep h) * stdBasisPInv
        = stdBasisP * stdRep g * (stdBasisPInv * stdBasisP) * stdRep h * stdBasisPInv := by
            rw [stdBasisP_inv_mul]; simp [Matrix.mul_assoc]
      _ = (stdBasisP * stdRep g * stdBasisPInv) * (stdBasisP * stdRep h * stdBasisPInv) := by
            simp [Matrix.mul_assoc]

/-- Explicit conjugacy isomorphism between `stdRep` and the orthogonal `stdOrthRep`. -/
theorem stdOrthRep_conj_stdRep (g : Equiv.Perm (Fin 3)) :
    stdBasisP * stdRep g * stdBasisP⁻¹ = stdOrthRep g := rfl

private def qAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
private def qSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
private def qNeg (x : ℤ × ℤ) : ℤ × ℤ := (-x.1, -x.2)
private def qScale (k : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (k * x.1, k * x.2)
private def qMul (d : ℕ) (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + (d : ℤ) * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private noncomputable def qReal (d : ℕ) (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt (d : ℝ)
private lemma qReal_add (d : ℕ) (x y : ℤ × ℤ) : qReal d (qAdd x y) = qReal d x + qReal d y := by simp only [qReal, qAdd, Int.cast_add]; ring
private lemma qReal_sub (d : ℕ) (x y : ℤ × ℤ) : qReal d (qSub x y) = qReal d x - qReal d y := by simp only [qReal, qSub, Int.cast_sub]; ring
private lemma qReal_neg (d : ℕ) (x : ℤ × ℤ) : qReal d (qNeg x) = -qReal d x := by simp only [qReal, qNeg, Int.cast_neg]; ring
private lemma qReal_scale (d : ℕ) (k : ℤ) (x : ℤ × ℤ) : qReal d (qScale k x) = (k : ℝ) * qReal d x := by simp only [qReal, qScale, Int.cast_mul]; ring
private lemma qReal_mul (d : ℕ) (x y : ℤ × ℤ) : qReal d (qMul d x y) = qReal d x * qReal d y := by
  simp only [qReal, qMul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linear_combination -((x.2 : ℝ) * (y.2 : ℝ)) * Real.mul_self_sqrt (Nat.cast_nonneg d)
private def stdOrthInt (g : Equiv.Perm (Fin 3)) (i j : Fin 2) : ℤ × ℤ :=
  let m := stdRepIntMatrix g
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => (m 1 0 + 2 * m 1 1, 0) | ⟨0, _⟩, ⟨1, _⟩ => (0, m 1 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, (2 * m 0 0 + 4 * m 0 1 - m 1 0 - 2 * m 1 1) / 3) | ⟨1, _⟩, ⟨1, _⟩ => (2 * m 0 0 - m 1 0, 0)
private lemma two_mul_stdOrthRep (g : Equiv.Perm (Fin 3)) (i j : Fin 2) : 2 * stdOrthRep g i j = qReal 3 (stdOrthInt g i j) := by
  have hdivInt : 3 * ((2 * stdRepIntMatrix g 0 0 + 4 * stdRepIntMatrix g 0 1 - stdRepIntMatrix g 1 0 - 2 * stdRepIntMatrix g 1 1) / 3) =
      2 * stdRepIntMatrix g 0 0 + 4 * stdRepIntMatrix g 0 1 - stdRepIntMatrix g 1 0 - 2 * stdRepIntMatrix g 1 1 := by revert g; decide
  have hdiv : (3 : ℝ) * (((2 * stdRepIntMatrix g 0 0 + 4 * stdRepIntMatrix g 0 1 - stdRepIntMatrix g 1 0 - 2 * stdRepIntMatrix g 1 1) / 3 : ℤ) : ℝ) =
      2 * (stdRepIntMatrix g 0 0 : ℝ) + 4 * (stdRepIntMatrix g 0 1 : ℝ) - (stdRepIntMatrix g 1 0 : ℝ) - 2 * (stdRepIntMatrix g 1 1 : ℝ) := by exact_mod_cast hdivInt
  change 2 * (stdBasisP * stdRep g * stdBasisP⁻¹) i j = qReal 3 (stdOrthInt g i j)
  rw [stdBasisP_inv_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [stdBasisP, stdBasisPInv, stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
      Matrix.map_apply, Int.coe_castRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, stdOrthInt, qReal, Nat.cast_ofNat, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero, zero_add]
  all_goals field_simp [sqrt2_ne_zero, sqrt3_ne_zero]; try rw [sqrt2_sq]
  all_goals try rw [sqrt3_sq]
  all_goals linarith [hdiv]

/-- `stdOrthRep g` is an orthogonal `2 × 2` matrix for every `g ∈ S₃`. -/
theorem stdOrthRep_orthogonal (g : Equiv.Perm (Fin 3)) : (stdOrthRep g)ᵀ * stdOrthRep g = 1 := by
  have hz3 : ∀ i j : Fin 2,
      qAdd (qMul 3 (stdOrthInt g 0 i) (stdOrthInt g 0 j)) (qMul 3 (stdOrthInt g 1 i) (stdOrthInt g 1 j)) =
      if i = j then (4, 0) else (0, 0) := by revert g; decide
  ext i j; have hreal := congrArg (qReal 3) (hz3 i j)
  simp only [qReal_add, qReal_mul, ← two_mul_stdOrthRep] at hreal
  rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.transpose_apply, Matrix.one_apply]
  split_ifs at hreal ⊢ <;>
    simp only [qReal, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at hreal <;> linarith

/-- `stdOrthRep` has the same character as `stdRep`. -/
theorem stdOrthRep_trace (g : Equiv.Perm (Fin 3)) : Matrix.trace (stdOrthRep g) = Matrix.trace (stdRep g) := by
  change Matrix.trace (stdBasisP * stdRep g * stdBasisP⁻¹) = Matrix.trace (stdRep g)
  rw [Matrix.trace_mul_cycle, stdBasisP_inv_eq, stdBasisP_inv_mul, Matrix.one_mul]

/-- Unified orthogonal concrete `S₃` representations indexed by `RepS3Obj`. -/
noncomputable def repMat : (a : RepS3Obj) → Equiv.Perm (Fin 3) → Matrix (Fin (qDim a)) (Fin (qDim a)) ℝ
  | .triv, g => trivRep g | .sign, g => signRep g | .std, g => stdOrthRep g

theorem repMat_one (a : RepS3Obj) : repMat a 1 = 1 := by cases a <;> exact map_one _
theorem repMat_mul (a : RepS3Obj) (g h : Equiv.Perm (Fin 3)) :
    repMat a (g * h) = repMat a g * repMat a h := by cases a <;> exact map_mul _ g h

private lemma sign_sq_real (g : Equiv.Perm (Fin 3)) : ((Equiv.Perm.sign g : ℤ) : ℝ) * ((Equiv.Perm.sign g : ℤ) : ℝ) = 1 := by
  have h : (Equiv.Perm.sign g : ℤ) * (Equiv.Perm.sign g : ℤ) = 1 := by
    cases Int.units_eq_one_or (Equiv.Perm.sign g) with | inl h1 => simp [h1] | inr h1 => simp [h1]
  exact_mod_cast h
/-- Every representation in `repMat` is orthogonal. -/
theorem repMat_orthogonal (a : RepS3Obj) (g : Equiv.Perm (Fin 3)) : (repMat a g)ᵀ * repMat a g = 1 := by
  cases a with
  | triv => change (trivRep g)ᵀ * trivRep g = 1; simp [trivRep]
  | sign =>
    change (signRep g)ᵀ * signRep g = 1; ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]; exact sign_sq_real g
  | std => exact stdOrthRep_orthogonal g
theorem repMat_trace_eq_repChar (a : RepS3Obj) (g : Equiv.Perm (Fin 3)) : Matrix.trace (repMat a g) = repChar a g := by
  cases a with | triv => rfl | sign => rfl | std => exact stdOrthRep_trace g

/-! ### 2. Explicit `S₃`-Equivariant Orthonormal Clebsch–Gordan Intertwiners -/

private def f0 (a : RepS3Obj) : Fin (qDim a) := ⟨0, by cases a <;> decide⟩
private def f1 : Fin (qDim .std) := ⟨1, by decide⟩
private def mk1 (a : RepS3Obj) (x : ℝ) : Fin (qDim a) → ℝ := fun _ => x
private def mk2 (x y : ℝ) : Fin (qDim .std) → ℝ := fun i => if i.1 = 0 then x else y

/-- Explicit orthonormal `S₃`-equivariant Clebsch–Gordan intertwiners `V_a ⊗ V_b → V_c`. -/
noncomputable def cgIntertwiner (a b c : RepS3Obj) :
    (Fin (qDim a) → ℝ) → (Fin (qDim b) → ℝ) → (Fin (qDim c) → ℝ) :=
  match a with
  | .triv => match b with
    | .triv => match c with | .triv => fun u v => mk1 .triv (u (f0 .triv) * v (f0 .triv)) | _ => fun _ _ => 0
    | .sign => match c with | .sign => fun u v => mk1 .sign (u (f0 .triv) * v (f0 .sign)) | _ => fun _ _ => 0
    | .std  => match c with | .std  => fun u v => mk2 (u (f0 .triv) * v (f0 .std)) (u (f0 .triv) * v f1) | _ => fun _ _ => 0
  | .sign => match b with
    | .triv => match c with | .sign => fun u v => mk1 .sign (u (f0 .sign) * v (f0 .triv)) | _ => fun _ _ => 0
    | .sign => match c with | .triv => fun u v => mk1 .triv (u (f0 .sign) * v (f0 .sign)) | _ => fun _ _ => 0
    | .std  => match c with | .std  => fun u v => mk2 (u (f0 .sign) * v f1) (-(u (f0 .sign) * v (f0 .std))) | _ => fun _ _ => 0
  | .std => match b with
    | .triv => match c with | .std => fun u v => mk2 (u (f0 .std) * v (f0 .triv)) (u f1 * v (f0 .triv)) | _ => fun _ _ => 0
    | .sign => match c with | .std => fun u v => mk2 (-(u f1 * v (f0 .sign))) (u (f0 .std) * v (f0 .sign)) | _ => fun _ _ => 0
    | .std => match c with
      | .triv => fun u v => mk1 .triv ((u (f0 .std) * v (f0 .std) + u f1 * v f1) / Real.sqrt 2)
      | .sign => fun u v => mk1 .sign ((u (f0 .std) * v f1 - u f1 * v (f0 .std)) / Real.sqrt 2)
      | .std  => fun u v => mk2 ((u (f0 .std) * v (f0 .std) - u f1 * v f1) / Real.sqrt 2)
                                (-((u (f0 .std) * v f1 + u f1 * v (f0 .std)) / Real.sqrt 2))

private lemma funext_qDim (a : RepS3Obj) {f g : Fin (qDim a) → ℝ} :
    (match a with
     | .triv => f (f0 .triv) = g (f0 .triv) | .sign => f (f0 .sign) = g (f0 .sign)
     | .std => f (f0 .std) = g (f0 .std) ∧ f f1 = g f1) → f = g := by
  cases a with
  | triv | sign => intro h0; ext ⟨k, hk⟩; cases k with | zero => exact h0 | succ _ => dsimp [qDim] at hk; omega
  | std => intro ⟨h0, h1⟩; ext ⟨k, hk⟩; rcases k with _ | _ | k; exact h0; exact h1; dsimp [qDim] at hk; omega

private lemma forall_qDim (a : RepS3Obj) {P : Fin (qDim a) → Prop} :
    (match a with | .triv => P (f0 .triv) | .sign => P (f0 .sign) | .std => P (f0 .std) ∧ P f1) → ∀ i, P i := by
  cases a with
  | triv | sign => intro h0 ⟨k, hk⟩; cases k with | zero => exact h0 | succ _ => dsimp [qDim] at hk; omega
  | std => intro ⟨h0, h1⟩ ⟨k, hk⟩; rcases k with _ | _ | k; exact h0; exact h1; dsimp [qDim] at hk; omega

private lemma mk1_f0 (a : RepS3Obj) (x : ℝ) : mk1 a x (f0 a) = x := rfl
private lemma mk2_f0 (x y : ℝ) : mk2 x y (f0 .std) = x := rfl
private lemma mk2_f1 (x y : ℝ) : mk2 x y f1 = y := rfl
private lemma mulVec_triv (g : Equiv.Perm (Fin 3)) (u : Fin (qDim .triv) → ℝ) : (repMat .triv g *ᵥ u) (f0 .triv) = u (f0 .triv) := by
  change ∑ j : Fin 1, trivRep g 0 j * u j = u (f0 .triv); simp [trivRep]; rfl
private lemma mulVec_sign (g : Equiv.Perm (Fin 3)) (u : Fin (qDim .sign) → ℝ) : (repMat .sign g *ᵥ u) (f0 .sign) = ((Equiv.Perm.sign g : ℤ) : ℝ) * u (f0 .sign) := by
  change ∑ j : Fin 1, signRep g 0 j * u j = _; simp [signRep]; rfl
private lemma mulVec_std0 (g : Equiv.Perm (Fin 3)) (u : Fin (qDim .std) → ℝ) : (repMat .std g *ᵥ u) (f0 .std) = stdOrthRep g 0 0 * u (f0 .std) + stdOrthRep g 0 1 * u f1 := by
  change ∑ j : Fin 2, stdOrthRep g 0 j * u j = _; rw [Fin.sum_univ_two]; rfl
private lemma mulVec_std1 (g : Equiv.Perm (Fin 3)) (u : Fin (qDim .std) → ℝ) : (repMat .std g *ᵥ u) f1 = stdOrthRep g 1 0 * u (f0 .std) + stdOrthRep g 1 1 * u f1 := by
  change ∑ j : Fin 2, stdOrthRep g 1 j * u j = _; rw [Fin.sum_univ_two]; rfl
theorem cgIntertwiner_eq_zero_of_fusionCoeff_zero {a b c : RepS3Obj} (h : fusionCoeff a b c = 0) (u : Fin (qDim a) → ℝ) (v : Fin (qDim b) → ℝ) :
    cgIntertwiner a b c u v = 0 := by cases a <;> cases b <;> cases c <;> simp [fusionCoeff] at h <;> rfl
/-- Left linearity of `cgIntertwiner`. -/
theorem cgIntertwiner_linear_left (a b c : RepS3Obj) (u₁ u₂ : Fin (qDim a) → ℝ) (r₁ r₂ : ℝ) (v : Fin (qDim b) → ℝ) :
    cgIntertwiner a b c (r₁ • u₁ + r₂ • u₂) v = r₁ • cgIntertwiner a b c u₁ v + r₂ • cgIntertwiner a b c u₂ v := by
  cases a <;> cases b <;> cases c
  all_goals apply funext_qDim; try constructor
  all_goals dsimp only [cgIntertwiner]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mk1_f0, mk2_f0, mk2_f1]; ring
/-- Right linearity of `cgIntertwiner`. -/
theorem cgIntertwiner_linear_right (a b c : RepS3Obj) (u : Fin (qDim a) → ℝ) (v₁ v₂ : Fin (qDim b) → ℝ) (r₁ r₂ : ℝ) :
    cgIntertwiner a b c u (r₁ • v₁ + r₂ • v₂) = r₁ • cgIntertwiner a b c u v₁ + r₂ • cgIntertwiner a b c u v₂ := by
  cases a <;> cases b <;> cases c
  all_goals apply funext_qDim; try constructor
  all_goals dsimp only [cgIntertwiner]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mk1_f0, mk2_f0, mk2_f1]; ring
private noncomputable def cgLeftLin (a b c : RepS3Obj) (v : Fin (qDim b) → ℝ) : (Fin (qDim a) → ℝ) →ₗ[ℝ] (Fin (qDim c) → ℝ) where
  toFun u := cgIntertwiner a b c u v
  map_add' u₁ u₂ := by simpa using cgIntertwiner_linear_left a b c u₁ u₂ 1 1 v
  map_smul' r u := by
    have h0 : cgIntertwiner a b c 0 v = 0 := by simpa using cgIntertwiner_linear_left a b c 0 0 0 0 v
    simpa [h0] using cgIntertwiner_linear_left a b c u 0 r 0 v
private noncomputable def cgRightLin (a b c : RepS3Obj) (u : Fin (qDim a) → ℝ) : (Fin (qDim b) → ℝ) →ₗ[ℝ] (Fin (qDim c) → ℝ) where
  toFun v := cgIntertwiner a b c u v
  map_add' v₁ v₂ := by simpa using cgIntertwiner_linear_right a b c u v₁ v₂ 1 1
  map_smul' r v := by
    have h0 : cgIntertwiner a b c u 0 = 0 := by simpa using cgIntertwiner_linear_right a b c u 0 0 0 0
    simpa [h0] using cgIntertwiner_linear_right a b c u v 0 r 0
private lemma cgLeftLin_apply (a b c : RepS3Obj) (v : Fin (qDim b) → ℝ) (u : Fin (qDim a) → ℝ) : cgLeftLin a b c v u = cgIntertwiner a b c u v := rfl
private lemma cgRightLin_apply (a b c : RepS3Obj) (u : Fin (qDim a) → ℝ) (v : Fin (qDim b) → ℝ) : cgRightLin a b c u v = cgIntertwiner a b c u v := rfl
private lemma vec_eq_sum_single {n : ℕ} (u : Fin n → ℝ) : u = ∑ p : Fin n, u p • Pi.single p (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]
private lemma cgIntertwiner_expand (a b c : RepS3Obj) (u : Fin (qDim a) → ℝ) (v : Fin (qDim b) → ℝ) :
    cgIntertwiner a b c u v = ∑ p, ∑ q, (u p * v q) • cgIntertwiner a b c (Pi.single p 1) (Pi.single q 1) := by
  rw [← cgLeftLin_apply]; conv_lhs => rw [vec_eq_sum_single u]
  rw [map_sum]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, cgLeftLin_apply, ← cgRightLin_apply]; conv_lhs => rw [vec_eq_sum_single v]
  rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_smul, cgRightLin_apply]

/-- Exact `S₃`-equivariance of `cgIntertwiner` on every fusion channel `(a, b, c)`. -/
theorem cgIntertwiner_equivariant (a b c : RepS3Obj) (g : Equiv.Perm (Fin 3))
    (u : Fin (qDim a) → ℝ) (v : Fin (qDim b) → ℝ) :
    cgIntertwiner a b c (repMat a g *ᵥ u) (repMat b g *ᵥ v) = repMat c g *ᵥ cgIntertwiner a b c u v := by
  have hzDet : ∀ s : Equiv.Perm (Fin 3), ∀ p q : Fin 2,
      qSub (qMul 3 (stdOrthInt s 0 p) (stdOrthInt s 1 q)) (qMul 3 (stdOrthInt s 1 p) (stdOrthInt s 0 q)) =
      if p = q then (0, 0) else if p = 0 then (4 * (Equiv.Perm.sign s : ℤ), 0) else (-4 * (Equiv.Perm.sign s : ℤ), 0) := by decide
  have hzJ : ∀ s : Equiv.Perm (Fin 3), ∀ i j : Fin 2,
      qScale (Equiv.Perm.sign s : ℤ) (if i = 0 then stdOrthInt s 1 j else qNeg (stdOrthInt s 0 j)) =
      if j = 0 then qNeg (stdOrthInt s i 1) else stdOrthInt s i 0 := by decide
  have hzS : ∀ s : Equiv.Perm (Fin 3), ∀ p q k : Fin 2,
      (if k = 0 then qSub (qMul 3 (stdOrthInt s 0 p) (stdOrthInt s 0 q)) (qMul 3 (stdOrthInt s 1 p) (stdOrthInt s 1 q))
       else qNeg (qAdd (qMul 3 (stdOrthInt s 0 p) (stdOrthInt s 1 q)) (qMul 3 (stdOrthInt s 1 p) (stdOrthInt s 0 q)))) =
      qScale 2 (if p = 0 ∧ q = 0 then stdOrthInt s k 0 else if p = 1 ∧ q = 1 then qNeg (stdOrthInt s k 0) else qNeg (stdOrthInt s k 1)) := by decide
  have horth : ∀ p q : Fin 2, stdOrthRep g 0 p * stdOrthRep g 0 q + stdOrthRep g 1 p * stdOrthRep g 1 q =
      if p = q then 1 else 0 := fun p q => by
    have h := congrFun (congrFun (stdOrthRep_orthogonal g) p) q
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [Matrix.transpose_apply, Matrix.one_apply] using h
  have hdet : ∀ p q : Fin 2, stdOrthRep g 0 p * stdOrthRep g 1 q - stdOrthRep g 1 p * stdOrthRep g 0 q =
      if p = q then 0 else if p = 0 then ((Equiv.Perm.sign g : ℤ) : ℝ) else -((Equiv.Perm.sign g : ℤ) : ℝ) := fun p q => by
    have hr := congrArg (qReal 3) (hzDet g p q); simp only [qReal_sub, qReal_mul, ← two_mul_stdOrthRep] at hr
    split_ifs at hr ⊢ <;> simp only [qReal, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at hr <;> linarith
  have hJ : ∀ i j : Fin 2, ((Equiv.Perm.sign g : ℤ) : ℝ) * (if i = 0 then stdOrthRep g 1 j else -stdOrthRep g 0 j) =
      if j = 0 then -stdOrthRep g i 1 else stdOrthRep g i 0 := fun i j => by
    have hr := congrArg (qReal 3) (hzJ g i j)
    fin_cases i <;> fin_cases j <;> simp only [qReal_scale, qReal_neg, ← two_mul_stdOrthRep, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false] at hr ⊢ <;> linarith
  have hstd3 : ∀ p q k : Fin 2,
      (if k = 0 then stdOrthRep g 0 p * stdOrthRep g 0 q - stdOrthRep g 1 p * stdOrthRep g 1 q
       else -(stdOrthRep g 0 p * stdOrthRep g 1 q + stdOrthRep g 1 p * stdOrthRep g 0 q)) =
      if p = 0 ∧ q = 0 then stdOrthRep g k 0 else if p = 1 ∧ q = 1 then -stdOrthRep g k 0 else -stdOrthRep g k 1 := fun p q k => by
    have hr := congrArg (qReal 3) (hzS g p q k)
    fin_cases p <;> fin_cases q <;> fin_cases k <;>
      simp only [qReal_sub, qReal_add, qReal_neg, qReal_mul, qReal_scale, ← two_mul_stdOrthRep, Int.cast_ofNat, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at hr ⊢ <;> linarith
  cases a <;> cases b <;> cases c
  all_goals apply funext_qDim; try constructor
  all_goals dsimp only [cgIntertwiner]; simp only [mulVec_triv, mulVec_sign, mulVec_std0, mulVec_std1, mk1_f0, mk2_f0, mk2_f1, Pi.zero_apply]
  all_goals try ring1
  · linear_combination (u (f0 .sign) * v (f0 .sign)) * sign_sq_real g
  · have h0 := hJ 0 0; have h1 := hJ 0 1; simp only [Fin.reduceEq, ite_true, ite_false] at h0 h1; linear_combination (u (f0 .sign) * v (f0 .std)) * h0 + (u (f0 .sign) * v f1) * h1
  · have h0 := hJ 1 0; have h1 := hJ 1 1; simp only [Fin.reduceEq, ite_true, ite_false] at h0 h1; linear_combination (u (f0 .sign) * v (f0 .std)) * h0 + (u (f0 .sign) * v f1) * h1
  · have h0 := hJ 0 0; have h1 := hJ 0 1; simp only [Fin.reduceEq, ite_true, ite_false] at h0 h1; linear_combination -(u (f0 .std) * v (f0 .sign)) * h0 - (u f1 * v (f0 .sign)) * h1
  · have h0 := hJ 1 0; have h1 := hJ 1 1; simp only [Fin.reduceEq, ite_true, ite_false] at h0 h1; linear_combination -(u (f0 .std) * v (f0 .sign)) * h0 - (u f1 * v (f0 .sign)) * h1
  · have h00 := horth 0 0; have h01 := horth 0 1; have h10 := horth 1 0; have h11 := horth 1 1; simp only [Fin.reduceEq, ite_true, ite_false] at h00 h01 h10 h11
    field_simp [sqrt2_ne_zero]; linear_combination (u (f0 .std) * v (f0 .std)) * h00 + (u (f0 .std) * v f1) * h01 + (u f1 * v (f0 .std)) * h10 + (u f1 * v f1) * h11
  · have h00 := hdet 0 0; have h01 := hdet 0 1; have h10 := hdet 1 0; have h11 := hdet 1 1; simp only [Fin.reduceEq, ite_true, ite_false] at h00 h01 h10 h11
    field_simp [sqrt2_ne_zero]; linear_combination (u (f0 .std) * v (f0 .std)) * h00 + (u (f0 .std) * v f1) * h01 + (u f1 * v (f0 .std)) * h10 + (u f1 * v f1) * h11
  · have h00 := hstd3 0 0 0; have h01 := hstd3 0 1 0; have h10 := hstd3 1 0 0; have h11 := hstd3 1 1 0; simp only [Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h00 h01 h10 h11
    field_simp [sqrt2_ne_zero]; linear_combination (u (f0 .std) * v (f0 .std)) * h00 + (u (f0 .std) * v f1) * h01 + (u f1 * v (f0 .std)) * h10 + (u f1 * v f1) * h11
  · have h00 := hstd3 0 0 1; have h01 := hstd3 0 1 1; have h10 := hstd3 1 0 1; have h11 := hstd3 1 1 1; simp only [Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h00 h01 h10 h11
    field_simp [sqrt2_ne_zero]; linear_combination (u (f0 .std) * v (f0 .std)) * h00 + (u (f0 .std) * v f1) * h01 + (u f1 * v (f0 .std)) * h10 + (u f1 * v f1) * h11

private def qSumFin : {n : ℕ} → (Fin n → ℤ × ℤ) → ℤ × ℤ | 1, f => f 0 | 2, f => qAdd (f 0) (f 1) | _, _ => (0, 0)
private lemma qReal_sumFin {n : ℕ} (hn : n = 1 ∨ n = 2) (f : Fin n → ℤ × ℤ) : qReal 2 (qSumFin f) = ∑ i : Fin n, qReal 2 (f i) := by
  rcases hn with rfl | rfl <;> simp [qSumFin, qReal_add, Fin.sum_univ_two]
private lemma qDim_eq_one_or_two (a : RepS3Obj) : qDim a = 1 ∨ qDim a = 2 := by cases a <;> simp [qDim]
private def cgBasis2 (a b c : RepS3Obj) : Fin (qDim a) → Fin (qDim b) → Fin (qDim c) → ℤ × ℤ :=
  match a with
  | .triv => match b with
    | .triv => match c with | .triv => fun _ _ _ => (2, 0) | _ => fun _ _ _ => (0, 0)
    | .sign => match c with | .sign => fun _ _ _ => (2, 0) | _ => fun _ _ _ => (0, 0)
    | .std  => match c with | .std => fun _ q i => if q.1 = i.1 then (2, 0) else (0, 0) | _ => fun _ _ _ => (0, 0)
  | .sign => match b with
    | .triv => match c with | .sign => fun _ _ _ => (2, 0) | _ => fun _ _ _ => (0, 0)
    | .sign => match c with | .triv => fun _ _ _ => (2, 0) | _ => fun _ _ _ => (0, 0)
    | .std  => match c with | .std => fun _ q i => if q.1 = 1 ∧ i.1 = 0 then (2, 0) else if q.1 = 0 ∧ i.1 = 1 then (-2, 0) else (0, 0) | _ => fun _ _ _ => (0, 0)
  | .std => match b with
    | .triv => match c with | .std => fun p _ i => if p.1 = i.1 then (2, 0) else (0, 0) | _ => fun _ _ _ => (0, 0)
    | .sign => match c with | .std => fun p _ i => if p.1 = 1 ∧ i.1 = 0 then (-2, 0) else if p.1 = 0 ∧ i.1 = 1 then (2, 0) else (0, 0) | _ => fun _ _ _ => (0, 0)
    | .std => match c with
      | .triv => fun p q _ => if p.1 = q.1 then (0, 1) else (0, 0)
      | .sign => fun p q _ => if p.1 = 0 ∧ q.1 = 1 then (0, 1) else if p.1 = 1 ∧ q.1 = 0 then (0, -1) else (0, 0)
      | .std  => fun p q i => if i.1 = 0 then (if p.1 = 0 ∧ q.1 = 0 then (0, 1) else if p.1 = 1 ∧ q.1 = 1 then (0, -1) else (0, 0))
          else (if p.1 = q.1 then (0, 0) else (0, -1))
private lemma single_at {a : RepS3Obj} (p k : Fin (qDim a)) :
    (Pi.single p (1 : ℝ) : Fin (qDim a) → ℝ) k = if k.1 = p.1 then 1 else 0 := by simp [Pi.single_apply, Fin.ext_iff]
private lemma two_mul_cgBasis (a b c : RepS3Obj) (p : Fin (qDim a)) (q : Fin (qDim b)) (i : Fin (qDim c)) :
    2 * cgIntertwiner a b c (Pi.single p 1) (Pi.single q 1) i = qReal 2 (cgBasis2 a b c p q i) := by
  have h2s : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by field_simp [sqrt2_ne_zero]; linarith [sqrt2_sq]
  revert p q i; cases a <;> cases b <;> cases c
  all_goals apply forall_qDim; try constructor
  all_goals apply forall_qDim; try constructor
  all_goals apply forall_qDim; try constructor
  all_goals dsimp only [cgIntertwiner, cgBasis2, mk1, mk2]; simp only [qReal, single_at, Pi.zero_apply, f0, f1,
    and_self, and_false, false_and, ite_true, ite_false, Nat.cast_ofNat, Nat.reduceEqDiff, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
    zero_div, neg_div]; try linarith [h2s]

/-- Channel and basis orthonormality of the Clebsch–Gordan intertwiners `cgIntertwiner`. -/
theorem cgIntertwiner_isometry (a b c₁ c₂ : RepS3Obj) (i : Fin (qDim c₁)) (j : Fin (qDim c₂)) :
    ∑ p : Fin (qDim a), ∑ q : Fin (qDim b),
      cgIntertwiner a b c₁ (Pi.single p 1) (Pi.single q 1) i * cgIntertwiner a b c₂ (Pi.single p 1) (Pi.single q 1) j =
    if c₁ = c₂ ∧ fusionCoeff a b c₁ = 1 ∧ i.1 = j.1 then 1 else 0 := by
  have hz2 : qSumFin (fun p => qSumFin (fun q => qMul 2 (cgBasis2 a b c₁ p q i) (cgBasis2 a b c₂ p q j))) =
      if c₁ = c₂ ∧ fusionCoeff a b c₁ = 1 ∧ i.1 = j.1 then (4, 0) else (0, 0) := by revert a b c₁ c₂ i j; decide
  have hr := congrArg (qReal 2) hz2
  rw [qReal_sumFin (qDim_eq_one_or_two a)] at hr
  simp_rw [qReal_sumFin (qDim_eq_one_or_two b), qReal_mul, ← two_mul_cgBasis] at hr
  have hfactor : ∑ p, ∑ q, (2 * cgIntertwiner a b c₁ (Pi.single p 1) (Pi.single q 1) i) *
      (2 * cgIntertwiner a b c₂ (Pi.single p 1) (Pi.single q 1) j) =
      4 * ∑ p, ∑ q, cgIntertwiner a b c₁ (Pi.single p 1) (Pi.single q 1) i *
        cgIntertwiner a b c₂ (Pi.single p 1) (Pi.single q 1) j := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hfactor] at hr; split_ifs at hr ⊢ <;>
    simp only [qReal, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at hr <;> linarith

/-! ### 3. Exact 6j Recoupling Equals `fSymbol` and Symmetric Braiding -/

private def fSym2 (a b c d e f : RepS3Obj) : ℤ × ℤ :=
  if admissible a b c d e f then
    match a, b, c, d, e, f with
    | .std, .std, .std, .std, .triv, .triv | .std, .std, .std, .std, .triv, .sign
    | .std, .std, .std, .std, .sign, .triv | .std, .std, .std, .std, .sign, .sign => (1, 0)
    | .std, .std, .std, .std, .triv, .std  | .std, .std, .std, .std, .std, .triv  => (0, 1)
    | .std, .std, .std, .std, .sign, .std  | .std, .std, .std, .std, .std, .sign  => (0, -1)
    | .std, .std, .std, .std, .std,  .std  => (0, 0)
    | .sign, .sign, .std, .std, .triv, .std | .sign, .std, .std, .triv, .std, .sign
    | .sign, .std, .std, .std, .std, .std   | .std, .sign, .sign, .std, .std, .triv
    | .std, .sign, .std, .std, .std, .std   | .std, .std, .sign, .triv, .sign, .std
    | .std, .std, .sign, .std, .std, .std   | .std, .std, .std, .sign, .std, .std => (-2, 0)
    | _, _, _, _, _, _ => (2, 0)
  else (0, 0)
private lemma two_mul_fSymbol_eq' (a b c d e f : RepS3Obj) : 2 * fSymbol a b c d e f = qReal 2 (fSym2 a b c d e f) := by
  have h2s : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by field_simp [sqrt2_ne_zero]; linarith [sqrt2_sq]
  by_cases h : admissible a b c d e f
  · simp only [fSymbol, fSym2, h, ite_true]
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> (simp [qReal]; try linarith [h2s])
  · simp [fSymbol, fSym2, h, qReal]
private def qSumObj (t : RepS3Obj → ℤ × ℤ) : ℤ × ℤ := qAdd (qAdd (t .triv) (t .sign)) (t .std)
private lemma qReal_sumObj (t : RepS3Obj → ℤ × ℤ) : qReal 2 (qSumObj t) = ∑ x : RepS3Obj, qReal 2 (t x) := by
  have huniv : (Finset.univ : Finset RepS3Obj) = {.triv, .sign, .std} := rfl
  simp only [qSumObj, qReal_add]
  change qReal 2 (t .triv) + qReal 2 (t .sign) + qReal 2 (t .std) = (Finset.univ : Finset RepS3Obj).sum _
  rw [huniv]; simp [add_assoc]
private lemma sum4_rot {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d
      = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm
private lemma cg_left_basis (a b c d e : RepS3Obj) (i : Fin (qDim a)) (j : Fin (qDim b)) (l : Fin (qDim c)) (k : Fin (qDim d)) :
    cgIntertwiner e c d (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1)) (Pi.single l 1) k =
      ∑ r, cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1) r * cgIntertwiner e c d (Pi.single r 1) (Pi.single l 1) k := by
  change (cgLeftLin e c d (Pi.single l 1) (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1))) k = _
  conv_lhs => rw [vec_eq_sum_single (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1))]
  rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl
private lemma cg_right_basis (a b c d f : RepS3Obj) (i : Fin (qDim a)) (j : Fin (qDim b)) (l : Fin (qDim c)) (k : Fin (qDim d)) :
    cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k =
      ∑ s, cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1) s * cgIntertwiner a f d (Pi.single i 1) (Pi.single s 1) k := by
  change (cgRightLin a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1))) k = _
  conv_lhs => rw [vec_eq_sum_single (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1))]
  rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl
private lemma cgIntertwiner_recoupling_basis (a b c d e : RepS3Obj)
    (i : Fin (qDim a)) (j : Fin (qDim b)) (l : Fin (qDim c)) (k : Fin (qDim d)) :
    cgIntertwiner e c d (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1)) (Pi.single l 1) k =
      ∑ f : RepS3Obj, fSymbol a b c d e f * cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k := by
  have hz2 : qScale 2 (qSumFin (fun r => qMul 2 (cgBasis2 a b e i j r) (cgBasis2 e c d r l k))) =
      qSumObj (fun f => qMul 2 (fSym2 a b c d e f) (qSumFin (fun s => qMul 2 (cgBasis2 b c f j l s) (cgBasis2 a f d i s k)))) := by
    revert a b c d e i j l k; decide
  have hr := congrArg (qReal 2) hz2
  rw [qReal_scale, qReal_sumFin (qDim_eq_one_or_two e), qReal_sumObj] at hr
  simp_rw [qReal_mul, qReal_sumFin (qDim_eq_one_or_two _), qReal_mul, ← two_mul_cgBasis, ← two_mul_fSymbol_eq'] at hr
  have hl8 : ((2 : ℤ) : ℝ) * ∑ r, (2 * cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1) r) * (2 * cgIntertwiner e c d (Pi.single r 1) (Pi.single l 1) k) =
      8 * cgIntertwiner e c d (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1)) (Pi.single l 1) k := by
    rw [cg_left_basis]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by norm_num; ring
  have hr8 : ∑ f : RepS3Obj, (2 * fSymbol a b c d e f) * ∑ s, (2 * cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1) s) * (2 * cgIntertwiner a f d (Pi.single i 1) (Pi.single s 1) k) =
      8 * ∑ f : RepS3Obj, fSymbol a b c d e f * cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k := by
    simp_rw [cg_right_basis, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hl8, hr8] at hr; linarith

/-- **Main 6j Recoupling Theorem:** Recoupling the explicit `S₃`-equivariant orthonormal
Clebsch–Gordan intertwiners reproduces `RepS3FusionCategory.fSymbol` identically on all vectors. -/
theorem cgIntertwiner_recoupling_eq_fSymbol (a b c d e : RepS3Obj)
    (u : Fin (qDim a) → ℝ) (v : Fin (qDim b) → ℝ) (w : Fin (qDim c) → ℝ) :
    cgIntertwiner e c d (cgIntertwiner a b e u v) w =
      ∑ f : RepS3Obj, fSymbol a b c d e f • cgIntertwiner a f d u (cgIntertwiner b c f v w) := by
  ext k
  have hL : cgIntertwiner e c d (cgIntertwiner a b e u v) w k =
      ∑ i, ∑ j, ∑ l, (u i * v j * w l) * cgIntertwiner e c d (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1)) (Pi.single l 1) k := by
    change (cgLeftLin e c d w (cgIntertwiner a b e u v)) k = _; conv_lhs => rw [cgIntertwiner_expand a b e u v]
    simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cgLeftLin_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← cgRightLin_apply]; conv_lhs => rw [vec_eq_sum_single w]
    simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, cgRightLin_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∀ f, cgIntertwiner a f d u (cgIntertwiner b c f v w) k =
      ∑ i, ∑ j, ∑ l, (u i * v j * w l) * cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k := fun f => by
    change (cgLeftLin a f d (cgIntertwiner b c f v w) u) k = _; conv_lhs => rw [vec_eq_sum_single u]
    simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cgLeftLin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cgRightLin_apply]; conv_lhs => rw [cgIntertwiner_expand b c f v w]
    simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, cgRightLin_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, Finset.sum_apply]; simp_rw [Pi.smul_apply, smul_eq_mul, hR, cgIntertwiner_recoupling_basis, Finset.mul_sum]
  rw [sum4_rot]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Exact 6j Extraction Formula:** Every `fSymbol a b c d e f` equals the Hilbert–Schmidt overlap
of left- and right-associated `S₃`-equivariant Clebsch–Gordan intertwiners for any `k : Fin (qDim d)`. -/
theorem fSymbol_eq_intertwiner_overlap (a b c d e f : RepS3Obj) (k : Fin (qDim d)) :
    fSymbol a b c d e f =
      ∑ i : Fin (qDim a), ∑ j : Fin (qDim b), ∑ l : Fin (qDim c),
        cgIntertwiner e c d (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1)) (Pi.single l 1) k *
        cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k := by
  have horth : ∀ f' : RepS3Obj,
      ∑ i, ∑ j, ∑ l, cgIntertwiner a f' d (Pi.single i 1) (cgIntertwiner b c f' (Pi.single j 1) (Pi.single l 1)) k *
        cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k =
      if f' = f ∧ fusionCoeff b c f = 1 ∧ fusionCoeff a f d = 1 then 1 else 0 := fun f' => by
    simp_rw [cg_right_basis]
    have hstep : ∑ i, ∑ j, ∑ l,
          (∑ r, cgIntertwiner b c f' (Pi.single j 1) (Pi.single l 1) r * cgIntertwiner a f' d (Pi.single i 1) (Pi.single r 1) k) *
          (∑ s, cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1) s * cgIntertwiner a f d (Pi.single i 1) (Pi.single s 1) k) =
        ∑ i, ∑ r, ∑ s, (cgIntertwiner a f' d (Pi.single i 1) (Pi.single r 1) k * cgIntertwiner a f d (Pi.single i 1) (Pi.single s 1) k) *
          (∑ j, ∑ l, cgIntertwiner b c f' (Pi.single j 1) (Pi.single l 1) r * cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1) s) := by
      refine Finset.sum_congr rfl fun i _ => ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ j, ∑ l, ∑ r, ∑ s, _ = ∑ j, ∑ r, ∑ l, ∑ s, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ j, ∑ l, ∑ s, _ := Finset.sum_comm
        _ = ∑ r, ∑ j, ∑ s, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ s, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hstep]; simp_rw [cgIntertwiner_isometry b c f' f]
    by_cases hff : f' = f
    · subst hff; by_cases hbc : fusionCoeff b c f' = 1
      · simp only [true_and, hbc, Fin.val_eq_val, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simpa [Fin.val_eq_val] using cgIntertwiner_isometry a f' d d k k
      · simp [hbc]
    · simp [hff]
  calc fSymbol a b c d e f
      = ∑ f', fSymbol a b c d e f' * (if f' = f ∧ fusionCoeff b c f = 1 ∧ fusionCoeff a f d = 1 then 1 else 0) := by
        by_cases h : fusionCoeff b c f = 1 ∧ fusionCoeff a f d = 1
        · simp [h]
        · rw [fSymbol_eq_zero_of_not_admissible (fun hadm => h ⟨hadm.2.2.1, hadm.2.2.2⟩)]
          exact (Finset.sum_eq_zero fun f' _ => by
            have h' : ¬ (f' = f ∧ fusionCoeff b c f = 1 ∧ fusionCoeff a f d = 1) := fun x => h ⟨x.2.1, x.2.2⟩; simp [h']).symm
    _ = ∑ f', ∑ i, ∑ j, ∑ l, fSymbol a b c d e f' *
          cgIntertwiner a f' d (Pi.single i 1) (cgIntertwiner b c f' (Pi.single j 1) (Pi.single l 1)) k *
          cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k := by
        simp_rw [← horth, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [← sum4_rot]; simp_rw [cgIntertwiner_recoupling_basis, Finset.sum_mul]

/-- Symmetric braiding `R`-symbols realized by swapping inputs of `cgIntertwiner`. -/
def rSymbol (a b c : RepS3Obj) : ℝ :=
  if fusionCoeff a b c = 1 then
    match a, b, c with | .sign, .std, .std => -1 | .std, .sign, .std => -1 | .std, .std, .sign => -1 | _, _, _ => 1
  else 0
/-- Swapping tensor factors in `cgIntertwiner` multiplies by the exact symmetric `R`-symbol. -/
theorem cgIntertwiner_swap (a b c : RepS3Obj) (u : Fin (qDim a) → ℝ) (v : Fin (qDim b) → ℝ) :
    cgIntertwiner b a c v u = rSymbol a b c • cgIntertwiner a b c u v := by
  cases a <;> cases b <;> cases c
  all_goals apply funext_qDim; try constructor
  all_goals dsimp only [cgIntertwiner]; simp only [rSymbol, fusionCoeff, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mk1_f0, mk2_f0, mk2_f1, ite_true]; ring
/-- The braiding realized by `cgIntertwiner` is symmetric (`R^{a,b}_c R^{b,a}_c = 1`),
distinguishing the symmetric category `Rep(S₃)` from non-symmetric braided realizations of the
same fusion ring such as the integer-spin subcategory of `SU(2)₄`. -/
theorem rSymbol_symmetric (a b c : RepS3Obj) (h : fusionCoeff a b c = 1) : rSymbol a b c * rSymbol b a c = 1 := by
  cases a <;> cases b <;> cases c <;> simp [fusionCoeff] at h <;> norm_num [rSymbol, fusionCoeff]
/-- The 2D standard representation has Frobenius–Schur indicator `+1`. -/
theorem frobenius_schur_std_eq_one : (qDim .std : ℝ) * fSymbol .std .std .std .std .triv .triv = 1 := by
  norm_num [qDim, fSymbol, admissible, fusionCoeff]

/-- Master summary theorem tying `RepS3FusionCategory.fSymbol` directly to the concrete
`S₃`-equivariant orthonormal Clebsch–Gordan intertwiners of `Rep(S₃)`. -/
theorem repS3_intertwiner_6j_master :
    (∀ g : Equiv.Perm (Fin 3), stdBasisP * stdRep g * stdBasisP⁻¹ = stdOrthRep g) ∧
    (∀ a : RepS3Obj, ∀ g : Equiv.Perm (Fin 3), (repMat a g)ᵀ * repMat a g = 1) ∧
    (∀ a b c : RepS3Obj, ∀ u₁ u₂ (r₁ r₂ : ℝ) v,
      cgIntertwiner a b c (r₁ • u₁ + r₂ • u₂) v = r₁ • cgIntertwiner a b c u₁ v + r₂ • cgIntertwiner a b c u₂ v) ∧
    (∀ a b c : RepS3Obj, ∀ u v₁ v₂ (r₁ r₂ : ℝ),
      cgIntertwiner a b c u (r₁ • v₁ + r₂ • v₂) = r₁ • cgIntertwiner a b c u v₁ + r₂ • cgIntertwiner a b c u v₂) ∧
    (∀ a b c : RepS3Obj, ∀ g : Equiv.Perm (Fin 3), ∀ u v,
      cgIntertwiner a b c (repMat a g *ᵥ u) (repMat b g *ᵥ v) = repMat c g *ᵥ cgIntertwiner a b c u v) ∧
    (∀ a b c₁ c₂ : RepS3Obj, ∀ (i : Fin (qDim c₁)) (j : Fin (qDim c₂)),
      ∑ p : Fin (qDim a), ∑ q : Fin (qDim b),
        cgIntertwiner a b c₁ (Pi.single p 1) (Pi.single q 1) i * cgIntertwiner a b c₂ (Pi.single p 1) (Pi.single q 1) j =
      if c₁ = c₂ ∧ fusionCoeff a b c₁ = 1 ∧ i.1 = j.1 then 1 else 0) ∧
    (∀ a b c d e : RepS3Obj, ∀ u v w,
      cgIntertwiner e c d (cgIntertwiner a b e u v) w =
        ∑ f : RepS3Obj, fSymbol a b c d e f • cgIntertwiner a f d u (cgIntertwiner b c f v w)) ∧
    (∀ a b c d e f : RepS3Obj, ∀ k : Fin (qDim d),
      fSymbol a b c d e f =
        ∑ i : Fin (qDim a), ∑ j : Fin (qDim b), ∑ l : Fin (qDim c),
          cgIntertwiner e c d (cgIntertwiner a b e (Pi.single i 1) (Pi.single j 1)) (Pi.single l 1) k *
          cgIntertwiner a f d (Pi.single i 1) (cgIntertwiner b c f (Pi.single j 1) (Pi.single l 1)) k) ∧
    (∀ a b c : RepS3Obj, ∀ u v, cgIntertwiner b a c v u = rSymbol a b c • cgIntertwiner a b c u v) ∧
    (∀ a b c : RepS3Obj, fusionCoeff a b c = 1 → rSymbol a b c * rSymbol b a c = 1) :=
  ⟨stdOrthRep_conj_stdRep, repMat_orthogonal, cgIntertwiner_linear_left, cgIntertwiner_linear_right,
   cgIntertwiner_equivariant, cgIntertwiner_isometry, cgIntertwiner_recoupling_eq_fSymbol,
   fSymbol_eq_intertwiner_overlap, cgIntertwiner_swap, rSymbol_symmetric⟩

end EverythingIsALie.GeneralizedSymmetries.RepS3
