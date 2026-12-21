/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Real.Sqrt

/-!
# The Non-Abelian Fusion Category `Rep(S₃)`

Constructs the fusion category `Rep(S₃)` concretely from `S₃ = Equiv.Perm (Fin 3)`:

1. **Simple Objects and Fusion Ring (`RepS3Obj`):** Three simple objects `triv`, `sign`, and `std`
   with multiplicity-free fusion rules `fusionCoeff`, integer quantum dimensions `qDim` (`1, 1, 2`),
   associativity, commutativity, total quantum dimension squared `6 = |S₃|`, and non-invertibility
   of `std`.
2. **Concrete `S₃` Representations and Characters:** Explicit real matrix representations
   `trivRep`, `signRep`, and `stdRep` (on the zero-sum hyperplane `{v : Fin 3 → ℝ | v 0 + v 1 + v 2 = 0}`
   in the basis `e₁ = (1, -1, 0)`, `e₂ = (0, 1, -1)` with entries in `{-1, 0, 1}`), faithfulness
   and non-commutativity of `stdRep`, Schur character orthogonality, exact character-ring
   correspondence with `fusionCoeff`, and the dimension identity `repChar a 1 = qDim a`.
3. **Unitary `F`-Symbols and Pentagon Theorem:** Explicit real orthogonal `F`-symbols `fSymbol`
   with admissibility support, triangle normalization, row and column orthogonality, and the full
   pentagon identity across all `3⁹` index tuples.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepS3

/-! ### 1. Simple Objects and Fusion Ring -/

/-- Simple objects of `Rep(S₃)`: trivial (`1`), sign (`ε`), and 2D standard (`ρ`). -/
inductive RepS3Obj where
  | triv
  | sign
  | std
  deriving DecidableEq, Repr

instance : Fintype RepS3Obj where
  elems := {.triv, .sign, .std}
  complete := by intro x; cases x <;> decide

/-- Multiplicity-free fusion coefficients `N_{a,b}^c` of `Rep(S₃)`. -/
def fusionCoeff : RepS3Obj → RepS3Obj → RepS3Obj → ℕ
  | .triv, b, c => if b = c then 1 else 0
  | a, .triv, c => if a = c then 1 else 0
  | .sign, .sign, .triv => 1
  | .sign, .sign, _ => 0
  | .sign, .std, .std => 1
  | .sign, .std, _ => 0
  | .std, .sign, .std => 1
  | .std, .sign, _ => 0
  | .std, .std, _ => 1

/-- Quantum (Frobenius–Perron / vector-space) dimensions of simple objects in `Rep(S₃)`. -/
def qDim : RepS3Obj → ℕ
  | .triv => 1
  | .sign => 1
  | .std => 2

theorem fusionCoeff_le_one (a b c : RepS3Obj) : fusionCoeff a b c ≤ 1 := by revert a b c; decide
theorem fusionCoeff_triv_left (b c : RepS3Obj) : fusionCoeff .triv b c = if b = c then 1 else 0 := rfl
theorem fusionCoeff_triv_right (a c : RepS3Obj) : fusionCoeff a .triv c = if a = c then 1 else 0 := by
  cases a <;> cases c <;> rfl
theorem fusionCoeff_comm (a b c : RepS3Obj) : fusionCoeff a b c = fusionCoeff b a c := by
  revert a b c; decide
theorem fusionCoeff_assoc (a b c d : RepS3Obj) :
    ∑ e : RepS3Obj, fusionCoeff a b e * fusionCoeff e c d =
      ∑ f : RepS3Obj, fusionCoeff b c f * fusionCoeff a f d := by revert a b c d; decide
theorem qDim_mul (a b : RepS3Obj) :
    qDim a * qDim b = ∑ c : RepS3Obj, fusionCoeff a b c * qDim c := by revert a b; decide
theorem total_qDim_sq_eq_six : ∑ a : RepS3Obj, qDim a ^ 2 = 6 := by decide
theorem total_qDim_sq_eq_card_S3 :
    ∑ a : RepS3Obj, qDim a ^ 2 = Fintype.card (Equiv.Perm (Fin 3)) := by
  rw [total_qDim_sq_eq_six, Fintype.card_perm, Fintype.card_fin]; rfl
theorem triv_invertible :
    ∀ c : RepS3Obj, fusionCoeff .triv .triv c = if c = .triv then 1 else 0 := by decide
theorem sign_invertible :
    ∀ c : RepS3Obj, fusionCoeff .sign .sign c = if c = .triv then 1 else 0 := by decide

/-- The 2D object `std` is non-invertible: it has no tensor inverse, satisfies `1 < qDim std`,
and `std ⊗ std` decomposes into all three distinct simple objects. -/
theorem std_noninvertible :
    (¬ ∃ x : RepS3Obj, ∀ c : RepS3Obj, fusionCoeff .std x c = if c = .triv then 1 else 0) ∧
    1 < qDim .std ∧
    (∀ c : RepS3Obj, fusionCoeff .std .std c = 1) ∧
    ∑ c : RepS3Obj, fusionCoeff .std .std c = 3 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rintro ⟨x, hx⟩
  cases x with
  | triv => have h := hx .triv; simp [fusionCoeff] at h
  | sign => have h := hx .triv; simp [fusionCoeff] at h
  | std => have h := hx .sign; simp [fusionCoeff] at h

/-! ### 2. Concrete `S₃` Representations and Character Realization -/

/-- Trivial 1D real representation of `S₃`. -/
def trivRep : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

/-- Sign 1D real representation of `S₃`. -/
def signRep : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun g := Matrix.of fun _ _ => ((Equiv.Perm.sign g : ℤ) : ℝ)
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp
  map_mul' g h := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, map_mul]

/-- Basis vectors `e₁ = (1, -1, 0)` and `e₂ = (0, 1, -1)` of the zero-sum hyperplane in `ℝ³`. -/
def stdBasis : Fin 2 → Fin 3 → ℤ := ![![1, -1, 0], ![0, 1, -1]]

/-- Embedding of `ℝ²` into the zero-sum hyperplane `{v : Fin 3 → ℝ | v 0 + v 1 + v 2 = 0}`
in the basis `e₁ = (1, -1, 0)`, `e₂ = (0, 1, -1)`. -/
def stdEmbed (v : Fin 2 → ℝ) : Fin 3 → ℝ := ![v 0, -v 0 + v 1, -v 1]

/-- Coordinate projection from the zero-sum hyperplane to `ℝ²` relative to `(e₁, e₂)`. -/
def stdProj (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![w 0, -w 2]

theorem stdEmbed_zeroSum (v : Fin 2 → ℝ) :
    stdEmbed v 0 + stdEmbed v 1 + stdEmbed v 2 = 0 := by
  simp [stdEmbed]

theorem stdEmbed_stdProj {w : Fin 3 → ℝ} (hw : w 0 + w 1 + w 2 = 0) :
    stdEmbed (stdProj w) = w := by
  ext i
  fin_cases i
  · simp [stdEmbed, stdProj]
  · change -w 0 + -w 2 = w 1
    linarith
  · simp [stdEmbed, stdProj]

/-- Integer matrix of `g ∈ S₃` acting on the zero-sum hyperplane in basis `(e₁, e₂)`. -/
def stdRepIntMatrix (g : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i with
    | ⟨0, _⟩ => stdBasis j (g⁻¹ 0)
    | ⟨1, _⟩ => -stdBasis j (g⁻¹ 2)

theorem stdRepIntMatrix_entries_bounded (g : Equiv.Perm (Fin 3)) (i j : Fin 2) :
    stdRepIntMatrix g i j = -1 ∨ stdRepIntMatrix g i j = 0 ∨ stdRepIntMatrix g i j = 1 := by
  fin_cases i <;> fin_cases j <;> revert g <;> decide

private theorem stdRepIntMatrix_one : stdRepIntMatrix 1 = 1 := by
  decide

private theorem stdRepIntMatrix_mul (g h : Equiv.Perm (Fin 3)) :
    stdRepIntMatrix (g * h) = stdRepIntMatrix g * stdRepIntMatrix h := by
  revert g h; decide

/-- Standard 2D real representation of `S₃` on the zero-sum hyperplane in basis `(e₁, e₂)`. -/
def stdRep : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun g := (stdRepIntMatrix g).map (Int.castRingHom ℝ)
  map_one' := by
    rw [stdRepIntMatrix_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    rw [stdRepIntMatrix_mul]
    exact Matrix.map_mul

/-- `stdRep g` agrees with the permutation action `(g • v) i = v (g⁻¹ i)` on the zero-sum
hyperplane via `stdEmbed`. -/
theorem stdRep_action_zeroSum (g : Equiv.Perm (Fin 3)) (v : Fin 2 → ℝ) (i : Fin 3) :
    stdEmbed (Matrix.mulVec (stdRep g) v) i = stdEmbed v (g⁻¹ i) := by
  have hproj : ∀ k : Fin 2,
      Matrix.mulVec (stdRep g) v k = stdProj (fun j => stdEmbed v (g⁻¹ j)) k := by
    have hbasis : ∀ m : Fin 3,
        stdEmbed v m = (stdBasis 0 m : ℝ) * v 0 + (stdBasis 1 m : ℝ) * v 1 := by
      intro m; fin_cases m <;> simp [stdEmbed, stdBasis]
    have h0 : Matrix.mulVec (stdRep g) v 0 = stdProj (fun j => stdEmbed v (g⁻¹ j)) 0 := by
      simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.map_apply, stdRepIntMatrix, Matrix.of_apply, stdProj,
        Fin.isValue, Matrix.cons_val_zero, Int.coe_castRingHom]
      rw [hbasis (g⁻¹ 0)]
    have h1 : Matrix.mulVec (stdRep g) v 1 = stdProj (fun j => stdEmbed v (g⁻¹ j)) 1 := by
      simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.map_apply, stdRepIntMatrix, Matrix.of_apply, stdProj,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Int.coe_castRingHom,
        Int.cast_neg]
      rw [hbasis (g⁻¹ 2)]
      ring
    rintro ⟨_ | _ | n, hn⟩
    · exact h0
    · exact h1
    · omega
  have hvec : Matrix.mulVec (stdRep g) v = stdProj (fun j => stdEmbed v (g⁻¹ j)) := funext hproj
  rw [hvec]
  have hsum : stdEmbed v (g⁻¹ 0) + stdEmbed v (g⁻¹ 1) + stdEmbed v (g⁻¹ 2) = 0 := by
    have hperm : ∑ j : Fin 3, stdEmbed v (g⁻¹ j) = ∑ j : Fin 3, stdEmbed v j :=
      Equiv.sum_comp g⁻¹ (stdEmbed v)
    have h0 : ∑ j : Fin 3, stdEmbed v j = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using stdEmbed_zeroSum v
    simpa [Fin.sum_univ_three, add_assoc] using hperm.trans h0
  exact congrFun (stdEmbed_stdProj hsum) i

/-- `stdRep` is a faithful representation of `S₃`. -/
theorem stdRep_injective : Function.Injective stdRep := by
  have hint : Function.Injective stdRepIntMatrix := by
    intro g h hgh
    revert g h hgh; decide
  intro g h hgh
  apply hint
  ext i j
  have hij := congrArg (fun M => M i j) hgh
  simpa [stdRep] using hij

/-- `stdRep` witnesses the non-abelian structure of `S₃`. -/
theorem stdRep_nonabelian :
    ∃ g h : Equiv.Perm (Fin 3), stdRep g * stdRep h ≠ stdRep h * stdRep g := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  intro heq
  have hmul : stdRep (Equiv.swap 0 1 * Equiv.swap 1 2) =
      stdRep (Equiv.swap 1 2 * Equiv.swap 0 1) := by
    rw [map_mul, map_mul, heq]
  have hperm := stdRep_injective hmul
  have hne : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  exact hne hperm

/-- Character `χ_a(g) = Tr(ρ_a(g))` of each simple object in `Rep(S₃)`. -/
def repChar (a : RepS3Obj) (g : Equiv.Perm (Fin 3)) : ℝ :=
  match a with
  | .triv => Matrix.trace (trivRep g)
  | .sign => Matrix.trace (signRep g)
  | .std => Matrix.trace (stdRep g)

private def repCharInt (a : RepS3Obj) (g : Equiv.Perm (Fin 3)) : ℤ :=
  match a with
  | .triv => 1
  | .sign => (Equiv.Perm.sign g : ℤ)
  | .std => stdRepIntMatrix g 0 0 + stdRepIntMatrix g 1 1

private lemma repChar_eq_intCast (a : RepS3Obj) (g : Equiv.Perm (Fin 3)) :
    repChar a g = (repCharInt a g : ℝ) := by
  cases a with
  | triv => simp [repChar, repCharInt, trivRep, Matrix.trace, Matrix.diag]
  | sign => simp [repChar, repCharInt, signRep, Matrix.trace, Matrix.diag]
  | std =>
    simp [repChar, repCharInt, stdRep, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Representation dimension identity: evaluating each character at `1 ∈ S₃` recovers `qDim`. -/
theorem repChar_one (a : RepS3Obj) : repChar a 1 = (qDim a : ℝ) := by
  rw [repChar_eq_intCast]
  have hint : repCharInt a 1 = (qDim a : ℤ) := by
    revert a; decide
  exact_mod_cast hint

/-- Exact Schur character orthogonality on `S₃`. -/
theorem repChar_orthogonality (a b : RepS3Obj) :
    (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), repChar a g * repChar b g =
      if a = b then 1 else 0 := by
  have hint : ∑ g : Equiv.Perm (Fin 3), repCharInt a g * repCharInt b g =
      if a = b then 6 else 0 := by
    revert a b; decide
  have hreal : ∑ g : Equiv.Perm (Fin 3), repChar a g * repChar b g =
      if a = b then (6 : ℝ) else 0 := by
    simp_rw [repChar_eq_intCast]
    have hcast := congrArg (Int.cast (R := ℝ)) hint
    push_cast at hcast
    split_ifs at hcast ⊢ <;> simpa using hcast
  rw [hreal]
  split_ifs <;> norm_num

/-- Exact character-ring correspondence: pointwise multiplication of characters reproduces the
fusion coefficients `fusionCoeff`. -/
theorem repChar_mul (a b : RepS3Obj) (g : Equiv.Perm (Fin 3)) :
    repChar a g * repChar b g = ∑ c : RepS3Obj, (fusionCoeff a b c : ℝ) * repChar c g := by
  have hint : repCharInt a g * repCharInt b g =
      ∑ c : RepS3Obj, (fusionCoeff a b c : ℤ) * repCharInt c g := by
    revert a b g; decide
  simp_rw [repChar_eq_intCast]
  have hcast := congrArg (Int.cast (R := ℝ)) hint
  push_cast at hcast
  exact hcast

/-! ### 3. Unitary `F`-Symbols and Full Pentagon Theorem -/

/-- Admissibility of a 6-tuple `(a, b, c, d, e, f)` for `[F^{a,b,c}_d]_{e,f}`. -/
def admissible (a b c d e f : RepS3Obj) : Prop :=
  fusionCoeff a b e = 1 ∧ fusionCoeff e c d = 1 ∧ fusionCoeff b c f = 1 ∧ fusionCoeff a f d = 1

instance (a b c d e f : RepS3Obj) : Decidable (admissible a b c d e f) := by
  unfold admissible; infer_instance

/-- Exact unitary real `F`-symbols `[F^{a,b,c}_d]_{e,f}` of `Rep(S₃)`. -/
noncomputable def fSymbol (a b c d e f : RepS3Obj) : ℝ :=
  if admissible a b c d e f then
    match a, b, c, d, e, f with
    | .std,  .std,  .std,  .std,  .triv, .triv => (1 : ℝ) / 2
    | .std,  .std,  .std,  .std,  .triv, .sign => (1 : ℝ) / 2
    | .std,  .std,  .std,  .std,  .triv, .std  => 1 / Real.sqrt 2
    | .std,  .std,  .std,  .std,  .sign, .triv => (1 : ℝ) / 2
    | .std,  .std,  .std,  .std,  .sign, .sign => (1 : ℝ) / 2
    | .std,  .std,  .std,  .std,  .sign, .std  => -(1 / Real.sqrt 2)
    | .std,  .std,  .std,  .std,  .std,  .triv => 1 / Real.sqrt 2
    | .std,  .std,  .std,  .std,  .std,  .sign => -(1 / Real.sqrt 2)
    | .std,  .std,  .std,  .std,  .std,  .std  => 0
    | .sign, .sign, .std,  .std,  .triv, .std  => -1
    | .sign, .std,  .std,  .triv, .std,  .sign => -1
    | .sign, .std,  .std,  .std,  .std,  .std  => -1
    | .std,  .sign, .sign, .std,  .std,  .triv => -1
    | .std,  .sign, .std,  .std,  .std,  .std  => -1
    | .std,  .std,  .sign, .triv, .sign, .std  => -1
    | .std,  .std,  .sign, .std,  .std,  .std  => -1
    | .std,  .std,  .std,  .sign, .std,  .std  => -1
    | _, _, _, _, _, _ => 1
  else 0

theorem fSymbol_eq_zero_of_not_admissible {a b c d e f : RepS3Obj}
    (h : ¬ admissible a b c d e f) : fSymbol a b c d e f = 0 := by
  simp [fSymbol, h]

/-- Triangle normalization: whenever one of `a`, `b`, `c` is `triv`, every admissible `F`-symbol
equals `1`. -/
theorem fSymbol_triangle_norm {a b c d e f : RepS3Obj}
    (hadm : admissible a b c d e f) (htriv : a = .triv ∨ b = .triv ∨ c = .triv) :
    fSymbol a b c d e f = 1 := by
  rcases htriv with rfl | rfl | rfl <;> simp [fSymbol, hadm]

/-! #### Exact `ℤ[√2]` arithmetic for `2 * fSymbol` -/

private def z2Add (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
private def z2Mul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def z2Scale2 (x : ℤ × ℤ) : ℤ × ℤ := (2 * x.1, 2 * x.2)
private def z2Sum3 (t : RepS3Obj → ℤ × ℤ) : ℤ × ℤ := z2Add (z2Add (t .triv) (t .sign)) (t .std)
private noncomputable def z2ToReal (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2

private lemma z2ToReal_add (x y : ℤ × ℤ) : z2ToReal (z2Add x y) = z2ToReal x + z2ToReal y := by
  simp only [z2ToReal, z2Add, Int.cast_add]; ring
private lemma z2ToReal_scale2 (x : ℤ × ℤ) : z2ToReal (z2Scale2 x) = 2 * z2ToReal x := by
  simp only [z2ToReal, z2Scale2, Int.cast_mul, Int.cast_ofNat]; ring
private lemma z2ToReal_mul (x y : ℤ × ℤ) : z2ToReal (z2Mul x y) = z2ToReal x * z2ToReal y := by
  simp only [z2ToReal, z2Mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination -((x.2 : ℝ) * (y.2 : ℝ)) * hsq
private lemma z2ToReal_sum3 (t : RepS3Obj → ℤ × ℤ) :
    z2ToReal (z2Sum3 t) = z2ToReal (t .triv) + z2ToReal (t .sign) + z2ToReal (t .std) := by
  simp only [z2Sum3, z2ToReal_add]

private def fSymbol2 (a b c d e f : RepS3Obj) : ℤ × ℤ :=
  if admissible a b c d e f then
    match a, b, c, d, e, f with
    | .std,  .std,  .std,  .std,  .triv, .triv => (1, 0)
    | .std,  .std,  .std,  .std,  .triv, .sign => (1, 0)
    | .std,  .std,  .std,  .std,  .triv, .std  => (0, 1)
    | .std,  .std,  .std,  .std,  .sign, .triv => (1, 0)
    | .std,  .std,  .std,  .std,  .sign, .sign => (1, 0)
    | .std,  .std,  .std,  .std,  .sign, .std  => (0, -1)
    | .std,  .std,  .std,  .std,  .std,  .triv => (0, 1)
    | .std,  .std,  .std,  .std,  .std,  .sign => (0, -1)
    | .std,  .std,  .std,  .std,  .std,  .std  => (0, 0)
    | .sign, .sign, .std,  .std,  .triv, .std  => (-2, 0)
    | .sign, .std,  .std,  .triv, .std,  .sign => (-2, 0)
    | .sign, .std,  .std,  .std,  .std,  .std  => (-2, 0)
    | .std,  .sign, .sign, .std,  .std,  .triv => (-2, 0)
    | .std,  .sign, .std,  .std,  .std,  .std  => (-2, 0)
    | .std,  .std,  .sign, .triv, .sign, .std  => (-2, 0)
    | .std,  .std,  .sign, .std,  .std,  .std  => (-2, 0)
    | .std,  .std,  .std,  .sign, .std,  .std  => (-2, 0)
    | _, _, _, _, _, _ => (2, 0)
  else (0, 0)

private lemma two_mul_fSymbol_eq (a b c d e f : RepS3Obj) :
    2 * fSymbol a b c d e f = z2ToReal (fSymbol2 a b c d e f) := by
  have hsqrt2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]
    linarith [hsq]
  by_cases h : admissible a b c d e f
  · simp only [fSymbol, fSymbol2, h, ite_true]
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      (simp [z2ToReal]; try linarith [hsqrt2])
  · simp [fSymbol, fSymbol2, h, z2ToReal]

private lemma sum_repS3Obj (f : RepS3Obj → ℝ) :
    ∑ x : RepS3Obj, f x = f .triv + f .sign + f .std := by
  change (Finset.univ : Finset RepS3Obj).sum f = f .triv + f .sign + f .std
  have huniv : (Finset.univ : Finset RepS3Obj) = {.triv, .sign, .std} := rfl
  rw [huniv]
  simp [add_assoc]

/-- Row orthogonality / unitarity of the `Rep(S₃)` `F`-matrices. -/
theorem fSymbol_orthogonal (a b c d e₁ e₂ : RepS3Obj) :
    ∑ f : RepS3Obj, fSymbol a b c d e₁ f * fSymbol a b c d e₂ f =
      if e₁ = e₂ ∧ fusionCoeff a b e₁ = 1 ∧ fusionCoeff e₁ c d = 1 then 1 else 0 := by
  have hz2 : z2Sum3 (fun f => z2Mul (fSymbol2 a b c d e₁ f) (fSymbol2 a b c d e₂ f)) =
      if e₁ = e₂ ∧ fusionCoeff a b e₁ = 1 ∧ fusionCoeff e₁ c d = 1 then (4, 0) else (0, 0) := by
    revert a b c d e₁ e₂; decide
  have hreal := congrArg z2ToReal hz2
  simp only [z2ToReal_sum3, z2ToReal_mul, ← two_mul_fSymbol_eq] at hreal
  rw [sum_repS3Obj]
  split_ifs at hreal ⊢ <;>
    simp only [z2ToReal, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at hreal <;> linarith

/-- Column orthogonality / unitarity of the `Rep(S₃)` `F`-matrices. -/
theorem fSymbol_orthogonal_right (a b c d f₁ f₂ : RepS3Obj) :
    ∑ e : RepS3Obj, fSymbol a b c d e f₁ * fSymbol a b c d e f₂ =
      if f₁ = f₂ ∧ fusionCoeff b c f₁ = 1 ∧ fusionCoeff a f₁ d = 1 then 1 else 0 := by
  have hz2 : z2Sum3 (fun e => z2Mul (fSymbol2 a b c d e f₁) (fSymbol2 a b c d e f₂)) =
      if f₁ = f₂ ∧ fusionCoeff b c f₁ = 1 ∧ fusionCoeff a f₁ d = 1 then (4, 0) else (0, 0) := by
    revert a b c d f₁ f₂; decide
  have hreal := congrArg z2ToReal hz2
  simp only [z2ToReal_sum3, z2ToReal_mul, ← two_mul_fSymbol_eq] at hreal
  rw [sum_repS3Obj]
  split_ifs at hreal ⊢ <;>
    simp only [z2ToReal, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at hreal <;> linarith

private def repS3List : List RepS3Obj := [.triv, .sign, .std]
private lemma mem_repS3List (x : RepS3Obj) : x ∈ repS3List := by cases x <;> simp [repS3List]

private def pentagonLHS2 (a b c d e f g k l : RepS3Obj) : ℤ × ℤ :=
  z2Scale2 (z2Mul (fSymbol2 f c d e g l) (fSymbol2 a b l e f k))

private def pentagonRHS2 (a b c d e f g k l : RepS3Obj) : ℤ × ℤ :=
  z2Sum3 fun h =>
    z2Mul (z2Mul (fSymbol2 a b c g f h) (fSymbol2 a h d e g k)) (fSymbol2 b c d k h l)

private def checkPentagonBool : Bool :=
  repS3List.all fun a => repS3List.all fun b => repS3List.all fun f =>
    if fusionCoeff a b f != 1 then true else
    repS3List.all fun c => repS3List.all fun g =>
    if fusionCoeff f c g != 1 then true else
    repS3List.all fun d => repS3List.all fun e =>
    if fusionCoeff g d e != 1 then true else
    repS3List.all fun l =>
    if fusionCoeff c d l != 1 then true else
    repS3List.all fun k =>
    if fusionCoeff b l k != 1 || fusionCoeff a k e != 1 then true else
    pentagonLHS2 a b c d e f g k l == pentagonRHS2 a b c d e f g k l

private lemma checkPentagonBool_eq_true : checkPentagonBool = true := by decide

private lemma fSymbol2_pentagon_admissible (a b f c g d e l k : RepS3Obj)
    (h1 : fusionCoeff a b f = 1) (h2 : fusionCoeff f c g = 1)
    (h3 : fusionCoeff g d e = 1) (h4 : fusionCoeff c d l = 1)
    (h5 : fusionCoeff b l k = 1) (h6 : fusionCoeff a k e = 1) :
    pentagonLHS2 a b c d e f g k l = pentagonRHS2 a b c d e f g k l := by
  have h := checkPentagonBool_eq_true
  unfold checkPentagonBool at h
  simp only [List.all_eq_true] at h
  have h := h a (mem_repS3List a) b (mem_repS3List b) f (mem_repS3List f)
  simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
  have h := h c (mem_repS3List c) g (mem_repS3List g)
  simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
  have h := h d (mem_repS3List d) e (mem_repS3List e)
  simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
  have h := h l (mem_repS3List l)
  simp only [h4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
  have h := h k (mem_repS3List k)
  simp only [h5, h6, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    beq_iff_eq] at h
  exact h

/-- **Full Pentagon Theorem for `Rep(S₃)`:** The unitary `F`-symbols satisfy every pentagon
coherence equation across all `3⁹` simple-object labellings. -/
theorem repS3_pentagon (a b c d e f g k l : RepS3Obj) :
    fSymbol f c d e g l * fSymbol a b l e f k =
      ∑ h : RepS3Obj, fSymbol a b c g f h * fSymbol a h d e g k * fSymbol b c d k h l := by
  by_cases hext :
      fusionCoeff a b f = 1 ∧ fusionCoeff f c g = 1 ∧ fusionCoeff g d e = 1 ∧
      fusionCoeff c d l = 1 ∧ fusionCoeff b l k = 1 ∧ fusionCoeff a k e = 1
  · rcases hext with ⟨h1, h2, h3, h4, h5, h6⟩
    have hz2 := fSymbol2_pentagon_admissible a b f c g d e l k h1 h2 h3 h4 h5 h6
    have hreal := congrArg z2ToReal hz2
    simp only [pentagonLHS2, pentagonRHS2, z2ToReal_scale2, z2ToReal_sum3, z2ToReal_mul,
      ← two_mul_fSymbol_eq] at hreal
    rw [sum_repS3Obj]
    linarith
  · have hlhs : fSymbol f c d e g l * fSymbol a b l e f k = 0 := by
      by_cases h1 : admissible f c d e g l
      · by_cases h2 : admissible a b l e f k
        · exfalso
          exact hext ⟨h2.1, h1.1, h1.2.1, h1.2.2.1, h2.2.2.1, h2.2.2.2⟩
        · rw [fSymbol_eq_zero_of_not_admissible h2, mul_zero]
      · rw [fSymbol_eq_zero_of_not_admissible h1, zero_mul]
    have hrhs : ∑ h : RepS3Obj,
        fSymbol a b c g f h * fSymbol a h d e g k * fSymbol b c d k h l = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      by_cases h1 : admissible a b c g f h
      · by_cases h2 : admissible a h d e g k
        · by_cases h3 : admissible b c d k h l
          · exfalso
            exact hext ⟨h1.1, h1.2.1, h2.2.1, h3.2.2.1, h3.2.2.2, h2.2.2.2⟩
          · rw [fSymbol_eq_zero_of_not_admissible h3, mul_zero]
        · rw [fSymbol_eq_zero_of_not_admissible h2, mul_zero, zero_mul]
      · rw [fSymbol_eq_zero_of_not_admissible h1, zero_mul, zero_mul]
    rw [hlhs, hrhs]

/-- Master summary bundling the fusion ring, concrete `S₃` representation and character realization,
unitarity, normalization, and full pentagon coherence of `Rep(S₃)`. -/
theorem repS3_fusion_category_master :
    (∀ a b c d : RepS3Obj,
      ∑ e : RepS3Obj, fusionCoeff a b e * fusionCoeff e c d =
        ∑ f : RepS3Obj, fusionCoeff b c f * fusionCoeff a f d) ∧
    (∀ a b c : RepS3Obj, fusionCoeff a b c = fusionCoeff b a c) ∧
    (∀ a b : RepS3Obj, qDim a * qDim b = ∑ c : RepS3Obj, fusionCoeff a b c * qDim c) ∧
    (∑ a : RepS3Obj, qDim a ^ 2 = Fintype.card (Equiv.Perm (Fin 3))) ∧
    (¬ ∃ x : RepS3Obj, ∀ c : RepS3Obj, fusionCoeff .std x c = if c = .triv then 1 else 0) ∧
    Function.Injective stdRep ∧
    (∀ a : RepS3Obj, repChar a 1 = (qDim a : ℝ)) ∧
    (∀ a b : RepS3Obj,
      (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), repChar a g * repChar b g =
        if a = b then 1 else 0) ∧
    (∀ a b : RepS3Obj, ∀ g : Equiv.Perm (Fin 3),
      repChar a g * repChar b g = ∑ c : RepS3Obj, (fusionCoeff a b c : ℝ) * repChar c g) ∧
    (∀ a b c d e f : RepS3Obj, admissible a b c d e f →
      (a = .triv ∨ b = .triv ∨ c = .triv) → fSymbol a b c d e f = 1) ∧
    (∀ a b c d e₁ e₂ : RepS3Obj,
      ∑ f : RepS3Obj, fSymbol a b c d e₁ f * fSymbol a b c d e₂ f =
        if e₁ = e₂ ∧ fusionCoeff a b e₁ = 1 ∧ fusionCoeff e₁ c d = 1 then 1 else 0) ∧
    (∀ a b c d e f g k l : RepS3Obj,
      fSymbol f c d e g l * fSymbol a b l e f k =
        ∑ h : RepS3Obj, fSymbol a b c g f h * fSymbol a h d e g k * fSymbol b c d k h l) :=
  ⟨fusionCoeff_assoc, fusionCoeff_comm, qDim_mul, total_qDim_sq_eq_card_S3,
   std_noninvertible.1, stdRep_injective, repChar_one, repChar_orthogonality, repChar_mul,
   fun _ _ _ _ _ _ hadm htriv => fSymbol_triangle_norm hadm htriv,
   fSymbol_orthogonal, repS3_pentagon⟩

end EverythingIsALie.GeneralizedSymmetries.RepS3
