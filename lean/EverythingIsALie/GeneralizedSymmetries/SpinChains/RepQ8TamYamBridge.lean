/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepD8TamYamBridge

/-!
# Concrete `Q₈` Representations, 6j Recoupling, and `Rep(Q₈) ≃ TY(ℤ₂ × ℤ₂, χ_off, -1)`

Constructs the quaternion group `Q₈ = {±1, ±i, ±j, ±k}`, its five irreducible complex
representations indexed by `TYObj (ZMod 2 × ZMod 2)`, its exact `Q₈`-equivariant
Clebsch–Gordan 6j intertwiners matching `TY(ℤ₂ × ℤ₂, χ_off, -1)`, and the categorical
separation `Rep(D₈) ≄ Rep(Q₈)` despite isomorphic fusion rings:

1. **Concrete Quaternion Group `Q₈`:** Explicit 8-element `Group Q8`, non-Abelianness
   (`i * j ≠ j * i`), and exact center `Z(Q₈) = {±1}`.
2. **Concrete Irreps, Characters, & Fusion Ring:** Four 1D irreps `q8Char1DRep u` and the
   faithful 2D unitary symplectic Pauli representation `stdRepQ8 : Q8 →* Mat_{2×2}(ℂ)`,
   Schur orthogonality (`q8Char_orthogonality`), Burnside completeness, and exact
   `TY(ℤ₂ × ℤ₂)` character fusion ring matching `Rep(D₈)`.
3. **Explicit `Q₈`-Equivariant Clebsch–Gordan Intertwiners & 6j Recoupling:** Orthonormal
   intertwiners `q8CgMat`, `q8CgMatR`, `q8CgBilin` (built from the invariant symplectic
   form `Ω`) deriving all eight associator / 6j recoupling identities and matching
   `tyFSymbol chiOff (-1)` with negative Frobenius–Schur indicator `ε = -1`.
4. **Frobenius–Schur Indicator & Categorical Separation:** Computes `ν₂(ρ₂, Q₈) = -1` vs.
   `ν₂(ρ₂, D₈) = +1` from `(1/|G|) ∑_g χ(g²)` and proves no fusion-ring bijection (with
   any unital gauge rescaling) can carry `Rep(D₈)` to `Rep(Q₈)`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepQ8

open scoped Matrix
open EverythingIsALie.Gauge EverythingIsALie.GeneralizedSymmetries.RepD8

/-! ### 1. Concrete Quaternion Group `Q₈` -/

/-- The eight elements `±1, ±i, ±j, ±k` of the quaternion group `Q₈`. -/
inductive Q8 where
  | one | negOne | i | negI | j | negJ | k | negK
  deriving DecidableEq, Repr

instance : Fintype Q8 where
  elems := {.one, .negOne, .i, .negI, .j, .negJ, .k, .negK}
  complete := by intro x; cases x <;> decide

/-- Multiplication table of `Q₈`. -/
def q8Mul : Q8 → Q8 → Q8
  | .one, x => x | x, .one => x | .negOne, .negOne => .one
  | .negOne, .i => .negI | .negOne, .negI => .i | .negOne, .j => .negJ | .negOne, .negJ => .j
  | .negOne, .k => .negK | .negOne, .negK => .k | .i, .negOne => .negI | .negI, .negOne => .i
  | .j, .negOne => .negJ | .negJ, .negOne => .j | .k, .negOne => .negK | .negK, .negOne => .k
  | .i, .i => .negOne | .i, .negI => .one | .negI, .i => .one | .negI, .negI => .negOne
  | .j, .j => .negOne | .j, .negJ => .one | .negJ, .j => .one | .negJ, .negJ => .negOne
  | .k, .k => .negOne | .k, .negK => .one | .negK, .k => .one | .negK, .negK => .negOne
  | .i, .j => .k | .i, .negJ => .negK | .negI, .j => .negK | .negI, .negJ => .k
  | .j, .i => .negK | .j, .negI => .k | .negJ, .i => .k | .negJ, .negI => .negK
  | .j, .k => .i | .j, .negK => .negI | .negJ, .k => .negI | .negJ, .negK => .i
  | .k, .j => .negI | .k, .negJ => .i | .negK, .j => .i | .negK, .negJ => .negI
  | .k, .i => .j | .k, .negI => .negJ | .negK, .i => .negJ | .negK, .negI => .j
  | .i, .k => .negJ | .i, .negK => .j | .negI, .k => .j | .negI, .negK => .negJ

/-- Inversion in `Q₈`. -/
def q8Inv : Q8 → Q8
  | .one => .one | .negOne => .negOne | .i => .negI | .negI => .i
  | .j => .negJ | .negJ => .j | .k => .negK | .negK => .k

instance : Group Q8 where
  mul := q8Mul
  one := .one
  inv := q8Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

theorem q8_card : Fintype.card Q8 = 8 := by decide
theorem q8_nonabelian : (Q8.i : Q8) * Q8.j ≠ Q8.j * Q8.i := by decide
theorem q8_center (g : Q8) : g ∈ Subgroup.center Q8 ↔ g = .one ∨ g = .negOne := by
  rw [Subgroup.mem_center_iff]; revert g; decide

lemma sum_q8 {α : Type*} [AddCommMonoid α] (f : Q8 → α) :
    ∑ g : Q8, f g = f .one + f .negOne + f .i + f .negI + f .j + f .negJ + f .k + f .negK := by
  change ({.one, .negOne, .i, .negI, .j, .negJ, .k, .negK} : Finset Q8).sum f = _
  simp [Finset.sum_insert, add_assoc]

/-! ### 2. Concrete Irreducible Representations, Characters, & Fusion Ring -/

/-- Abelianization map `Q₈ → ℤ₂ × ℤ₂` killing `{±1}` (`i ↦ (1,0), j ↦ (0,1), k ↦ (1,1)`). -/
def q8Ab : Q8 → ZMod 2 × ZMod 2
  | .one | .negOne => (0, 0) | .i | .negI => (1, 0) | .j | .negJ => (0, 1) | .k | .negK => (1, 1)

lemma q8Ab_mul (g h : Q8) : q8Ab (g * h) = q8Ab g + q8Ab h := by revert g h; decide

/-- One-dimensional real character homomorphism `χ_u : Q₈ →* ℝ` for `u : ZMod 2 × ZMod 2`. -/
def q8Char1DHom (u : ZMod 2 × ZMod 2) : Q8 →* ℝ where
  toFun g := zmod2Sign (u.1 * (q8Ab g).1 + u.2 * (q8Ab g).2)
  map_one' := by change zmod2Sign (u.1 * 0 + u.2 * 0) = 1; simp [zmod2Sign_zero]
  map_mul' g h := by
    rw [q8Ab_mul, ← zmod2Sign_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- One-dimensional complex matrix representation `Q₈ →* Mat_{1×1}(ℂ)` for `u : ZMod 2 × ZMod 2`. -/
def q8Char1DRep (u : ZMod 2 × ZMod 2) : Q8 →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.of fun _ _ => (q8Char1DHom u g : ℂ)
  map_one' := by ext a b; fin_cases a; fin_cases b; simp [map_one]
  map_mul' g h := by ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, map_mul]

/-- The `2 × 2` Pauli-quaternion matrices generating `SU(2) ⊃ Q₈`: `I_q = iσ_z, J_q = iσ_y, K_q = iσ_x`. -/
noncomputable def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
noncomputable def pauliJ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
noncomputable def pauliK : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

/-- Canonical invariant symplectic form `Ω = !![0, 1; -1, 0]` on `ℂ²`. -/
def sympForm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private noncomputable def stdRepQ8Fun : Q8 → Matrix (Fin 2) (Fin 2) ℂ
  | .one => 1 | .negOne => -1 | .i => pauliI | .negI => -pauliI
  | .j => pauliJ | .negJ => -pauliJ | .k => pauliK | .negK => -pauliK

/-- Faithful 2D unitary symplectic representation `ρ₂ : Q₈ →* Mat_{2×2}(ℂ)` via Pauli matrices. -/
noncomputable def stdRepQ8 : Q8 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := stdRepQ8Fun
  map_one' := rfl
  map_mul' g h := by
    cases g <;> cases h <;>
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [stdRepQ8Fun, pauliI, pauliJ, pauliK, Matrix.mul_apply, Fin.sum_univ_two,
          Complex.I_mul_I, show (· * · : Q8 → Q8 → Q8) = q8Mul from rfl, q8Mul]

lemma stdRepQ8_apply (g : Q8) : stdRepQ8 g = stdRepQ8Fun g := rfl

private lemma stdRepQ8_eq_one_iff (g : Q8) : stdRepQ8 g = 1 ↔ g = .one := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  rw [stdRepQ8_apply] at h
  cases g
  · rfl
  all_goals
    have h00 := congrFun (congrFun h 0) 0
    simp [stdRepQ8Fun, pauliI, pauliJ, pauliK, Complex.ext_iff] at h00
    try norm_num at h00

/-- `stdRepQ8` is a faithful (injective) 2D representation of `Q₈`. -/
theorem stdRepQ8_injective : Function.Injective stdRepQ8 := by
  intro g h hgh
  have h1 : stdRepQ8 (g * h⁻¹) = 1 := by rw [map_mul, hgh, ← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.mp ((stdRepQ8_eq_one_iff (g * h⁻¹)).mp h1)
theorem stdRepQ8_nonabelian : stdRepQ8 Q8.i * stdRepQ8 Q8.j ≠ stdRepQ8 Q8.j * stdRepQ8 Q8.i := by
  intro h; rw [← map_mul, ← map_mul] at h; exact q8_nonabelian (stdRepQ8_injective h)
theorem stdRepQ8_unitary (g : Q8) : (stdRepQ8 g)ᴴ * stdRepQ8 g = 1 := by
  rw [stdRepQ8_apply]
  cases g <;> (ext a b; fin_cases a <;> fin_cases b <;>
    simp [stdRepQ8Fun, pauliI, pauliJ, pauliK, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.I_mul_I])
theorem stdRepQ8_symplectic (g : Q8) : (stdRepQ8 g)ᵀ * sympForm * stdRepQ8 g = sympForm := by
  rw [stdRepQ8_apply]
  cases g <;> (ext a b; fin_cases a <;> fin_cases b <;>
    simp [stdRepQ8Fun, pauliI, pauliJ, pauliK, sympForm, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Complex.I_mul_I])

/-- Characters of the five irreducible representations of `Q₈`, indexed by `TYObj (ZMod 2 × ZMod 2)`. -/
noncomputable def q8Char : TYObj (ZMod 2 × ZMod 2) → Q8 → ℂ
  | some u, g => Matrix.trace (q8Char1DRep u g)
  | none, g => Matrix.trace (stdRepQ8 g)

lemma q8Char_some (u : ZMod 2 × ZMod 2) (g : Q8) : q8Char (some u) g = (q8Char1DHom u g : ℂ) := by
  simp [q8Char, q8Char1DRep, Matrix.trace]

lemma q8Char_none (g : Q8) :
    q8Char none g = if g = .one then 2 else if g = .negOne then -2 else 0 := by
  rw [q8Char, stdRepQ8_apply]
  cases g <;>
    (simp [stdRepQ8Fun, pauliI, pauliJ, pauliK, Matrix.trace, Fin.sum_univ_two]; try ring)

theorem q8Char_mul_some_some (u v : ZMod 2 × ZMod 2) (g : Q8) :
    q8Char (some u) g * q8Char (some v) g = q8Char (some (u + v)) g := by
  rw [q8Char_some, q8Char_some, q8Char_some, ← Complex.ofReal_mul]
  congr 1; simp only [q8Char1DHom, MonoidHom.coe_mk, OneHom.coe_mk, ← zmod2Sign_add]
  congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
theorem q8Char_mul_some_none (u : ZMod 2 × ZMod 2) (g : Q8) :
    q8Char (some u) g * q8Char none g = q8Char none g := by
  rw [q8Char_some, q8Char_none]; cases g <;> simp [q8Char1DHom, q8Ab, zmod2Sign_zero]
theorem q8Char_mul_none_some (u : ZMod 2 × ZMod 2) (g : Q8) :
    q8Char none g * q8Char (some u) g = q8Char none g := by rw [mul_comm, q8Char_mul_some_none]
theorem q8Char_mul_none_none (g : Q8) :
    q8Char none g * q8Char none g = ∑ u : ZMod 2 × ZMod 2, q8Char (some u) g := by
  rw [sum_z2x2, q8Char_none]
  cases g <;> (simp [q8Char_some, q8Char1DHom, q8Ab, zmod2Sign_zero, zmod2Sign_one,
    show (1 : ZMod 2) + 1 = 0 by decide]; try norm_num)
/-- Unified `Rep(Q₈)`–`TY(ℤ₂ × ℤ₂)` fusion ring identity. -/
theorem q8Char_mul (x y : TYObj (ZMod 2 × ZMod 2)) (g : Q8) :
    q8Char x g * q8Char y g = ∑ z : TYObj (ZMod 2 × ZMod 2), (tyFusionCoeff x y z : ℂ) * q8Char z g := by
  cases x with
  | none => cases y with
    | none => rw [q8Char_mul_none_none, Fintype.sum_option]; simp [tyFusionCoeff]
    | some v => rw [q8Char_mul_none_some, Fintype.sum_option]; simp [tyFusionCoeff]
  | some u => cases y with
    | none => rw [q8Char_mul_some_none, Fintype.sum_option]; simp [tyFusionCoeff]
    | some v => rw [q8Char_mul_some_some, Fintype.sum_option]; simp [tyFusionCoeff]
private lemma q8Char_real (x : TYObj (ZMod 2 × ZMod 2)) (g : Q8) : star (q8Char x g) = q8Char x g := by
  cases x with | some u => rw [q8Char_some]; simp | none => rw [q8Char_none]; split_ifs <;> simp
private lemma sum_q8Char1D (u : ZMod 2 × ZMod 2) :
    ∑ g : Q8, (q8Char1DHom u g : ℂ) = if u = 0 then 8 else 0 := by
  rw [sum_q8]; rcases u with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [q8Char1DHom, q8Ab, zmod2Sign_zero]; norm_num
  · simp [q8Char1DHom, q8Ab, zmod2Sign_zero, zmod2Sign_one, show ((0, 1) : ZMod 2 × ZMod 2) ≠ 0 by decide]
  · simp [q8Char1DHom, q8Ab, zmod2Sign_zero, zmod2Sign_one, show ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 by decide]
  · simp [q8Char1DHom, q8Ab, zmod2Sign_zero, zmod2Sign_one,
      show (1 : ZMod 2) + 1 = 0 by decide, show ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 by decide]
/-- Schur character orthogonality on `Q₈`. -/
theorem q8Char_orthogonality (x y : TYObj (ZMod 2 × ZMod 2)) :
    (1 / 8 : ℂ) * ∑ g : Q8, star (q8Char x g) * q8Char y g = if x = y then 1 else 0 := by
  simp_rw [q8Char_real]
  have hsum_none : ∑ g : Q8, q8Char none g = 0 := by rw [sum_q8]; simp [q8Char_none]
  cases x with
  | none => cases y with
    | none => rw [sum_q8]; simp [q8Char_none]; norm_num
    | some v => simp_rw [q8Char_mul_none_some]; simp [hsum_none]
  | some u => cases y with
    | none => simp_rw [q8Char_mul_some_none]; simp [hsum_none]
    | some v =>
      simp_rw [Option.some.injEq, q8Char_mul_some_some, q8Char_some]; rw [sum_q8Char1D]
      have huv : u + v = 0 ↔ u = v := by
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;>
          rcases zmod2_cases v1 with rfl | rfl <;> rcases zmod2_cases v2 with rfl | rfl <;> decide
      simp only [huv]; split_ifs <;> norm_num
theorem q8Char_completeness :
    ∑ x : TYObj (ZMod 2 × ZMod 2), (q8Char x 1) ^ 2 = (Fintype.card Q8 : ℂ) := by
  rw [q8_card, Fintype.sum_option, sum_z2x2, show (1 : Q8) = .one from rfl]
  simp only [q8Char_some, q8Char_none, ite_true, show (Q8.one : Q8) = 1 from rfl, map_one]; norm_num
theorem q8Char_one_eq_tyDim (x : TYObj (ZMod 2 × ZMod 2)) : q8Char x 1 = (tyDim x : ℂ) := by
  cases x with
  | some u => rw [q8Char_some, map_one]; simp [tyDim]
  | none => rw [tyDim_z2x2_none, show (1 : Q8) = .one from rfl, q8Char_none]; simp
/-- Isomorphic fusion rings of `Rep(D₈)` and `Rep(Q₈)`: identical `TY(ℤ₂ × ℤ₂)` structure constants. -/
theorem repQ8_repD8_isomorphic_fusion_rings :
    (∀ x y : TYObj (ZMod 2 × ZMod 2), ∀ g : Q8,
      q8Char x g * q8Char y g = ∑ z, (tyFusionCoeff x y z : ℂ) * q8Char z g) ∧
    (∀ x y : TYObj (ZMod 2 × ZMod 2), ∀ g : DihedralGroup 4,
      d8Char x g * d8Char y g = ∑ z, (tyFusionCoeff x y z : ℝ) * d8Char z g) ∧
    (∀ x : TYObj (ZMod 2 × ZMod 2), q8Char x 1 = (d8Char x 1 : ℂ)) :=
  ⟨q8Char_mul, d8Char_mul, fun x => by rw [q8Char_one_eq_tyDim, d8Char_one_eq_tyDim]⟩

/-! ### 3. Explicit `Q₈`-Equivariant Clebsch–Gordan Intertwiners & Exact 6j Recoupling -/

/-- Unitary Clebsch–Gordan intertwiners `M_u : V_u ⊗ V_ρ → V_ρ`, `N_u = M_uᴴ : V_ρ ⊗ V_u → V_ρ`,
normalized 2-cocycle `η(u, v) = (-1)^(u₁ v₁ + u₂ v₂ + u₁ v₂)`, and symplectic `P_u : V_ρ ⊗ V_ρ → V_u`. -/
noncomputable def q8CgMat (u : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if u.1 = 0 then (if u.2 = 0 then 1 else pauliI) else (if u.2 = 0 then pauliJ else pauliK)
noncomputable def q8CgMatR (u : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ := (q8CgMat u)ᴴ
def q8CgCocycle (u v : ZMod 2 × ZMod 2) : ℂ :=
  ((zmod2Sign (u.1 * v.1 + u.2 * v.2 + u.1 * v.2) : ℝ) : ℂ)
noncomputable def q8CgBilinMat (u : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ := sympForm * q8CgMat u
noncomputable def q8CgBilin (u : ZMod 2 × ZMod 2) (x y : Fin 2 → ℂ) : ℂ :=
  dotProduct x ((q8CgBilinMat u).mulVec y)
theorem q8CgMat_unitary (u : ZMod 2 × ZMod 2) :
    (q8CgMat u)ᴴ * q8CgMat u = 1 ∧ q8CgMat u * (q8CgMat u)ᴴ = 1 := by
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  all_goals constructor <;> (ext a b; fin_cases a <;> fin_cases b <;>
    simp [q8CgMat, pauliI, pauliJ, pauliK, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.I_mul_I])
private lemma q8CgMat_mem_stdRep (u : ZMod 2 × ZMod 2) : ∃ g : Q8, q8CgMat u = stdRepQ8 g := by
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  · exact ⟨.one, by simp [q8CgMat, stdRepQ8_apply, stdRepQ8Fun]⟩
  · exact ⟨.i, by simp [q8CgMat, stdRepQ8_apply, stdRepQ8Fun]⟩
  · exact ⟨.j, by simp [q8CgMat, stdRepQ8_apply, stdRepQ8Fun]⟩
  · exact ⟨.k, by simp [q8CgMat, stdRepQ8_apply, stdRepQ8Fun]⟩
theorem q8CgMat_equivariant (u : ZMod 2 × ZMod 2) (g : Q8) :
    q8CgMat u * ((q8Char1DHom u g : ℂ) • stdRepQ8 g) = stdRepQ8 g * q8CgMat u := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [stdRepQ8_apply]; rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;> cases g
  all_goals ext a b; fin_cases a <;> fin_cases b <;>
    simp [q8CgMat, stdRepQ8Fun, pauliI, pauliJ, pauliK, q8Char1DHom, q8Ab,
      zmod2Sign_zero, zmod2Sign_one, h11, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
private lemma q8CgMatR_eval :
    q8CgMatR (0, 0) = 1 ∧ q8CgMatR (0, 1) = -pauliI ∧
    q8CgMatR (1, 0) = -pauliJ ∧ q8CgMatR (1, 1) = -pauliK := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;> simp [q8CgMatR, q8CgMat, pauliI, pauliJ, pauliK])
private lemma q8CgMatR_eq_pm (u : ZMod 2 × ZMod 2) :
    q8CgMatR u = q8CgMat u ∨ q8CgMatR u = -q8CgMat u := by
  rcases q8CgMatR_eval with ⟨h00, h01, h10, h11⟩; rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  · left; rw [h00]; simp [q8CgMat]
  · right; rw [h01]; simp [q8CgMat]
  · right; rw [h10]; simp [q8CgMat]
  · right; rw [h11]; simp [q8CgMat]
theorem q8CgMatR_equivariant (u : ZMod 2 × ZMod 2) (g : Q8) :
    q8CgMatR u * ((q8Char1DHom u g : ℂ) • stdRepQ8 g) = stdRepQ8 g * q8CgMatR u := by
  rcases q8CgMatR_eq_pm u with h | h <;> rw [h]
  · exact q8CgMat_equivariant u g
  · rw [Matrix.neg_mul, Matrix.mul_neg, q8CgMat_equivariant u g]

private lemma dotProduct_mulVec_left_C (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) :
    dotProduct (A.mulVec x) (B.mulVec y) = dotProduct x ((Aᵀ * B).mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring

private lemma q8Char1DHom_sq (u : ZMod 2 × ZMod 2) (g : Q8) :
    (q8Char1DHom u g : ℂ) * (q8Char1DHom u g : ℂ) = 1 := by
  rw [← q8Char_some, q8Char_mul_some_some]
  have huu : u + u = 0 := by
    rcases u with ⟨a, b⟩
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
  rw [huu, q8Char_some]; simp [q8Char1DHom, zmod2Sign_zero]

/-- `Q₈`-equivariance of `q8CgBilin u : V_ρ ⊗ V_ρ → V_u`: `P_u(ρ(g) x, ρ(g) y) = χ_u(g) P_u(x, y)`. -/
theorem q8CgBilin_equivariant (u : ZMod 2 × ZMod 2) (g : Q8) (x y : Fin 2 → ℂ) :
    q8CgBilin u ((stdRepQ8 g).mulVec x) ((stdRepQ8 g).mulVec y) =
      (q8Char1DHom u g : ℂ) * q8CgBilin u x y := by
  have h1 : stdRepQ8 g * q8CgMat u = (q8Char1DHom u g : ℂ) • (q8CgMat u * stdRepQ8 g) := by
    rw [← q8CgMat_equivariant u g, Matrix.mul_smul]
  have hmat : (stdRepQ8 g)ᵀ * q8CgBilinMat u * stdRepQ8 g = (q8Char1DHom u g : ℂ) • q8CgBilinMat u := by
    calc (stdRepQ8 g)ᵀ * (sympForm * q8CgMat u) * stdRepQ8 g
        = (stdRepQ8 g)ᵀ * sympForm * (q8CgMat u * stdRepQ8 g) := by simp [Matrix.mul_assoc]
      _ = (stdRepQ8 g)ᵀ * sympForm * ((q8Char1DHom u g : ℂ) • (stdRepQ8 g * q8CgMat u)) := by
            rw [h1, smul_smul, q8Char1DHom_sq, one_smul]
      _ = (q8Char1DHom u g : ℂ) • (((stdRepQ8 g)ᵀ * sympForm * stdRepQ8 g) * q8CgMat u) := by
            simp [Matrix.mul_assoc]
      _ = (q8Char1DHom u g : ℂ) • (sympForm * q8CgMat u) := by rw [stdRepQ8_symplectic]
  unfold q8CgBilin
  rw [Matrix.mulVec_mulVec, dotProduct_mulVec_left_C, ← Matrix.mul_assoc, hmat,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact 2-cocycle associativity for `q8CgCocycle` (`F^{u, v, w}_{u + v + w} = 1`). -/
theorem q8CgCocycle_assoc (u v w : ZMod 2 × ZMod 2) :
    q8CgCocycle u v * q8CgCocycle (u + v) w = q8CgCocycle v w * q8CgCocycle u (v + w) := by
  unfold q8CgCocycle
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← zmod2Sign_add, ← zmod2Sign_add]
  congr 2; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- Exact left-fusion associativity `M_u M_v = η(u, v) M_{u + v}` (`F^{u, v, ρ}_ρ = 1`). -/
theorem q8CgMat_mul (u v : ZMod 2 × ZMod 2) :
    q8CgMat u * q8CgMat v = q8CgCocycle u v • q8CgMat (u + v) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;>
    rcases zmod2_cases v1 with rfl | rfl <;> rcases zmod2_cases v2 with rfl | rfl
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [q8CgMat, q8CgCocycle, pauliI, pauliJ, pauliK, Prod.mk_add_mk, h11,
        zmod2Sign_zero, zmod2Sign_one, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- Exact right-fusion associativity `N_v N_u = η(u, v) N_{u + v}` (`F^{ρ, u, v}_ρ = 1`). -/
theorem q8CgMatR_mul (u v : ZMod 2 × ZMod 2) :
    q8CgMatR v * q8CgMatR u = q8CgCocycle u v • q8CgMatR (u + v) := by
  have hstar : star (q8CgCocycle u v) = q8CgCocycle u v := by simp [q8CgCocycle]
  unfold q8CgMatR; rw [← Matrix.conjTranspose_mul, q8CgMat_mul, Matrix.conjTranspose_smul, hstar]

private lemma z2x2_self_add (u : ZMod 2 × ZMod 2) : u + u = 0 := by
  rcases u with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

private lemma q8CgCocycle_sq (u v : ZMod 2 × ZMod 2) : q8CgCocycle u v * q8CgCocycle u v = 1 := by
  unfold q8CgCocycle
  rcases zmod2_cases (u.1 * v.1 + u.2 * v.2 + u.1 * v.2) with h | h <;> rw [h] <;>
    norm_num [zmod2Sign_zero, zmod2Sign_one]

private lemma q8CgMat_transpose_symp (u : ZMod 2 × ZMod 2) :
    (q8CgMat u)ᵀ * sympForm = sympForm * q8CgMatR u := by
  rcases q8CgMat_mem_stdRep u with ⟨g, hg⟩
  have h1 := congrArg (· * (stdRepQ8 g)ᴴ) (stdRepQ8_symplectic g)
  have hunit : stdRepQ8 g * (stdRepQ8 g)ᴴ = 1 := by rw [← hg]; exact (q8CgMat_unitary u).2
  rw [Matrix.mul_assoc, hunit, Matrix.mul_one] at h1; simpa [q8CgMatR, hg] using h1

/-- Exact `(u ⊗ ρ) ⊗ ρ → v` associativity (`F^{u, ρ, ρ}_v = 1`). -/
theorem q8CgBilin_left_cgMat (u v : ZMod 2 × ZMod 2) (x y : Fin 2 → ℂ) :
    q8CgBilin v ((q8CgMat u).mulVec x) y = q8CgCocycle u (u + v) * q8CgBilin (u + v) x y := by
  have hmul : q8CgMatR u * q8CgMat v = q8CgCocycle u (u + v) • q8CgMat (u + v) := by
    have h1 := congrArg (q8CgMatR u * ·) (q8CgMat_mul u (u + v))
    rw [← Matrix.mul_assoc, show q8CgMatR u * q8CgMat u = 1 from (q8CgMat_unitary u).1,
      Matrix.one_mul, ← add_assoc, z2x2_self_add, zero_add, Matrix.mul_smul] at h1
    simpa [smul_smul, q8CgCocycle_sq] using congrArg (q8CgCocycle u (u + v) • ·) h1.symm
  have hmat : (q8CgMat u)ᵀ * q8CgBilinMat v = q8CgCocycle u (u + v) • q8CgBilinMat (u + v) := by
    unfold q8CgBilinMat
    rw [← Matrix.mul_assoc, q8CgMat_transpose_symp, Matrix.mul_assoc, hmul, Matrix.mul_smul]
  unfold q8CgBilin
  rw [dotProduct_mulVec_left_C, hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact `(ρ ⊗ ρ) ⊗ v → u` associativity (`F^{ρ, ρ, v}_u = 1`). -/
theorem q8CgBilin_right_cgMatR (u v : ZMod 2 × ZMod 2) (x y : Fin 2 → ℂ) :
    q8CgCocycle (u + v) v * q8CgBilin (u + v) x y = q8CgBilin u x ((q8CgMatR v).mulVec y) := by
  have hmul : q8CgMat u * q8CgMatR v = q8CgCocycle (u + v) v • q8CgMat (u + v) := by
    have h1 := congrArg (· * q8CgMatR v) (q8CgMat_mul (u + v) v)
    rw [Matrix.mul_assoc, show q8CgMat v * q8CgMatR v = 1 from (q8CgMat_unitary v).2,
      Matrix.mul_one, add_assoc, z2x2_self_add, add_zero, Matrix.smul_mul] at h1
    simpa [smul_smul, q8CgCocycle_sq] using congrArg (q8CgCocycle (u + v) v • ·) h1.symm
  have hmat : q8CgBilinMat u * q8CgMatR v = q8CgCocycle (u + v) v • q8CgBilinMat (u + v) := by
    unfold q8CgBilinMat; rw [Matrix.mul_assoc, hmul, Matrix.mul_smul]
  unfold q8CgBilin
  rw [Matrix.mulVec_mulVec, hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma q8CgMat_comm (u v : ZMod 2 × ZMod 2) :
    q8CgMat u * q8CgMat v = ((zmod2Sign (u.1 * v.2 + u.2 * v.1) : ℝ) : ℂ) • (q8CgMat v * q8CgMat u) := by
  rw [q8CgMat_mul, q8CgMat_mul, add_comm u v, smul_smul]
  congr 1; unfold q8CgCocycle; rw [← Complex.ofReal_mul, ← zmod2Sign_add]; congr 2
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;>
    rcases zmod2_cases v1 with rfl | rfl <;> rcases zmod2_cases v2 with rfl | rfl <;> decide

/-- Exact commutation `F^{u, ρ, v}_ρ = χ_off(u, v)` matching `tyFSymbol chiOff (-1)`. -/
theorem q8CgMat_comm_eq_tyFSymbol (u v : ZMod 2 × ZMod 2) :
    q8CgMatR v * q8CgMat u = chiOff u v • (q8CgMat u * q8CgMatR v) ∧
    chiOff u v = tyFSymbol chiOff (-1) (some u) none (some v) none none none := by
  have hchi : ((zmod2Sign (u.1 * v.2 + u.2 * v.1) : ℝ) : ℂ) = chiOff u v := by
    rw [chiOff, zmod2Sign_cast_eq_zmodPhase2]
  refine ⟨?_, by simp [tyFSymbol, tyFusionCoeff]⟩
  have hcomm := q8CgMat_comm v u
  rw [show v.1 * u.2 + v.2 * u.1 = u.1 * v.2 + u.2 * v.1 by ring, hchi] at hcomm
  rcases q8CgMatR_eq_pm v with h | h <;> rw [h]
  · exact hcomm
  · rw [Matrix.neg_mul, Matrix.mul_neg, smul_neg, hcomm]

/-- Exact middle associator `F^{ρ, u, ρ}_v = χ_off(u, v)` matching `tyFSymbol chiOff (-1)`. -/
theorem q8CgBilin_middle_eq_tyFSymbol (u v : ZMod 2 × ZMod 2) (x y : Fin 2 → ℂ) :
    q8CgBilin v ((q8CgMatR u).mulVec x) y = chiOff u v * q8CgBilin v x ((q8CgMat u).mulVec y) ∧
    chiOff u v = tyFSymbol chiOff (-1) none (some u) none (some v) none none := by
  have hchi : ((zmod2Sign (u.1 * v.2 + u.2 * v.1) : ℝ) : ℂ) = chiOff u v := by
    rw [chiOff, zmod2Sign_cast_eq_zmodPhase2]
  refine ⟨?_, by simp [tyFSymbol, tyFusionCoeff]⟩
  have hmat : (q8CgMatR u)ᵀ * q8CgBilinMat v = chiOff u v • (q8CgBilinMat v * q8CgMat u) := by
    have htr : (q8CgMatR u)ᵀ * sympForm = sympForm * q8CgMat u := by
      rcases q8CgMatR_eq_pm u with h | h
      · rw [h, q8CgMat_transpose_symp, h]
      · rw [h, Matrix.transpose_neg, Matrix.neg_mul, q8CgMat_transpose_symp, h, Matrix.mul_neg, neg_neg]
    unfold q8CgBilinMat
    rw [← Matrix.mul_assoc, htr, Matrix.mul_assoc, q8CgMat_comm, hchi, Matrix.mul_smul, Matrix.mul_assoc]
  unfold q8CgBilin
  rw [dotProduct_mulVec_left_C, hmat, Matrix.mulVec_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact 6j recoupling identity for `ρ ⊗ ρ ⊗ ρ → ρ` in `Rep(Q₈)` deriving `χ = χ_off` and `ε = -1`. -/
theorem q8Cg_recoupling_6j (u : ZMod 2 × ZMod 2) (x y z : Fin 2 → ℂ) :
    q8CgBilin u x y • (q8CgMat u).mulVec z =
      ∑ v : ZMod 2 × ZMod 2,
        ((-1 / 2 : ℂ) * chiOff u v) • (q8CgBilin v y z • (q8CgMatR v).mulVec x) := by
  rw [sum_z2x2]
  rcases q8CgMatR_eval with ⟨hr00, hr01, hr10, hr11⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  all_goals
    ext i; rcases hfin2 i with rfl | rfl
    all_goals
      simp only [hr00, hr01, hr10, hr11, q8CgBilin, q8CgBilinMat, q8CgMat, sympForm,
        pauliI, pauliJ, pauliK, chiOff, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.neg_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h11,
        add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, zmodPhase2_0, zmodPhase2_1,
        ite_true, ite_false, one_ne_zero, zero_ne_one, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring_nf; simp [Complex.I_sq]; ring

/-- Concrete `Q₈` 6j recoupling coefficient equals `tyFSymbol chiOff (-1)` on every channel. -/
theorem q8Cg_recoupling_coeff_eq_tyFSymbol (u v : ZMod 2 × ZMod 2) :
    (-1 / 2 : ℂ) * chiOff u v = tyFSymbol chiOff (-1) none none none none (some u) (some v) := by
  have hstar : star (chiOff u v) = chiOff u v := by
    unfold chiOff
    rcases zmod2_cases (u.1 * v.2 + u.2 * v.1) with h | h <;> rw [h] <;>
      simp [zmodPhase2_0, zmodPhase2_1]
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  simp only [tyFSymbol, tyFusionCoeff, and_self, ite_true, hcard, hstar]
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, real_sqrt_4_cast]

/-! ### 4. Frobenius–Schur Indicator & Categorical Separation `Rep(D₈) ≄ Rep(Q₈)` -/

/-- Second Frobenius–Schur indicator `ν₂(χ) = (1 / |G|) ∑_{g ∈ G} χ(g²)` of a group character. -/
noncomputable def fsIndicator {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : ℂ :=
  (1 / (Fintype.card G : ℂ)) * ∑ g : G, χ (g * g)
theorem fsIndicator_q8_1D (u : ZMod 2 × ZMod 2) : fsIndicator (q8Char (some u)) = 1 := by
  unfold fsIndicator; rw [q8_card, sum_q8]
  simp only [q8Char_some, show (· * · : Q8 → Q8 → Q8) = q8Mul from rfl, q8Mul,
    q8Char1DHom, MonoidHom.coe_mk, OneHom.coe_mk, q8Ab, mul_zero, add_zero, zmod2Sign_zero]; norm_num
theorem fsIndicator_q8_rho : fsIndicator (q8Char none) = -1 := by
  unfold fsIndicator; rw [q8_card, sum_q8]
  simp [q8Char_none, show (· * · : Q8 → Q8 → Q8) = q8Mul from rfl, q8Mul]; norm_num
private lemma sum_d8_C (f : DihedralGroup 4 → ℂ) :
    ∑ g : DihedralGroup 4, f g =
      f (DihedralGroup.r 0) + f (DihedralGroup.r 1) + f (DihedralGroup.r 2) + f (DihedralGroup.r 3) +
      f (DihedralGroup.sr 0) + f (DihedralGroup.sr 1) + f (DihedralGroup.sr 2) + f (DihedralGroup.sr 3) := by
  have h1 : ∑ g : DihedralGroup 4, f g =
      ∑ k : ZMod 4, f (DihedralGroup.r k) + ∑ k : ZMod 4, f (DihedralGroup.sr k) := by
    rw [← Fintype.sum_equiv DihedralGroup.equivSum.symm
      (fun x => f (DihedralGroup.equivSum.symm x)) f (fun _ => rfl), Fintype.sum_sum_type]; rfl
  have hz4 : ∀ h : ZMod 4 → ℂ, ∑ k : ZMod 4, h k = h 0 + h 1 + h 2 + h 3 := fun h => by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; abel
  rw [h1, hz4, hz4]; abel
theorem fsIndicator_d8_1D (u : ZMod 2 × ZMod 2) :
    fsIndicator (fun g : DihedralGroup 4 => (d8Char (some u) g : ℂ)) = 1 := by
  unfold fsIndicator; rw [d8_card, sum_d8_C]
  simp only [DihedralGroup.r_mul_r, DihedralGroup.sr_mul_sr, d8Char_some, char1DHom_r, sub_self,
    show (0 : ZMod 4) + 0 = 0 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
    show (2 : ZMod 4) + 2 = 0 by decide, show (3 : ZMod 4) + 3 = 2 by decide,
    parity4_0, parity4_2, mul_zero, zmod2Sign_zero]; norm_num
theorem fsIndicator_d8_rho :
    fsIndicator (fun g : DihedralGroup 4 => (d8Char none g : ℂ)) = 1 := by
  unfold fsIndicator; rw [d8_card, sum_d8_C]; rcases stdRepD8_eval_r with ⟨hr0, _, hr2, _⟩
  simp only [DihedralGroup.r_mul_r, DihedralGroup.sr_mul_sr, d8Char, sub_self,
    show (0 : ZMod 4) + 0 = 0 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
    show (2 : ZMod 4) + 2 = 0 by decide, show (3 : ZMod 4) + 3 = 2 by decide,
    hr0, hr2, Matrix.trace, Fin.sum_univ_two]; norm_num

/-- Any fusion-ring bijection of `TY(ℤ₂ × ℤ₂)` fixes both `some 0` and `none`. -/
theorem ty_fusion_equiv_fixes_unit_and_duality
    (φ : TYObj (ZMod 2 × ZMod 2) ≃ TYObj (ZMod 2 × ZMod 2))
    (hφ : ∀ a b c, tyFusionCoeff (φ a) (φ b) (φ c) = tyFusionCoeff a b c) :
    φ (some 0) = some 0 ∧ φ none = none := by
  have hnone : φ none = none := by
    by_contra hne
    rcases Option.ne_none_iff_exists'.mp hne with ⟨u, hu⟩
    have hsum_phi : ∑ z : TYObj (ZMod 2 × ZMod 2), tyFusionCoeff (φ none) (φ none) z = 1 := by
      rw [hu, Fintype.sum_option]; simp [tyFusionCoeff]
    have hsum_orig : ∑ z : TYObj (ZMod 2 × ZMod 2), tyFusionCoeff none none z = 4 := by
      rw [Fintype.sum_option, sum_z2x2]; simp [tyFusionCoeff]
    have heq : ∑ z : TYObj (ZMod 2 × ZMod 2), tyFusionCoeff (φ none) (φ none) z =
        ∑ z : TYObj (ZMod 2 × ZMod 2), tyFusionCoeff none none z := by
      rw [← Fintype.sum_equiv φ (fun z => tyFusionCoeff none none z)
        (fun z => tyFusionCoeff (φ none) (φ none) z) (fun z => (hφ none none z).symm)]
    omega
  have hunit : φ (some 0) = some 0 := by
    have h0 : tyFusionCoeff (φ (some 0)) (φ (some 0)) (φ (some 0)) = 1 := by
      rw [hφ]; simp [tyFusionCoeff]
    cases h : φ (some 0) with
    | none => exact absurd (φ.injective (h.trans hnone.symm)) (by simp)
    | some u =>
      rw [h] at h0; simp only [tyFusionCoeff] at h0
      have hu : u + u = u := by by_contra hne; simp [hne] at h0
      rw [z2x2_self_add] at hu; exact congrArg some hu.symm
  exact ⟨hunit, hnone⟩

/-- **Categorical Separation `Rep(D₈) ≄ Rep(Q₈)`:** No fusion-ring equivalence preserves the
Frobenius–Schur indicator (`+1 ≠ -1`), and no fusion-ring equivalence plus unital nonzero
gauge rescaling transforms `tyFSymbol chiOff 1` into `tyFSymbol chiOff (-1)`. -/
theorem repD8_not_equiv_repQ8_categorical :
    (¬ ∃ φ : TYObj (ZMod 2 × ZMod 2) ≃ TYObj (ZMod 2 × ZMod 2),
      (∀ a b c, tyFusionCoeff (φ a) (φ b) (φ c) = tyFusionCoeff a b c) ∧
      ∀ x, fsIndicator (fun g : DihedralGroup 4 => (d8Char x g : ℂ)) = fsIndicator (q8Char (φ x))) ∧
    (¬ ∃ (φ : TYObj (ZMod 2 × ZMod 2) ≃ TYObj (ZMod 2 × ZMod 2))
         (g : TYObj (ZMod 2 × ZMod 2) → TYObj (ZMod 2 × ZMod 2) → TYObj (ZMod 2 × ZMod 2) → ℂ),
      (∀ a b c, tyFusionCoeff (φ a) (φ b) (φ c) = tyFusionCoeff a b c) ∧
      (∀ a b c, g a b c ≠ 0) ∧ (g (some 0) none none = g none (some 0) none) ∧
      (∀ a b c d e f,
        g (φ a) (φ b) (φ e) * g (φ e) (φ c) (φ d) * tyFSymbol chiOff 1 a b c d e f =
          g (φ b) (φ c) (φ f) * g (φ a) (φ f) (φ d) *
            tyFSymbol chiOff (-1) (φ a) (φ b) (φ c) (φ d) (φ e) (φ f))) := by
  constructor
  · rintro ⟨φ, hφ, hfs⟩
    have h := hfs none
    rw [(ty_fusion_equiv_fixes_unit_and_duality φ hφ).2, fsIndicator_d8_rho, fsIndicator_q8_rho] at h
    norm_num at h
  · rintro ⟨φ, g, hφ, hgnz, hunit_g, hF⟩
    rcases ty_fusion_equiv_fixes_unit_and_duality φ hφ with ⟨h0, hnone⟩
    have h := hF none none none none (some 0) (some 0)
    rw [h0, hnone, repD8_fs_indicator, repQ8_fs_indicator, hunit_g] at h
    have hdiff : (g none none (some 0) * g none (some 0) none) * ((1 / 2 : ℂ) - (-1 / 2 : ℂ)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hdiff with hz | hz
    · exact mul_ne_zero (hgnz none none (some 0)) (hgnz none (some 0) none) hz
    · norm_num at hz

/-- Master bridge theorem for `Rep(Q₈) ≃ TY(ℤ₂ × ℤ₂, χ_off, -1)` and `Rep(D₈) ≄ Rep(Q₈)`. -/
theorem repQ8_tamYam_bridge_master :
    Fintype.card Q8 = 8 ∧ ((Q8.i : Q8) * Q8.j ≠ Q8.j * Q8.i) ∧
    (∀ g : Q8, g ∈ Subgroup.center Q8 ↔ g = .one ∨ g = .negOne) ∧
    Function.Injective stdRepQ8 ∧
    (∀ g : Q8, (stdRepQ8 g)ᴴ * stdRepQ8 g = 1 ∧ (stdRepQ8 g)ᵀ * sympForm * stdRepQ8 g = sympForm) ∧
    (∀ x y : TYObj (ZMod 2 × ZMod 2),
      (1 / 8 : ℂ) * ∑ g : Q8, star (q8Char x g) * q8Char y g = if x = y then 1 else 0) ∧
    (∑ x : TYObj (ZMod 2 × ZMod 2), (q8Char x 1) ^ 2 = (Fintype.card Q8 : ℂ)) ∧
    (∀ x y : TYObj (ZMod 2 × ZMod 2), ∀ g : Q8,
      q8Char x g * q8Char y g = ∑ z, (tyFusionCoeff x y z : ℂ) * q8Char z g) ∧
    (∀ u x y z, q8CgBilin u x y • (q8CgMat u).mulVec z =
      ∑ v : ZMod 2 × ZMod 2,
        ((-1 / 2 : ℂ) * chiOff u v) • (q8CgBilin v y z • (q8CgMatR v).mulVec x)) ∧
    (∀ u v, (-1 / 2 : ℂ) * chiOff u v =
      tyFSymbol chiOff (-1) none none none none (some u) (some v)) ∧
    (fsIndicator (q8Char none) = -1 ∧
      fsIndicator (fun g : DihedralGroup 4 => (d8Char none g : ℂ)) = 1) :=
  ⟨q8_card, q8_nonabelian, q8_center, stdRepQ8_injective,
   fun g => ⟨stdRepQ8_unitary g, stdRepQ8_symplectic g⟩,
   q8Char_orthogonality, q8Char_completeness, q8Char_mul,
   q8Cg_recoupling_6j, q8Cg_recoupling_coeff_eq_tyFSymbol,
   ⟨fsIndicator_q8_rho, fsIndicator_d8_rho⟩⟩

end EverythingIsALie.GeneralizedSymmetries.RepQ8
