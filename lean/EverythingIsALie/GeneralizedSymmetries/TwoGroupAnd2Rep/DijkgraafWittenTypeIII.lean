/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.DijkgraafWittenCohomology
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTD8

/-!
# Type-III Dijkgraaf–Witten Theory `𝒟^{ω_III}(ℤ₂³)` and Exact Equivalence to `𝒟(D₈)`

Constructs the 2+1D twisted quantum double `𝒟^{ω_III}(ℤ₂³)` for the Type-III 3-cocycle
`ω_III(a, b, c) = (-1)^{a₁ b₂ c₃}` on `ℤ₂³` and proves its exact braided modular equivalence to
the non-Abelian untwisted quantum double `𝒟(D₈)`:
1. **Type-III 3-Cocycle, Nontriviality, and Radical Classification:**
   Proves `Is3Cocycle omegaTypeIII`, computes `slant omegaTypeIII` and `commBichar omegaTypeIII`
   (the `𝔽₂` determinant `(-1)^{det(g, h, k)}`), proves `¬ Is3Coboundary omegaTypeIII` via
   `commBichar omegaTypeIII (1, 0, 0) (0, 1, 0) (0, 0, 1) = -1 ≠ 1`, and proves that every nonzero
   flux `g ≠ 0` has a non-trivial alternating bicharacter with 2-element radical `{0, g}`.
2. **Explicit 2D Unitary Projective Irreps `ρ_{g, ±} : ℤ₂³ → U(2)`:**
   Constructs all `14 = 7 × 2` two-dimensional unitary projective representations directly in
   `M₂(ℤ[i])`, proves unitarity `ρ(h)ᴴ ρ(h) = 1`, the projective law
   `ρ(h) ρ(k) = slant(g, h, k) • ρ(h + k)`, irreducibility (Schur's lemma), mutual
   non-isomorphism of `ρ_{g, +}` and `ρ_{g, -}`, and exact projective traces.
3. **22-Anyon Modular Data and Exact Equivalence `𝒟^{ω_III}(ℤ₂³) ≃ 𝒟(D₈)`:**
   Derives the `22 × 22` modular `S`- and `T`-matrices directly from the projective characters,
   proves projective character orthonormality and `∑ d_a² = 8 + 56 = 64 = |ℤ₂³|²`, constructs an
   explicit bijection `dwTypeIIIToD8Equiv : DWTypeIIIAnyon ≃ SymTFTD8.D8Anyon` preserving BOTH `S`
   and `T` on the nose across all `22 × 22` pairs, and derives symmetry, unitarity, `S² = 1`,
   `(S T)³ = S²`, Verlinde integrality, and the exact spin census `(14, 6, 1, 1)`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.DijkgraafWittenTypeIII

open EverythingIsALie.GeneralizedSymmetries.DijkgraafWitten EverythingIsALie.GeneralizedSymmetries.SymTFTD8
open scoped Matrix

/-! ### 1. `G = ℤ₂³`, Type-III 3-Cocycle `ω_III`, and Radical Classification -/

/-- The elementary Abelian group `ℤ₂³`. -/
abbrev G3 := ZMod 2 × ZMod 2 × ZMod 2

/-- Sign character `(-1)^b : ℂ` on `ZMod 2`. -/
def z2Sign (b : ZMod 2) : ℂ := if b = 1 then -1 else 1

private lemma z2Sign_zero : z2Sign 0 = 1 := by simp [z2Sign]
private lemma z2Sign_one : z2Sign 1 = -1 := by simp [z2Sign]
private lemma z2Sign_norm (b : ZMod 2) : ‖z2Sign b‖ = 1 := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl <;> simp [z2Sign]
private lemma z2Sign_star (b : ZMod 2) : star (z2Sign b) = z2Sign b := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl <;> simp [z2Sign]
private lemma z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
    simp [z2Sign, show (1 : ZMod 2) + 1 = 0 by decide]
private lemma z2Sign_eq_one_iff (b : ZMod 2) : z2Sign b = 1 ↔ b = 0 := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl
  · simp [z2Sign]
  · simp only [z2Sign, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, iff_false]; norm_num

/-- The Type-III 3-cocycle `ω_III(a, b, c) = (-1)^{a₁ b₂ c₃}` on `ℤ₂³`. -/
def omegaTypeIII (a b c : G3) : ℂ := if a.1 = 1 ∧ b.2.1 = 1 ∧ c.2.2 = 1 then -1 else 1

private lemma omegaTypeIII_eq_z2Sign (a b c : G3) :
    omegaTypeIII a b c = z2Sign (a.1 * b.2.1 * c.2.2) := by
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hz2 a.1 with h1 | h1 <;> rcases hz2 b.2.1 with h2 | h2 <;> rcases hz2 c.2.2 with h3 | h3 <;>
    simp [omegaTypeIII, z2Sign, h1, h2, h3]

/-- `omegaTypeIII` is a normalized `U(1)`-valued 3-cocycle on `ℤ₂³`. -/
theorem omegaTypeIII_is3Cocycle : DijkgraafWitten.Is3Cocycle omegaTypeIII where
  unit a b c := by rw [omegaTypeIII_eq_z2Sign]; exact z2Sign_norm _
  norm₁ b c := by simp [omegaTypeIII]
  norm₂ a c := by simp [omegaTypeIII]
  norm₃ a b := by simp [omegaTypeIII]
  cocycle a b c d := by
    simp only [omegaTypeIII_eq_z2Sign, ← z2Sign_add, Prod.fst_add, Prod.snd_add]
    congr 1; ring

/-- Exact `ZMod 2` exponent of the slant 2-cocycle `slant omegaTypeIII g h k`. -/
def slantExp (g h k : G3) : ZMod 2 := g.1 * h.2.1 * k.2.2 + h.1 * g.2.1 * k.2.2 + h.1 * k.2.1 * g.2.2

/-- Exact `ZMod 2` determinant exponent of the commutator bicharacter `commBichar omegaTypeIII g h k`. -/
def det3 (g h k : G3) : ZMod 2 := slantExp g h k + slantExp g k h

theorem slant_omegaTypeIII (g h k : G3) : slant omegaTypeIII g h k = z2Sign (slantExp g h k) := by
  unfold slant slantExp
  rw [omegaTypeIII_eq_z2Sign, omegaTypeIII_eq_z2Sign, omegaTypeIII_eq_z2Sign, z2Sign_star,
    ← z2Sign_add, ← z2Sign_add]

theorem commBichar_omegaTypeIII (g h k : G3) :
    commBichar omegaTypeIII g h k = z2Sign (det3 g h k) := by
  unfold commBichar det3
  rw [slant_omegaTypeIII, slant_omegaTypeIII, z2Sign_star, ← z2Sign_add]

/-- Gauge-invariant Type-III flux braiding witness `c_{ω_III}((1,0,0); (0,1,0), (0,0,1)) = -1`. -/
theorem commBichar_omegaTypeIII_witness :
    commBichar omegaTypeIII (1, 0, 0) (0, 1, 0) (0, 0, 1) = -1 := by
  rw [commBichar_omegaTypeIII, show det3 (1, 0, 0) (0, 1, 0) (0, 0, 1) = 1 by decide, z2Sign_one]

/-- **Nontriviality in `H³(ℤ₂³, U(1))`:** `omegaTypeIII` is NOT a 3-coboundary. -/
theorem omegaTypeIII_not_is3Coboundary : ¬ Is3Coboundary omegaTypeIII := by
  intro h
  have h1 := commBichar_eq_one_of_is3Coboundary h (1, 0, 0) (0, 1, 0) (0, 0, 1)
  rw [commBichar_omegaTypeIII_witness] at h1; norm_num at h1

/-- **Radical Classification of `commBichar omegaTypeIII`:**
At `g = 0`, `commBichar ≡ 1`; for EVERY nonzero flux `g ≠ 0`, `commBichar g` is a nontrivial
alternating bicharacter whose radical `{h | ∀ k, commBichar g h k = 1}` is precisely `{0, g}`. -/
theorem commBichar_omegaTypeIII_radical :
    (∀ h k : G3, commBichar omegaTypeIII 0 h k = 1) ∧
    (∀ g : G3, g ≠ 0 →
      (∃ h k : G3, commBichar omegaTypeIII g h k = -1) ∧
      (∀ h : G3, (∀ k : G3, commBichar omegaTypeIII g h k = 1) ↔ h = 0 ∨ h = g)) := by
  refine ⟨fun h k => by rw [commBichar_omegaTypeIII, show det3 0 h k = 0 by simp [det3, slantExp], z2Sign_zero],
    fun g hg => ⟨?_, fun h => ?_⟩⟩
  · have hex : ∃ h k : G3, det3 g h k = 1 := by revert g hg; decide
    rcases hex with ⟨h, k, hk⟩; exact ⟨h, k, by rw [commBichar_omegaTypeIII, hk, z2Sign_one]⟩
  · simp only [commBichar_omegaTypeIII, z2Sign_eq_one_iff]
    revert g hg h; decide

/-! ### 2. Explicit 2D Unitary Projective Irreps `ρ_{g, ±} : ℤ₂³ → U(2)` -/

/-- Exact `2 × 2` Gaussian-integer matrices `M₂(ℤ[i])` for fast verified projective irreps. -/
@[ext] structure Mat2Z where
  m00 : ZGauss
  m01 : ZGauss
  m10 : ZGauss
  m11 : ZGauss
  deriving DecidableEq, Repr

namespace Mat2Z

def I : Mat2Z := ⟨1, 0, 0, 1⟩
def X : Mat2Z := ⟨0, 1, 1, 0⟩
def Y : Mat2Z := ⟨0, ZGauss.negImUnit, ZGauss.imUnit, 0⟩
def Z : Mat2Z := ⟨1, 0, 0, ZGauss.negOne⟩
def neg (A : Mat2Z) : Mat2Z :=
  ⟨ZGauss.negOne * A.m00, ZGauss.negOne * A.m01, ZGauss.negOne * A.m10, ZGauss.negOne * A.m11⟩
def mul (A B : Mat2Z) : Mat2Z :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩
def conjT (A : Mat2Z) : Mat2Z := ⟨A.m00.conj, A.m10.conj, A.m01.conj, A.m11.conj⟩
def trace (A : Mat2Z) : ZGauss := A.m00 + A.m11
def scaleZ2 (b : ZMod 2) (A : Mat2Z) : Mat2Z := if b = 1 then A.neg else A
def scalar (z : ZGauss) : Mat2Z := ⟨z, 0, 0, z⟩

noncomputable def eval (A : Mat2Z) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A.m00.eval, A.m01.eval; A.m10.eval, A.m11.eval]

lemma eval_I : I.eval = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eval, I, ZGauss.eval_one, ZGauss.eval_zero]

lemma eval_mul (A B : Mat2Z) : (A.mul B).eval = A.eval * B.eval := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eval, mul, Matrix.mul_apply, Fin.sum_univ_two, ZGauss.eval_add, ZGauss.eval_mul]

lemma eval_conjT (A : Mat2Z) : A.conjT.eval = (A.eval)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eval, conjT, Matrix.conjTranspose_apply, ZGauss.eval_conj]

lemma eval_trace (A : Mat2Z) : A.trace.eval = Matrix.trace A.eval := by
  simp [trace, eval, Matrix.trace, Fin.sum_univ_two, ZGauss.eval_add]

lemma eval_scaleZ2 (b : ZMod 2) (A : Mat2Z) : (scaleZ2 b A).eval = z2Sign b • A.eval := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl
  · simp [scaleZ2, z2Sign]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [scaleZ2, z2Sign, neg, eval, ZGauss.eval_mul, ZGauss.eval_negOne]

lemma eval_scalar (z : ZGauss) : (scalar z).eval = z.eval • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [scalar, eval, ZGauss.eval_zero]

end Mat2Z

/-- The 7 nonzero fluxes of `ℤ₂³`. -/
inductive NonzeroG3 where
  | g100 | g010 | g001 | g110 | g101 | g011 | g111
  deriving DecidableEq, Repr

instance : Fintype NonzeroG3 where
  elems := {.g100, .g010, .g001, .g110, .g101, .g011, .g111}
  complete := by intro x; cases x <;> decide

def NonzeroG3.toG3 : NonzeroG3 → G3
  | .g100 => (1, 0, 0) | .g010 => (0, 1, 0) | .g001 => (0, 0, 1)
  | .g110 => (1, 1, 0) | .g101 => (1, 0, 1) | .g011 => (0, 1, 1) | .g111 => (1, 1, 1)

def ofNonzeroG3 (g : G3) : Option NonzeroG3 :=
  if g = (1, 0, 0) then some .g100 else if g = (0, 1, 0) then some .g010
  else if g = (0, 0, 1) then some .g001 else if g = (1, 1, 0) then some .g110
  else if g = (1, 0, 1) then some .g101 else if g = (0, 1, 1) then some .g011
  else if g = (1, 1, 1) then some .g111 else none

theorem nonzeroG3_toG3_ne_zero (g : NonzeroG3) : g.toG3 ≠ 0 := by cases g <;> decide

/-- Canonical bijection between `NonzeroG3` and `{g : G3 // g ≠ 0}` (all 7 nonzero fluxes). -/
def nonzeroG3Equiv : NonzeroG3 ≃ {g : G3 // g ≠ 0} where
  toFun g := ⟨g.toG3, nonzeroG3_toG3_ne_zero g⟩
  invFun g := match ofNonzeroG3 g.1 with | some x => x | none => .g100
  left_inv g := by cases g <;> decide
  right_inv g := by rcases g with ⟨x, hx⟩; apply Subtype.ext; revert x hx; decide

/-- Generator triple `(A₁, A₂, A₃)` in `M₂(ℤ[i])` for the 2D projective irrep `ρ_{g, ε}`. -/
def projIrrepGenZ (g : NonzeroG3) (ε : Bool) : Mat2Z × Mat2Z × Mat2Z :=
  match g with
  | .g100 => (if ε then Mat2Z.I else Mat2Z.I.neg, Mat2Z.X, Mat2Z.Z)
  | .g010 => (Mat2Z.X, if ε then Mat2Z.I else Mat2Z.I.neg, Mat2Z.Z)
  | .g001 => (Mat2Z.X, Mat2Z.Z, if ε then Mat2Z.I else Mat2Z.I.neg)
  | .g110 => (Mat2Z.X, if ε then Mat2Z.X else Mat2Z.X.neg, Mat2Z.Z)
  | .g101 => (Mat2Z.X, Mat2Z.Z, if ε then Mat2Z.X else Mat2Z.X.neg)
  | .g011 => (Mat2Z.Z, Mat2Z.X, if ε then Mat2Z.X else Mat2Z.X.neg)
  | .g111 => (Mat2Z.X, Mat2Z.Y, if ε then Mat2Z.Z.neg else Mat2Z.Z)

/-- Explicit 2D unitary projective irrep `ρ_{g, ε}(h₁, h₂, h₃) = A₃^{h₃} A₂^{h₂} A₁^{h₁}` in `M₂(ℤ[i])`
and its complex matrix evaluation `projIrrep g ε h : Matrix (Fin 2) (Fin 2) ℂ`. -/
def projIrrepZ (g : NonzeroG3) (ε : Bool) (h : G3) : Mat2Z :=
  let (A₁, A₂, A₃) := projIrrepGenZ g ε
  (if h.2.2 = 1 then A₃ else Mat2Z.I).mul
    ((if h.2.1 = 1 then A₂ else Mat2Z.I).mul (if h.1 = 1 then A₁ else Mat2Z.I))

noncomputable def projIrrep (g : NonzeroG3) (ε : Bool) (h : G3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (projIrrepZ g ε h).eval

/-- Exact Gaussian-integer topological twist `θ_{g, ε}` of the non-Abelian anyon `(g, ε)`. -/
def fluxTwistZ (g : NonzeroG3) (ε : Bool) : ZGauss :=
  match g with
  | .g111 => if ε then ZGauss.imUnit else ZGauss.negImUnit
  | _ => if ε then 1 else ZGauss.negOne

/-- Every `ρ_{g, ε}` is unitary: `ρ(h)ᴴ * ρ(h) = 1`. -/
theorem projIrrep_unitary (g : NonzeroG3) (ε : Bool) (h : G3) :
    (projIrrep g ε h)ᴴ * projIrrep g ε h = 1 := by
  unfold projIrrep
  rw [← Mat2Z.eval_conjT, ← Mat2Z.eval_mul, ← Mat2Z.eval_I]
  congr 1; revert g ε h; decide

/-- Every `ρ_{g, ε}` satisfies the exact slant-product projective law
`ρ(h) ρ(k) = slant(ω_III, g, h, k) • ρ(h + k)` for ALL `h, k ∈ ℤ₂³`. -/
theorem projIrrep_mul (g : NonzeroG3) (ε : Bool) (h k : G3) :
    projIrrep g ε h * projIrrep g ε k = slant omegaTypeIII g.toG3 h k • projIrrep g ε (h + k) := by
  unfold projIrrep
  rw [slant_omegaTypeIII, ← Mat2Z.eval_mul, ← Mat2Z.eval_scaleZ2]
  congr 1; revert g ε h k; decide

/-- Value of `ρ_{g, ε}` at `0` and at its own flux `g`: `ρ(0) = 1` and `ρ(g) = θ_{g, ε} • 1`. -/
theorem projIrrep_at_zero_and_flux (g : NonzeroG3) (ε : Bool) :
    projIrrep g ε 0 = 1 ∧ projIrrep g ε g.toG3 = (fluxTwistZ g ε).eval • 1 := by
  refine ⟨?_, ?_⟩
  · unfold projIrrep; rw [← Mat2Z.eval_I]; congr 1
  · unfold projIrrep; rw [← Mat2Z.eval_scalar]; congr 1; revert g ε; decide

private lemma comm_X_Z_scalar (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : M * Mat2Z.X.eval = Mat2Z.X.eval * M) (hZ : M * Mat2Z.Z.eval = Mat2Z.Z.eval * M) :
    ∃ c : ℂ, M = c • 1 := by
  have hX00 := congrFun (congrFun hX 0) 0; have hX01 := congrFun (congrFun hX 0) 1
  have hZ01 := congrFun (congrFun hZ 0) 1; have hZ10 := congrFun (congrFun hZ 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Mat2Z.eval, Mat2Z.X, Mat2Z.Z, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ZGauss.eval_zero, ZGauss.eval_one, ZGauss.eval_negOne,
    mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, mul_neg, neg_mul] at hX00 hX01 hZ01 hZ10
  have h01 : M 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * (-hZ01)
  have h10 : M 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * hZ10
  have h11 : M 1 1 = M 0 0 := by linear_combination -hX01
  refine ⟨M 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

private lemma comm_X_Y_scalar (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : M * Mat2Z.X.eval = Mat2Z.X.eval * M) (hY : M * Mat2Z.Y.eval = Mat2Z.Y.eval * M) :
    ∃ c : ℂ, M = c • 1 := by
  have hX00 := congrFun (congrFun hX 0) 0; have hX01 := congrFun (congrFun hX 0) 1
  have hY00 := congrFun (congrFun hY 0) 0; have hY01 := congrFun (congrFun hY 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Mat2Z.eval, Mat2Z.X, Mat2Z.Y, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ZGauss.eval_zero, ZGauss.eval_one, ZGauss.eval_imUnit,
    ZGauss.eval_negImUnit, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, mul_neg, neg_mul] at hX00 hX01 hY00 hY01
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h01 : M 0 1 = 0 := by
    have h : (M 0 1 + M 1 0) * Complex.I = 0 := by linear_combination hY00
    have h2 : M 0 1 + M 1 0 = 0 := (mul_eq_zero.mp h).resolve_right hI
    linear_combination (1 / 2 : ℂ) * (h2 + hX00)
  have h10 : M 1 0 = 0 := by linear_combination h01 - hX00
  have h11 : M 1 1 = M 0 0 := by linear_combination -hX01
  refine ⟨M 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

/-- **Irreducibility (Schur's Lemma) for All 14 Projective Representations `ρ_{g, ε}`:**
Every `2 × 2` matrix commuting with all `ρ_{g, ε}(h)` is a scalar multiple of `1`. -/
theorem projIrrep_irreducible (g : NonzeroG3) (ε : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ h : G3, M * projIrrep g ε h = projIrrep g ε h * M) : ∃ c : ℂ, M = c • 1 := by
  have hcomm : ∀ (h : G3) (A : Mat2Z), projIrrepZ g ε h = A → M * A.eval = A.eval * M := fun h A hA => by
    have := hM h; unfold projIrrep at this; rwa [hA] at this
  cases g
  · exact comm_X_Z_scalar M (hcomm (0, 1, 0) Mat2Z.X (by cases ε <;> decide)) (hcomm (0, 0, 1) Mat2Z.Z (by cases ε <;> decide))
  · exact comm_X_Z_scalar M (hcomm (1, 0, 0) Mat2Z.X (by cases ε <;> decide)) (hcomm (0, 0, 1) Mat2Z.Z (by cases ε <;> decide))
  · exact comm_X_Z_scalar M (hcomm (1, 0, 0) Mat2Z.X (by cases ε <;> decide)) (hcomm (0, 1, 0) Mat2Z.Z (by cases ε <;> decide))
  · exact comm_X_Z_scalar M (hcomm (1, 0, 0) Mat2Z.X (by cases ε <;> decide)) (hcomm (0, 0, 1) Mat2Z.Z (by cases ε <;> decide))
  · exact comm_X_Z_scalar M (hcomm (1, 0, 0) Mat2Z.X (by cases ε <;> decide)) (hcomm (0, 1, 0) Mat2Z.Z (by cases ε <;> decide))
  · exact comm_X_Z_scalar M (hcomm (0, 1, 0) Mat2Z.X (by cases ε <;> decide)) (hcomm (1, 0, 0) Mat2Z.Z (by cases ε <;> decide))
  · exact comm_X_Y_scalar M (hcomm (1, 0, 0) Mat2Z.X (by cases ε <;> decide)) (hcomm (0, 1, 0) Mat2Z.Y (by cases ε <;> decide))

/-- For every nonzero flux `g`, the two 2D projective irreps `ρ_{g, +}` and `ρ_{g, -}` are
strictly non-isomorphic (distinguished by the central scalar `ρ(g) = ±θ • 1`). -/
theorem projIrrep_not_equiv (g : NonzeroG3) :
    ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U.det ∧
      ∀ h : G3, U * projIrrep g true h = projIrrep g false h * U := by
  rintro ⟨U, hU, hinter⟩
  have hg := hinter g.toG3
  rw [(projIrrep_at_zero_and_flux g true).2, (projIrrep_at_zero_and_flux g false).2,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at hg
  have hneg : (fluxTwistZ g false).eval = -(fluxTwistZ g true).eval := by
    cases g <;> simp [fluxTwistZ, ZGauss.eval_one, ZGauss.eval_negOne, ZGauss.eval_imUnit, ZGauss.eval_negImUnit]
  have hne : (fluxTwistZ g true).eval ≠ 0 := by
    cases g <;> simp [fluxTwistZ, ZGauss.eval_one, ZGauss.eval_imUnit, Complex.I_ne_zero]
  have hU0 : (2 * (fluxTwistZ g true).eval) • U = 0 := by
    ext i j; have hij := congrFun (congrFun hg i) j; simp only [Matrix.smul_apply, smul_eq_mul, hneg] at hij
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; linear_combination hij
  have hUzero : U = 0 := by
    have h2ne : (2 * (fluxTwistZ g true).eval : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hne
    exact (smul_eq_zero.mp hU0).resolve_left h2ne
  rw [hUzero, Matrix.det_zero] at hU
  exact not_isUnit_zero hU

/-- Exact projective trace of `ρ_{g, ε}`: `2` at `h = 0`, `2 θ_{g, ε}` at `h = g`, and `0` elsewhere. -/
theorem projIrrep_trace (g : NonzeroG3) (ε : Bool) (h : G3) :
    Matrix.trace (projIrrep g ε h) =
      if h = 0 then 2 else if h = g.toG3 then 2 * (fluxTwistZ g ε).eval else 0 := by
  unfold projIrrep; rw [← Mat2Z.eval_trace]
  have hz : (projIrrepZ g ε h).trace =
      if h = 0 then ZGauss.ofInt 2 else if h = g.toG3 then ZGauss.ofInt 2 * fluxTwistZ g ε else 0 := by
    revert g ε h; decide
  rw [hz]; split_ifs <;> simp [ZGauss.eval_ofInt, ZGauss.eval_mul, ZGauss.eval_zero]

/-! ### 3. The 22 Anyons of `𝒟^{ω_III}(ℤ₂³)`, Modular `S, T`, and Exact Equivalence to `𝒟(D₈)` -/

/-- The 22 simple anyons of `𝒟^{ω_III}(ℤ₂³)`: `8` Abelian electric charges (`g = 0, d = 1`)
and `14` non-Abelian dyons (`g ≠ 0, ε ∈ {+, -}, d = 2`). -/
inductive DWTypeIIIAnyon where
  | elec (q : G3)
  | mag (g : NonzeroG3) (ε : Bool)
  deriving DecidableEq, Repr

instance : Fintype DWTypeIIIAnyon where
  elems :=
    (Finset.univ.image DWTypeIIIAnyon.elec) ∪
    ((Finset.univ ×ˢ Finset.univ).image fun p : NonzeroG3 × Bool => DWTypeIIIAnyon.mag p.1 p.2)
  complete := by
    intro a; cases a with
    | elec q => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    | mag g ε =>
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(g, ε), Finset.mem_product.mpr ⟨Finset.mem_univ g, Finset.mem_univ ε⟩, rfl⟩)

theorem card_dwTypeIIIAnyon : Fintype.card DWTypeIIIAnyon = 22 := by decide

/-- Flux sector `g ∈ ℤ₂³` and quantum dimension `d_a ∈ {1, 2}` of each simple anyon. -/
def anyonFlux : DWTypeIIIAnyon → G3
  | .elec _ => 0
  | .mag g _ => g.toG3

def dwQDim : DWTypeIIIAnyon → ℕ
  | .elec _ => 1
  | .mag _ _ => 2

/-- Exact `ℤ[i]`-valued and complex projective characters `χ_a(h)` of `𝒟^{ω_III}(ℤ₂³)`,
defined directly from the 1D characters at `g = 0` and `Matrix.trace (projIrrep g ε h)` at `g ≠ 0`. -/
def dwCharZ (a : DWTypeIIIAnyon) (h : G3) : ZGauss :=
  match a with
  | .elec q => if q.1 * h.1 + q.2.1 * h.2.1 + q.2.2 * h.2.2 = 0 then 1 else ZGauss.negOne
  | .mag g ε => (projIrrepZ g ε h).trace

noncomputable def dwChar (a : DWTypeIIIAnyon) (h : G3) : ℂ := (dwCharZ a h).eval

theorem dwChar_mag_eq_trace (g : NonzeroG3) (ε : Bool) (h : G3) :
    dwChar (.mag g ε) h = Matrix.trace (projIrrep g ε h) := by
  unfold dwChar dwCharZ projIrrep; exact Mat2Z.eval_trace _

theorem dwChar_elec_hom (q h k : G3) :
    dwChar (.elec q) h * dwChar (.elec q) k = slant omegaTypeIII 0 h k * dwChar (.elec q) (h + k) := by
  have hz : dwCharZ (.elec q) h * dwCharZ (.elec q) k = dwCharZ (.elec q) (h + k) := by revert q h k; decide
  have hsl : slant omegaTypeIII 0 h k = 1 := by
    rw [slant_omegaTypeIII, show slantExp 0 h k = 0 by simp [slantExp], z2Sign_zero]
  rw [hsl, one_mul]; unfold dwChar; rw [← ZGauss.eval_mul, hz]

/-- Projective character orthonormality within every flux sector `g ∈ ℤ₂³`. -/
theorem dwChar_orthonormal (a b : DWTypeIIIAnyon) (hflux : anyonFlux a = anyonFlux b) :
    (1 / 8 : ℂ) * ∑ h : G3, star (dwChar a h) * dwChar b h = if a = b then 1 else 0 := by
  have hz : ∑ h : G3, (dwCharZ a h).conj * dwCharZ b h = if a = b then ZGauss.ofInt 8 else 0 := by
    revert a b hflux; decide
  have hsum : (∑ h : G3, star (dwChar a h) * dwChar b h) =
      (∑ h : G3, (dwCharZ a h).conj * dwCharZ b h).eval := by
    simp only [dwChar, ZGauss.eval_sum, ZGauss.eval_mul, ZGauss.eval_conj]
  rw [hsum, hz]; split_ifs
  · rw [ZGauss.eval_ofInt]; norm_num
  · rw [ZGauss.eval_zero]; ring

/-- Modular `T`-twist `θ_a = χ_a(g_a) / χ_a(0)` and modular `S`-matrix
`S_{a, b} = (1 / 8) star(χ_a(g_b)) star(χ_b(g_a))` of `𝒟^{ω_III}(ℤ₂³)`. -/
noncomputable def dwTypeIIIT (a : DWTypeIIIAnyon) : ℂ := dwChar a (anyonFlux a) / dwChar a 0

noncomputable def dwTypeIIIS : Matrix DWTypeIIIAnyon DWTypeIIIAnyon ℂ :=
  Matrix.of fun a b => (1 / 8 : ℂ) * star (dwChar a (anyonFlux b)) * star (dwChar b (anyonFlux a))

def dwTypeIIITwistZ : DWTypeIIIAnyon → ZGauss
  | .elec _ => 1
  | .mag g ε => fluxTwistZ g ε

theorem dwTypeIIIT_eq_eval (a : DWTypeIIIAnyon) : dwTypeIIIT a = (dwTypeIIITwistZ a).eval := by
  unfold dwTypeIIIT
  have hnum : dwCharZ a (anyonFlux a) = dwTypeIIITwistZ a * dwCharZ a 0 := by revert a; decide
  have hden : dwChar a 0 ≠ 0 := by
    rw [dwChar, (by revert a; decide : dwCharZ a 0 = ZGauss.ofInt (dwQDim a : ℤ)), ZGauss.eval_ofInt]
    cases a <;> norm_num [dwQDim]
  rw [dwChar, hnum, ZGauss.eval_mul]; exact mul_div_cancel_right₀ _ hden

/-- Quantum dimension spectrum: `8` Abelian (`d = 1`) and `14` non-Abelian (`d = 2`) anyons,
with `∑ d_a² = 64 = |ℤ₂³|²`. -/
theorem dwTypeIII_qDim_spectrum :
    (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwQDim a = 1)).card = 8 ∧
    (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwQDim a = 2)).card = 14 ∧
    ∑ a : DWTypeIIIAnyon, dwQDim a ^ 2 = (Fintype.card G3) ^ 2 ∧
    (∀ a : DWTypeIIIAnyon, dwTypeIIIS (.elec 0) a = (dwQDim a : ℂ) / 8) := by
  refine ⟨by decide, by decide, by decide, fun a => ?_⟩
  unfold dwTypeIIIS; simp only [Matrix.of_apply, dwChar, ← ZGauss.eval_conj]
  have hz : (dwCharZ (.elec 0) (anyonFlux a)).conj * (dwCharZ a (anyonFlux (.elec 0))).conj =
      ZGauss.ofInt (dwQDim a : ℤ) := by revert a; decide
  rw [mul_assoc, ← ZGauss.eval_mul, hz, ZGauss.eval_ofInt, Int.cast_natCast]; ring

/-- Explicit bijection `𝒟^{ω_III}(ℤ₂³) ≃ 𝒟(D₈)` matching both `S` and `T` on the nose. -/
def dwTypeIIIToD8 : DWTypeIIIAnyon → D8Anyon
  | .elec (0, 0, 0) => .c1_00 | .elec (1, 0, 0) => .c1_10
  | .elec (0, 1, 0) => .c1_11 | .elec (1, 1, 0) => .c1_01
  | .elec (0, 0, 1) => .cz_00 | .elec (1, 0, 1) => .cz_10
  | .elec (0, 1, 1) => .cz_11 | .elec (1, 1, 1) => .cz_01
  | .mag .g001 true  => .c1_rho | .mag .g001 false => .cz_rho
  | .mag .g110 true  => .cr_0   | .mag .g110 false => .cr_2
  | .mag .g111 true  => .cr_1   | .mag .g111 false => .cr_3
  | .mag .g010 true  => .cs_00  | .mag .g010 false => .cs_01
  | .mag .g011 true  => .cs_10  | .mag .g011 false => .cs_11
  | .mag .g100 true  => .crs_00 | .mag .g100 false => .crs_01
  | .mag .g101 true  => .crs_10 | .mag .g101 false => .crs_11

def d8ToDWTypeIII : D8Anyon → DWTypeIIIAnyon
  | .c1_00 => .elec (0, 0, 0) | .c1_10 => .elec (1, 0, 0)
  | .c1_11 => .elec (0, 1, 0) | .c1_01 => .elec (1, 1, 0)
  | .cz_00 => .elec (0, 0, 1) | .cz_10 => .elec (1, 0, 1)
  | .cz_11 => .elec (0, 1, 1) | .cz_01 => .elec (1, 1, 1)
  | .c1_rho => .mag .g001 true  | .cz_rho => .mag .g001 false
  | .cr_0   => .mag .g110 true  | .cr_2   => .mag .g110 false
  | .cr_1   => .mag .g111 true  | .cr_3   => .mag .g111 false
  | .cs_00  => .mag .g010 true  | .cs_01  => .mag .g010 false
  | .cs_10  => .mag .g011 true  | .cs_11  => .mag .g011 false
  | .crs_00 => .mag .g100 true  | .crs_01 => .mag .g100 false
  | .crs_10 => .mag .g101 true  | .crs_11 => .mag .g101 false

def dwTypeIIIToD8Equiv : DWTypeIIIAnyon ≃ D8Anyon where
  toFun := dwTypeIIIToD8
  invFun := d8ToDWTypeIII
  left_inv a := by revert a; decide
  right_inv x := by revert x; decide

/-- **Exact Braided Modular Equivalence `𝒟^{ω_III}(ℤ₂³) ≃ 𝒟(D₈)`:**
The explicit bijection `dwTypeIIIToD8Equiv` preserves BOTH `S` and `T` on the nose across all
`22 × 22` pairs (and quantum dimensions). -/
theorem dw_typeIII_equiv_symtft_d8 :
    (∀ a b : DWTypeIIIAnyon, dwTypeIIIS a b = SymTFTD8.sMatrix (dwTypeIIIToD8Equiv a) (dwTypeIIIToD8Equiv b)) ∧
    (∀ a : DWTypeIIIAnyon, dwTypeIIIT a = SymTFTD8.tTwist (dwTypeIIIToD8Equiv a)) ∧
    (∀ a : DWTypeIIIAnyon, dwQDim a = SymTFTD8.qDim (dwTypeIIIToD8Equiv a)) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · rw [SymTFTD8.sMatrix_eq_int_div_eight, SymTFTD8.sMatrixInt_values]
    have hz : (dwCharZ a (anyonFlux b)).conj * (dwCharZ b (anyonFlux a)).conj =
        ZGauss.ofInt (SymTFTD8.sMatrixTable (dwTypeIIIToD8 a) (dwTypeIIIToD8 b)) := by
      revert a b; decide
    change (1 / 8 : ℂ) * star (dwChar a (anyonFlux b)) * star (dwChar b (anyonFlux a)) = _
    rw [mul_assoc, dwChar, dwChar, ← ZGauss.eval_conj, ← ZGauss.eval_conj, ← ZGauss.eval_mul, hz,
      ZGauss.eval_ofInt]; change _ = (SymTFTD8.sMatrixTable (dwTypeIIIToD8 a) (dwTypeIIIToD8 b) : ℂ) / 8; ring
  · rw [dwTypeIIIT_eq_eval, SymTFTD8.tTwist_eq_eval]
    congr 1; revert a; decide
  · rw [SymTFTD8.qDim_eval]; revert a; decide

/-- Full modular `SL(2, ℤ)` axioms, Verlinde fusion integrality, and exact spin census `(14, 6, 1, 1)`
of `𝒟^{ω_III}(ℤ₂³)` derived directly via `dw_typeIII_equiv_symtft_d8`. -/
theorem dwTypeIII_modular_verlinde_and_census :
    (∀ a b, dwTypeIIIS a b = dwTypeIIIS b a) ∧
    (∀ a b, star (dwTypeIIIS a b) = dwTypeIIIS a b) ∧
    dwTypeIIIS * dwTypeIIIS = 1 ∧
    dwTypeIIISᴴ * dwTypeIIIS = 1 ∧
    (dwTypeIIIS * Matrix.diagonal dwTypeIIIT) ^ 3 = dwTypeIIIS * dwTypeIIIS ∧
    (∀ a b c : DWTypeIIIAnyon,
      ∑ x : DWTypeIIIAnyon, dwTypeIIIS a x * dwTypeIIIS b x * star (dwTypeIIIS c x) / dwTypeIIIS (.elec 0) x =
        (SymTFTD8.verlindeCoeff (dwTypeIIIToD8Equiv a) (dwTypeIIIToD8Equiv b) (dwTypeIIIToD8Equiv c) : ℂ)) ∧
    ((Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = 1)).card = 14 ∧
     (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = ZGauss.negOne)).card = 6 ∧
     (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = ZGauss.imUnit)).card = 1 ∧
     (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = ZGauss.negImUnit)).card = 1) := by
  rcases dw_typeIII_equiv_symtft_d8 with ⟨hS, hT, _⟩
  let e := dwTypeIIIToD8Equiv
  have hsymm : ∀ a b, dwTypeIIIS a b = dwTypeIIIS b a := fun a b => by
    rw [hS, hS, SymTFTD8.sMatrix_symm]
  have hreal : ∀ a b, star (dwTypeIIIS a b) = dwTypeIIIS a b := fun a b => by
    rw [hS, SymTFTD8.sMatrix_real]
  have hsq : dwTypeIIIS * dwTypeIIIS = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hS]
    rw [Fintype.sum_equiv e _ (fun y => SymTFTD8.sMatrix (e a) y * SymTFTD8.sMatrix y (e b)) (fun _ => rfl)]
    have h1 := congrFun (congrFun SymTFTD8.sMatrix_sq (e a)) (e b)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [e.injective.eq_iff] using h1
  have hunit : dwTypeIIISᴴ * dwTypeIIIS = 1 := by
    have hH : dwTypeIIISᴴ = dwTypeIIIS := by ext a b; rw [Matrix.conjTranspose_apply, hreal, hsymm]
    rw [hH, hsq]
  have hST : (dwTypeIIIS * Matrix.diagonal dwTypeIIIT) ^ 3 = dwTypeIIIS * dwTypeIIIS := by
    let A : Matrix DWTypeIIIAnyon DWTypeIIIAnyon ℂ := dwTypeIIIS * Matrix.diagonal dwTypeIIIT
    let B : Matrix D8Anyon D8Anyon ℂ := SymTFTD8.sMatrix * Matrix.diagonal SymTFTD8.tTwist
    have hAB : ∀ a b, A a b = B (e a) (e b) := fun a b => by
      simp only [A, B, Matrix.mul_diagonal, hS, hT]; rfl
    have hAB2 : ∀ a b, (A * A) a b = (B * B) (e a) (e b) := fun a b => by
      rw [Matrix.mul_apply, Matrix.mul_apply]; simp_rw [hAB]
      exact Fintype.sum_equiv e _ (fun y => B (e a) y * B y (e b)) (fun _ => rfl)
    have hAB3 : ∀ a b, (A ^ 3) a b = (B ^ 3) (e a) (e b) := fun a b => by
      rw [pow_three, pow_three, Matrix.mul_apply, Matrix.mul_apply]; simp_rw [hAB, hAB2]
      exact Fintype.sum_equiv e _ (fun y => B (e a) y * (B * B) y (e b)) (fun _ => rfl)
    ext a b
    change (A ^ 3) a b = (dwTypeIIIS * dwTypeIIIS) a b
    rw [hAB3, hsq, Matrix.one_apply, SymTFTD8.modular_ST_cube, SymTFTD8.sMatrix_sq, Matrix.one_apply]
    simp only [e.injective.eq_iff]
  have hver : ∀ a b c : DWTypeIIIAnyon,
      ∑ x : DWTypeIIIAnyon, dwTypeIIIS a x * dwTypeIIIS b x * star (dwTypeIIIS c x) / dwTypeIIIS (.elec 0) x =
        (SymTFTD8.verlindeCoeff (e a) (e b) (e c) : ℂ) := fun a b c => by
    have he0 : e (.elec 0) = .c1_00 := rfl
    have hterm : ∀ x : DWTypeIIIAnyon,
        dwTypeIIIS a x * dwTypeIIIS b x * star (dwTypeIIIS c x) / dwTypeIIIS (.elec 0) x =
        SymTFTD8.sMatrix (e a) (e x) * SymTFTD8.sMatrix (e b) (e x) *
          star (SymTFTD8.sMatrix (e c) (e x)) / SymTFTD8.sMatrix .c1_00 (e x) := fun x => by
      rw [hS a x, hS b x, hS c x, hS (.elec 0) x]; exact congrArg (fun u => _ / SymTFTD8.sMatrix u _) he0
    simp_rw [hterm]
    rw [Fintype.sum_equiv e _ (fun y => SymTFTD8.sMatrix (e a) y * SymTFTD8.sMatrix (e b) y *
      star (SymTFTD8.sMatrix (e c) y) / SymTFTD8.sMatrix .c1_00 y) (fun _ => rfl)]
    exact SymTFTD8.verlinde_nonneg_int (e a) (e b) (e c)
  exact ⟨hsymm, hreal, hsq, hunit, hST, hver, ⟨by decide, by decide, by decide, by decide⟩⟩

/-! ### 4. Master Summary Theorem -/

/-- **Master Summary Theorem for Type-III Dijkgraaf–Witten Theory `𝒟^{ω_III}(ℤ₂³) ≃ 𝒟(D₈)`.** -/
theorem dijkgraaf_witten_typeIII_master :
    (DijkgraafWitten.Is3Cocycle omegaTypeIII ∧ ¬ Is3Coboundary omegaTypeIII ∧
      commBichar omegaTypeIII (1, 0, 0) (0, 1, 0) (0, 0, 1) = -1) ∧
    (∀ g : NonzeroG3, ∀ ε : Bool, ∀ h k : G3,
      (projIrrep g ε h)ᴴ * projIrrep g ε h = 1 ∧
      projIrrep g ε h * projIrrep g ε k = slant omegaTypeIII g.toG3 h k • projIrrep g ε (h + k)) ∧
    (∀ g : NonzeroG3, ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U.det ∧
      ∀ h : G3, U * projIrrep g true h = projIrrep g false h * U) ∧
    (Fintype.card DWTypeIIIAnyon = 22 ∧ ∑ a : DWTypeIIIAnyon, dwQDim a ^ 2 = (Fintype.card G3) ^ 2) ∧
    (∀ a b : DWTypeIIIAnyon, dwTypeIIIS a b = SymTFTD8.sMatrix (dwTypeIIIToD8Equiv a) (dwTypeIIIToD8Equiv b)) ∧
    (∀ a : DWTypeIIIAnyon, dwTypeIIIT a = SymTFTD8.tTwist (dwTypeIIIToD8Equiv a)) ∧
    (dwTypeIIISᴴ * dwTypeIIIS = 1 ∧ dwTypeIIIS * dwTypeIIIS = 1 ∧
      (dwTypeIIIS * Matrix.diagonal dwTypeIIIT) ^ 3 = dwTypeIIIS * dwTypeIIIS) ∧
    ((Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = 1)).card = 14 ∧
     (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = ZGauss.negOne)).card = 6 ∧
     (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = ZGauss.imUnit)).card = 1 ∧
     (Finset.univ.filter (fun a : DWTypeIIIAnyon => dwTypeIIITwistZ a = ZGauss.negImUnit)).card = 1) :=
  ⟨⟨omegaTypeIII_is3Cocycle, omegaTypeIII_not_is3Coboundary, commBichar_omegaTypeIII_witness⟩,
   fun g ε h k => ⟨projIrrep_unitary g ε h, projIrrep_mul g ε h k⟩,
   projIrrep_not_equiv,
   ⟨card_dwTypeIIIAnyon, dwTypeIII_qDim_spectrum.2.2.1⟩,
   dw_typeIII_equiv_symtft_d8.1,
   dw_typeIII_equiv_symtft_d8.2.1,
   ⟨dwTypeIII_modular_verlinde_and_census.2.2.2.1, dwTypeIII_modular_verlinde_and_census.2.2.1,
    dwTypeIII_modular_verlinde_and_census.2.2.2.2.1⟩,
   dwTypeIII_modular_verlinde_and_census.2.2.2.2.2.2⟩

end EverythingIsALie.GeneralizedSymmetries.DijkgraafWittenTypeIII
