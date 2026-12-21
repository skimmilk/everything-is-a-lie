/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.Spin10U1

/-!
# Concrete `SU(3)³ / ℤ₃` Trinification Subgroup Inside `CompactE6`

Constructs the maximal trinification subgroup `SU(3)³ / ℤ₃ ↪ CompactE6 ⊂ U(27)` via an explicit
unitary equivalence between the complexified Albert algebra `J₃(𝕆)_ℂ ≅ ℂ²⁷` and `M₃(ℂ)³`:

1. Explicit `SU(3)`-adapted unitary splitting `octP, octQ, octU, octV` of `OctC ≅ ℂ ⊕ ℂ ⊕ ℂ³ ⊕ ℂ³`
   and exact 4-component formula for `octConjC (octMulC x y)`.
2. Exact unitary equivalence `albertToTri : Vec27C ≃ M₃(ℂ) × M₃(ℂ) × M₃(ℂ)` preserving the
   Hermitian squared norm and carrying the Freudenthal cubic form `albertDetC X` identically to
   `A.det + B.det + C.det - (A * B * C).trace`.
3. Concrete group homomorphism `su3CubedToE6 : CompactSU 3 × CompactSU 3 × CompactSU 3 →* CompactE6`
   acting as `(A, B, C) ↦ (U₁ A U₂ᴴ, U₂ B U₃ᴴ, U₃ C U₁ᴴ)`, with exact order-3 diagonal kernel
   `{(c I₃, c I₃, c I₃) | c³ = 1}`, central image `su3CubedToE6 (omega3SU3, 1, omega3SU3 ^ 2) = e6CenterGen`,
   and exact trace branching `Tr(U₁) conj(Tr(U₂)) + conj(Tr(U₁)) Tr(U₃) + Tr(U₂) conj(Tr(U₃))`
   (`27 = (3, 3̄, 1) ⊕ (3̄, 1, 3) ⊕ (1, 3, 3̄)`).
-/

namespace EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6Group
noncomputable section

/-! ### 1. Unitary `SU(3)`-Adapted Splitting `OctC ≃ ℂ × ℂ × ℂ³ × ℂ³` and `ℂ²⁷ ≃ M₃(ℂ)³` -/

abbrev TriC := Mat3C × Mat3C × Mat3C
def invSqrt2C : ℂ := (Real.sqrt 2 : ℂ) / 2

lemma invSqrt2C_sq : invSqrt2C ^ 2 = (1 : ℂ) / 2 := by
  unfold invSqrt2C
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (1 / 4 : ℂ) * h2

lemma invSqrt2C_star : star invSqrt2C = invSqrt2C := by simp [invSqrt2C]

def octP (x : OctC) : ℂ := invSqrt2C * (x 0 + Complex.I * x 1)
def octQ (x : OctC) : ℂ := invSqrt2C * (x 0 - Complex.I * x 1)
def octU (x : OctC) : Vec3C :=
  ![invSqrt2C * (x 2 + Complex.I * x 3), invSqrt2C * (x 4 + Complex.I * x 5), invSqrt2C * (x 6 + Complex.I * x 7)]
def octV (x : OctC) : Vec3C :=
  ![invSqrt2C * (x 2 - Complex.I * x 3), invSqrt2C * (x 4 - Complex.I * x 5), invSqrt2C * (x 6 - Complex.I * x 7)]

def octOfSplit (p q : ℂ) (u v : Vec3C) : OctC :=
  ![invSqrt2C * (p + q), -Complex.I * invSqrt2C * (p - q),
    invSqrt2C * (u 0 + v 0), -Complex.I * invSqrt2C * (u 0 - v 0),
    invSqrt2C * (u 1 + v 1), -Complex.I * invSqrt2C * (u 1 - v 1),
    invSqrt2C * (u 2 + v 2), -Complex.I * invSqrt2C * (u 2 - v 2)]

lemma octOfSplit_inv (x : OctC) : octOfSplit (octP x) (octQ x) (octU x) (octV x) = x := by
  funext i; fin_cases i <;>
    (simp [octOfSplit, octP, octQ, octU, octV]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring)

lemma octSplit_ofSplit (p q : ℂ) (u v : Vec3C) :
    octP (octOfSplit p q u v) = p ∧ octQ (octOfSplit p q u v) = q ∧
    octU (octOfSplit p q u v) = u ∧ octV (octOfSplit p q u v) = v := by
  refine ⟨by simp [octP, octOfSplit]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring,
    by simp [octQ, octOfSplit]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring,
    funext fun k => by fin_cases k <;> (simp [octU, octOfSplit]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring),
    funext fun k => by fin_cases k <;> (simp [octV, octOfSplit]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring)⟩

lemma dot_octC_split (x y : OctC) :
    dotProduct x y = octP x * octQ y + octQ x * octP y + dotProduct (octU x) (octV y) + dotProduct (octV x) (octU y) := by
  simp only [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, octP, octQ, octU, octV,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring

lemma herm_octC_split (x : OctC) :
    ∑ i : Fin 8, star (x i) * x i =
      star (octP x) * octP x + star (octQ x) * octQ x +
      ∑ k : Fin 3, (star (octU x k) * octU x k + star (octV x k) * octV x k) := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_three, octP, octQ, octU, octV,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [star_mul', star_add, star_sub, invSqrt2C_star, Complex.star_def, Complex.conj_I]
  ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring

private lemma octCrossC_eval (k : Fin 7) (u v : Vec7C) :
    octCrossC u v k = match k.1 with
      | 0 => (u 1 * v 2 - u 2 * v 1) + (u 3 * v 4 - u 4 * v 3) + (u 5 * v 6 - u 6 * v 5)
      | 1 => (u 2 * v 0 - u 0 * v 2) + (u 3 * v 5 - u 5 * v 3) + (u 6 * v 4 - u 4 * v 6)
      | 2 => (u 0 * v 1 - u 1 * v 0) + (u 6 * v 3 - u 3 * v 6) + (u 5 * v 4 - u 4 * v 5)
      | 3 => (u 4 * v 0 - u 0 * v 4) + (u 5 * v 1 - u 1 * v 5) + (u 2 * v 6 - u 6 * v 2)
      | 4 => (u 0 * v 3 - u 3 * v 0) + (u 1 * v 6 - u 6 * v 1) + (u 2 * v 5 - u 5 * v 2)
      | 5 => (u 6 * v 0 - u 0 * v 6) + (u 1 * v 3 - u 3 * v 1) + (u 4 * v 2 - u 2 * v 4)
      | _ => (u 0 * v 5 - u 5 * v 0) + (u 4 * v 1 - u 1 * v 4) + (u 3 * v 2 - u 2 * v 3) := by
  have he (i j : Fin 7) : (octEps i j k : ℂ) = (octEpsZ i j k : ℂ) := by simp [octEps]
  have htable : ∀ a b : Fin 7, octEpsZ a b k = match k.1 with
      | 0 => (if a = 1 ∧ b = 2 then 1 else 0) - (if a = 2 ∧ b = 1 then 1 else 0) + (if a = 3 ∧ b = 4 then 1 else 0) - (if a = 4 ∧ b = 3 then 1 else 0) + (if a = 5 ∧ b = 6 then 1 else 0) - (if a = 6 ∧ b = 5 then 1 else 0)
      | 1 => (if a = 2 ∧ b = 0 then 1 else 0) - (if a = 0 ∧ b = 2 then 1 else 0) + (if a = 3 ∧ b = 5 then 1 else 0) - (if a = 5 ∧ b = 3 then 1 else 0) + (if a = 6 ∧ b = 4 then 1 else 0) - (if a = 4 ∧ b = 6 then 1 else 0)
      | 2 => (if a = 0 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 0 then 1 else 0) + (if a = 6 ∧ b = 3 then 1 else 0) - (if a = 3 ∧ b = 6 then 1 else 0) + (if a = 5 ∧ b = 4 then 1 else 0) - (if a = 4 ∧ b = 5 then 1 else 0)
      | 3 => (if a = 4 ∧ b = 0 then 1 else 0) - (if a = 0 ∧ b = 4 then 1 else 0) + (if a = 5 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 5 then 1 else 0) + (if a = 2 ∧ b = 6 then 1 else 0) - (if a = 6 ∧ b = 2 then 1 else 0)
      | 4 => (if a = 0 ∧ b = 3 then 1 else 0) - (if a = 3 ∧ b = 0 then 1 else 0) + (if a = 1 ∧ b = 6 then 1 else 0) - (if a = 6 ∧ b = 1 then 1 else 0) + (if a = 2 ∧ b = 5 then 1 else 0) - (if a = 5 ∧ b = 2 then 1 else 0)
      | 5 => (if a = 6 ∧ b = 0 then 1 else 0) - (if a = 0 ∧ b = 6 then 1 else 0) + (if a = 1 ∧ b = 3 then 1 else 0) - (if a = 3 ∧ b = 1 then 1 else 0) + (if a = 4 ∧ b = 2 then 1 else 0) - (if a = 2 ∧ b = 4 then 1 else 0)
      | _ => (if a = 0 ∧ b = 5 then 1 else 0) - (if a = 5 ∧ b = 0 then 1 else 0) + (if a = 4 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 4 then 1 else 0) + (if a = 3 ∧ b = 2 then 1 else 0) - (if a = 2 ∧ b = 3 then 1 else 0) := by
    fin_cases k <;> decide
  have hpair (p q : Fin 7) : ∑ i : Fin 7, ∑ j : Fin 7, (if i = p ∧ j = q then (1 : ℂ) else 0) * u i * v j = u p * v q := by
    rw [Finset.sum_eq_single p (fun _ _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single q (fun _ _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  unfold octCrossC; simp_rw [he, htable]
  fin_cases k <;> (simp only [Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpair]; ring)

/-- Exact 4-component split of `octConjC (octMulC x y)` in `(p, q, u, v)` coordinates. -/
private lemma octConjC_mul_split (x y : OctC) :
    invSqrt2C * octP (octConjC (octMulC x y)) = octQ x * octQ y - dotProduct (octV x) (octU y) ∧
    invSqrt2C * octQ (octConjC (octMulC x y)) = octP x * octP y - dotProduct (octU x) (octV y) ∧
    (∀ k : Fin 3, invSqrt2C * octU (octConjC (octMulC x y)) k = -(octP x * octU y k) - octQ y * octU x k - crossC (octV x) (octV y) k) ∧
    (∀ k : Fin 3, invSqrt2C * octV (octConjC (octMulC x y)) k = -(octQ x * octV y k) - octP y * octV x k - crossC (octU x) (octU y) k) := by
  have h0 : octConjC (octMulC x y) 0 = x 0 * y 0 - (x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7) := by
    simp [octConjC, octMulC, octReC, octImC, dotProduct, Fin.sum_univ_seven]
  have h1 : octConjC (octMulC x y) 1 = -(x 0 * y 1 + y 0 * x 1 + ((x 2 * y 3 - x 3 * y 2) + (x 4 * y 5 - x 5 * y 4) + (x 6 * y 7 - x 7 * y 6))) := by
    change -(x 0 * y 1 + y 0 * x 1 + octCrossC (octImC x) (octImC y) 0) = _; rw [octCrossC_eval 0]; rfl
  have h2 : octConjC (octMulC x y) 2 = -(x 0 * y 2 + y 0 * x 2 + ((x 3 * y 1 - x 1 * y 3) + (x 4 * y 6 - x 6 * y 4) + (x 7 * y 5 - x 5 * y 7))) := by
    change -(x 0 * y 2 + y 0 * x 2 + octCrossC (octImC x) (octImC y) 1) = _; rw [octCrossC_eval 1]; rfl
  have h3 : octConjC (octMulC x y) 3 = -(x 0 * y 3 + y 0 * x 3 + ((x 1 * y 2 - x 2 * y 1) + (x 7 * y 4 - x 4 * y 7) + (x 6 * y 5 - x 5 * y 6))) := by
    change -(x 0 * y 3 + y 0 * x 3 + octCrossC (octImC x) (octImC y) 2) = _; rw [octCrossC_eval 2]; rfl
  have h4 : octConjC (octMulC x y) 4 = -(x 0 * y 4 + y 0 * x 4 + ((x 5 * y 1 - x 1 * y 5) + (x 6 * y 2 - x 2 * y 6) + (x 3 * y 7 - x 7 * y 3))) := by
    change -(x 0 * y 4 + y 0 * x 4 + octCrossC (octImC x) (octImC y) 3) = _; rw [octCrossC_eval 3]; rfl
  have h5 : octConjC (octMulC x y) 5 = -(x 0 * y 5 + y 0 * x 5 + ((x 1 * y 4 - x 4 * y 1) + (x 2 * y 7 - x 7 * y 2) + (x 3 * y 6 - x 6 * y 3))) := by
    change -(x 0 * y 5 + y 0 * x 5 + octCrossC (octImC x) (octImC y) 4) = _; rw [octCrossC_eval 4]; rfl
  have h6 : octConjC (octMulC x y) 6 = -(x 0 * y 6 + y 0 * x 6 + ((x 7 * y 1 - x 1 * y 7) + (x 2 * y 4 - x 4 * y 2) + (x 5 * y 3 - x 3 * y 5))) := by
    change -(x 0 * y 6 + y 0 * x 6 + octCrossC (octImC x) (octImC y) 5) = _; rw [octCrossC_eval 5]; rfl
  have h7 : octConjC (octMulC x y) 7 = -(x 0 * y 7 + y 0 * x 7 + ((x 1 * y 6 - x 6 * y 1) + (x 5 * y 2 - x 2 * y 5) + (x 4 * y 3 - x 3 * y 4))) := by
    change -(x 0 * y 7 + y 0 * x 7 + octCrossC (octImC x) (octImC y) 6) = _; rw [octCrossC_eval 6]; rfl
  refine ⟨?_, ?_, fun k => ?_, fun k => ?_⟩
  · simp [octP, octQ, octV, octU, dotProduct, Fin.sum_univ_three, h0, h1]
    ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring
  · simp [octP, octQ, octV, octU, dotProduct, Fin.sum_univ_three, h0, h1]
    ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring
  · fin_cases k
    · simp [octP, octQ, octU, octV, crossC, h2, h3]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring
    · simp [octP, octQ, octU, octV, crossC, h4, h5]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring
    · simp [octP, octQ, octU, octV, crossC, h6, h7]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring
  · fin_cases k
    · simp [octP, octQ, octU, octV, crossC, h2, h3]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring
    · simp [octP, octQ, octU, octV, crossC, h4, h5]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring
    · simp [octP, octQ, octU, octV, crossC, h6, h7]; ring_nf; simp only [invSqrt2C_sq, Complex.I_sq]; ring

/-- Explicit unitary equivalence `albertToTri : Vec27C ≃ M₃(ℂ) × M₃(ℂ) × M₃(ℂ)` and inverse `triToAlbert`. -/
def albertToTri (X : Vec27C) : TriC :=
  let a := (toAlbertC X).1; let x₁ := (toAlbertC X).2.1; let x₂ := (toAlbertC X).2.2.1; let x₃ := (toAlbertC X).2.2.2
  (Matrix.of ![![a 0, octQ x₃, octP x₂], ![octP x₃, a 1, octQ x₁], ![octQ x₂, octP x₁, a 2]],
   Matrix.of ![![-octU x₁ 0, -octU x₁ 1, -octU x₁ 2], ![-octU x₂ 0, -octU x₂ 1, -octU x₂ 2], ![-octU x₃ 0, -octU x₃ 1, -octU x₃ 2]],
   Matrix.of ![![-octV x₁ 0, -octV x₂ 0, -octV x₃ 0], ![-octV x₁ 1, -octV x₂ 1, -octV x₃ 1], ![-octV x₁ 2, -octV x₂ 2, -octV x₃ 2]])

def triToAlbert (M : TriC) : Vec27C :=
  let A := M.1; let B := M.2.1; let C := M.2.2
  ofAlbertC (![A 0 0, A 1 1, A 2 2],
    octOfSplit (A 2 1) (A 1 2) (fun j => -B 0 j) (fun j => -C j 0),
    octOfSplit (A 0 2) (A 2 0) (fun j => -B 1 j) (fun j => -C j 1),
    octOfSplit (A 1 0) (A 0 1) (fun j => -B 2 j) (fun j => -C j 2))

lemma triToAlbert_albertToTri (X : Vec27C) : triToAlbert (albertToTri X) = X := albertC_ext <| by
  have h1 : (fun j : Fin 3 => -((albertToTri X).2.1 0 j)) = octU (toAlbertC X).2.1 := funext fun j => by fin_cases j <;> simp [albertToTri]
  have h2 : (fun j : Fin 3 => -((albertToTri X).2.1 1 j)) = octU (toAlbertC X).2.2.1 := funext fun j => by fin_cases j <;> simp [albertToTri]
  have h3 : (fun j : Fin 3 => -((albertToTri X).2.1 2 j)) = octU (toAlbertC X).2.2.2 := funext fun j => by fin_cases j <;> simp [albertToTri]
  have g1 : (fun j : Fin 3 => -((albertToTri X).2.2 j 0)) = octV (toAlbertC X).2.1 := funext fun j => by fin_cases j <;> simp [albertToTri]
  have g2 : (fun j : Fin 3 => -((albertToTri X).2.2 j 1)) = octV (toAlbertC X).2.2.1 := funext fun j => by fin_cases j <;> simp [albertToTri]
  have g3 : (fun j : Fin 3 => -((albertToTri X).2.2 j 2)) = octV (toAlbertC X).2.2.2 := funext fun j => by fin_cases j <;> simp [albertToTri]
  simp only [triToAlbert, toAlbertC_ofAlbertC, h1, h2, h3, g1, g2, g3]
  refine Prod.ext (funext fun k => by fin_cases k <;> rfl)
    (Prod.ext (octOfSplit_inv _) (Prod.ext (octOfSplit_inv _) (octOfSplit_inv _)))

lemma albertToTri_triToAlbert (M : TriC) : albertToTri (triToAlbert M) = M := by
  rcases M with ⟨A, B, C⟩
  simp only [albertToTri, triToAlbert, toAlbertC_ofAlbertC]
  have h1 := octSplit_ofSplit (A 2 1) (A 1 2) (fun j => -B 0 j) (fun j => -C j 0)
  have h2 := octSplit_ofSplit (A 0 2) (A 2 0) (fun j => -B 1 j) (fun j => -C j 1)
  have h3 := octSplit_ofSplit (A 1 0) (A 0 1) (fun j => -B 2 j) (fun j => -C j 2)
  refine Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [h1.1, h1.2.1, h2.1, h2.2.1, h3.1, h3.2.1])
    (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [h1.2.2.1, h2.2.2.1, h3.2.2.1])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [h1.2.2.2, h2.2.2.2, h3.2.2.2]))

lemma albertToTri_add (X Y : Vec27C) : albertToTri (X + Y) = albertToTri X + albertToTri Y := by
  have hp (u v : OctC) : octP (u + v) = octP u + octP v := by simp [octP]; ring
  have hq (u v : OctC) : octQ (u + v) = octQ u + octQ v := by simp [octQ]; ring
  have hu (u v : OctC) (k : Fin 3) : octU (u + v) k = octU u k + octU v k := by fin_cases k <;> (simp [octU]; ring)
  have hv (u v : OctC) (k : Fin 3) : octV (u + v) k = octV u k + octV v k := by fin_cases k <;> (simp [octV]; ring)
  refine Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, toAlbertC_add, hp, hq])
    (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [albertToTri, toAlbertC_add, hu]; ring))
      (by ext i j; fin_cases i <;> fin_cases j <;> (simp [albertToTri, toAlbertC_add, hv]; ring)))

lemma albertToTri_smul (c : ℂ) (X : Vec27C) : albertToTri (c • X) = c • albertToTri X := by
  have hp (u : OctC) : octP (c • u) = c * octP u := by simp [octP]; ring
  have hq (u : OctC) : octQ (c • u) = c * octQ u := by simp [octQ]; ring
  have hu (u : OctC) (k : Fin 3) : octU (c • u) k = c * octU u k := by fin_cases k <;> (simp [octU]; ring)
  have hv (u : OctC) (k : Fin 3) : octV (c • u) k = c * octV u k := by fin_cases k <;> (simp [octV]; ring)
  refine Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, toAlbertC_smul, hp, hq])
    (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, toAlbertC_smul, hu])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, toAlbertC_smul, hv]))

lemma triToAlbert_add (M N : TriC) : triToAlbert (M + N) = triToAlbert M + triToAlbert N := by
  conv_lhs => rw [← albertToTri_triToAlbert M, ← albertToTri_triToAlbert N]
  rw [← albertToTri_add, triToAlbert_albertToTri]

lemma triToAlbert_smul (c : ℂ) (M : TriC) : triToAlbert (c • M) = c • triToAlbert M := by
  conv_lhs => rw [← albertToTri_triToAlbert M]
  rw [← albertToTri_smul, triToAlbert_albertToTri]

/-- **Exact Unitarity of `albertToTri`:** preserves the `ℂ²⁷` Hermitian squared norm identically. -/
theorem albertToTri_herm_sq (X : Vec27C) :
    let (A, B, C) := albertToTri X
    ∑ idx : Fin 27, star (X idx) * X idx = (Aᴴ * A).trace + (Bᴴ * B).trace + (Cᴴ * C).trace := by
  dsimp only
  have hL : ∑ idx : Fin 27, star (X idx) * X idx =
      (∑ k : Fin 3, star ((toAlbertC X).1 k) * (toAlbertC X).1 k) +
      (∑ i : Fin 8, star ((toAlbertC X).2.1 i) * (toAlbertC X).2.1 i) +
      (∑ i : Fin 8, star ((toAlbertC X).2.2.1 i) * (toAlbertC X).2.2.1 i) +
      (∑ i : Fin 8, star ((toAlbertC X).2.2.2 i) * (toAlbertC X).2.2.2 i) := by
    rw [← Equiv.sum_comp albertEquiv]; simp only [Fintype.sum_sum_type, toAlbertC]; ring
  have htr (M : Mat3C) : (Mᴴ * M).trace = ∑ i : Fin 3, ∑ j : Fin 3, star (M i j) * M i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [hL, herm_octC_split, herm_octC_split, herm_octC_split, htr, htr, htr]
  simp [albertToTri, Fin.sum_univ_three]; ring

/-- **Exact Freudenthal–Trinification Cubic Identity:** `albertDetC X = det A + det B + det C - Tr(A B C)`. -/
theorem albertDetC_eq_triCubic (X : Vec27C) :
    let (A, B, C) := albertToTri X
    albertDetC X = A.det + B.det + C.det - (A * B * C).trace := by
  dsimp only; rw [albertDetC_eq_blocks]
  set x₁ := (toAlbertC X).2.1; set x₂ := (toAlbertC X).2.2.1; set x₃ := (toAlbertC X).2.2.2
  have hspl := octConjC_mul_split x₂ x₃
  have hcube : ((Real.sqrt 2 : ℂ) / 2) * dotProduct x₁ (octConjC (octMulC x₂ x₃)) =
      octP x₁ * (octP x₂ * octP x₃ - dotProduct (octU x₂) (octV x₃)) +
      octQ x₁ * (octQ x₂ * octQ x₃ - dotProduct (octV x₂) (octU x₃)) +
      (∑ k : Fin 3, octU x₁ k * (-(octQ x₂ * octV x₃ k) - octP x₃ * octV x₂ k - crossC (octU x₂) (octU x₃) k)) +
      (∑ k : Fin 3, octV x₁ k * (-(octP x₂ * octU x₃ k) - octQ x₃ * octU x₂ k - crossC (octV x₂) (octV x₃) k)) := by
    rw [dot_octC_split, show ((Real.sqrt 2 : ℂ) / 2) = invSqrt2C from rfl, mul_add, mul_add, mul_add]
    have h1 : invSqrt2C * (octP x₁ * octQ (octConjC (octMulC x₂ x₃))) = octP x₁ * (invSqrt2C * octQ (octConjC (octMulC x₂ x₃))) := by ring
    have h2 : invSqrt2C * (octQ x₁ * octP (octConjC (octMulC x₂ x₃))) = octQ x₁ * (invSqrt2C * octP (octConjC (octMulC x₂ x₃))) := by ring
    have h3 : invSqrt2C * dotProduct (octU x₁) (octV (octConjC (octMulC x₂ x₃))) =
        ∑ k : Fin 3, octU x₁ k * (invSqrt2C * octV (octConjC (octMulC x₂ x₃)) k) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h4 : invSqrt2C * dotProduct (octV x₁) (octU (octConjC (octMulC x₂ x₃))) =
        ∑ k : Fin 3, octV x₁ k * (invSqrt2C * octU (octConjC (octMulC x₂ x₃)) k) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, h3, h4, hspl.1, hspl.2.1]
    simp_rw [hspl.2.2.1, hspl.2.2.2]
  rw [hcube, dot_octC_split x₁ x₁, dot_octC_split x₂ x₂, dot_octC_split x₃ x₃]
  simp [albertToTri, Matrix.det_fin_three, Matrix.trace, Matrix.diag_apply,
    dotProduct, crossC, Fin.sum_univ_three]; ring

/-! ### 2. Concrete `SU(3)³ →* CompactE6`, Exact `ℤ₃` Kernel, Center Image, and Trace Branching -/

/-- Helper constructing a `CompactE6` unitary matrix from any linear, norm-preserving map on `TriC`. -/
def triEndMat (f : TriC → TriC) : Mat27C :=
  Matrix.of fun i j => triToAlbert (f (albertToTri (Pi.single j 1))) i

lemma triEndMat_mulVec (f : TriC → TriC) (hadd : ∀ M N, f (M + N) = f M + f N) (hsmul : ∀ (c : ℂ) M, f (c • M) = c • f M)
    (X : Vec27C) : triEndMat f *ᵥ X = triToAlbert (f (albertToTri X)) := by
  have hX : X = ∑ j : Fin 27, X j • Pi.single j (1 : ℂ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  have h0a : albertToTri 0 = 0 := by simpa using albertToTri_smul 0 0
  have h0t : triToAlbert 0 = 0 := by simpa using triToAlbert_smul 0 0
  have h0f : f 0 = 0 := by simpa using hsmul 0 0
  have hsum : ∀ (s : Finset (Fin 27)) (g : Fin 27 → Vec27C),
      triToAlbert (f (albertToTri (∑ j ∈ s, g j))) = ∑ j ∈ s, triToAlbert (f (albertToTri (g j))) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp [h0a, h0f, h0t]
    | insert a t ha ih => intro g; rw [Finset.sum_insert ha, albertToTri_add, hadd, triToAlbert_add, ih, Finset.sum_insert ha]
  conv_rhs => rw [hX, hsum]
  have hsc (j : Fin 27) : triToAlbert (f (albertToTri (X j • Pi.single j (1 : ℂ)))) = X j • triToAlbert (f (albertToTri (Pi.single j 1))) := by
    rw [albertToTri_smul, hsmul, triToAlbert_smul]
  simp_rw [hsc]; funext i; simp [triEndMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma triEndMat_mem_unitary (f : TriC → TriC) (hadd : ∀ M N, f (M + N) = f M + f N) (hsmul : ∀ (c : ℂ) M, f (c • M) = c • f M)
    (hnorm : ∀ M : TriC, ((f M).1ᴴ * (f M).1).trace + ((f M).2.1ᴴ * (f M).2.1).trace + ((f M).2.2ᴴ * (f M).2.2).trace =
      (M.1ᴴ * M.1).trace + (M.2.1ᴴ * M.2.1).trace + (M.2.2ᴴ * M.2.2).trace) :
    triEndMat f ∈ Matrix.unitaryGroup (Fin 27) ℂ := by
  have hsq (X : Vec27C) : dotProduct (vecConj (triEndMat f *ᵥ X)) (triEndMat f *ᵥ X) = dotProduct (vecConj X) X := by
    have h1 := albertToTri_herm_sq (triEndMat f *ᵥ X); have h2 := albertToTri_herm_sq X
    dsimp only at h1 h2
    rw [triEndMat_mulVec f hadd hsmul, albertToTri_triToAlbert, hnorm] at h1
    change ∑ idx : Fin 27, star ((triEndMat f *ᵥ X) idx) * (triEndMat f *ᵥ X) idx = ∑ idx : Fin 27, star (X idx) * X idx
    rw [triEndMat_mulVec f hadd hsmul, h1, ← h2]
  have hpol (X Y : Vec27C) : dotProduct (vecConj (triEndMat f *ᵥ X)) (triEndMat f *ᵥ Y) = dotProduct (vecConj X) Y := by
    have h1 := hsq (X + Y); have h2 := hsq (X + Complex.I • Y); have h3 := hsq X; have h4 := hsq Y
    have hvc_add (A B : Vec27C) : vecConj (A + B) = vecConj A + vecConj B := funext fun i => by simp [vecConj]
    have hvc_smul (c : ℂ) (A : Vec27C) : vecConj (c • A) = star c • vecConj A := funext fun i => by simp [vecConj]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hvc_add, hvc_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_I] at h1 h2
    have ha : dotProduct (vecConj (triEndMat f *ᵥ X)) (triEndMat f *ᵥ Y) +
        dotProduct (vecConj (triEndMat f *ᵥ Y)) (triEndMat f *ᵥ X) =
        dotProduct (vecConj X) Y + dotProduct (vecConj Y) X := by linear_combination h1 - h3 - h4
    have hb : Complex.I * (dotProduct (vecConj (triEndMat f *ᵥ X)) (triEndMat f *ᵥ Y) -
        dotProduct (vecConj (triEndMat f *ᵥ Y)) (triEndMat f *ᵥ X)) =
        Complex.I * (dotProduct (vecConj X) Y - dotProduct (vecConj Y) X) := by
      linear_combination h2 - h3 - h4 +
        (dotProduct (vecConj (triEndMat f *ᵥ Y)) (triEndMat f *ᵥ Y) - dotProduct (vecConj Y) Y) * Complex.I_sq
    have hb' := mul_left_cancel₀ Complex.I_ne_zero hb
    linear_combination (1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hb'
  rw [Matrix.mem_unitaryGroup_iff']; ext i j
  have hp := hpol (Pi.single i 1) (Pi.single j 1)
  have hL : dotProduct (vecConj (triEndMat f *ᵥ Pi.single i 1)) (triEndMat f *ᵥ Pi.single j 1) =
      ((triEndMat f)ᴴ * triEndMat f) i j := by
    simp only [dotProduct, vecConj, Matrix.mulVec_single_one, Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
  have hR : dotProduct (vecConj (Pi.single i (1 : ℂ))) (Pi.single j 1) = (1 : Mat27C) i j := by
    simp [dotProduct, vecConj, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hL, hR] at hp; exact hp

private lemma su3_h_mul (U : CompactSU 3) : U.1ᴴ * U.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2.1
private lemma su3_mul_h (U : CompactSU 3) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2.1

def su3CubedTri (U₁ U₂ U₃ : CompactSU 3) (M : TriC) : TriC :=
  (U₁.1 * M.1 * U₂.1ᴴ, U₂.1 * M.2.1 * U₃.1ᴴ, U₃.1 * M.2.2 * U₁.1ᴴ)

lemma su3CubedTri_add (U₁ U₂ U₃ : CompactSU 3) (M N : TriC) :
    su3CubedTri U₁ U₂ U₃ (M + N) = su3CubedTri U₁ U₂ U₃ M + su3CubedTri U₁ U₂ U₃ N :=
  Prod.ext (by simp [su3CubedTri, mul_add, add_mul])
    (Prod.ext (by simp [su3CubedTri, mul_add, add_mul]) (by simp [su3CubedTri, mul_add, add_mul]))

lemma su3CubedTri_smul (U₁ U₂ U₃ : CompactSU 3) (c : ℂ) (M : TriC) :
    su3CubedTri U₁ U₂ U₃ (c • M) = c • su3CubedTri U₁ U₂ U₃ M :=
  Prod.ext (by simp [su3CubedTri]) (Prod.ext (by simp [su3CubedTri]) (by simp [su3CubedTri]))

/-- **Concrete `SU(3)³ →* CompactE6` Trinification Homomorphism.** -/
def su3CubedToE6 : CompactSU 3 × CompactSU 3 × CompactSU 3 →* CompactE6 where
  toFun p :=
    let U₁ := p.1; let U₂ := p.2.1; let U₃ := p.2.2
    ⟨⟨triEndMat (su3CubedTri U₁ U₂ U₃),
      triEndMat_mem_unitary (su3CubedTri U₁ U₂ U₃) (su3CubedTri_add U₁ U₂ U₃) (su3CubedTri_smul U₁ U₂ U₃) fun M => by
        have hconj (P Q : CompactSU 3) (A : Mat3C) : ((P.1 * A * Q.1ᴴ)ᴴ * (P.1 * A * Q.1ᴴ)).trace = (Aᴴ * A).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc (Q.1 * (Aᴴ * P.1ᴴ) * (P.1 * A * Q.1ᴴ)).trace
              = (Q.1 * Aᴴ * (P.1ᴴ * P.1) * A * Q.1ᴴ).trace := by simp only [Matrix.mul_assoc]
            _ = (Q.1 * (Aᴴ * A) * Q.1ᴴ).trace := by rw [su3_h_mul P, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Q.1ᴴ * Q.1 * (Aᴴ * A)).trace := Matrix.trace_mul_cycle _ _ _
            _ = (Aᴴ * A).trace := by rw [su3_h_mul Q, Matrix.one_mul]
        simp only [su3CubedTri, hconj]⟩,
     fun X => by
       have h1 := albertDetC_eq_triCubic (triEndMat (su3CubedTri U₁ U₂ U₃) *ᵥ X)
       have h2 := albertDetC_eq_triCubic X
       dsimp only at h1 h2
       rw [h1, h2, triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
       have hd (U : CompactSU 3) : U.1.det = 1 := U.2.2
       have hdh (U : CompactSU 3) : U.1ᴴ.det = 1 := by rw [Matrix.det_conjTranspose, hd, star_one]
       have htr : ((U₁.1 * (albertToTri X).1 * U₂.1ᴴ) * (U₂.1 * (albertToTri X).2.1 * U₃.1ᴴ) *
           (U₃.1 * (albertToTri X).2.2 * U₁.1ᴴ)).trace = ((albertToTri X).1 * (albertToTri X).2.1 * (albertToTri X).2.2).trace := by
         calc _ = (U₁.1 * (albertToTri X).1 * (U₂.1ᴴ * U₂.1) * (albertToTri X).2.1 * (U₃.1ᴴ * U₃.1) * (albertToTri X).2.2 * U₁.1ᴴ).trace := by simp only [Matrix.mul_assoc]
           _ = (U₁.1 * ((albertToTri X).1 * (albertToTri X).2.1 * (albertToTri X).2.2) * U₁.1ᴴ).trace := by rw [su3_h_mul U₂, su3_h_mul U₃]; simp only [Matrix.mul_one, Matrix.mul_assoc]
           _ = (U₁.1ᴴ * U₁.1 * ((albertToTri X).1 * (albertToTri X).2.1 * (albertToTri X).2.2)).trace := Matrix.trace_mul_cycle _ _ _
           _ = _ := by rw [su3_h_mul U₁, Matrix.one_mul]
       simp only [su3CubedTri, Matrix.det_mul, hd, hdh, one_mul, mul_one, htr]⟩
  map_one' := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change triEndMat (su3CubedTri 1 1 1) *ᵥ Pi.single j 1 = (1 : Mat27C) *ᵥ Pi.single j 1
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), Matrix.one_mulVec]
    have h1 : su3CubedTri 1 1 1 (albertToTri (Pi.single j 1)) = albertToTri (Pi.single j 1) := by
      simp [su3CubedTri]
    rw [h1, triToAlbert_albertToTri]
  map_mul' p q := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change triEndMat (su3CubedTri (p.1 * q.1) (p.2.1 * q.2.1) (p.2.2 * q.2.2)) *ᵥ Pi.single j 1 =
      (triEndMat (su3CubedTri p.1 p.2.1 p.2.2) * triEndMat (su3CubedTri q.1 q.2.1 q.2.2)) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _),
      triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _),
      triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
    congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (simp only [su3CubedTri, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc])

/-- Exact kernel characterization `ker(su3CubedToE6) = {(c I₃, c I₃, c I₃) | c³ = 1}` (`≅ ℤ₃`, order `3`). -/
theorem su3CubedToE6_ker_iff (U₁ U₂ U₃ : CompactSU 3) :
    (U₁, U₂, U₃) ∈ su3CubedToE6.ker ↔ ∃ c : ℂ, c ^ 3 = 1 ∧ U₁.1 = c • 1 ∧ U₂.1 = c • 1 ∧ U₃.1 = c • 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hact (M : TriC) : su3CubedTri U₁ U₂ U₃ M = M := by
      have hm := congrArg (fun f : CompactE6 => albertToTri (f.1.1 *ᵥ triToAlbert M)) h
      change albertToTri (triEndMat (su3CubedTri U₁ U₂ U₃) *ᵥ triToAlbert M) = albertToTri ((1 : Mat27C) *ᵥ triToAlbert M) at hm
      rwa [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert,
        albertToTri_triToAlbert, Matrix.one_mulVec, albertToTri_triToAlbert] at hm
    have h12 : U₁.1 = U₂.1 := by
      have h1 := congrArg Prod.fst (hact (1, 0, 0)); simp only [su3CubedTri, Matrix.mul_one] at h1
      calc U₁.1 = (U₁.1 * U₂.1ᴴ) * U₂.1 := by rw [Matrix.mul_assoc, su3_h_mul U₂, Matrix.mul_one]
        _ = U₂.1 := by rw [h1, Matrix.one_mul]
    have h23 : U₂.1 = U₃.1 := by
      have h2 := congrArg (fun p : TriC => p.2.1) (hact (0, 1, 0)); simp only [su3CubedTri, Matrix.mul_one] at h2
      calc U₂.1 = (U₂.1 * U₃.1ᴴ) * U₃.1 := by rw [Matrix.mul_assoc, su3_h_mul U₃, Matrix.mul_one]
        _ = U₃.1 := by rw [h2, Matrix.one_mul]
    have hcomm (A : Mat3C) : U₁.1 * A = A * U₁.1 := by
      have hA := congrArg Prod.fst (hact (A, 0, 0)); simp only [su3CubedTri, ← h12] at hA
      calc U₁.1 * A = (U₁.1 * A * U₁.1ᴴ) * U₁.1 := by rw [Matrix.mul_assoc, su3_h_mul U₁, Matrix.mul_one]
        _ = A * U₁.1 := by rw [hA]
    set c : ℂ := U₁.1 0 0
    have hU1 : U₁.1 = c • 1 := by
      ext i j
      by_cases he : i = j
      · subst he
        have h0i := congrFun (congrFun (hcomm (Matrix.single 0 i 1)) 0) i
        simp only [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three] at h0i
        fin_cases i <;> simp_all [c]
      · have hij := congrFun (congrFun (hcomm (Matrix.single j j 1)) i) j
        simp only [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three] at hij
        fin_cases i <;> fin_cases j <;> simp_all
    have hc3 : c ^ 3 = 1 := by
      have hd : U₁.1.det = 1 := U₁.2.2
      rw [hU1, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hd; exact hd
    exact ⟨c, hc3, hU1, h12.symm.trans hU1, (h12.trans h23).symm.trans hU1⟩
  · rintro ⟨c, hc3, h1, h2, h3⟩
    have hcs : star c * c = 1 := by
      have hu := congrFun (congrFun (su3_mul_h U₁) 0) 0; rw [h1] at hu; simpa using hu
    refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
    change triEndMat (su3CubedTri U₁ U₂ U₃) *ᵥ Pi.single j 1 = (1 : Mat27C) *ᵥ Pi.single j 1
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), Matrix.one_mulVec]
    have hsc (M : Mat3C) : (c • (1 : Mat3C)) * M * (c • (1 : Mat3C))ᴴ = M := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, hcs, one_smul]
    have hact : su3CubedTri U₁ U₂ U₃ (albertToTri (Pi.single j 1)) = albertToTri (Pi.single j 1) := by
      simp only [su3CubedTri, h1, h2, h3, hsc]
    rw [hact, triToAlbert_albertToTri]

/-- Concrete central generator `ω • I₃ ∈ SU(3)`. -/
def omega3SU3 : CompactSU 3 :=
  ⟨omega3 • 1,
    ⟨by change omega3 • (1 : Mat3C) ∈ Matrix.unitaryGroup (Fin 3) ℂ
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
          omega3_mul_star, one_smul],
     by change (omega3 • (1 : Mat3C)).det = 1
        rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, omega3_pow_three]⟩⟩

private lemma omega3SU3_pow_val (n : ℕ) : (omega3SU3 ^ n).1 = (omega3 ^ n) • (1 : Mat3C) := by
  induction n with
  | zero => simp
  | succ k ih =>
    change (omega3SU3 ^ k).1 * omega3SU3.1 = _
    rw [ih]; change ((omega3 ^ k) • (1 : Mat3C)) * (omega3 • (1 : Mat3C)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, pow_succ]

theorem su3CubedToE6_ker_card : Nat.card su3CubedToE6.ker = 3 := by
  let f : Fin 3 → su3CubedToE6.ker := fun k =>
    ⟨(omega3SU3 ^ k.1, omega3SU3 ^ k.1, omega3SU3 ^ k.1), (su3CubedToE6_ker_iff _ _ _).mpr
      ⟨omega3 ^ k.1, by rw [← pow_mul, mul_comm, pow_mul, omega3_pow_three, one_pow],
        omega3SU3_pow_val k.1, omega3SU3_pow_val k.1, omega3SU3_pow_val k.1⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨⟨U₁, U₂, U₃⟩, hk⟩ => ?_⟩
    · have h0 := congrArg (fun x : su3CubedToE6.ker => x.1.1.1 0 0) h
      simp only [f, omega3SU3_pow_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
      fin_cases a <;> fin_cases b <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pow_zero, pow_one] at h0 ⊢;
         try first | rfl | exact absurd h0 omega3_ne_one | exact absurd h0.symm omega3_ne_one
                   | exact absurd h0 omega3_sq_ne_one | exact absurd h0.symm omega3_sq_ne_one
                   | exact absurd h0 omega3_ne_sq | exact absurd h0.symm omega3_ne_sq)
    · obtain ⟨c, hc3, h1, h2, h3⟩ := (su3CubedToE6_ker_iff U₁ U₂ U₃).mp hk
      rcases eq_one_or_omega3_or_sq hc3 with rfl | rfl | rfl
      · exact ⟨0, Subtype.ext <| Prod.ext (Subtype.ext (by rw [omega3SU3_pow_val]; simpa using h1.symm))
          (Prod.ext (Subtype.ext (by rw [omega3SU3_pow_val]; simpa using h2.symm))
            (Subtype.ext (by rw [omega3SU3_pow_val]; simpa using h3.symm)))⟩
      · exact ⟨1, Subtype.ext <| Prod.ext (Subtype.ext (by rw [omega3SU3_pow_val]; simpa using h1.symm))
          (Prod.ext (Subtype.ext (by rw [omega3SU3_pow_val]; simpa using h2.symm))
            (Subtype.ext (by rw [omega3SU3_pow_val]; simpa using h3.symm)))⟩
      · exact ⟨2, Subtype.ext <| Prod.ext (Subtype.ext (by rw [omega3SU3_pow_val]; exact h1.symm))
          (Prod.ext (Subtype.ext (by rw [omega3SU3_pow_val]; exact h2.symm))
            (Subtype.ext (by rw [omega3SU3_pow_val]; exact h3.symm)))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact central image: `su3CubedToE6 (ω I₃, I₃, ω² I₃) = e6CenterGen`. -/
theorem su3CubedToE6_centerGen : su3CubedToE6 (omega3SU3, 1, omega3SU3 ^ 2) = e6CenterGen :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change triEndMat (su3CubedTri omega3SU3 1 (omega3SU3 ^ 2)) *ᵥ Pi.single j 1 = (omega3 • (1 : Mat27C)) *ᵥ Pi.single j 1
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (omega3SU3 ^ 2).1 = (omega3 ^ 2) • (1 : Mat3C) := omega3SU3_pow_val 2
    have hA : omega3SU3.1 * (albertToTri (Pi.single j 1)).1 * (1 : CompactSU 3).1ᴴ = omega3 • (albertToTri (Pi.single j 1)).1 := by
      simp [omega3SU3]
    have hB : (1 : CompactSU 3).1 * (albertToTri (Pi.single j 1)).2.1 * (omega3SU3 ^ 2).1ᴴ = omega3 • (albertToTri (Pi.single j 1)).2.1 := by
      rw [h2, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← omega3_star, star_star]; simp
    have hC : (omega3SU3 ^ 2).1 * (albertToTri (Pi.single j 1)).2.2 * omega3SU3.1ᴴ = omega3 • (albertToTri (Pi.single j 1)).2.2 := by
      rw [h2]; change ((omega3 ^ 2) • (1 : Mat3C)) * _ * (omega3 • (1 : Mat3C))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, omega3_star, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, show omega3 ^ 2 * omega3 ^ 2 = omega3 * omega3 ^ 3 by ring,
        omega3_pow_three, mul_one]
    have hact : su3CubedTri omega3SU3 1 (omega3SU3 ^ 2) (albertToTri (Pi.single j 1)) = omega3 • albertToTri (Pi.single j 1) :=
      Prod.ext hA (Prod.ext hB hC)
    rw [hact, triToAlbert_smul, triToAlbert_albertToTri]

/-- **Exact Trinification Character Branching (`27 = (3, 3̄, 1) ⊕ (3̄, 1, 3) ⊕ (1, 3, 3̄)`).** -/
theorem su3CubedToE6_trace_branching (U₁ U₂ U₃ : CompactSU 3) :
    (su3CubedToE6 (U₁, U₂, U₃)).1.1.trace =
      U₁.1.trace * star U₂.1.trace + star U₁.1.trace * U₃.1.trace + U₂.1.trace * star U₃.1.trace := by
  let eTri : (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ≃ Fin 27 :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)).trans
      { toFun := fun | Sum.inl k => ⟨k.1, by omega⟩ | Sum.inr (Sum.inl k) => ⟨9 + k.1, by omega⟩ | Sum.inr (Sum.inr k) => ⟨18 + k.1, by omega⟩
        invFun := fun idx =>
          if h0 : idx.1 < 9 then Sum.inl ⟨idx.1, h0⟩
          else if h1 : idx.1 < 18 then Sum.inr (Sum.inl ⟨idx.1 - 9, by omega⟩)
          else Sum.inr (Sum.inr ⟨idx.1 - 18, by omega⟩)
        left_inv := fun x => by
          rcases x with k | k | k
          · simp [k.2]
          · dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; congr 2; ext; dsimp; omega
          · dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; congr 2; ext; dsimp; omega
        right_inv := fun idx => by dsimp only; split_ifs <;> (ext; dsimp; try omega) }
  let basisTri (s : (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3))) : TriC :=
    match s with
    | Sum.inl p => (Matrix.single p.1 p.2 1, 0, 0)
    | Sum.inr (Sum.inl p) => (0, Matrix.single p.1 p.2 1, 0)
    | Sum.inr (Sum.inr p) => (0, 0, Matrix.single p.1 p.2 1)
  let P : Mat27C := Matrix.of fun i j => triToAlbert (basisTri (eTri.symm j)) i
  let Q : Mat27C := Matrix.of fun i j =>
    let M := albertToTri (Pi.single j 1)
    match eTri.symm i with
    | Sum.inl p => M.1 p.1 p.2 | Sum.inr (Sum.inl p) => M.2.1 p.1 p.2 | Sum.inr (Sum.inr p) => M.2.2 p.1 p.2
  have hQ (X : Vec27C) (i : Fin 27) : (Q *ᵥ X) i =
      match eTri.symm i with
      | Sum.inl p => (albertToTri X).1 p.1 p.2
      | Sum.inr (Sum.inl p) => (albertToTri X).2.1 p.1 p.2
      | Sum.inr (Sum.inr p) => (albertToTri X).2.2 p.1 p.2 := by
    have hX : X = ∑ j : Fin 27, X j • Pi.single j (1 : ℂ) := funext fun r => by simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Vec27C),
        albertToTri (∑ j ∈ s, f j) = ∑ j ∈ s, albertToTri (f j) := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simpa using albertToTri_smul 0 0
      | insert a t ha ih => intro f; rw [Finset.sum_insert ha, albertToTri_add, ih, Finset.sum_insert ha]
    conv_rhs => rw [hX, hsum]
    simp_rw [albertToTri_smul]; simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rcases eTri.symm i with p | p | p <;> simp [Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, mul_comm]
  have hdecomp (M : TriC) : M = ∑ s : (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)),
      (match s with | Sum.inl p => M.1 p.1 p.2 | Sum.inr (Sum.inl p) => M.2.1 p.1 p.2 | Sum.inr (Sum.inr p) => M.2.2 p.1 p.2) • basisTri s := by
    refine Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [Fintype.sum_sum_type, Fintype.sum_prod_type, basisTri, Matrix.single, Fin.sum_univ_three])
      (Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [Fintype.sum_sum_type, Fintype.sum_prod_type, basisTri, Matrix.single, Fin.sum_univ_three])
        (by ext a b; fin_cases a <;> fin_cases b <;> simp [Fintype.sum_sum_type, Fintype.sum_prod_type, basisTri, Matrix.single, Fin.sum_univ_three]))
  have hPQ : P * Q = 1 := Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hP (v : Vec27C) : P *ᵥ v = triToAlbert (∑ k : Fin 27, v k • basisTri (eTri.symm k)) := by
      have htsum : ∀ (s : Finset (Fin 27)) (f : Fin 27 → TriC),
          triToAlbert (∑ k ∈ s, f k) = ∑ k ∈ s, triToAlbert (f k) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simpa using triToAlbert_smul 0 0
        | insert a t ha ih => intro f; rw [Finset.sum_insert ha, triToAlbert_add, ih, Finset.sum_insert ha]
      rw [htsum]; simp_rw [triToAlbert_smul]; funext i; simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hP, show (∑ k : Fin 27, (Q *ᵥ Pi.single j 1) k • basisTri (eTri.symm k)) = albertToTri (Pi.single j 1) by
      rw [← Equiv.sum_comp eTri]; simp_rw [hQ, eTri.symm_apply_apply]; exact (hdecomp _).symm, triToAlbert_albertToTri]
  have htr_conj : (triEndMat (su3CubedTri U₁ U₂ U₃)).trace = (Q * triEndMat (su3CubedTri U₁ U₂ U₃) * P).trace := by
    rw [Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  change (triEndMat (su3CubedTri U₁ U₂ U₃)).trace = _; rw [htr_conj]
  have hsing (A B : Mat3C) (a b : Fin 3) : (A * Matrix.single a b (1 : ℂ) * Bᴴ) a b = A a a * star (B b b) := by
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hdiag (s : (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3))) :
      (Q * triEndMat (su3CubedTri U₁ U₂ U₃) * P) (eTri s) (eTri s) =
        match s with
        | Sum.inl p => U₁.1 p.1 p.1 * star (U₂.1 p.2 p.2)
        | Sum.inr (Sum.inl p) => U₂.1 p.1 p.1 * star (U₃.1 p.2 p.2)
        | Sum.inr (Sum.inr p) => U₃.1 p.1 p.1 * star (U₁.1 p.2 p.2) := by
    have h1 : (Q * triEndMat (su3CubedTri U₁ U₂ U₃) * P) (eTri s) (eTri s) =
        (Q *ᵥ (triEndMat (su3CubedTri U₁ U₂ U₃) *ᵥ (P *ᵥ Pi.single (eTri s) 1))) (eTri s) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    have hP : P *ᵥ Pi.single (eTri s) 1 = triToAlbert (basisTri s) := funext fun i => by simp [P]
    rw [h1, hP, triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert,
      hQ, albertToTri_triToAlbert, eTri.symm_apply_apply]
    rcases s with ⟨a, b⟩ | (⟨a, b⟩ | ⟨a, b⟩) <;> exact hsing _ _ a b
  unfold Matrix.trace Matrix.diag; rw [← Equiv.sum_comp eTri]; simp_rw [hdiag]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have htr_prod (A B : Mat3C) : ∑ i : Fin 3, ∑ j : Fin 3, A i i * star (B j j) = (∑ i : Fin 3, A i i) * star (∑ j : Fin 3, B j j) := by
    simp only [star_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [htr_prod, htr_prod, htr_prod]; ring

end
end EverythingIsALie.CompactLie.E6GUT
