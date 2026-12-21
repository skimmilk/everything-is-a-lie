/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# The Steenrod Subalgebra `𝒜(1)` and Exterior Subalgebra `ℰ(1)`

Constructs the 8-dimensional graded non-commutative `𝔽₂`-Hopf algebra `𝒜(1) = ⟨Sq¹, Sq²⟩`
(controlling `ko` and Spin/Pin bordism via Anderson–Brown–Peterson) and its 4-dimensional
exterior subalgebra `ℰ(1) = Λ(Q₀, Q₁)` (controlling `ku` and `Spinᶜ` bordism).

- Basis `1, Sq¹, Sq², Sq¹ Sq², Sq² Sq¹, Sq¹ Sq² Sq¹, Sq² Sq¹ Sq², Sq¹ Sq² Sq¹ Sq²` in
  degrees `0, 1, 2, 3, 3, 4, 5, 6` with monomial multiplication `basisMul`.
- `Ring` and `Algebra (ZMod 2)` instances on `SteenrodA1`, `finrank = 8`, Adem relations
  (`Sq¹ Sq¹ = 0`, `Sq² Sq² = Sq¹ Sq² Sq¹`), non-commutativity (`Sq¹ Sq² ≠ Sq² Sq¹`),
  and exterior relations for `Q₀ = Sq¹` and `Q₁ = Sq¹ Sq² + Sq² Sq¹`.
- Hopf algebra structure: Cartan coproduct `coprod` (algebra homomorphism with primitive
  `Q₀, Q₁`), counit `counit`, and antipode `antipode` (anti-automorphism satisfying the
  Hopf antipode law).
-/

namespace EverythingIsALie.Topology.SteenrodA1Algebra

open scoped BigOperators

lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) : v + v = 0 := by
  have h : (1 : ZMod 2) • v + (1 : ZMod 2) • v = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
  rw [one_smul] at h
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, h2, zero_smul]

/-- Homogeneous degrees of the 8 basis elements of `𝒜(1)`. -/
@[simp] def basisDeg : Fin 8 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6

lemma basisDeg_eq_vec : basisDeg = ![0, 1, 2, 3, 3, 4, 5, 6] := by
  funext i; fin_cases i <;> rfl

/-- Monomial multiplication table on the 8 basis elements of `𝒜(1)`:
`0: 1`, `1: Sq¹`, `2: Sq²`, `3: Sq¹ Sq²`, `4: Sq² Sq¹`,
`5: Sq¹ Sq² Sq¹ = Sq² Sq²`, `6: Sq² Sq¹ Sq²`, `7: Sq¹ Sq² Sq¹ Sq² = Sq² Sq¹ Sq² Sq¹`. -/
def basisMul : Fin 8 → Fin 8 → Option (Fin 8)
  | 0, j => some j
  | 1, 0 => some 1 | 1, 2 => some 3 | 1, 4 => some 5 | 1, 6 => some 7
  | 2, 0 => some 2 | 2, 1 => some 4 | 2, 2 => some 5 | 2, 3 => some 6 | 2, 5 => some 7
  | 3, 0 => some 3 | 3, 1 => some 5 | 3, 3 => some 7
  | 4, 0 => some 4 | 4, 2 => some 6 | 4, 4 => some 7
  | 5, 0 => some 5 | 5, 2 => some 7
  | 6, 0 => some 6 | 6, 1 => some 7
  | 7, 0 => some 7
  | _, _ => none

lemma basisMul_deg (i j k : Fin 8) (h : basisMul i j = some k) :
    basisDeg i + basisDeg j = basisDeg k := by revert i j k h; decide

lemma basisMul_assoc (i j k : Fin 8) :
    (basisMul i j).bind (fun m => basisMul m k) =
    (basisMul j k).bind (fun m => basisMul i m) := by revert i j k; decide

lemma basisMul_zero_left (j : Fin 8) : basisMul 0 j = some j := rfl
lemma basisMul_zero_right (i : Fin 8) : basisMul i 0 = some i := by revert i; decide
lemma basisMul_eq_some_zero (i j : Fin 8) : basisMul i j = some 0 ↔ i = 0 ∧ j = 0 := by
  revert i j; decide

/-- The 8-dimensional graded `𝔽₂`-algebra `𝒜(1) = ⟨Sq¹, Sq²⟩`. -/
@[ext] structure SteenrodA1 where
  coeff : Fin 8 → ZMod 2
  deriving DecidableEq

namespace SteenrodA1

instance : Fintype SteenrodA1 :=
  Fintype.ofEquiv (Fin 8 → ZMod 2) ⟨fun f => ⟨f⟩, fun x => x.coeff, fun _ => rfl, fun _ => rfl⟩

instance : Zero SteenrodA1 := ⟨⟨fun _ => 0⟩⟩
instance : One SteenrodA1 := ⟨⟨fun k => if k = 0 then 1 else 0⟩⟩
instance : Add SteenrodA1 := ⟨fun x y => ⟨fun k => x.coeff k + y.coeff k⟩⟩
instance : Neg SteenrodA1 := ⟨fun x => ⟨fun k => -x.coeff k⟩⟩
instance : Sub SteenrodA1 := ⟨fun x y => ⟨fun k => x.coeff k - y.coeff k⟩⟩
instance : SMul (ZMod 2) SteenrodA1 := ⟨fun c x => ⟨fun k => c * x.coeff k⟩⟩
instance : Mul SteenrodA1 :=
  ⟨fun x y => ⟨fun k =>
    ∑ i : Fin 8, ∑ j : Fin 8, if basisMul i j = some k then x.coeff i * y.coeff j else 0⟩⟩

@[simp] lemma zero_coeff (k : Fin 8) : (0 : SteenrodA1).coeff k = 0 := rfl
@[simp] lemma one_coeff (k : Fin 8) : (1 : SteenrodA1).coeff k = if k = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff (x y : SteenrodA1) (k : Fin 8) : (x + y).coeff k = x.coeff k + y.coeff k := rfl
@[simp] lemma neg_coeff (x : SteenrodA1) (k : Fin 8) : (-x).coeff k = -x.coeff k := rfl
@[simp] lemma sub_coeff (x y : SteenrodA1) (k : Fin 8) : (x - y).coeff k = x.coeff k - y.coeff k := rfl
@[simp] lemma smul_coeff (c : ZMod 2) (x : SteenrodA1) (k : Fin 8) : (c • x).coeff k = c * x.coeff k := rfl
lemma mul_coeff (x y : SteenrodA1) (k : Fin 8) :
    (x * y).coeff k =
      ∑ i : Fin 8, ∑ j : Fin 8, if basisMul i j = some k then x.coeff i * y.coeff j else 0 := rfl

instance : AddCommGroup SteenrodA1 where
  add_assoc _ _ _ := by ext _; exact add_assoc _ _ _
  zero_add _ := by ext _; exact zero_add _
  add_zero _ := by ext _; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext _; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext _; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext _; exact add_comm _ _

instance : Module (ZMod 2) SteenrodA1 where
  one_smul _ := by ext _; exact one_mul _
  mul_smul _ _ _ := by ext _; exact mul_assoc _ _ _
  smul_zero _ := by ext _; exact mul_zero _
  smul_add _ _ _ := by ext _; exact mul_add _ _ _
  add_smul _ _ _ := by ext _; exact add_mul _ _ _
  zero_smul _ := by ext _; exact zero_mul _

/-- Linear equivalence `SteenrodA1 ≃ₗ[ZMod 2] (Fin 8 → ZMod 2)`. -/
def coeffEquiv : SteenrodA1 ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun := SteenrodA1.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → SteenrodA1) (k : Fin 8) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Basis element `e_i` of `𝒜(1)`. -/
def basisElem (i : Fin 8) : SteenrodA1 := ⟨fun k => if k = i then 1 else 0⟩

@[simp] lemma basisElem_coeff (i k : Fin 8) :
    (basisElem i).coeff k = if k = i then 1 else 0 := rfl

lemma eq_sum_basisElem (x : SteenrodA1) : x = ∑ i : Fin 8, x.coeff i • basisElem i := by
  ext k; rw [sum_coeff, Finset.sum_eq_single k]
  · simp
  · intro _ _ hi; simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma left_distrib' (a b c : SteenrodA1) : a * (b + c) = a * b + a * c := by
  ext _; simp only [mul_coeff, add_coeff, mul_add, ite_add_zero, Finset.sum_add_distrib]
lemma right_distrib' (a b c : SteenrodA1) : (a + b) * c = a * c + b * c := by
  ext _; simp only [mul_coeff, add_coeff, add_mul, ite_add_zero, Finset.sum_add_distrib]
lemma zero_mul' (a : SteenrodA1) : (0 : SteenrodA1) * a = 0 := by ext _; simp [mul_coeff]
lemma mul_zero' (a : SteenrodA1) : a * (0 : SteenrodA1) = 0 := by ext _; simp [mul_coeff]
lemma smul_mul' (r : ZMod 2) (x y : SteenrodA1) : (r • x) * y = r • (x * y) := by
  ext _; simp only [smul_coeff, mul_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
lemma mul_smul' (r : ZMod 2) (x y : SteenrodA1) : x * (r • y) = r • (x * y) := by
  ext _; simp only [smul_coeff, mul_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

lemma sum_mul' {ι : Type*} (s : Finset ι) (f : ι → SteenrodA1) (y : SteenrodA1) :
    (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul']
  | insert _ _ ha ih => simp [Finset.sum_insert ha, right_distrib', ih]

lemma mul_sum' {ι : Type*} (x : SteenrodA1) (s : Finset ι) (f : ι → SteenrodA1) :
    x * (∑ i ∈ s, f i) = ∑ i ∈ s, x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero']
  | insert _ _ ha ih => simp [Finset.sum_insert ha, left_distrib', ih]

lemma basisElem_mul (i j : Fin 8) :
    basisElem i * basisElem j = match basisMul i j with | some k => basisElem k | none => 0 := by
  ext m; simp only [mul_coeff, basisElem_coeff]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      cases h : basisMul i j with
      | none => simp
      | some k =>
        simp only [Option.some.injEq, basisElem_coeff]
        by_cases hk : k = m
        · subst hk; simp
        · simp [hk, Ne.symm hk]
    · intro _ _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro _ _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma basisElem_mul_assoc (i j k : Fin 8) :
    (basisElem i * basisElem j) * basisElem k = basisElem i * (basisElem j * basisElem k) := by
  have hassoc := basisMul_assoc i j k
  rw [basisElem_mul i j, basisElem_mul j k]
  cases h1 : basisMul i j <;> cases h2 : basisMul j k <;>
    simp only [h1, h2, Option.bind_none, Option.bind_some] at hassoc ⊢
  · simp [zero_mul', mul_zero']
  · simp [zero_mul', basisElem_mul, ← hassoc]
  · simp [mul_zero', basisElem_mul, hassoc]
  · simp [basisElem_mul, hassoc]

instance : Ring SteenrodA1 where
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  one_mul a := by
    conv_lhs => rw [show (1 : SteenrodA1) = basisElem 0 from rfl, eq_sum_basisElem a]
    rw [mul_sum']; conv_rhs => rw [eq_sum_basisElem a]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul', basisElem_mul, basisMul_zero_left]
  mul_one a := by
    conv_lhs => rw [show (1 : SteenrodA1) = basisElem 0 from rfl, eq_sum_basisElem a]
    rw [sum_mul']; conv_rhs => rw [eq_sum_basisElem a]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_mul', basisElem_mul, basisMul_zero_right]
  mul_assoc a b c := by
    conv_lhs => rw [eq_sum_basisElem a, eq_sum_basisElem b, eq_sum_basisElem c]
    conv_rhs => rw [eq_sum_basisElem a, eq_sum_basisElem b, eq_sum_basisElem c]
    simp only [sum_mul', mul_sum', smul_mul', mul_smul', basisElem_mul_assoc]

instance : Algebra (ZMod 2) SteenrodA1 := Algebra.ofModule smul_mul' mul_smul'

theorem finrank_eq_eight : Module.finrank (ZMod 2) SteenrodA1 = 8 := by
  rw [coeffEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Steenrod square `Sq¹`. -/
def sq1 : SteenrodA1 := basisElem 1
/-- Steenrod square `Sq²`. -/
def sq2 : SteenrodA1 := basisElem 2
/-- Steenrod square `Sq³ = Sq¹ Sq²`. -/
def sq3 : SteenrodA1 := sq1 * sq2
/-- Milnor primitive `Q₀ = Sq¹`. -/
def q0 : SteenrodA1 := sq1
/-- Milnor primitive `Q₁ = Sq¹ Sq² + Sq² Sq¹ = [Sq¹, Sq²]`. -/
def q1 : SteenrodA1 := sq1 * sq2 + sq2 * sq1

theorem sq1_sq : sq1 * sq1 = 0 := by simp [sq1, basisElem_mul, basisMul]
theorem sq2_sq : sq2 * sq2 = sq1 * sq2 * sq1 := by simp [sq1, sq2, basisElem_mul, basisMul]
theorem sq1_sq2_ne_sq2_sq1 : sq1 * sq2 ≠ sq2 * sq1 := fun h => by
  have hc := congrArg (fun x : SteenrodA1 => x.coeff 3) h
  simp [sq1, sq2, basisElem_mul, basisMul] at hc
theorem top_class_comm : (sq1 * sq2) * (sq1 * sq2) = (sq2 * sq1) * (sq2 * sq1) := by
  simp [sq1, sq2, basisElem_mul, basisMul]
theorem top_class_ne_zero : (sq1 * sq2) * (sq1 * sq2) ≠ 0 := fun h => by
  have hc := congrArg (fun x : SteenrodA1 => x.coeff 7) h
  simp [sq1, sq2, basisElem_mul, basisMul] at hc
theorem q0_sq : q0 * q0 = 0 := sq1_sq
theorem q1_sq : q1 * q1 = 0 := by
  simp only [q1, sq1, sq2, mul_add, add_mul, basisElem_mul, basisMul, add_zero, zero_add]
  exact zmod2_add_self _
theorem q0_q1_eq : q0 * q1 = basisElem 5 := by
  simp [q0, q1, sq1, sq2, mul_add, basisElem_mul, basisMul]
theorem q0_q1_comm : q0 * q1 = q1 * q0 := by
  simp [q0, q1, sq1, sq2, mul_add, add_mul, basisElem_mul, basisMul]
theorem q0_q1_ne_zero : q0 * q1 ≠ 0 := fun h => by
  rw [q0_q1_eq] at h
  have hc := congrArg (fun x : SteenrodA1 => x.coeff 5) h; simp at hc

/-! ### Hopf Algebra Structure: Cartan Coproduct, Counit, and Antipode -/

/-- Elementary tensor `a ⊗ b` represented on `Fin 8 × Fin 8 → ZMod 2`. -/
def tensorElem (a b : SteenrodA1) : Fin 8 × Fin 8 → ZMod 2 :=
  fun p => a.coeff p.1 * b.coeff p.2

/-- Multiplication on `𝒜(1) ⊗ 𝒜(1)` represented on `Fin 8 × Fin 8 → ZMod 2`. -/
def mulTensor (x y : Fin 8 × Fin 8 → ZMod 2) : Fin 8 × Fin 8 → ZMod 2 :=
  fun p =>
    ∑ i : Fin 8, ∑ i' : Fin 8, if basisMul i i' = some p.1 then
      ∑ j : Fin 8, ∑ j' : Fin 8, if basisMul j j' = some p.2 then x (i, j) * y (i', j') else 0
    else 0

lemma mulTensor_add_left (x₁ x₂ y : Fin 8 × Fin 8 → ZMod 2) :
    mulTensor (x₁ + x₂) y = mulTensor x₁ y + mulTensor x₂ y := by
  funext ⟨_, _⟩; simp only [mulTensor, Pi.add_apply, add_mul, ite_add_zero, Finset.sum_add_distrib]

lemma mulTensor_add_right (x y₁ y₂ : Fin 8 × Fin 8 → ZMod 2) :
    mulTensor x (y₁ + y₂) = mulTensor x y₁ + mulTensor x y₂ := by
  funext ⟨_, _⟩; simp only [mulTensor, Pi.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib]

lemma mulTensor_smul_left (c : ZMod 2) (x y : Fin 8 × Fin 8 → ZMod 2) :
    mulTensor (c • x) y = c • mulTensor x y := by
  funext ⟨_, _⟩; simp only [mulTensor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs
  · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · simp

lemma mulTensor_smul_right (c : ZMod 2) (x y : Fin 8 × Fin 8 → ZMod 2) :
    mulTensor x (c • y) = c • mulTensor x y := by
  funext ⟨_, _⟩; simp only [mulTensor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs
  · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · simp

lemma mulTensor_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 8 × Fin 8 → ZMod 2)
    (y : Fin 8 × Fin 8 → ZMod 2) :
    mulTensor (∑ i ∈ s, f i) y = ∑ i ∈ s, mulTensor (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => funext _; simp [mulTensor]
  | insert _ _ ha ih => simp [Finset.sum_insert ha, mulTensor_add_left, ih]

lemma mulTensor_sum_right {ι : Type*} (x : Fin 8 × Fin 8 → ZMod 2)
    (s : Finset ι) (f : ι → Fin 8 × Fin 8 → ZMod 2) :
    mulTensor x (∑ i ∈ s, f i) = ∑ i ∈ s, mulTensor x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext _; simp [mulTensor]
  | insert _ _ ha ih => simp [Finset.sum_insert ha, mulTensor_add_right, ih]

lemma mulTensor_tensorElem (a b c d : SteenrodA1) :
    mulTensor (tensorElem a b) (tensorElem c d) = tensorElem (a * c) (b * d) := by
  funext ⟨p1, p2⟩; simp only [mulTensor, tensorElem, mul_coeff]
  have hfact : ∀ i i' : Fin 8,
      (∑ j : Fin 8, ∑ j' : Fin 8, if basisMul j j' = some p2 then
        (a.coeff i * b.coeff j) * (c.coeff i' * d.coeff j') else 0) =
      (a.coeff i * c.coeff i') *
      (∑ j : Fin 8, ∑ j' : Fin 8, if basisMul j j' = some p2 then b.coeff j * d.coeff j' else 0) := by
    intro i i'; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp_rw [hfact, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

lemma eq_sum_tensorElem (x : Fin 8 × Fin 8 → ZMod 2) :
    x = ∑ i : Fin 8, ∑ j : Fin 8, x (i, j) • tensorElem (basisElem i) (basisElem j) := by
  funext ⟨p1, p2⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorElem, basisElem_coeff]
  rw [Finset.sum_eq_single p1]
  · rw [Finset.sum_eq_single p2]
    · simp
    · intro _ _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ p2) h
  · intro _ _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ p1) h

lemma mulTensor_assoc (x y z : Fin 8 × Fin 8 → ZMod 2) :
    mulTensor (mulTensor x y) z = mulTensor x (mulTensor y z) := by
  conv_lhs => rw [eq_sum_tensorElem x, eq_sum_tensorElem y, eq_sum_tensorElem z]
  conv_rhs => rw [eq_sum_tensorElem x, eq_sum_tensorElem y, eq_sum_tensorElem z]
  simp only [mulTensor_sum_left, mulTensor_sum_right, mulTensor_smul_left, mulTensor_smul_right,
    mulTensor_tensorElem, mul_assoc]

/-- Support indicator of the Cartan coproduct `Δ(e_k)` on basis pairs `(i, j)`. -/
def coprodSupport : Fin 8 → Fin 8 → Fin 8 → Bool
  | 0, 0, 0 => true
  | 1, 1, 0 | 1, 0, 1 => true
  | 2, 2, 0 | 2, 1, 1 | 2, 0, 2 => true
  | 3, 3, 0 | 3, 1, 2 | 3, 2, 1 | 3, 0, 3 => true
  | 4, 4, 0 | 4, 2, 1 | 4, 1, 2 | 4, 0, 4 => true
  | 5, 5, 0 | 5, 3, 1 | 5, 4, 1 | 5, 1, 3 | 5, 1, 4 | 5, 0, 5 => true
  | 6, 6, 0 | 6, 5, 1 | 6, 4, 2 | 6, 3, 2 | 6, 2, 3 | 6, 2, 4 | 6, 1, 5 | 6, 0, 6 => true
  | 7, 7, 0 | 7, 6, 1 | 7, 5, 2 | 7, 4, 3 | 7, 3, 4 | 7, 2, 5 | 7, 1, 6 | 7, 0, 7 => true
  | _, _, _ => false

/-- Cartan coproduct `Δ : 𝒜(1) →ₗ[ZMod 2] (𝒜(1) ⊗ 𝒜(1))`. -/
def coprod : SteenrodA1 →ₗ[ZMod 2] (Fin 8 × Fin 8 → ZMod 2) where
  toFun a p := ∑ k : Fin 8, if coprodSupport k p.1 p.2 then a.coeff k else 0
  map_add' a b := by
    funext p; simp only [Pi.add_apply, add_coeff, ite_add_zero, Finset.sum_add_distrib]
  map_smul' c a := by
    funext p; simp only [Pi.smul_apply, smul_coeff, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> simp

lemma coprod_basisElem (k : Fin 8) (p : Fin 8 × Fin 8) :
    coprod (basisElem k) p = if coprodSupport k p.1 p.2 then 1 else 0 := by
  simp only [coprod, LinearMap.coe_mk, AddHom.coe_mk, basisElem_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem coprod_one : coprod 1 = tensorElem 1 1 := by
  funext ⟨i, j⟩
  change coprod (basisElem 0) (i, j) = (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0)
  rw [coprod_basisElem]; revert i j; decide

theorem coprod_sq1 : coprod sq1 = tensorElem sq1 1 + tensorElem 1 sq1 := by
  funext ⟨i, j⟩
  simp only [sq1, Pi.add_apply, tensorElem, coprod_basisElem, basisElem_coeff, one_coeff]
  revert i j; decide

theorem coprod_sq2 :
    coprod sq2 = tensorElem sq2 1 + tensorElem sq1 sq1 + tensorElem 1 sq2 := by
  funext ⟨i, j⟩
  simp only [sq1, sq2, Pi.add_apply, tensorElem, coprod_basisElem, basisElem_coeff, one_coeff]
  revert i j; decide

theorem coprod_q0 : coprod q0 = tensorElem q0 1 + tensorElem 1 q0 := coprod_sq1

theorem coprod_q1 : coprod q1 = tensorElem q1 1 + tensorElem 1 q1 := by
  funext ⟨i, j⟩
  have hq1 : q1 = basisElem 3 + basisElem 4 := by simp [q1, sq1, sq2, basisElem_mul, basisMul]
  rw [hq1, map_add]
  simp only [Pi.add_apply, tensorElem, coprod_basisElem, add_coeff, basisElem_coeff, one_coeff]
  revert i j; decide

private lemma mulTensor_tensorBasis_left (a1 a2 : Fin 8) (y : Fin 8 × Fin 8 → ZMod 2)
    (p : Fin 8 × Fin 8) :
    mulTensor (tensorElem (basisElem a1) (basisElem a2)) y p =
      ∑ i' : Fin 8, if basisMul a1 i' = some p.1 then
        ∑ j' : Fin 8, if basisMul a2 j' = some p.2 then y (i', j') else 0
      else 0 := by
  simp only [mulTensor, tensorElem, basisElem_coeff]
  rw [Finset.sum_eq_single a1]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h1 : basisMul a1 i' = some p.1
    · simp only [h1, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single a2]
      · simp
      · intro j _ hj; exact Finset.sum_eq_zero fun j' _ => by simp [hj]
      · intro h; exact absurd (Finset.mem_univ a2) h
    · simp [h1]
  · intro i _ hi
    exact Finset.sum_eq_zero fun i' _ => by
      by_cases h1 : basisMul i i' = some p.1
      · simp only [h1, ↓reduceIte, hi, zero_mul]
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => by simp
      · simp [h1]
  · intro h; exact absurd (Finset.mem_univ a1) h

private def shiftCoprod (a1 a2 b p1 p2 : Fin 8) : ZMod 2 :=
  ∑ i' : Fin 8, if basisMul a1 i' = some p1 then
    ∑ j' : Fin 8, if basisMul a2 j' = some p2 then
      (if coprodSupport b i' j' then 1 else 0) else 0 else 0

private lemma coprod_mul_sq1_left (b : Fin 8) :
    coprod (sq1 * basisElem b) = mulTensor (coprod sq1) (coprod (basisElem b)) := by
  rw [coprod_sq1, mulTensor_add_left]
  funext ⟨p1, p2⟩
  simp only [Pi.add_apply, sq1, show (1 : SteenrodA1) = basisElem 0 from rfl,
    mulTensor_tensorBasis_left, coprod_basisElem, basisElem_mul]
  change _ = shiftCoprod 1 0 b p1 p2 + shiftCoprod 0 1 b p1 p2
  cases h : basisMul 1 b with
  | none =>
    simp only [map_zero, Pi.zero_apply]
    exact (show ∀ b p1 p2 : Fin 8, basisMul 1 b = none →
      shiftCoprod 1 0 b p1 p2 + shiftCoprod 0 1 b p1 p2 = 0 by decide) b p1 p2 h |>.symm
  | some k =>
    rw [coprod_basisElem]
    exact (show ∀ b k p1 p2 : Fin 8, basisMul 1 b = some k →
      (if coprodSupport k p1 p2 then (1 : ZMod 2) else 0) =
      shiftCoprod 1 0 b p1 p2 + shiftCoprod 0 1 b p1 p2 by decide) b k p1 p2 h

private lemma coprod_mul_sq2_left (b : Fin 8) :
    coprod (sq2 * basisElem b) = mulTensor (coprod sq2) (coprod (basisElem b)) := by
  rw [coprod_sq2, mulTensor_add_left, mulTensor_add_left]
  funext ⟨p1, p2⟩
  simp only [Pi.add_apply, sq1, sq2, show (1 : SteenrodA1) = basisElem 0 from rfl,
    mulTensor_tensorBasis_left, coprod_basisElem, basisElem_mul]
  change _ = shiftCoprod 2 0 b p1 p2 + shiftCoprod 1 1 b p1 p2 + shiftCoprod 0 2 b p1 p2
  cases h : basisMul 2 b with
  | none =>
    simp only [map_zero, Pi.zero_apply]
    exact (show ∀ b p1 p2 : Fin 8, basisMul 2 b = none →
      shiftCoprod 2 0 b p1 p2 + shiftCoprod 1 1 b p1 p2 + shiftCoprod 0 2 b p1 p2 = 0 by
      decide) b p1 p2 h |>.symm
  | some k =>
    rw [coprod_basisElem]
    exact (show ∀ b k p1 p2 : Fin 8, basisMul 2 b = some k →
      (if coprodSupport k p1 p2 then (1 : ZMod 2) else 0) =
      shiftCoprod 2 0 b p1 p2 + shiftCoprod 1 1 b p1 p2 + shiftCoprod 0 2 b p1 p2 by
      decide) b k p1 p2 h

private lemma coprod_mul_gen_any (g : SteenrodA1)
    (hg : ∀ b : Fin 8, coprod (g * basisElem b) = mulTensor (coprod g) (coprod (basisElem b)))
    (y : SteenrodA1) :
    coprod (g * y) = mulTensor (coprod g) (coprod y) := by
  conv_lhs => rw [eq_sum_basisElem y]
  conv_rhs => rw [eq_sum_basisElem y]
  simp only [mul_sum', mul_smul', map_sum, map_smul, mulTensor_sum_right, mulTensor_smul_right, hg]

private lemma coprod_mul_basisElem : ∀ (a : Fin 8) (y : SteenrodA1),
    coprod (basisElem a * y) = mulTensor (coprod (basisElem a)) (coprod y)
  | 0, y => by
    rw [show basisElem 0 = 1 from rfl, one_mul, coprod_one]
    funext ⟨p1, p2⟩
    rw [show (1 : SteenrodA1) = basisElem 0 from rfl, mulTensor_tensorBasis_left]
    simp [basisMul_zero_left]
  | 1, y => coprod_mul_gen_any sq1 coprod_mul_sq1_left y
  | 2, y => coprod_mul_gen_any sq2 coprod_mul_sq2_left y
  | 3, y => by
    have h1 := coprod_mul_gen_any sq1 coprod_mul_sq1_left
    have h2 := coprod_mul_gen_any sq2 coprod_mul_sq2_left
    have h3 : basisElem 3 = sq1 * sq2 := by simp [sq1, sq2, basisElem_mul, basisMul]
    rw [h3, mul_assoc, h1, h2, h1, mulTensor_assoc]
  | 4, y => by
    have h1 := coprod_mul_gen_any sq1 coprod_mul_sq1_left
    have h2 := coprod_mul_gen_any sq2 coprod_mul_sq2_left
    have h4 : basisElem 4 = sq2 * sq1 := by simp [sq1, sq2, basisElem_mul, basisMul]
    rw [h4, mul_assoc, h2, h1, h2, mulTensor_assoc]
  | 5, y => by
    have h1 := coprod_mul_gen_any sq1 coprod_mul_sq1_left
    have h2 := coprod_mul_gen_any sq2 coprod_mul_sq2_left
    have h5 : basisElem 5 = sq1 * (sq2 * sq1) := by simp [sq1, sq2, basisElem_mul, basisMul]
    rw [h5, mul_assoc, mul_assoc, h1, h2, h1, h1, h2, mulTensor_assoc, mulTensor_assoc]
  | 6, y => by
    have h1 := coprod_mul_gen_any sq1 coprod_mul_sq1_left
    have h2 := coprod_mul_gen_any sq2 coprod_mul_sq2_left
    have h6 : basisElem 6 = sq2 * (sq1 * sq2) := by simp [sq1, sq2, basisElem_mul, basisMul]
    rw [h6, mul_assoc, mul_assoc, h2, h1, h2, h2, h1, mulTensor_assoc, mulTensor_assoc]
  | 7, y => by
    have h1 := coprod_mul_gen_any sq1 coprod_mul_sq1_left
    have h2 := coprod_mul_gen_any sq2 coprod_mul_sq2_left
    have h7 : basisElem 7 = sq1 * (sq2 * (sq1 * sq2)) := by simp [sq1, sq2, basisElem_mul, basisMul]
    rw [h7, mul_assoc, mul_assoc, mul_assoc, h1, h2, h1, h2, h1, h2, h1,
      mulTensor_assoc, mulTensor_assoc, mulTensor_assoc]

theorem coprod_mul (x y : SteenrodA1) : coprod (x * y) = mulTensor (coprod x) (coprod y) := by
  conv_lhs => rw [eq_sum_basisElem x]
  conv_rhs => rw [eq_sum_basisElem x]
  simp only [sum_mul', smul_mul', map_sum, map_smul, mulTensor_sum_left, mulTensor_smul_left,
    coprod_mul_basisElem]

/-- Augmentation / counit `ε : 𝒜(1) →+* 𝔽₂` projecting to the degree-0 coefficient. -/
def counit : SteenrodA1 →+* ZMod 2 where
  toFun x := x.coeff 0
  map_one' := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' x y := by
    simp only [mul_coeff]
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · rw [Finset.sum_eq_single (0 : Fin 8)]
      · simp [basisMul]
      · intro _ _ hb; simp [basisMul_eq_some_zero, hb]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro _ _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [basisMul_eq_some_zero, ha]
    · intro h; exact absurd (Finset.mem_univ 0) h

/-- Antipode index involution: fixes `0, 1, 2, 5, 6, 7` and swaps `3 ↔ 4` (`Sq¹ Sq² ↔ Sq² Sq¹`). -/
def antipodeIdx : Fin 8 → Fin 8
  | 3 => 4 | 4 => 3 | i => i

/-- Canonical Hopf antipode `χ : 𝒜(1) →ₗ[ZMod 2] 𝒜(1)`. -/
def antipode : SteenrodA1 →ₗ[ZMod 2] SteenrodA1 :=
  ⟨⟨fun x => ⟨fun k => x.coeff (antipodeIdx k)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma antipode_basisElem (i : Fin 8) : antipode (basisElem i) = basisElem (antipodeIdx i) := by
  ext k; have hiff : antipodeIdx k = i ↔ k = antipodeIdx i := by revert i k; decide
  simp [antipode, hiff]

private lemma antipode_mul_basisElem (i j : Fin 8) :
    antipode (basisElem i * basisElem j) = antipode (basisElem j) * antipode (basisElem i) := by
  have h : (basisMul i j).map antipodeIdx = basisMul (antipodeIdx j) (antipodeIdx i) := by
    revert i j; decide
  rw [antipode_basisElem, antipode_basisElem, basisElem_mul, basisElem_mul, ← h]
  cases basisMul i j <;> simp [antipode_basisElem]

theorem antipode_mul (x y : SteenrodA1) : antipode (x * y) = antipode y * antipode x := by
  conv_lhs => rw [eq_sum_basisElem x, eq_sum_basisElem y]
  conv_rhs => rw [eq_sum_basisElem x, eq_sum_basisElem y]
  simp only [sum_mul', mul_sum', smul_mul', mul_smul', map_sum, map_smul, antipode_mul_basisElem,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem antipode_left (x : SteenrodA1) :
    (∑ i : Fin 8, ∑ j : Fin 8,
      coprod x (i, j) • (antipode (basisElem i) * basisElem j)) =
    algebraMap (ZMod 2) SteenrodA1 (counit x) := by
  have hbasis : ∀ a : Fin 8,
      (∑ i : Fin 8, ∑ j : Fin 8,
        coprod (basisElem a) (i, j) • (antipode (basisElem i) * basisElem j)) =
      algebraMap (ZMod 2) SteenrodA1 (counit (basisElem a)) := fun a => by
    ext k; rw [sum_coeff]
    simp_rw [sum_coeff, smul_coeff, coprod_basisElem, antipode_basisElem, basisElem_mul]
    simp only [counit, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Algebra.algebraMap_eq_smul_one, smul_coeff, one_coeff, basisElem_coeff]
    revert a k; decide
  conv_lhs => rw [eq_sum_basisElem x]
  conv_rhs => rw [eq_sum_basisElem x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul,
    smul_eq_mul, mul_smul]
  have hswap : ∀ (f : Fin 8 → Fin 8 → Fin 8 → SteenrodA1),
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ a : Fin 8, f i j a) =
      (∑ a : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, f i j a) := fun f => by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j a => f _ j a)]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [← Finset.smul_sum, hbasis a]
  simp [counit, Algebra.algebraMap_eq_smul_one]

end SteenrodA1

end EverythingIsALie.Topology.SteenrodA1Algebra
