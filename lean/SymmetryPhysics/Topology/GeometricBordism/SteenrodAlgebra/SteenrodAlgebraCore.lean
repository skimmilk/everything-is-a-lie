/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Full Mod-2 Steenrod Algebra: Quotient Presentation and Degree Grading

Constructs the full mod-2 Steenrod algebra `𝒜` (`SteenrodAlgebra`) as the quotient of the
free associative `𝔽₂`-algebra `FreeAlgebra (ZMod 2) ℕ` by `Sq⁰ = 1` and all Adem relations
for `0 < a < 2 * b`. Establishes:

1. Universal property `steenrodLift`, `sqGen_zero`, `steenrodAlgebra_adem_relation`, and
   low-degree Adem specializations.
2. Natural-number degree grading `steenrodDeg`, degree projections `degProj`, independence
   `steenrodDeg_iSupIndep`, and `GradedAlgebra steenrodDeg`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-! ### Part 1: Quotient Construction and Adem Relations -/

/-- The free associative `𝔽₂`-algebra on generators `ℕ`. -/
abbrev FreeSteenrod := FreeAlgebra (ZMod 2) ℕ

/-- The `n`-th generator in the free associative `𝔽₂`-algebra on `ℕ`. -/
def freeSq (n : ℕ) : FreeSteenrod := FreeAlgebra.ι (ZMod 2) n

/-- The right-hand side of the Adem relation for `Sq^a Sq^b` in `FreeSteenrod`. -/
def ademRHS (a b : ℕ) : FreeSteenrod :=
  ∑ c ∈ Finset.range (a / 2 + 1),
    (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (freeSq (a + b - c) * freeSq c)

/-- Defining relations for the mod-2 Steenrod algebra: `Sq⁰ = 1` and all Adem relations
for `0 < a < 2 * b`. -/
inductive SteenrodRel : FreeSteenrod → FreeSteenrod → Prop
  | sq_zero : SteenrodRel (freeSq 0) 1
  | adem (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
      SteenrodRel (freeSq a * freeSq b) (ademRHS a b)

/-- The full mod-2 Steenrod algebra `𝒜 = FreeAlgebra (ZMod 2) ℕ / ⟨Sq⁰ - 1, Adem⟩`. -/
abbrev SteenrodAlgebra := RingQuot SteenrodRel

/-- Canonical quotient algebra homomorphism `FreeSteenrod →ₐ[ZMod 2] SteenrodAlgebra`. -/
def steenrodMk : FreeSteenrod →ₐ[ZMod 2] SteenrodAlgebra :=
  RingQuot.mkAlgHom (ZMod 2) SteenrodRel

/-- The `n`-th Steenrod square generator `Sqⁿ ∈ 𝒜`. -/
def sqGen (n : ℕ) : SteenrodAlgebra := steenrodMk (freeSq n)

theorem sqGen_zero : sqGen 0 = 1 :=
  (RingQuot.mkAlgHom_rel (ZMod 2) SteenrodRel.sq_zero).trans (map_one _)

theorem steenrodAlgebra_adem_relation (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
    sqGen a * sqGen b =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (sqGen (a + b - c) * sqGen c) := by
  have hrel : steenrodMk (freeSq a * freeSq b) = steenrodMk (ademRHS a b) :=
    RingQuot.mkAlgHom_rel (ZMod 2) (SteenrodRel.adem a b ha hab)
  simpa [sqGen, ademRHS, map_mul, map_sum, map_smul] using hrel

theorem steenrodAlgebra_adem_sub (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
    sqGen a * sqGen b -
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (sqGen (a + b - c) * sqGen c) = 0 :=
  sub_eq_zero.mpr (steenrodAlgebra_adem_relation a b ha hab)

/-- Universal property of `SteenrodAlgebra`: an `𝔽₂`-algebra homomorphism out of `𝒜` is
determined by images of `Sqⁿ` satisfying `Sq⁰ = 1` and all Adem relations. -/
def steenrodLift {A : Type*} [Semiring A] [Algebra (ZMod 2) A] (f : ℕ → A)
    (h0 : f 0 = 1)
    (hadem : ∀ a b, 0 < a → a < 2 * b →
      f a * f b = ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (f (a + b - c) * f c)) :
    SteenrodAlgebra →ₐ[ZMod 2] A :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) f, by
      intro x y hxy
      cases hxy with
      | sq_zero => simp [freeSq, h0]
      | adem a b ha hab =>
        simp only [freeSq, ademRHS, map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
        exact hadem a b ha hab⟩

@[simp] theorem steenrodLift_sqGen {A : Type*} [Semiring A] [Algebra (ZMod 2) A] (f : ℕ → A)
    (h0 : f 0 = 1)
    (hadem : ∀ a b, 0 < a → a < 2 * b →
      f a * f b = ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (f (a + b - c) * f c))
    (n : ℕ) : steenrodLift f h0 hadem (sqGen n) = f n := by
  simp [steenrodLift, sqGen, steenrodMk, freeSq]

theorem steenrod_algHom_ext {A : Type*} [Semiring A] [Algebra (ZMod 2) A]
    {φ ψ : SteenrodAlgebra →ₐ[ZMod 2] A} (h : ∀ n, φ (sqGen n) = ψ (sqGen n)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext n
  exact h n

lemma zmod2_add_self_mod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h : (1 : ZMod 2) • v + (1 : ZMod 2) • v = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
  rw [one_smul] at h
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, h2, zero_smul]

/-! ### Low-Degree Adem Specializations -/

theorem sqGen_one_mul_one : sqGen 1 * sqGen 1 = 0 := by
  rw [steenrodAlgebra_adem_relation 1 1 (by omega) (by omega)]
  simp

theorem sqGen_one_mul_two : sqGen 1 * sqGen 2 = sqGen 3 := by
  rw [steenrodAlgebra_adem_relation 1 2 (by omega) (by omega)]
  simp [sqGen_zero]

theorem sqGen_two_mul_two : sqGen 2 * sqGen 2 = sqGen 3 * sqGen 1 := by
  rw [steenrodAlgebra_adem_relation 2 2 (by omega) (by omega)]
  simp [Finset.sum_range_succ]

theorem sqGen_two_mul_three : sqGen 2 * sqGen 3 = sqGen 5 + sqGen 4 * sqGen 1 := by
  rw [steenrodAlgebra_adem_relation 2 3 (by omega) (by omega)]
  simp [Finset.sum_range_succ, sqGen_zero]

theorem sqGen_three_mul_three : sqGen 3 * sqGen 3 = sqGen 5 * sqGen 1 := by
  rw [steenrodAlgebra_adem_relation 3 3 (by omega) (by omega)]
  simp [Finset.sum_range_succ]

theorem sqGen_one_mul_four : sqGen 1 * sqGen 4 = sqGen 5 := by
  rw [steenrodAlgebra_adem_relation 1 4 (by omega) (by omega)]
  simp only [Nat.reduceDiv, zero_add, Finset.sum_range_one, Nat.sub_zero,
    Nat.reduceSub, Nat.mul_zero, Nat.reduceAdd, sqGen_zero, mul_one]
  have h3 : ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 := by decide
  rw [h3, one_smul]

theorem sqGen_one_mul_five : sqGen 1 * sqGen 5 = 0 := by
  rw [steenrodAlgebra_adem_relation 1 5 (by omega) (by omega)]
  simp only [Nat.reduceDiv, zero_add, Finset.sum_range_one, Nat.sub_zero,
    Nat.reduceSub, Nat.mul_zero, Nat.reduceAdd, sqGen_zero, mul_one]
  have h4 : ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 := by decide
  rw [h4, zero_smul]

theorem sqGen_two_mul_two_eq_sq1_sq2_sq1 :
    sqGen 2 * sqGen 2 = sqGen 1 * sqGen 2 * sqGen 1 := by
  rw [sqGen_two_mul_two, sqGen_one_mul_two]

/-! ### Part 2: Monomials and Natural-Number Grading -/

/-- Product `Sq^{i₁} Sq^{i₂} ⋯ Sq^{iₖ}` of Steenrod squares along a list `I`. -/
def sqMonomial : List ℕ → SteenrodAlgebra
  | [] => 1
  | a :: L => sqGen a * sqMonomial L

@[simp] lemma sqMonomial_nil : sqMonomial [] = 1 := rfl
@[simp] lemma sqMonomial_cons (a : ℕ) (L : List ℕ) : sqMonomial (a :: L) = sqGen a * sqMonomial L := rfl
@[simp] lemma sqMonomial_singleton (a : ℕ) : sqMonomial [a] = sqGen a := by simp

lemma sqMonomial_append (I J : List ℕ) :
    sqMonomial (I ++ J) = sqMonomial I * sqMonomial J := by
  induction I with
  | nil => simp
  | cons a L ih => simp [ih, mul_assoc]

/-- The homogeneous degree-`d` subspace `𝒜_d ⊆ 𝒜`, spanned by monomials of total degree `d`. -/
def steenrodDeg (d : ℕ) : Submodule (ZMod 2) SteenrodAlgebra :=
  Submodule.span (ZMod 2) {x | ∃ I : List ℕ, I.sum = d ∧ sqMonomial I = x}

lemma sqMonomial_mem_steenrodDeg (I : List ℕ) : sqMonomial I ∈ steenrodDeg I.sum :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

lemma sqGen_mem_steenrodDeg (n : ℕ) : sqGen n ∈ steenrodDeg n := by
  simpa using sqMonomial_mem_steenrodDeg [n]

lemma one_mem_steenrodDeg : (1 : SteenrodAlgebra) ∈ steenrodDeg 0 :=
  sqMonomial_mem_steenrodDeg []

lemma mul_mem_steenrodDeg {d₁ d₂ : ℕ} {x y : SteenrodAlgebra}
    (hx : x ∈ steenrodDeg d₁) (hy : y ∈ steenrodDeg d₂) :
    x * y ∈ steenrodDeg (d₁ + d₂) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨I, rfl, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨J, rfl, rfl⟩
      rw [← sqMonomial_append, ← List.sum_append]
      exact sqMonomial_mem_steenrodDeg (I ++ J)
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul r y _ ih => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul r x _ ih => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r ih

instance : SetLike.GradedMonoid steenrodDeg where
  one_mem := one_mem_steenrodDeg
  mul_mem _ _ _ _ hx hy := mul_mem_steenrodDeg hx hy

/-- Grading shift algebra homomorphism `𝒜 →ₐ 𝒜 ⊗ 𝔽₂[t]` sending `Sqⁿ ↦ Sqⁿ ⊗ tⁿ`. -/
noncomputable def gradeShift :
    SteenrodAlgebra →ₐ[ZMod 2] TensorProduct (ZMod 2) SteenrodAlgebra (Polynomial (ZMod 2)) :=
  steenrodLift (fun n => sqGen n ⊗ₜ[ZMod 2] (Polynomial.X ^ n))
    (by simp [sqGen_zero]; rfl)
    (fun a b ha hab => by
      have hexp : ∀ c ∈ Finset.range (a / 2 + 1), a + b - c + c = a + b := by
        intro c hc
        rw [Finset.mem_range] at hc
        omega
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← pow_add, steenrodAlgebra_adem_relation a b ha hab]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← pow_add, hexp c hc, TensorProduct.smul_tmul'])

lemma gradeShift_sqMonomial (I : List ℕ) :
    gradeShift (sqMonomial I) = sqMonomial I ⊗ₜ[ZMod 2] (Polynomial.X ^ I.sum) := by
  induction I with
  | nil => simp [gradeShift]; rfl
  | cons a L ih =>
    simp only [sqMonomial_cons, map_mul, gradeShift, steenrodLift_sqGen] at ih ⊢
    rw [ih, Algebra.TensorProduct.tmul_mul_tmul, ← pow_add, List.sum_cons]

/-- Homogeneous degree-`d` projection `𝒜 →ₗ[ZMod 2] 𝒜`. -/
noncomputable def degProj (d : ℕ) : SteenrodAlgebra →ₗ[ZMod 2] SteenrodAlgebra :=
  (TensorProduct.rid (ZMod 2) SteenrodAlgebra).toLinearMap.comp
    ((LinearMap.lTensor SteenrodAlgebra (Polynomial.lcoeff (ZMod 2) d)).comp
      gradeShift.toLinearMap)

lemma degProj_sqMonomial (d : ℕ) (I : List ℕ) :
    degProj d (sqMonomial I) = if I.sum = d then sqMonomial I else 0 := by
  simp only [degProj, LinearMap.comp_apply, AlgHom.toLinearMap_apply, gradeShift_sqMonomial,
    LinearMap.lTensor_tmul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  by_cases h : I.sum = d
  · rw [if_pos h.symm, if_pos h, one_smul]
  · rw [if_neg (Ne.symm h), if_neg h, zero_smul]

lemma degProj_of_mem_steenrodDeg {k d : ℕ} {x : SteenrodAlgebra} (hx : x ∈ steenrodDeg k) :
    degProj d x = if k = d then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨I, rfl, rfl⟩
    exact degProj_sqMonomial d I
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add, ihx, ihy]
    split_ifs <;> simp
  | smul r x _ ih =>
    rw [map_smul, ih]
    split_ifs <;> simp

lemma iSup_steenrodDeg_eq_top : ⨆ d : ℕ, steenrodDeg d = ⊤ := by
  have hmul : ∀ u ∈ (⨆ d : ℕ, steenrodDeg d), ∀ v ∈ (⨆ d : ℕ, steenrodDeg d),
      u * v ∈ (⨆ d : ℕ, steenrodDeg d) := by
    intro u hu
    induction hu using Submodule.iSup_induction' with
    | mem d₁ u hu =>
      intro v hv
      induction hv using Submodule.iSup_induction' with
      | mem d₂ v hv => exact Submodule.mem_iSup_of_mem (d₁ + d₂) (mul_mem_steenrodDeg hu hv)
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | zero => intro _ _; simp
    | add u₁ u₂ _ _ ih₁ ih₂ => intro v hv; rw [add_mul]; exact add_mem (ih₁ v hv) (ih₂ v hv)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ r one_mem_steenrodDeg)
  | grade1 n =>
    exact Submodule.mem_iSup_of_mem n (sqGen_mem_steenrodDeg n)
  | mul a b iha ihb =>
    rw [map_mul]; exact hmul _ (iha trivial) _ (ihb trivial)
  | add a b iha ihb =>
    rw [map_add]; exact add_mem (iha trivial) (ihb trivial)

lemma degProj_mem_steenrodDeg (d : ℕ) (x : SteenrodAlgebra) : degProj d x ∈ steenrodDeg d := by
  have hx : x ∈ ⨆ k : ℕ, steenrodDeg k := by rw [iSup_steenrodDeg_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem k u hu =>
    rw [degProj_of_mem_steenrodDeg hu]
    split_ifs with hkd
    · subst hkd; exact hu
    · exact zero_mem _
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂

lemma steenrodDeg_iSupIndep : iSupIndep steenrodDeg := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hxi hxj
  have h1 : degProj i x = x := by rw [degProj_of_mem_steenrodDeg hxi, if_pos rfl]
  have h2 : ∀ y ∈ ⨆ (j : ℕ) (_ : j ≠ i), steenrodDeg j, degProj i y = 0 := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem j u hu =>
      induction hu using Submodule.iSup_induction' with
      | mem hji u hu => rw [degProj_of_mem_steenrodDeg hu, if_neg hji]
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  exact h1.symm.trans (h2 x hxj)

/-- `SteenrodAlgebra` is the internal direct sum `⨁_{d : ℕ} steenrodDeg d`. -/
theorem steenrodDeg_isInternal : DirectSum.IsInternal steenrodDeg :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top steenrodDeg).mpr
    ⟨steenrodDeg_iSupIndep, iSup_steenrodDeg_eq_top⟩

/-- Direct-sum decomposition `𝒜 = ⨁_{d : ℕ} 𝒜_d` making `SteenrodAlgebra` an `ℕ`-graded algebra. -/
noncomputable instance steenrodDeg_decomposition : DirectSum.Decomposition steenrodDeg :=
  DirectSum.IsInternal.chooseDecomposition steenrodDeg steenrodDeg_isInternal

noncomputable instance steenrodDeg_gradedAlgebra : GradedAlgebra steenrodDeg where
  one_mem := one_mem_steenrodDeg
  mul_mem _ _ _ _ hx hy := mul_mem_steenrodDeg hx hy
  decompose' := steenrodDeg_decomposition.decompose'
  left_inv := steenrodDeg_decomposition.left_inv
  right_inv := steenrodDeg_decomposition.right_inv

end SymmetryPhysics.Topology.GeometricBordism
