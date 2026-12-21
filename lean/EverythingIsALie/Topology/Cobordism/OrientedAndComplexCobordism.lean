/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.WuManifoldAndHigherCobordism
import EverythingIsALie.Topology.Cobordism.Spin8ManifoldsAndRokhlin

/-!
# Oriented Cobordism `Ω_d^{SO}` (`d = 1..8`) and Milnor–Novikov Complex Cobordism `Ω_{2k}^U`

1. **Universal Oriented (`w₁ = 0`) Stiefel–Whitney Classification (`d = 1..7`):**
   Complete vanishing in `d ∈ {1, 2, 3, 6, 7}`; 1D subspaces spanned by `ℂℙ²` (`d = 4`, `w₄ = w₂²`)
   and oriented `W⁵ = SU(3)/SO(3)` / `P(1, 2)` (`d = 5`, `w₂ w₃`), with non-orientable contrasts.
2. **Oriented `4D` and `8D` Pontryagin–Signature Lattices (`Ω₄^{SO} ≅ ℤ`, `Ω₈^{SO} ≅ ℤ ⊕ ℤ`):**
   4D generator `ℂℙ²` (`p₁ = 3, σ = 1`); 8D benchmarks `ℂℙ⁴` `(25, 10; 1)`, `ℂℙ² × ℂℙ²` `(18, 9; 1)`
   (from `prod_4d_multiplicativity_from_mulSeq`), and `ℍℙ²` `(4, 7; 1)`. Unimodular `(ℂℙ⁴, ℂℙ² × ℂℙ²)`
   basis (`det = 45` on `(p₁², p₂)`, `det = 1` on `(p₂, σ)`), decompositions of `[ℍℙ²]`, `[B⁸]`,
   `[K3 × K3]`, and index `[Ω₈^{SO} : Ω₈^{Spin}] = 128`.
3. **Milnor–Novikov Complex Cobordism `Ω_{2k}^U` (`k = 1, 2, 3`) & Milnor Hypersurfaces `H_{i, j}`:**
   Newton power-sum genus `s_k` (`s₁, s₂, s₃` Newton identities, Whitney additivity, product vanishing),
   closed forms `s_k(ℂℙ^k) = k + 1` and adjunction derivation of `s_{i+j-1}(H_{i, j})` in `ℤ[a, b]`
   (`-(Nat.choose (i + j) i : ℤ)` for `i, j ≥ 2`, `0` for `i = 1, j ≥ 2`, `2` for `i = j = 1`),
   Milnor's primitivity criterion (`k = 1..5` + all primes `p`), adjunction/product Chern numbers,
   and exact unimodular Chern-number bases of `Ω₂^U`, `Ω₄^U`, and `Ω₆^U`.
-/

namespace EverythingIsALie.Topology.OrientedComplexCobordism

open PowerSeries EverythingIsALie.Topology.WuAdemCobordism EverythingIsALie.Topology.Spin8Bordism
open EverythingIsALie.Topology.Hirzebruch
open scoped BigOperators

/-! ### Part 1: Universal Oriented (`w₁ = 0`) Stiefel–Whitney Classification (`d = 1..7`) -/

/-- Oriented 4D Stiefel–Whitney subspace (`w₄ = w₂²`, `w₁w₃ = w₁²w₂ = w₁⁴ = 0`). -/
def orientedSWSubspace4 : Submodule (ZMod 2) (Fin 5 → ZMod 2) where
  carrier := {v | v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 0 = v 2}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' {_ _} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
    by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
  smul_mem' _ {_} hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2]⟩

theorem orientedSWSubspace4_le : orientedSWSubspace4 ≤ swSubspace4 := fun v hv =>
  ⟨hv.1, hv.2.1, by
    have h2 : ∀ a : ZMod 2, a + a + 0 = 0 := by decide
    rw [hv.2.2.2, hv.2.2.1]; exact h2 (v 2)⟩

theorem oriented_swVector2_eq_zero (M : PoincareSteenrodManifold 2) (h1 : M.w 1 = 0) :
    swVector2 M = 0 := by
  have hw2 : M.w 2 = 0 := by rw [M.sw_relations_dim2.1, h1]; simp
  ext i; fin_cases i <;> simp [swVector2, h1, hw2]

theorem oriented_swVector4_mem (M : PoincareSteenrodManifold 4) (h1 : M.w 1 = 0) :
    swVector4 M ∈ orientedSWSubspace4 := by
  have hrel := M.sw_relations_dim4
  have h4 : M.evalTop (M.w 1 ^ 4) = 0 := by simp [h1]
  have hsum : M.evalTop (M.w 4) + M.evalTop (M.w 2 ^ 2) = 0 := by
    have h := hrel.2.2; rw [map_add, map_add, h4, add_zero] at h; exact h
  have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact ⟨hrel.1, hrel.2.1, h4, hz _ _ hsum⟩

theorem orientedSWSubspace4_span_and_finrank :
    (cpManifold 2).w 1 = 0 ∧
    Submodule.span (ZMod 2) {swVector4 (cpManifold 2)} = orientedSWSubspace4 ∧
    Module.finrank (ZMod 2) orientedSWSubspace4 = 1 ∧
    swVector4 (rpManifold 4) ∉ orientedSWSubspace4 ∧
    (cpManifold 2).evalTop ((cpManifold 2).w 2 ^ 2) = ((1 : ℤ) : ZMod 2) := by
  have hw1 : (cpManifold 2).w 1 = 0 := by rw [(cpManifold 2).w_one]; rfl
  have hspan : Submodule.span (ZMod 2) {swVector4 (cpManifold 2)} = orientedSWSubspace4 := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv => by
      rcases hv with rfl; exact oriented_swVector4_mem _ hw1) ?_
    intro v hv; rw [Submodule.mem_span_singleton]; refine ⟨v 2, ?_⟩
    rw [cpManifold2_sw4]; ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  have heq : orientedSWSubspace4 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun x => ![x.1 2], map_add' := fun _ _ => by ext i; fin_cases i; rfl,
      map_smul' := fun _ _ => by ext i; fin_cases i; rfl,
      invFun := fun c => ⟨![c 0, 0, c 0, 0, 0], ⟨rfl, rfl, rfl, rfl⟩⟩,
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]),
      right_inv := fun c => by ext i; fin_cases i; rfl }
  have hrp : swVector4 (rpManifold 4) ∉ orientedSWSubspace4 := fun hmem => by
    have h4 : swVector4 (rpManifold 4) 4 = 0 := hmem.2.2.1
    rw [rpManifold_sw4] at h4; exact (by decide : (1 : ZMod 2) ≠ 0) h4
  exact ⟨hw1, hspan, by rw [heq.finrank_eq, Module.finrank_fin_fun], hrp, congrFun cpManifold2_sw4 2⟩

/-- Every orientable 6-manifold (`w₁ = 0`) has all 11 Stiefel–Whitney numbers zero (`Ω₆^{SO} = 0`). -/
theorem oriented_swVector6_eq_zero (M : PoincareSteenrodManifold 6) (h1 : M.w 1 = 0) :
    swVector6 M = 0 := by
  have hv1 : M.v 1 = 0 := by rw [← M.w_one, h1]
  have hw6 : M.evalTop (M.w 6) = 0 := by rw [← M.sw_relations_dim6.1, h1, zero_mul, map_zero]
  have hw3sq : M.evalTop (M.w 3 ^ 2) = 0 := by
    rw [← M.sq_self (M.w_mem_homog 3), ← M.adem_1_2,
      M.wu_duality (by decide : 1 ≤ 6) (M.sq_mem_homog (i := 2) (M.w_mem_homog 3)),
      hv1, zero_mul, map_zero]
  rw [swVector6_eq_of_three M hw6 (b := 0) (by simp [h1]) hw3sq]; ext i; fin_cases i <;> rfl

/-- Every orientable 7-manifold (`w₁ = 0`) has all 15 Stiefel–Whitney numbers zero (`Ω₇^{SO} = 0`). -/
theorem oriented_swVector7_eq_zero (M : PoincareSteenrodManifold 7) (h1 : M.w 1 = 0) :
    swVector7 M = 0 := by
  have hw25 : M.evalTop (M.w 2 * M.w 5) = 0 := by
    rw [← M.sw_relations_dim7.2.2.2.2.2.2.2.2.2.2.2.2.1, h1, zero_mul, zero_mul, map_zero]
  rw [swVector7_eq_of_w2w5 M hw25]; ext i; fin_cases i <;> rfl

/-- **Universal Oriented (`w₁ = 0`) Stiefel–Whitney Classification Across `d = 1..7`.** -/
theorem oriented_sw_classification_dim1_to_7 :
    (∀ M : PoincareSteenrodManifold 1, M.w 1 = 0 → swVector1 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 2, M.w 1 = 0 → swVector2 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 3, M.w 1 = 0 → swVector3 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 4, M.w 1 = 0 → swVector4 M ∈ orientedSWSubspace4) ∧
    (Module.finrank (ZMod 2) orientedSWSubspace4 = 1 ∧
      Submodule.span (ZMod 2) {swVector4 (cpManifold 2)} = orientedSWSubspace4) ∧
    (∀ M : PoincareSteenrodManifold 5, M.w 1 = 0 → swVector5 M ∈ swSubspace5) ∧
    (Module.finrank (ZMod 2) swSubspace5 = 1 ∧ wuManifold5.w 1 = 0 ∧ doldManifold12.w 1 = 0 ∧
      Submodule.span (ZMod 2) {swVector5 wuManifold5} = swSubspace5) ∧
    (∀ M : PoincareSteenrodManifold 6, M.w 1 = 0 → swVector6 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 7, M.w 1 = 0 → swVector7 M = 0) ∧
    (swVector6 (rpManifold 6) ≠ 0 ∧ swVector7 (prodRPManifold doldManifold12 2) ≠ 0) := by
  have h5span : Submodule.span (ZMod 2) {swVector5 wuManifold5} = swSubspace5 := by
    rw [wuManifold5_sw_classes.2.2.2.2.2.2.2.2.2]; exact swSubspace5_span_and_finrank.1
  have hrp6 : swVector6 (rpManifold 6) ≠ 0 := fun h =>
    (by decide : (1 : ZMod 2) ≠ 0) ((congrFun rpManifold_sw6 0).symm.trans (congrFun h 0))
  have hrp7 : swVector7 (prodRPManifold doldManifold12 2) ≠ 0 := fun h =>
    (by decide : (1 : ZMod 2) ≠ 0)
      ((congrFun swSubspace7_generators_and_finrank.1 2).symm.trans (congrFun h 2))
  exact ⟨fun M _ => swVector1_eq_zero M, oriented_swVector2_eq_zero,
    fun M _ => swVector3_eq_zero M, oriented_swVector4_mem,
    ⟨orientedSWSubspace4_span_and_finrank.2.2.1, orientedSWSubspace4_span_and_finrank.2.1⟩,
    fun M _ => swVector5_mem M,
    ⟨swSubspace5_span_and_finrank.2, wuManifold5_sw_classes.2.1,
      doldManifold12_sw_classes.2.1, h5span⟩,
    oriented_swVector6_eq_zero, oriented_swVector7_eq_zero, ⟨hrp6, hrp7⟩⟩

/-! ### Part 2: Oriented `4D` and `8D` Pontryagin–Signature Lattices (`Ω₄^{SO} ≅ ℤ`, `Ω₈^{SO} ≅ ℤ ⊕ ℤ`) -/

noncomputable section

/-- Pontryagin `(p₁², p₂)` matrix of `(ℂℙ⁴, ℂℙ² × ℂℙ²)`, unimodular `(p₂, σ)` basis matrix, and
change-of-basis matrix from `Ω₈^{Spin}` (`ℍℙ², B⁸`) into `Ω₈^{SO}` (`ℂℙ⁴, ℂℙ² × ℂℙ²`). -/
def oriented8PontryaginMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![25, 10; 18, 9]
def oriented8BasisMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![10, 1; 9, 1]
def spin8IntoOriented8Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 3; 128, -128]

/-- **First-Principles `ℂℙ² × ℂℙ²` Pontryagin Classes and Signature:**
From `prod_4d_multiplicativity_from_mulSeq`, yields `p₁ = 3(h₁² + h₂²)`, `p₁² = 18 h₁² h₂²`,
`p₂ = 9 h₁² h₂²`, and `L₂ = h₁² h₂²` (`(p₁², p₂, σ) = (18, 9, 1)`). -/
theorem cp2_prod_cp2_pontryagin_and_signature {R : Type*} [CommRing R] [Algebra ℚ R]
    (h1 h2 : R) (hh1 : h1 ^ 3 = 0) (hh2 : h2 ^ 3 = 0) :
    let xs : List R := [h1, h1, h1]; let ys : List R := [h2, h2, h2]
    pontryaginClass 1 (xs ++ ys) = 3 * h1 ^ 2 + 3 * h2 ^ 2 ∧
    (pontryaginClass 1 (xs ++ ys)) ^ 2 = 18 * (h1 ^ 2 * h2 ^ 2) ∧
    pontryaginClass 2 (xs ++ ys) = 9 * (h1 ^ 2 * h2 ^ 2) ∧
    coeff 4 (mulSeq Q_L (xs ++ ys)) = h1 ^ 2 * h2 ^ 2 := by
  intro xs ys
  have hp := pontryaginClass_cons_succ (R := R)
  have hp0 : ∀ k, pontryaginClass (k + 1) ([] : List R) = 0 := fun k => by
    simp [pontryaginClass, totalPontryagin, totalChern, coeff_one]
  have h1_4 : h1 ^ 4 = 0 := by rw [show h1 ^ 4 = h1 ^ 3 * h1 by ring, hh1, zero_mul]
  have h2_4 : h2 ^ 4 = 0 := by rw [show h2 ^ 4 = h2 ^ 3 * h2 by ring, hh2, zero_mul]
  have hx1 : pontryaginClass 1 xs = 3 * h1 ^ 2 := by simp [xs, hp, hp0]; ring
  have hy1 : pontryaginClass 1 ys = 3 * h2 ^ 2 := by simp [ys, hp, hp0]; ring
  have hx2 : pontryaginClass 2 xs = 0 := by
    simp only [xs, hp, hp0, pontryaginClass_zero, mul_one, mul_zero, add_zero]
    rw [show h1 ^ 2 * (h1 ^ 2 + h1 ^ 2) + h1 ^ 2 * h1 ^ 2 = 3 * h1 ^ 4 by ring, h1_4, mul_zero]
  have hy2 : pontryaginClass 2 ys = 0 := by
    simp only [ys, hp, hp0, pontryaginClass_zero, mul_one, mul_zero, add_zero]
    rw [show h2 ^ 2 * (h2 ^ 2 + h2 ^ 2) + h2 ^ 2 * h2 ^ 2 = 3 * h2 ^ 4 by ring, h2_4, mul_zero]
  have hprod := prod_4d_multiplicativity_from_mulSeq xs ys
    (by rw [hx1, show (3 * h1 ^ 2) ^ 2 = 9 * h1 ^ 4 by ring, h1_4, mul_zero]) hx2
    (by rw [hy1, show (3 * h2 ^ 2) ^ 2 = 9 * h2 ^ 4 by ring, h2_4, mul_zero]) hy2
  have h3inv : algebraMap ℚ R (1 / 3) * 3 = 1 := by
    rw [show (3 : R) = algebraMap ℚ R 3 by rw [map_ofNat], ← map_mul]; norm_num
  refine ⟨by rw [hprod.1, hx1, hy1], by rw [hprod.2.1, hx1, hy1]; ring,
    by rw [hprod.2.2.1, hx1, hy1]; ring, ?_⟩
  rw [hprod.2.2.2.1, hx1, hy1]; simp only [LPoly1, Algebra.smul_def]
  calc algebraMap ℚ R (1 / 3) * (3 * h1 ^ 2) * (algebraMap ℚ R (1 / 3) * (3 * h2 ^ 2))
      = (algebraMap ℚ R (1 / 3) * 3) * (algebraMap ℚ R (1 / 3) * 3) * (h1 ^ 2 * h2 ^ 2) := by ring
    _ = h1 ^ 2 * h2 ^ 2 := by rw [h3inv]; ring

/-- **Oriented `4D` and `8D` Pontryagin–Signature Lattice Theorem (`Ω₄^{SO} ≅ ℤ`, `Ω₈^{SO} ≅ ℤ ⊕ ℤ`).** -/
theorem oriented_4d_8d_pontryagin_lattices :
    (pontryaginClass 1 (cpnRoots 2) = 3 ∧ LPoly1 (3 : ℚ) = 1 ∧
      ∀ p1 sigma : ℤ, LPoly1 (p1 : ℚ) = (sigma : ℚ) ↔ p1 = 3 * sigma) ∧
    (spin8Sigma 25 10 = 1 ∧ spin8Sigma 18 9 = 1 ∧ spin8Sigma 4 7 = 1 ∧
      spin8Sigma 896 128 = 0 ∧ spin8Sigma 4608 2304 = 256) ∧
    (oriented8PontryaginMatrix.det = 45 ∧ oriented8BasisMatrix.det = 1 ∧
      spin8IntoOriented8Matrix.det = -128) ∧
    (∀ p1sq p2 sigma : ℤ, spin8Sigma (p1sq : ℚ) (p2 : ℚ) = (sigma : ℚ) ↔
        (p1sq = 7 * p2 - 45 * sigma ∧ p1sq ≡ 7 * p2 [ZMOD 45])) ∧
    (∀ p1sq p2 sigma : ℤ, spin8Sigma (p1sq : ℚ) (p2 : ℚ) = (sigma : ℚ) →
        ∃! ab : ℤ × ℤ, 25 * ab.1 + 18 * ab.2 = p1sq ∧ 10 * ab.1 + 9 * ab.2 = p2 ∧
          ab.1 + ab.2 = sigma) ∧
    ((-2 : ℤ) * 25 + 3 * 18 = 4 ∧ (-2 : ℤ) * 10 + 3 * 9 = 7 ∧ (-2 : ℤ) + 3 = 1) ∧
    ((128 : ℤ) * 25 + (-128) * 18 = 896 ∧ (128 : ℤ) * 10 + (-128) * 9 = 128 ∧
      (128 : ℤ) + (-128) = 0) ∧
    ((0 : ℤ) * 25 + 256 * 18 = 4608 ∧ (0 : ℤ) * 10 + 256 * 9 = 2304 ∧ (0 : ℤ) + 256 = 256) := by
  have hp := pontryaginClass_cons_succ (R := ℚ)
  have hp0 : ∀ k, pontryaginClass (k + 1) ([] : List ℚ) = 0 := fun k => by
    simp [pontryaginClass, totalPontryagin, totalChern, coeff_one]
  have h8iff : ∀ p1sq p2 sigma : ℤ, spin8Sigma (p1sq : ℚ) (p2 : ℚ) = (sigma : ℚ) ↔
        (p1sq = 7 * p2 - 45 * sigma ∧ p1sq ≡ 7 * p2 [ZMOD 45]) := fun p1sq p2 sigma => by
    refine ⟨fun h => ?_, fun ⟨heq, _⟩ => by rw [heq]; simp only [spin8Sigma]; push_cast; ring⟩
    simp only [spin8Sigma] at h
    have heq : p1sq = 7 * p2 - 45 * sigma := by
      exact_mod_cast (show (p1sq : ℚ) = ((7 * p2 - 45 * sigma : ℤ) : ℚ) by push_cast; linarith)
    exact ⟨heq, Int.modEq_iff_dvd.mpr ⟨sigma, by omega⟩⟩
  refine ⟨⟨by simp [cpnRoots, hp, hp0]; norm_num, by simp [LPoly1], fun p1 sigma =>
      ⟨fun h => by simp only [LPoly1, smul_eq_mul] at h; exact_mod_cast (show (p1 : ℚ) = ((3 * sigma : ℤ) : ℚ) by push_cast; linarith),
       fun h => by rw [h]; simp only [LPoly1, smul_eq_mul]; push_cast; ring⟩⟩,
    by simp [spin8Sigma]; norm_num,
    ⟨by simp [oriented8PontryaginMatrix, Matrix.det_fin_two_of],
     by simp [oriented8BasisMatrix, Matrix.det_fin_two_of],
     by simp [spin8IntoOriented8Matrix, Matrix.det_fin_two_of]⟩,
    h8iff, fun p1sq p2 sigma h => by
      have hp1 := ((h8iff p1sq p2 sigma).mp h).1
      exact ⟨(p2 - 9 * sigma, 10 * sigma - p2), ⟨by omega, by omega, by omega⟩,
        fun ⟨a, b⟩ ⟨_, h2, h3⟩ => by ext <;> dsimp only <;> omega⟩,
    by norm_num, by norm_num, by norm_num⟩

/-! ### Part 3: Milnor–Novikov Complex Cobordism `Ω_{2k}^U` & Milnor Hypersurfaces `H_{i, j}` -/

/-- **Milnor Power-Sum Symmetric Polynomial (`s_k`):** `∑_{x ∈ xs} x^k` for Chern roots `xs`. -/
def milnorPowerSum {R : Type*} [Semiring R] (k : ℕ) (xs : List R) : R := (xs.map (· ^ k)).sum

@[simp] theorem milnorPowerSum_nil {R : Type*} [Semiring R] (k : ℕ) :
    milnorPowerSum k ([] : List R) = 0 := rfl
@[simp] theorem milnorPowerSum_cons {R : Type*} [Semiring R] (k : ℕ) (a : R) (tl : List R) :
    milnorPowerSum k (a :: tl) = a ^ k + milnorPowerSum k tl := rfl
theorem milnorPowerSum_append {R : Type*} [Semiring R] (k : ℕ) (xs ys : List R) :
    milnorPowerSum k (xs ++ ys) = milnorPowerSum k xs + milnorPowerSum k ys := by
  simp [milnorPowerSum]

/-- **Newton's Identities (`s₁, s₂, s₃`):** `s₁ = c₁`, `s₂ = c₁² - 2 c₂`, `s₃ = c₁³ - 3 c₁ c₂ + 3 c₃`. -/
theorem milnorPowerSum_newton_123 {R : Type*} [CommRing R] [Algebra ℚ R] (xs : List R) :
    milnorPowerSum 1 xs = chernClass 1 xs ∧
    milnorPowerSum 2 xs = chernClass 1 xs ^ 2 - 2 * chernClass 2 xs ∧
    milnorPowerSum 3 xs =
      chernClass 1 xs ^ 3 - 3 * chernClass 1 xs * chernClass 2 xs + 3 * chernClass 3 xs := by
  induction xs with
  | nil => simp [milnorPowerSum, chernClass, totalChern, coeff_one]
  | cons a tl ih =>
    rcases ih with ⟨h1, h2, h3⟩
    have hc1 : chernClass 1 (a :: tl) = a + chernClass 1 tl := by
      rw [chernClass_cons_succ 0, chernClass_zero, mul_one]
    have hc2 := chernClass_cons_succ 1 a tl; have hc3 := chernClass_cons_succ 2 a tl
    exact ⟨by rw [milnorPowerSum_cons, h1, hc1, pow_one],
      by rw [milnorPowerSum_cons, h2, hc1, hc2]; ring,
      by rw [milnorPowerSum_cons, h3, hc1, hc2, hc3]; ring⟩

theorem milnorPowerSum_prod_eq_zero {R : Type*} [Semiring R] (k : ℕ) (xs ys : List R)
    (hx : milnorPowerSum k xs = 0) (hy : milnorPowerSum k ys = 0) :
    milnorPowerSum k (xs ++ ys) = 0 := by rw [milnorPowerSum_append, hx, hy, add_zero]

/-- Exact Milnor genus `s_k(ℂℙ^k)` (`= k + 1` for all `k`). -/
def milnorGenusCP (k : ℕ) : ℤ := milnorPowerSum k (List.replicate (k + 1) (1 : ℤ))
theorem milnorGenusCP_eq (k : ℕ) : milnorGenusCP k = (k + 1 : ℤ) := by
  simp [milnorGenusCP, milnorPowerSum]

/-- Bivariate polynomial ring `ℤ[a, b]` modeling `H^*(ℂℙ^i × ℂℙ^j; ℤ)` and top-class evaluation. -/
abbrev BiIntPoly := Polynomial (Polynomial ℤ)
def biA : BiIntPoly := Polynomial.X
def biB : BiIntPoly := Polynomial.C Polynomial.X
def evalBiTop (i j : ℕ) (f : BiIntPoly) : ℤ := (f.coeff i).coeff j
private def biMono (p q : ℕ) (c : ℤ) : BiIntPoly := biA ^ p * biB ^ q * Polynomial.C (Polynomial.C c)

private lemma evalBiTop_add (i j : ℕ) (f g : BiIntPoly) :
    evalBiTop i j (f + g) = evalBiTop i j f + evalBiTop i j g := by simp [evalBiTop]
private lemma evalBiTop_sub (i j : ℕ) (f g : BiIntPoly) :
    evalBiTop i j (f - g) = evalBiTop i j f - evalBiTop i j g := by simp [evalBiTop]

private lemma evalBiTop_monomial (i j p q : ℕ) (c : ℤ) :
    evalBiTop i j (biMono p q c) = if p = i ∧ q = j then c else 0 := by
  have h : biMono p q c = Polynomial.C (Polynomial.C c * Polynomial.X ^ q) * Polynomial.X ^ p := by
    rw [biMono, biA, biB, ← Polynomial.C_pow, mul_assoc, ← Polynomial.C_mul,
      mul_comm (Polynomial.X ^ p), mul_comm (Polynomial.X ^ q)]
  rw [evalBiTop, h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hpi : p = i
  · subst hpi; simp [Polynomial.coeff_X_pow, eq_comm]
  · simp [Ne.symm hpi, hpi]

private lemma evalBiTop_add_pow (i j : ℕ) :
    evalBiTop i j ((biA + biB) ^ (i + j)) = (Nat.choose (i + j) i : ℤ) := by
  rw [add_pow]
  have hsum : evalBiTop i j (∑ m ∈ Finset.range (i + j + 1),
      biA ^ m * biB ^ (i + j - m) * ((i + j).choose m : BiIntPoly)) =
      ∑ m ∈ Finset.range (i + j + 1),
        evalBiTop i j (biA ^ m * biB ^ (i + j - m) * ((i + j).choose m : BiIntPoly)) := by
    simp only [evalBiTop, Polynomial.finsetSum_coeff]
  rw [hsum, Finset.sum_eq_single i]
  · rw [show biA ^ i * biB ^ (i + j - i) * ((i + j).choose i : BiIntPoly) =
      biMono i (i + j - i) ((i + j).choose i : ℤ) by simp [biMono], evalBiTop_monomial]; simp
  · intro m _ hm
    rw [show biA ^ m * biB ^ (i + j - m) * ((i + j).choose m : BiIntPoly) =
      biMono m (i + j - m) ((i + j).choose m : ℤ) by simp [biMono],
      evalBiTop_monomial, if_neg (by intro h; exact hm h.1)]
  · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi

/-- **Milnor Genus of `H_{i, j} ⊂ ℂℙ^i × ℂℙ^j` (`dim_ℂ = i + j - 1`):**
Derived from adjunction `T(H_{i, j}) ⊕ O(1, 1) ≅ T(ℂℙ^i × ℂℙ^j)` evaluated against `a + b`. -/
def milnorGenusH (i j : ℕ) : ℤ :=
  evalBiTop i j
    ((milnorPowerSum (i + j - 1) (List.replicate (i + 1) biA ++ List.replicate (j + 1) biB) -
      milnorPowerSum (i + j - 1) [biA + biB]) * (biA + biB))

/-- **Exact Closed-Form Milnor Genus of `H_{i, j}` (`i, j ≥ 1`):**
Yields `-(Nat.choose (i + j) i : ℤ)` for all `i, j ≥ 2`, `0` for `i = 1, j ≥ 2`, and `2` for `i = j = 1`. -/
theorem milnorGenusH_closed_form :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      milnorGenusH i j =
        (if j = 1 then (i + 1 : ℤ) else 0) + (if i = 1 then (j + 1 : ℤ) else 0) -
          (Nat.choose (i + j) i : ℤ)) ∧
    (∀ i j : ℕ, 2 ≤ i → 2 ≤ j → milnorGenusH i j = -(Nat.choose (i + j) i : ℤ)) ∧
    (∀ j : ℕ, 2 ≤ j → milnorGenusH 1 j = 0) ∧
    (milnorGenusH 1 1 = 2 ∧ milnorGenusH 1 1 = milnorGenusCP 1) := by
  have hmain : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      milnorGenusH i j =
        (if j = 1 then (i + 1 : ℤ) else 0) + (if i = 1 then (j + 1 : ℤ) else 0) -
          (Nat.choose (i + j) i : ℤ) := fun i j hi hj => by
    unfold milnorGenusH
    have hs : milnorPowerSum (i + j - 1) (List.replicate (i + 1) biA ++ List.replicate (j + 1) biB) -
        milnorPowerSum (i + j - 1) [biA + biB] =
        Polynomial.C (Polynomial.C (i + 1 : ℤ)) * biA ^ (i + j - 1) +
        Polynomial.C (Polynomial.C (j + 1 : ℤ)) * biB ^ (i + j - 1) - (biA + biB) ^ (i + j - 1) := by
      simp [milnorPowerSum, map_add, map_natCast, add_mul]
    have hk : i + j - 1 + 1 = i + j := by omega
    have h1 : biA ^ (i + j - 1) * biA = biA ^ (i + j) := by rw [← pow_succ, hk]
    have h2 : biB ^ (i + j - 1) * biB = biB ^ (i + j) := by rw [← pow_succ, hk]
    have h3 : (biA + biB) ^ (i + j - 1) * (biA + biB) = (biA + biB) ^ (i + j) := by rw [← pow_succ, hk]
    rw [hs, show (Polynomial.C (Polynomial.C (i + 1 : ℤ)) * biA ^ (i + j - 1) +
        Polynomial.C (Polynomial.C (j + 1 : ℤ)) * biB ^ (i + j - 1) -
        (biA + biB) ^ (i + j - 1)) * (biA + biB) =
        biMono (i + j) 0 (i + 1) + biMono (i + j - 1) 1 (i + 1) +
        biMono 1 (i + j - 1) (j + 1) + biMono 0 (i + j) (j + 1) - (biA + biB) ^ (i + j) by
          simp only [biMono]; rw [← h1, ← h2, ← h3]; ring,
      evalBiTop_sub, evalBiTop_add, evalBiTop_add, evalBiTop_add, evalBiTop_monomial,
      evalBiTop_monomial, evalBiTop_monomial, evalBiTop_monomial, evalBiTop_add_pow]
    have hc0 : ¬ (i + j = i ∧ 0 = j) := by omega
    have hc1 : (i + j - 1 = i ∧ 1 = j) ↔ j = 1 := by omega
    have hc2 : (1 = i ∧ i + j - 1 = j) ↔ i = 1 := by omega
    have hc3 : ¬ (0 = i ∧ i + j = j) := by omega
    simp only [hc0, hc1, hc2, hc3, ↓reduceIte, zero_add, add_zero]
  refine ⟨hmain, fun i j hi hj => ?_, fun j hj => ?_, ?_⟩
  · rw [hmain i j (by omega) (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · rw [hmain 1 j le_rfl (by omega), if_neg (by omega), if_pos rfl, Nat.choose_one_right]; push_cast; ring
  · rw [hmain 1 1 le_rfl le_rfl, milnorGenusCP_eq]; norm_num

private lemma prime_le_of_dvd_factorial {p : ℕ} (hp : Nat.Prime p) :
    ∀ {n : ℕ}, p ∣ n.factorial → p ≤ n
  | 0, h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | n + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact Nat.le_succ_of_le (prime_le_of_dvd_factorial hp h2)

/-- **Milnor's Primitivity Criterion (Milnor 1960):**
Prime divisibility for all primes `p`, prime-power gcds at `k = 1..4` (`gcd(4, -6) = 2` at `k = 3`),
and unit gcd `gcd(6, -15, -20) = 1` at composite non-prime-power `k = 5` (`k + 1 = 6`). -/
theorem milnor_primitivity_criterion :
    (∀ p : ℕ, Nat.Prime p →
      (p : ℤ) ∣ milnorGenusCP (p - 1) ∧
      ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i + j = p → (p : ℤ) ∣ milnorGenusH i j) ∧
    (milnorGenusCP 1 = 2 ∧ milnorGenusCP 2 = 3 ∧
      milnorGenusCP 3 = 4 ∧ milnorGenusH 2 2 = -6 ∧
      Int.gcd (milnorGenusCP 3) (milnorGenusH 2 2) = 2 ∧
      2 * milnorGenusCP 3 + milnorGenusH 2 2 = 2) ∧
    (milnorGenusCP 4 = 5 ∧ milnorGenusH 2 3 = -10 ∧
      Int.gcd (milnorGenusCP 4) (milnorGenusH 2 3) = 5) ∧
    (milnorGenusCP 5 = 6 ∧ milnorGenusH 2 4 = -15 ∧ milnorGenusH 3 3 = -20 ∧
      Int.gcd (milnorGenusCP 5) (Int.gcd (milnorGenusH 2 4) (milnorGenusH 3 3)) = 1 ∧
      milnorGenusCP 5 - milnorGenusH 2 4 + milnorGenusH 3 3 = 1) := by
  have hcp3 : milnorGenusCP 3 = 4 := milnorGenusCP_eq 3
  have hcp4 : milnorGenusCP 4 = 5 := milnorGenusCP_eq 4
  have hcp5 : milnorGenusCP 5 = 6 := milnorGenusCP_eq 5
  have hh22 : milnorGenusH 2 2 = -6 := by rw [milnorGenusH_closed_form.2.1 2 2 le_rfl le_rfl]; decide
  have hh23 : milnorGenusH 2 3 = -10 := by rw [milnorGenusH_closed_form.2.1 2 3 le_rfl (by decide)]; decide
  have hh24 : milnorGenusH 2 4 = -15 := by rw [milnorGenusH_closed_form.2.1 2 4 le_rfl (by decide)]; decide
  have hh33 : milnorGenusH 3 3 = -20 := by rw [milnorGenusH_closed_form.2.1 3 3 (by decide) (by decide)]; decide
  refine ⟨fun p hp => ⟨by rw [milnorGenusCP_eq, show ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) by have := hp.one_lt; omega],
      fun i j hi hj hij => by
        rw [milnorGenusH_closed_form.2.1 i j hi hj, hij]
        have h1 : p ∣ p.choose i * i.factorial * (p - i).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ p)]
          exact Nat.dvd_factorial hp.pos le_rfl
        refine dvd_neg.mpr (Int.ofNat_dvd.mpr ?_)
        rcases hp.dvd_mul.mp h1 with h2 | h3
        · rcases hp.dvd_mul.mp h2 with h4 | h5
          · exact h4
          · exact absurd (prime_le_of_dvd_factorial hp h5) (by omega)
        · exact absurd (prime_le_of_dvd_factorial hp h3) (by omega)⟩,
    ⟨milnorGenusCP_eq 1, milnorGenusCP_eq 2, hcp3, hh22,
      by rw [hcp3, hh22]; decide, by rw [hcp3, hh22]; norm_num⟩,
    ⟨hcp4, hh23, by rw [hcp4, hh23]; decide⟩,
    ⟨hcp5, hh24, hh33, by rw [hcp5, hh24, hh33]; decide, by rw [hcp5, hh24, hh33]; norm_num⟩⟩

/-! ### Part 4: Adjunction/Product Chern Numbers and Unimodular Bases of `Ω₂^U, Ω₄^U, Ω₆^U` -/

/-- **First-Principles Chern Classes & Numbers of `H_{2, 2} = SU(3)/T²`:**
Uniquely solves adjunction `c(H_{2,2})(1 + (a+b)T) = (1 + aT)³(1 + bT)³` through degree 3 and
evaluates `(c₁³, c₁ c₂, c₃)[H_{2,2}] = (48, 24, 6)` via `evalBiTop 2 2`. -/
theorem h22_chern_classes_and_numbers {R : Type*} [CommRing R] [Algebra ℚ R] (a b c1 c2 c3 : R) :
    ((c1 + (a + b) = chernClass 1 [a, a, a, b, b, b] ∧
      c2 + c1 * (a + b) = chernClass 2 [a, a, a, b, b, b] ∧
      c3 + c2 * (a + b) = chernClass 3 [a, a, a, b, b, b]) ↔
      (c1 = 2 * (a + b) ∧ c2 = a ^ 2 + 5 * a * b + b ^ 2 ∧
        c3 = 3 * a ^ 2 * b + 3 * a * b ^ 2)) ∧
    evalBiTop 2 2 ((2 * (biA + biB)) ^ 3 * (biA + biB)) = 48 ∧
    evalBiTop 2 2 ((2 * (biA + biB)) * (biA ^ 2 + 5 * biA * biB + biB ^ 2) * (biA + biB)) = 24 ∧
    evalBiTop 2 2 ((3 * biA ^ 2 * biB + 3 * biA * biB ^ 2) * (biA + biB)) = 6 := by
  have hc := chernClass_cons_succ (R := R)
  have hc0 : ∀ k, chernClass (k + 1) ([] : List R) = 0 := fun k => by
    simp [chernClass, totalChern, coeff_one]
  have h1 : chernClass 1 [a, a, a, b, b, b] = 3 * a + 3 * b := by simp [hc, hc0]; ring
  have h2 : chernClass 2 [a, a, a, b, b, b] = 3 * a ^ 2 + 9 * a * b + 3 * b ^ 2 := by simp [hc, hc0]; ring
  have h3 : chernClass 3 [a, a, a, b, b, b] = a ^ 3 + 9 * a ^ 2 * b + 9 * a * b ^ 2 + b ^ 3 := by
    simp [hc, hc0]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h2, h3]; constructor
    · rintro ⟨e1, e2, e3⟩
      have f1 : c1 = 2 * (a + b) := by rw [eq_sub_of_add_eq e1]; ring
      rw [f1] at e2; have f2 : c2 = a ^ 2 + 5 * a * b + b ^ 2 := by rw [eq_sub_of_add_eq e2]; ring
      rw [f2] at e3; exact ⟨f1, f2, by rw [eq_sub_of_add_eq e3]; ring⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨by ring, by ring, by ring⟩
  · rw [show (2 * (biA + biB)) ^ 3 * (biA + biB) =
      biMono 4 0 8 + biMono 3 1 32 + biMono 2 2 48 + biMono 1 3 32 + biMono 0 4 8 by
        simp only [biMono, map_ofNat]; ring]
    simp only [evalBiTop_add, evalBiTop_monomial]; norm_num
  · rw [show (2 * (biA + biB)) * (biA ^ 2 + 5 * biA * biB + biB ^ 2) * (biA + biB) =
      biMono 4 0 2 + biMono 3 1 14 + biMono 2 2 24 + biMono 1 3 14 + biMono 0 4 2 by
        simp only [biMono, map_ofNat]; ring]
    simp only [evalBiTop_add, evalBiTop_monomial]; norm_num
  · rw [show (3 * biA ^ 2 * biB + 3 * biA * biB ^ 2) * (biA + biB) =
      biMono 3 1 3 + biMono 2 2 6 + biMono 1 3 3 by simp only [biMono, map_ofNat]; ring]
    simp only [evalBiTop_add, evalBiTop_monomial]; norm_num

/-- **Splitting-Principle `X¹ × Y²` Complex 3-Fold Product Chern Numbers:**
Derives `c₁³`, `c₁ c₂`, `c₃`, `Td₃(X × Y) = Td₁(X) Td₂(Y)`, and `s₃(X × Y) = 0` from `totalChern_append`. -/
theorem prod_complex_1x2_chern_numbers {R : Type*} [CommRing R] [Algebra ℚ R] (xs ys : List R)
    (hx1sq : chernClass 1 xs ^ 2 = 0) (hx2 : chernClass 2 xs = 0) (hx3 : chernClass 3 xs = 0)
    (hy3 : chernClass 3 ys = 0) (hy13 : chernClass 1 ys ^ 3 = 0)
    (hy12 : chernClass 1 ys * chernClass 2 ys = 0) :
    chernClass 1 (xs ++ ys) ^ 3 = 3 * chernClass 1 xs * chernClass 1 ys ^ 2 ∧
    chernClass 1 (xs ++ ys) * chernClass 2 (xs ++ ys) =
      chernClass 1 xs * (chernClass 1 ys ^ 2 + chernClass 2 ys) ∧
    chernClass 3 (xs ++ ys) = chernClass 1 xs * chernClass 2 ys ∧
    TdPoly3 (chernClass 1 (xs ++ ys)) (chernClass 2 (xs ++ ys)) =
      TdPoly1 (chernClass 1 xs) * TdPoly2 (chernClass 1 ys) (chernClass 2 ys) ∧
    milnorPowerSum 3 (xs ++ ys) = 0 := by
  have hm := coeff_mul_le6 (totalChern xs) (totalChern ys)
  have hc1 : chernClass 1 (xs ++ ys) = chernClass 1 xs + chernClass 1 ys := by
    change coeff 1 (totalChern (xs ++ ys)) = _; rw [totalChern_append, hm.2.1]
    change chernClass 0 xs * chernClass 1 ys + chernClass 1 xs * chernClass 0 ys = _; simp [add_comm]
  have hc2 : chernClass 2 (xs ++ ys) = chernClass 1 xs * chernClass 1 ys + chernClass 2 ys := by
    change coeff 2 (totalChern (xs ++ ys)) = _; rw [totalChern_append, hm.2.2.1]
    change chernClass 0 xs * chernClass 2 ys + chernClass 1 xs * chernClass 1 ys +
      chernClass 2 xs * chernClass 0 ys = _; rw [hx2]; simp [add_comm]
  have hc3 : chernClass 3 (xs ++ ys) = chernClass 1 xs * chernClass 2 ys := by
    change coeff 3 (totalChern (xs ++ ys)) = _; rw [totalChern_append, hm.2.2.2.1]
    change chernClass 0 xs * chernClass 3 ys + chernClass 1 xs * chernClass 2 ys +
      chernClass 2 xs * chernClass 1 ys + chernClass 3 xs * chernClass 0 ys = _
    rw [hx2, hx3, hy3]; simp
  have h13 : chernClass 1 (xs ++ ys) ^ 3 = 3 * chernClass 1 xs * chernClass 1 ys ^ 2 := by
    rw [hc1, show (chernClass 1 xs + chernClass 1 ys) ^ 3 =
      chernClass 1 xs ^ 2 * (chernClass 1 xs + 3 * chernClass 1 ys) +
      3 * chernClass 1 xs * chernClass 1 ys ^ 2 + chernClass 1 ys ^ 3 by ring, hx1sq, hy13]; ring
  have h12 : chernClass 1 (xs ++ ys) * chernClass 2 (xs ++ ys) =
      chernClass 1 xs * (chernClass 1 ys ^ 2 + chernClass 2 ys) := by
    rw [hc1, hc2, show (chernClass 1 xs + chernClass 1 ys) *
      (chernClass 1 xs * chernClass 1 ys + chernClass 2 ys) =
      chernClass 1 xs ^ 2 * chernClass 1 ys + chernClass 1 xs * (chernClass 1 ys ^ 2 + chernClass 2 ys) +
      chernClass 1 ys * chernClass 2 ys by ring, hx1sq, hy12]; ring
  have hq : algebraMap ℚ R (1 / 24) = algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 12) := by
    rw [← map_mul]; norm_num
  refine ⟨h13, h12, hc3, ?_, ?_⟩
  · rw [TdPoly3, h12, TdPoly1, TdPoly2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, hq]; ring
  · rw [(milnorPowerSum_newton_123 _).2.2, h13,
      show 3 * chernClass 1 (xs ++ ys) * chernClass 2 (xs ++ ys) =
        3 * (chernClass 1 (xs ++ ys) * chernClass 2 (xs ++ ys)) by ring, h12, hc3]; ring

/-- Complex cobordism Chern-number matrices for `Ω₄^U` and `Ω₆^U`. -/
def omegaU4ChernMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![9, 3; 8, 4]
def omegaU4TdSigmaMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]
def omegaU6CPMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![64, 24, 4; 54, 24, 6; 48, 24, 8]
def omegaU6BasisChernMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![176, 72, 14; 54, 24, 6; 48, 24, 8]
def omegaU6ReducedMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![88, 3, 7; 27, 1, 3; 24, 1, 4]
def omegaU6MilnorTdMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![1, 3, 7; 0, 1, 3; 0, 1, 4]

/-- **Exact Unimodular Chern-Number Bases of `Ω₂^U ≅ ℤ`, `Ω₄^U ≅ ℤ²`, and `Ω₆^U ≅ ℤ³`.** -/
theorem complex_cobordism_bases_dim2_4_6 :
    (chernClass 1 (cpnRoots 1) = 2 ∧ TdPoly1 (2 : ℚ) = 1 ∧
      ∀ c1 td : ℤ, TdPoly1 (c1 : ℚ) = (td : ℚ) ↔ c1 = 2 * td) ∧
    (chernClass 1 (cpnRoots 2) = 3 ∧ chernClass 2 (cpnRoots 2) = 3 ∧
      omegaU4ChernMatrix.det = 12 ∧ omegaU4TdSigmaMatrix.det = -1 ∧
      (∀ c1sq c2 : ℤ, (12 : ℤ) ∣ (c1sq + c2) ↔
        ∃! ab : ℤ × ℤ, 9 * ab.1 + 8 * ab.2 = c1sq ∧ 3 * ab.1 + 4 * ab.2 = c2) ∧
      ((-16 : ℤ) * 9 + 18 * 8 = 0 ∧ (-16 : ℤ) * 3 + 18 * 4 = 24)) ∧
    (chernClass 1 (cpnRoots 3) = 4 ∧ chernClass 2 (cpnRoots 3) = 6 ∧
      chernClass 3 (cpnRoots 3) = 4 ∧ omegaU6CPMatrix.det = 192 ∧
      (∀ a b c : ℤ, (4 : ℤ) ∣ (4 * a + 0 * b + 0 * c)) ∧ ¬ (4 : ℤ) ∣ (-6 : ℤ) ∧
      omegaU6BasisChernMatrix.det = 96 ∧ omegaU6ReducedMatrix.det = 1 ∧
      omegaU6MilnorTdMatrix.det = 1 ∧
      (∀ c1cu c1c2 c3 : ℤ, ((2 : ℤ) ∣ c1cu ∧ (24 : ℤ) ∣ c1c2 ∧ (2 : ℤ) ∣ c3) ↔
        ∃! abc : ℤ × ℤ × ℤ,
          176 * abc.1 + 54 * abc.2.1 + 48 * abc.2.2 = c1cu ∧
          72 * abc.1 + 24 * abc.2.1 + 24 * abc.2.2 = c1c2 ∧
          14 * abc.1 + 6 * abc.2.1 + 8 * abc.2.2 = c3) ∧
      ((2 : ℤ) * 176 + (-8) * 54 + 3 * 48 = 64 ∧ (2 : ℤ) * 72 + (-8) * 24 + 3 * 24 = 24 ∧
        (2 : ℤ) * 14 + (-8) * 6 + 3 * 8 = 4) ∧
      ((-3 : ℤ) * 176 + 16 * 54 + (-6) * 48 = 48 ∧ (-3 : ℤ) * 72 + 16 * 24 + (-6) * 24 = 24 ∧
        (-3 : ℤ) * 14 + 16 * 6 + (-6) * 8 = 6)) := by
  have hc := chernClass_cons_succ (R := ℚ)
  have hc0 : ∀ k, chernClass (k + 1) ([] : List ℚ) = 0 := fun k => by
    simp [chernClass, totalChern, coeff_one]
  refine ⟨⟨by simp [cpnRoots, hc, hc0]; norm_num, by simp [TdPoly1], fun c1 td =>
      ⟨fun h => by simp only [TdPoly1, smul_eq_mul] at h; exact_mod_cast (show (c1 : ℚ) = ((2 * td : ℤ) : ℚ) by push_cast; linarith),
       fun h => by rw [h]; simp only [TdPoly1, smul_eq_mul]; push_cast; ring⟩⟩,
    ⟨by simp [cpnRoots, hc, hc0]; norm_num, by simp [cpnRoots, hc, hc0]; norm_num,
      by simp [omegaU4ChernMatrix, Matrix.det_fin_two_of],
      by simp [omegaU4TdSigmaMatrix, Matrix.det_fin_two_of], fun c1sq c2 =>
        ⟨fun ⟨t, ht⟩ => ⟨(4 * t - c2, c2 - 3 * t), ⟨by omega, by omega⟩,
          fun ⟨a, b⟩ ⟨h1, h2⟩ => by ext <;> dsimp only <;> omega⟩,
         fun ⟨⟨a, b⟩, ⟨h1, h2⟩, _⟩ => ⟨a + b, by omega⟩⟩,
      by norm_num, by norm_num⟩,
    ⟨by simp [cpnRoots, hc, hc0]; norm_num, by simp [cpnRoots, hc, hc0]; norm_num,
      by simp [cpnRoots, hc, hc0]; norm_num, by simp [omegaU6CPMatrix, Matrix.det_fin_three],
      fun a b c => ⟨a, by ring⟩, by decide, by simp [omegaU6BasisChernMatrix, Matrix.det_fin_three],
      by simp [omegaU6ReducedMatrix, Matrix.det_fin_three],
      by simp [omegaU6MilnorTdMatrix, Matrix.det_fin_three], fun c1cu c1c2 c3 =>
        ⟨fun ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ =>
          ⟨(x - 36 * y + 3 * z, -5 * x + 184 * y - 16 * z, 2 * x - 75 * y + 7 * z),
            ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
            fun ⟨a, b, c⟩ ⟨h1, h2, h3⟩ => by
              dsimp only at h1 h2 h3
              exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩,
         fun ⟨⟨a, b, c⟩, ⟨h1, h2, h3⟩, _⟩ => by
           dsimp only at h1 h2 h3
           exact ⟨⟨88 * a + 27 * b + 24 * c, by omega⟩, ⟨3 * a + b + c, by omega⟩,
             ⟨7 * a + 3 * b + 4 * c, by omega⟩⟩⟩,
      by norm_num, by norm_num⟩⟩

/-! ### Part 5: Master Summary Theorem -/

/-- **Master Theorem (`oriented_and_complex_cobordism_master`):**
Packages universal oriented (`w₁ = 0`) Stiefel–Whitney classification (`d = 1..7`), oriented 4D/8D
Pontryagin–signature lattices (`Ω₄^{SO} ≅ ℤ`, `Ω₈^{SO} ≅ ℤ ⊕ ℤ`), Milnor power-sum genus `s_k` of
`ℂℙ^k` and Milnor hypersurfaces `H_{i, j}`, Milnor's primitivity criterion, and exact unimodular
Chern-number bases of `Ω₂^U`, `Ω₄^U`, and `Ω₆^U`. -/
theorem oriented_and_complex_cobordism_master :
    (∀ M : PoincareSteenrodManifold 1, M.w 1 = 0 → swVector1 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 2, M.w 1 = 0 → swVector2 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 3, M.w 1 = 0 → swVector3 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 4, M.w 1 = 0 → swVector4 M ∈ orientedSWSubspace4) ∧
    (Module.finrank (ZMod 2) orientedSWSubspace4 = 1 ∧
      Module.finrank (ZMod 2) swSubspace5 = 1 ∧
      swVector4 (rpManifold 4) ∉ orientedSWSubspace4) ∧
    (∀ M : PoincareSteenrodManifold 6, M.w 1 = 0 → swVector6 M = 0) ∧
    (∀ M : PoincareSteenrodManifold 7, M.w 1 = 0 → swVector7 M = 0) ∧
    (oriented8PontryaginMatrix.det = 45 ∧ oriented8BasisMatrix.det = 1 ∧
      spin8IntoOriented8Matrix.det = -128) ∧
    (∀ k : ℕ, milnorGenusCP k = (k + 1 : ℤ)) ∧
    (∀ i j : ℕ, 2 ≤ i → 2 ≤ j → milnorGenusH i j = -(Nat.choose (i + j) i : ℤ)) ∧
    (Int.gcd (milnorGenusCP 3) (milnorGenusH 2 2) = 2 ∧
      Int.gcd (milnorGenusCP 5) (Int.gcd (milnorGenusH 2 4) (milnorGenusH 3 3)) = 1) ∧
    (omegaU4ChernMatrix.det = 12 ∧ omegaU4TdSigmaMatrix.det = -1 ∧
      omegaU6CPMatrix.det = 192 ∧ omegaU6BasisChernMatrix.det = 96 ∧
      omegaU6ReducedMatrix.det = 1 ∧ omegaU6MilnorTdMatrix.det = 1) := by
  have h1 := oriented_sw_classification_dim1_to_7; have h2 := oriented_4d_8d_pontryagin_lattices
  have h3 := milnor_primitivity_criterion; have h4 := complex_cobordism_bases_dim2_4_6
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
    ⟨h1.2.2.2.2.1.1, h1.2.2.2.2.2.2.1.1, orientedSWSubspace4_span_and_finrank.2.2.2.1⟩,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h2.2.2.1, milnorGenusCP_eq, milnorGenusH_closed_form.2.1,
    ⟨h3.2.1.2.2.2.2.1, h3.2.2.2.2.2.2.1⟩,
    ⟨h4.2.1.2.2.1, h4.2.1.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1,
      h4.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.1⟩⟩

end

end EverythingIsALie.Topology.OrientedComplexCobordism
