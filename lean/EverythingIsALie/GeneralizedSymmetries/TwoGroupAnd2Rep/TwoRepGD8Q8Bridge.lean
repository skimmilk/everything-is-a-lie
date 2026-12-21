/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoRepGD8Fusion
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTQ8Lagrangian

/-!
# Concrete Higher 2-Fusion Ring `2Rep(Q₈)`, `2Rep(D₈) ≄ 2Rep(Q₈)` Separation, & Master Theorem

Completes the concrete higher-categorical 2-representation study by classifying `2Rep(Q₈)`,
separating `2Rep(D₈)` from `2Rep(Q₈)`, and uniting all results in `two_rep_g_higher_fusion_master`:
1. **`H²(Q₈, U(1)) = 1` (`q8_h2_trivial`, `q8H2Equiv`):** Every normalized `U(1)`-valued 2-cocycle
   on `Q₈` is a 2-coboundary.
2. **Complete 6-Surface Classification (`q8Simple_bijective`), SymTFT Bridge
   (`twoRepQ8_equiv_symTFTQ8_lagrangian`), & Fusion (`twoRepQ8_fusion`):** All 6 simple surfaces of
   `2Rep(Q₈)` (1 invertible), exact 6-element bijection to the 6 Davydov Lagrangian boundaries of
   `Z(Vec_{Q₈}) = 𝒟(Q₈)`, and `C_i² = 2 C_i`, `C_i ⊠ C_j = C_{ℤ₂}`, `C_1² = 8 C_1`.
3. **Higher-Symmetry Separation (`twoRep_d8_q8_separation`):** `11 ≠ 6` simple surfaces,
   `2 ≠ 1` invertible surfaces, `¬ Nonempty (SimpleTwoRep D8 ≃ SimpleTwoRep Q8)`, and
   `¬ Nonempty (TwoRepK0 D8 ≃+* TwoRepK0 Q8)`.
4. **Master Theorem (`two_rep_g_higher_fusion_master`).**
-/

namespace EverythingIsALie.GeneralizedSymmetries.TwoRepG

open EverythingIsALie.GeneralizedSymmetries.RepD8 EverythingIsALie.GeneralizedSymmetries.RepQ8
open EverythingIsALie.GeneralizedSymmetries.SymTFTD8 (D8)

/-! ### 1. `Q₈` Parametrization and `H²(Q₈, U(1)) = 1` -/

/-- Canonical parametrization `ℤ₄ × ℤ₂ ≃ Q₈`, `(a, b) ↦ i^a j^b`. -/
def q8Elem (p : ZMod 4 × ZMod 2) : Q8 := Q8.i ^ p.1.val * (if p.2 = 0 then 1 else Q8.j)

private lemma q8Elem_bijective : Function.Bijective q8Elem := ⟨by decide, fun g => by revert g; decide⟩

private lemma q8Elem_mul (a c : ZMod 4) (b d : ZMod 2) :
    q8Elem (a, b) * q8Elem (c, d) =
      q8Elem (if b = 0 then a + c else if d = 0 then a - c else a - c + 2, b + d) := by
  revert a c b d; decide

/-- All 6 Davydov subgroup carriers lifted to `Subgroup Q8`. -/
abbrev q8Sub (i : Fin 6) : Subgroup Q8 :=
  subgroupOfFinset (RepQ8.davydovSubgroup i)
    (RepQ8.davydovSubgroup_is_subgroup i).1
    (RepQ8.davydovSubgroup_is_subgroup i).2.1
    (RepQ8.davydovSubgroup_is_subgroup i).2.2

/-- **`H²(Q₈, U(1)) = 1`:** Every normalized `U(1)`-valued 2-cocycle on `Q₈` is a 2-coboundary. -/
theorem q8_h2_trivial (ψ : Cocycle2Mult Q8) : Is2CoboundaryMult ψ.val := by
  rcases coboundary_of_cyclic_fin (q8Sub 2) Q8.i (by decide) 4 (by rw [card_subgroupOfFinset]; decide)
      (by intro x hx; revert x hx; decide) (Cocycle2Mult.pullback (q8Sub 2).subtype ψ) with ⟨ε₀, hε₀, hε₀_eq⟩
  have hε₀1 : ε₀ 1 = 1 := by
    have h0 := hε₀_eq 1 1; change ψ.val 1 1 = 1 * (ε₀ 1 * ε₀ 1 * star (ε₀ 1)) at h0
    rw [ψ.isCocycle.norm_left, one_mul, mul_assoc, unit_mul_star (hε₀ 1), mul_one] at h0; exact h0.symm
  let ε₁ : Q8 → ℂ := fun x => if hx : x ∈ q8Sub 2 then ε₀ ⟨x, hx⟩ else 1
  have hε₁_u : ∀ x, ‖ε₁ x‖ = 1 := fun x => by dsimp [ε₁]; split_ifs <;> simp [hε₀]
  have hε₁_1 : ε₁ 1 = 1 := by simp only [ε₁, (q8Sub 2).one_mem, ↓reduceDIte]; exact hε₀1
  let ψ₁ := ψ.gauge ε₁ hε₁_u hε₁_1
  have hψ₁_I : ∀ a b : Q8, a ∈ q8Sub 2 → b ∈ q8Sub 2 → ψ₁.val a b = 1 := fun a b ha hb => by
    have h0 := hε₀_eq ⟨a, ha⟩ ⟨b, hb⟩; change ψ.val a b = 1 * coboundary2Mult ε₀ ⟨a, ha⟩ ⟨b, hb⟩ at h0; rw [one_mul] at h0
    change ψ.val a b * star (ε₁ a * ε₁ b * star (ε₁ (a * b))) = 1
    simp only [ε₁, ha, hb, (q8Sub 2).mul_mem ha hb, ↓reduceDIte]
    rw [h0]; exact unit_mul_star (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε₀, mul_one])
  rcases exists_unit_pow_eq (ψ₁.isCocycle.unit Q8.j Q8.j) (by decide : 0 < 2) with ⟨u, hu, hu2⟩
  let e := Equiv.ofBijective q8Elem q8Elem_bijective
  let ε₂ : Q8 → ℂ := fun x => if (e.symm x).2 = 0 then 1 else u * star (ψ₁.val (Q8.i ^ (e.symm x).1.val) Q8.j)
  have hε₂_u : ∀ x, ‖ε₂ x‖ = 1 := fun x => by dsimp [ε₂]; split_ifs <;> simp [hu, ψ₁.isCocycle.unit]
  have hε₂_0 : ∀ a : ZMod 4, ε₂ (q8Elem (a, 0)) = 1 := fun a => by
    simp [ε₂, show e.symm (q8Elem (a, 0)) = (a, 0) from e.symm_apply_apply (a, 0)]
  have hε₂_1 : ∀ a : ZMod 4, ε₂ (q8Elem (a, 1)) = u * star (ψ₁.val (Q8.i ^ a.val) Q8.j) := fun a => by
    simp [ε₂, show e.symm (q8Elem (a, 1)) = (a, 1) from e.symm_apply_apply (a, 1)]
  have hε₂_one : ε₂ 1 = 1 := by simpa [q8Elem] using hε₂_0 0
  let φ := ψ₁.gauge ε₂ hε₂_u hε₂_one
  have hmemI : ∀ a : ZMod 4, q8Elem (a, 0) ∈ q8Sub 2 := by decide
  have hφ_I : ∀ a c : ZMod 4, φ.val (q8Elem (a, 0)) (q8Elem (c, 0)) = 1 := fun a c => by
    change ψ₁.val _ _ * star (ε₂ (q8Elem (a, 0)) * ε₂ (q8Elem (c, 0)) * star (ε₂ (q8Elem (a, 0) * q8Elem (c, 0)))) = 1
    rw [hψ₁_I _ _ (hmemI a) (hmemI c), q8Elem_mul]; simp only [↓reduceIte, add_zero, hε₂_0]; simp
  have hq01 : q8Elem (0, 1) = Q8.j := by decide
  have hq10 : q8Elem (1, 0) = Q8.i := by decide
  have hεj : ε₂ Q8.j = u := by have h0 := hε₂_1 0; rw [hq01] at h0; simpa [ψ₁.isCocycle.norm_left] using h0
  have hφ_ij : ∀ a : ZMod 4, φ.val (q8Elem (a, 0)) Q8.j = 1 := fun a => by
    have hmul : q8Elem (a, 0) * Q8.j = q8Elem (a, 1) := by rw [← hq01, q8Elem_mul]; simp
    change ψ₁.val _ _ * star (ε₂ (q8Elem (a, 0)) * ε₂ Q8.j * star (ε₂ (q8Elem (a, 0) * Q8.j))) = 1
    rw [hmul, hε₂_0, hεj, hε₂_1, show q8Elem (a, 0) = Q8.i ^ a.val by simp [q8Elem]]
    simp only [one_mul, star_mul, star_star]
    calc _ = (ψ₁.val (Q8.i ^ a.val) Q8.j * star (ψ₁.val (Q8.i ^ a.val) Q8.j)) * (u * star u) := by ring
      _ = 1 := by rw [unit_mul_star (ψ₁.isCocycle.unit _ _), unit_mul_star hu, mul_one]
  have hφ_jj : φ.val Q8.j Q8.j = 1 := by
    change ψ₁.val Q8.j Q8.j * star (ε₂ Q8.j * ε₂ Q8.j * star (ε₂ (Q8.j * Q8.j))) = 1
    rw [show Q8.j * Q8.j = q8Elem (2, 0) by decide, hε₂_0, hεj, star_one, mul_one, ← pow_two, hu2]
    exact unit_mul_star (ψ₁.isCocycle.unit Q8.j Q8.j)
  have hφ_left0 : ∀ (a c : ZMod 4) (d : ZMod 2), φ.val (q8Elem (a, 0)) (q8Elem (c, d)) = 1 := fun a c d => by
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) d with rfl | rfl
    · exact hφ_I a c
    · have c1 := φ.isCocycle.cocycle (q8Elem (a, 0)) (q8Elem (c, 0)) Q8.j
      have hm1 : q8Elem (a, 0) * q8Elem (c, 0) = q8Elem (a + c, 0) := by simpa using q8Elem_mul a c 0 0
      have hm2 : q8Elem (c, 0) * Q8.j = q8Elem (c, 1) := by rw [← hq01, q8Elem_mul]; simp
      rw [hφ_I a c, hm1, hφ_ij (a + c), hm2, hφ_ij c, one_mul, mul_one] at c1; exact c1.symm
  have hφ_shift : ∀ (a : ZMod 4) (x : Q8), φ.val (q8Elem (a, 1)) x = φ.val Q8.j x := fun a x => by
    have hmul : q8Elem (a, 0) * Q8.j = q8Elem (a, 1) := by rw [← hq01, q8Elem_mul]; simp
    have c1 := φ.isCocycle.cocycle (q8Elem (a, 0)) Q8.j x
    rcases q8Elem_bijective.2 (Q8.j * x) with ⟨⟨c, d⟩, hcd⟩
    rw [hφ_ij a, hmul, ← hcd, hφ_left0 a c d, one_mul, one_mul] at c1; exact c1
  let α : ℂ := φ.val Q8.j Q8.i
  have hφ_ji : ∀ c : ZMod 4, φ.val Q8.j (q8Elem (c, 0)) = α ^ c.val := by
    have h0 : φ.val Q8.j (q8Elem (0, 0)) = 1 := by simpa [q8Elem] using φ.isCocycle.norm_right Q8.j
    have h1 : φ.val Q8.j (q8Elem (1, 0)) = α := by rw [hq10]
    have h2 : φ.val Q8.j (q8Elem (2, 0)) = α ^ 2 := by
      have c1 := φ.isCocycle.cocycle Q8.j Q8.i Q8.i
      rw [show Q8.j * Q8.i = q8Elem (3, 1) by decide, hφ_shift 3 Q8.i, show Q8.i * Q8.i = q8Elem (2, 0) by decide,
        show φ.val Q8.i Q8.i = 1 from by rw [← hq10]; exact hφ_I 1 1, mul_one, ← pow_two] at c1; exact c1.symm
    have h3 : φ.val Q8.j (q8Elem (3, 0)) = α ^ 3 := by
      have c1 := φ.isCocycle.cocycle Q8.j Q8.i (q8Elem (2, 0))
      rw [show Q8.j * Q8.i = q8Elem (3, 1) by decide, hφ_shift 3 (q8Elem (2, 0)), h2,
        show Q8.i * q8Elem (2, 0) = q8Elem (3, 0) by decide,
        show φ.val Q8.i (q8Elem (2, 0)) = 1 from by rw [← hq10]; exact hφ_I 1 2, mul_one] at c1
      calc φ.val Q8.j (q8Elem (3, 0)) = α * α ^ 2 := c1.symm
        _ = α ^ 3 := by ring
    intro c; rcases (by decide : ∀ v : ZMod 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) c with rfl | rfl | rfl | rfl
    · simpa using h0
    · simpa [show (1 : ZMod 4).val = 1 by decide] using h1
    · simpa [show (2 : ZMod 4).val = 2 by decide] using h2
    · simpa [show (3 : ZMod 4).val = 3 by decide] using h3
  have hα2 : α ^ 2 = 1 := by
    have c1 := φ.isCocycle.cocycle Q8.j Q8.j Q8.j
    rw [hφ_jj, show Q8.j * Q8.j = q8Elem (2, 0) by decide, hφ_ij 2, hφ_ji 2, one_mul, mul_one] at c1
    simpa [show (2 : ZMod 4).val = 2 by decide] using c1.symm
  have hφ_left1 : ∀ (a c : ZMod 4) (d : ZMod 2), φ.val (q8Elem (a, 1)) (q8Elem (c, d)) = α ^ c.val := fun a c d => by
    rw [hφ_shift a]; rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) d with rfl | rfl
    · exact hφ_ji c
    · have c1 := φ.isCocycle.cocycle Q8.j (q8Elem (c, 0)) Q8.j
      have hjc : Q8.j * q8Elem (c, 0) = q8Elem (-c, 1) := by rw [← hq01, q8Elem_mul]; simp
      have hcj : q8Elem (c, 0) * Q8.j = q8Elem (c, 1) := by rw [← hq01, q8Elem_mul]; simp
      rw [hjc, hφ_shift (-c) Q8.j, hφ_jj, hcj, hφ_ij c, mul_one, mul_one] at c1; rw [← c1, hφ_ji c]
  rcases sq_eq_one_iff.mp hα2 with hα1 | hαm1
  · exact is2Cohomologous_of_two_gauges ψ 1 (fun _ => 1) hε₁_u hε₁_1 hε₂_u hε₂_one (fun _ => by simp) fun x y => by
      change φ.val x y = _
      rcases q8Elem_bijective.2 x with ⟨⟨a, b⟩, rfl⟩; rcases q8Elem_bijective.2 y with ⟨⟨c, d⟩, rfl⟩
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl
      · rw [hφ_left0]; change (1 : ℂ) = 1 * coboundary2Mult (fun _ => 1) _ _; simp [coboundary2Mult]
      · rw [hφ_left1, hα1, one_pow]; change (1 : ℂ) = 1 * coboundary2Mult (fun _ => 1) _ _; simp [coboundary2Mult]
  · let δ : Q8 → ℂ := fun x => Complex.I ^ ((e.symm x).1.val + (e.symm x).2.val)
    have hδ_eval : ∀ a b, δ (q8Elem (a, b)) = Complex.I ^ (a.val + b.val) := fun a b => by
      simp [δ, show e.symm (q8Elem (a, b)) = (a, b) from e.symm_apply_apply (a, b)]
    exact is2Cohomologous_of_two_gauges ψ 1 δ hε₁_u hε₁_1 hε₂_u hε₂_one (fun _ => by simp [δ]) fun x y => by
      change φ.val x y = _
      rcases q8Elem_bijective.2 x with ⟨⟨a, b⟩, rfl⟩; rcases q8Elem_bijective.2 y with ⟨⟨c, d⟩, rfl⟩
      change φ.val _ _ = (1 : ℂ) * coboundary2Mult δ (q8Elem (a, b)) (q8Elem (c, d))
      rw [one_mul]; unfold coboundary2Mult; rw [q8Elem_mul, hδ_eval a b, hδ_eval c d]
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl <;>
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) d with rfl | rfl
      · simp only [↓reduceIte, add_zero, hδ_eval, hφ_left0, ZMod.val_zero]
        rw [unit_pow_mod4 Complex.I_pow_four (a + c) (a.val + c.val) (by simp), pow_add, star_mul]
        calc (1 : ℂ) = (Complex.I ^ a.val * star (Complex.I ^ a.val)) * (Complex.I ^ c.val * star (Complex.I ^ c.val)) := by
              rw [unit_mul_star (by simp), unit_mul_star (by simp), mul_one]
          _ = _ := by ring
      · simp only [↓reduceIte, zero_add, hδ_eval, hφ_left0, ZMod.val_zero, add_zero]
        rw [pow_add, pow_add, unit_pow_mod4 Complex.I_pow_four (a + c) (a.val + c.val) (by simp), pow_add, star_mul, star_mul]
        calc (1 : ℂ) = (Complex.I ^ a.val * star (Complex.I ^ a.val)) * (Complex.I ^ c.val * star (Complex.I ^ c.val)) *
              (Complex.I ^ (1 : ZMod 2).val * star (Complex.I ^ (1 : ZMod 2).val)) := by
              rw [unit_mul_star (by simp), unit_mul_star (by simp), unit_mul_star (by simp)]; ring
          _ = _ := by ring
      · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, add_zero, hδ_eval, hφ_left1, hαm1, ZMod.val_zero]
        rw [pow_add, pow_add, star_mul]
        have hsub : Complex.I ^ (a - c).val * Complex.I ^ c.val = Complex.I ^ a.val := by
          rw [← pow_add, ← unit_pow_mod4 Complex.I_pow_four ((a - c) + c) ((a - c).val + c.val) (by simp), sub_add_cancel]
        have hst : star (Complex.I ^ (a - c).val) = Complex.I ^ c.val * star (Complex.I ^ a.val) := by
          apply unit_eq_of_mul_star_eq_one (by simp); rw [star_mul, star_star, ← hsub]
          calc _ = (Complex.I ^ (a - c).val * star (Complex.I ^ (a - c).val)) *
                (Complex.I ^ c.val * star (Complex.I ^ c.val)) := by ring
            _ = 1 := by rw [unit_mul_star (by simp), unit_mul_star (by simp), mul_one]
        rw [hst]
        calc (-1 : ℂ) ^ c.val = (Complex.I ^ 2) ^ c.val * (Complex.I ^ a.val * star (Complex.I ^ a.val)) *
              (Complex.I ^ (1 : ZMod 2).val * star (Complex.I ^ (1 : ZMod 2).val)) := by
              rw [Complex.I_sq, unit_mul_star (by simp), unit_mul_star (by simp)]; ring
          _ = _ := by ring
      · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, show (1 : ZMod 2) + 1 = 0 by decide,
          hδ_eval, hφ_left1, hαm1, ZMod.val_zero, add_zero, show (1 : ZMod 2).val = 1 by decide]
        have hsub : Complex.I ^ (a - c + 2).val * Complex.I ^ c.val = -Complex.I ^ a.val := by
          rw [← pow_add, ← unit_pow_mod4 Complex.I_pow_four ((a - c + 2) + c) ((a - c + 2).val + c.val) (by simp),
            show a - c + 2 + c = a + 2 by ring, unit_pow_mod4 Complex.I_pow_four (a + 2) (a.val + 2) (by simp),
            pow_add, Complex.I_sq]; ring
        have hst : star (Complex.I ^ (a - c + 2).val) = -Complex.I ^ c.val * star (Complex.I ^ a.val) := by
          apply unit_eq_of_mul_star_eq_one (by simp)
          rw [star_mul, star_neg, star_star]
          calc _ = star (Complex.I ^ (a - c + 2).val) * (star (Complex.I ^ c.val) * (-Complex.I ^ a.val)) := by ring
            _ = star (Complex.I ^ (a - c + 2).val) * (star (Complex.I ^ c.val) * (Complex.I ^ (a - c + 2).val * Complex.I ^ c.val)) := by rw [← hsub]
            _ = (Complex.I ^ (a - c + 2).val * star (Complex.I ^ (a - c + 2).val)) * (Complex.I ^ c.val * star (Complex.I ^ c.val)) := by ring
            _ = 1 := by rw [unit_mul_star (by simp), unit_mul_star (by simp), mul_one]
        rw [hst, pow_add, pow_add, pow_one]
        calc (-1 : ℂ) ^ c.val = (Complex.I ^ 2) ^ c.val * (Complex.I ^ a.val * star (Complex.I ^ a.val)) * (-Complex.I ^ 2) := by
              rw [Complex.I_sq, unit_mul_star (by simp)]; ring
          _ = _ := by ring

/-- Exact bijection `Fin 1 ≃ H2U1 Q8`. -/
noncomputable def q8H2Equiv : Fin 1 ≃ H2U1 Q8 :=
  Equiv.ofBijective (fun _ => (1 : H2U1 Q8))
    ⟨fun i j _ => Subsingleton.elim i j,
     fun c => Quotient.inductionOn c fun ψ => ⟨0, (Quotient.sound (q8_h2_trivial ψ)).symm⟩⟩

/-! ### 2. Complete 6-Surface Classification of `2Rep(Q₈)`, Fusion Rules, & SymTFT Davydov Bridge -/

/-- The 6 simple surfaces of `2Rep(Q₈)`, aligned index-for-index with `RepQ8.lagrangianFamily`. -/
def q8Pair (i : Fin 6) : OstrikPair Q8 := ⟨q8Sub i, 1⟩
def q8Simple (i : Fin 6) : SimpleTwoRep Q8 := Quotient.mk (ostrikSetoid Q8) (q8Pair i)
noncomputable def q8K0 (i : Fin 6) : TwoRepK0 Q8 := TwoRepK0.ofSimple (q8Simple i)

/-- Complete 6-element classification of `SimpleTwoRep Q8`. -/
theorem q8Simple_bijective : Function.Bijective q8Simple := by
  have hconj_eq : ∀ (i j : Fin 6) (g : Q8),
      (∀ x : Q8, g⁻¹ * x * g ∈ RepQ8.davydovSubgroup i ↔ x ∈ RepQ8.davydovSubgroup j) → i = j := by decide
  refine ⟨fun i j hij => ?_, fun s => Quotient.inductionOn s fun p => ?_⟩
  · rcases Quotient.exact hij with ⟨g, hH, _, _, _⟩
    dsimp only [q8Pair] at hH
    exact hconj_eq i j g fun x => by
      have h0 : x ∈ conjSubgroup g (q8Sub i) ↔ x ∈ q8Sub j := by rw [hH]
      simpa [mem_conjSubgroup_iff, mem_subgroupOfFinset] using h0
  · have hcov : ∀ x : Q8, x = .one ∨ x = .negOne ∨ x = .i ∨ x = .negI ∨
        x = .j ∨ x = .negJ ∨ x = .k ∨ x = .negK := by decide
    have h1 : Q8.one ∈ p.H := p.H.one_mem
    have hchk : ∀ i : Fin 6,
        (Q8.one ∈ p.H ↔ Q8.one ∈ RepQ8.davydovSubgroup i) → (Q8.negOne ∈ p.H ↔ Q8.negOne ∈ RepQ8.davydovSubgroup i) →
        (Q8.i ∈ p.H ↔ Q8.i ∈ RepQ8.davydovSubgroup i) → (Q8.negI ∈ p.H ↔ Q8.negI ∈ RepQ8.davydovSubgroup i) →
        (Q8.j ∈ p.H ↔ Q8.j ∈ RepQ8.davydovSubgroup i) → (Q8.negJ ∈ p.H ↔ Q8.negJ ∈ RepQ8.davydovSubgroup i) →
        (Q8.k ∈ p.H ↔ Q8.k ∈ RepQ8.davydovSubgroup i) → (Q8.negK ∈ p.H ↔ Q8.negK ∈ RepQ8.davydovSubgroup i) →
        conjSubgroup (1 : Q8) p.H = q8Sub i := fun i e0 e1 e2 e3 e4 e5 e6 e7 => by
      ext x; rw [mem_conjSubgroup_iff, mem_subgroupOfFinset, inv_one, one_mul, mul_one]
      rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hT : ∀ {P Q : Prop}, P → Q → (P ↔ Q) := fun hp hq => ⟨fun _ => hq, fun _ => hp⟩
    have hF : ∀ {P Q : Prop}, ¬P → ¬Q → (P ↔ Q) := fun hp hq => ⟨fun h => absurd h hp, fun h => absurd h hq⟩
    have htr : ∀ (i₀ : Fin 6) (a₀ : Q8) (ha₀ : a₀ ∈ q8Sub i₀) (n : ℕ) (hn : Fintype.card (q8Sub i₀) = n)
        (hcov₀ : ∀ y ∈ q8Sub i₀, ∃ k : Fin n, a₀ ^ k.val = y), conjSubgroup 1 p.H = q8Sub i₀ → ∃ k, q8Simple k = ⟦p⟧ :=
      fun i₀ a₀ ha₀ n hn hcov₀ hH₀ => by
        classical
        exact ⟨i₀, (Quotient.sound (ostrikEquiv_triv_of_coboundary p 1 hH₀
          (coboundary_of_conj_cyclic p.H (q8Sub i₀) 1 hH₀ a₀ ha₀ n hn hcov₀ p.ψ))).symm⟩
    have hmul := fun {a b : Q8} (ha : a ∈ p.H) (hb : b ∈ p.H) => p.H.mul_mem ha hb
    have hinv := fun {a : Q8} (ha : a ∈ p.H) => p.H.inv_mem ha
    have htop_case : Q8.i ∈ p.H → Q8.j ∈ p.H → ∃ k, q8Simple k = ⟦p⟧ := fun hi hj => by
      have hm1 : Q8.negOne ∈ p.H := by simpa [show Q8.i * Q8.i = Q8.negOne by decide] using hmul hi hi
      have hni : Q8.negI ∈ p.H := by simpa [show Q8.i⁻¹ = Q8.negI by decide] using hinv hi
      have hnj : Q8.negJ ∈ p.H := by simpa [show Q8.j⁻¹ = Q8.negJ by decide] using hinv hj
      have hk : Q8.k ∈ p.H := by simpa [show Q8.i * Q8.j = Q8.k by decide] using hmul hi hj
      have hnk : Q8.negK ∈ p.H := by simpa [show Q8.k⁻¹ = Q8.negK by decide] using hinv hk
      have hH : conjSubgroup (1 : Q8) p.H = q8Sub 5 := hchk 5 (hT h1 (by decide)) (hT hm1 (by decide))
        (hT hi (by decide)) (hT hni (by decide)) (hT hj (by decide)) (hT hnj (by decide)) (hT hk (by decide)) (hT hnk (by decide))
      let ψG : Cocycle2Mult Q8 :=
        ⟨fun a b => p.ψ.val ⟨a, by simpa using mem_of_conjSubgroup_eq hH (Finset.mem_univ a)⟩
                            ⟨b, by simpa using mem_of_conjSubgroup_eq hH (Finset.mem_univ b)⟩,
         ⟨fun _ _ => p.ψ.isCocycle.unit _ _, fun _ => p.ψ.isCocycle.norm_left _,
          fun _ => p.ψ.isCocycle.norm_right _, fun _ _ _ => p.ψ.isCocycle.cocycle _ _ _⟩⟩
      rcases q8_h2_trivial ψG with ⟨ε, hε, heq⟩
      exact ⟨5, (Quotient.sound (ostrikEquiv_triv_of_coboundary p 1 hH
        ⟨fun x => ε x.1, fun x => hε x.1, fun a b => by
          have h0 := heq a.1 b.1
          change p.ψ.val ⟨a.1, _⟩ ⟨b.1, _⟩ = (1 : ℂ) * (ε a.1 * ε b.1 * star (ε (a.1 * b.1))) at h0; exact h0⟩)).symm⟩
    by_cases hi : Q8.i ∈ p.H
    · by_cases hj : Q8.j ∈ p.H
      · exact htop_case hi hj
      · by_cases hk : Q8.k ∈ p.H
        · exact htop_case hi (by simpa [show Q8.i⁻¹ * Q8.k = Q8.j by decide] using hmul (hinv hi) hk)
        · have hm1 : Q8.negOne ∈ p.H := by simpa [show Q8.i * Q8.i = Q8.negOne by decide] using hmul hi hi
          have hni : Q8.negI ∈ p.H := by simpa [show Q8.i⁻¹ = Q8.negI by decide] using hinv hi
          have hnj : Q8.negJ ∉ p.H := fun h => hj (by simpa [show Q8.negJ⁻¹ = Q8.j by decide] using hinv h)
          have hnk : Q8.negK ∉ p.H := fun h => hk (by simpa [show Q8.negK⁻¹ = Q8.k by decide] using hinv h)
          have hH := hchk 2 (hT h1 (by decide)) (hT hm1 (by decide)) (hT hi (by decide)) (hT hni (by decide))
            (hF hj (by decide)) (hF hnj (by decide)) (hF hk (by decide)) (hF hnk (by decide))
          exact htr 2 Q8.i (by decide) 4 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH
    · have hni : Q8.negI ∉ p.H := fun h => hi (by simpa [show Q8.negI⁻¹ = Q8.i by decide] using hinv h)
      by_cases hj : Q8.j ∈ p.H
      · by_cases hk : Q8.k ∈ p.H
        · exact htop_case (by simpa [show Q8.j * Q8.k = Q8.i by decide] using hmul hj hk) hj
        · have hm1 : Q8.negOne ∈ p.H := by simpa [show Q8.j * Q8.j = Q8.negOne by decide] using hmul hj hj
          have hnj : Q8.negJ ∈ p.H := by simpa [show Q8.j⁻¹ = Q8.negJ by decide] using hinv hj
          have hnk : Q8.negK ∉ p.H := fun h => hk (by simpa [show Q8.negK⁻¹ = Q8.k by decide] using hinv h)
          have hH := hchk 3 (hT h1 (by decide)) (hT hm1 (by decide)) (hF hi (by decide)) (hF hni (by decide))
            (hT hj (by decide)) (hT hnj (by decide)) (hF hk (by decide)) (hF hnk (by decide))
          exact htr 3 Q8.j (by decide) 4 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH
      · have hnj : Q8.negJ ∉ p.H := fun h => hj (by simpa [show Q8.negJ⁻¹ = Q8.j by decide] using hinv h)
        by_cases hk : Q8.k ∈ p.H
        · have hm1 : Q8.negOne ∈ p.H := by simpa [show Q8.k * Q8.k = Q8.negOne by decide] using hmul hk hk
          have hnk : Q8.negK ∈ p.H := by simpa [show Q8.k⁻¹ = Q8.negK by decide] using hinv hk
          have hH := hchk 4 (hT h1 (by decide)) (hT hm1 (by decide)) (hF hi (by decide)) (hF hni (by decide))
            (hF hj (by decide)) (hF hnj (by decide)) (hT hk (by decide)) (hT hnk (by decide))
          exact htr 4 Q8.k (by decide) 4 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH
        · have hnk : Q8.negK ∉ p.H := fun h => hk (by simpa [show Q8.negK⁻¹ = Q8.k by decide] using hinv h)
          by_cases hm1 : Q8.negOne ∈ p.H
          · have hH := hchk 1 (hT h1 (by decide)) (hT hm1 (by decide)) (hF hi (by decide)) (hF hni (by decide))
              (hF hj (by decide)) (hF hnj (by decide)) (hF hk (by decide)) (hF hnk (by decide))
            exact htr 1 Q8.negOne (by decide) 2 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH
          · have hH := hchk 0 (hT h1 (by decide)) (hF hm1 (by decide)) (hF hi (by decide)) (hF hni (by decide))
              (hF hj (by decide)) (hF hnj (by decide)) (hF hk (by decide)) (hF hnk (by decide))
            exact htr 0 Q8.one (by decide) 1 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH

/-- Exact canonical 6-element bijection between `SimpleTwoRep Q8` and the 6 Davydov Lagrangian
boundaries of `Z(Vec_{Q₈}) = 𝒟(Q₈)`. -/
noncomputable def twoRepQ8_equiv_symTFTQ8_lagrangian :
    SimpleTwoRep Q8 ≃ {n : Q8Anyon → ℕ // RepQ8.IsLagrangianVector n} :=
  (Equiv.ofBijective q8Simple q8Simple_bijective).symm.trans
    (Equiv.ofBijective (fun i => ⟨RepQ8.lagrangianFamily i, RepQ8.lagrangianFamily_isLagrangian i⟩)
      ⟨fun _ _ h => RepQ8.lagrangian_six_distinct (congrArg Subtype.val h),
       fun ⟨n, hn⟩ => by rcases (RepQ8.isLagrangianVector_iff n).mp hn with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩)

/-- Key non-invertible 2-fusion rules in `TwoRepK0 Q8`: `1`, `C_i² = 2 C_i`, `C_i ⊠ C_j = C_{ℤ₂}`,
and `C_1² = 8 C_1`. -/
theorem twoRepQ8_fusion :
    q8K0 5 = 1 ∧ q8K0 2 * q8K0 2 = 2 • q8K0 2 ∧
    q8K0 2 * q8K0 3 = q8K0 1 ∧ q8K0 0 * q8K0 0 = 8 • q8K0 0 := by
  have h1 : q8K0 5 = 1 := by
    rw [q8K0, ← TwoRepK0.ofSimple_topSimple_one]; congr 1
    change Quotient.mk (ostrikSetoid Q8) (q8Pair 5) = Quotient.mk (ostrikSetoid Q8) ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) 1⟩
    exact Quotient.sound ⟨1, by ext x; simp [q8Pair, mem_conjSubgroup_iff, mem_subgroupOfFinset, RepQ8.davydovSubgroup],
      fun _ => 1, fun _ => by simp,
      fun _ _ => by change (1 : ℂ) = (1 : ℂ) * coboundary2Mult (fun _ => 1) _ _; simp [coboundary2Mult]⟩
  have h22 : q8K0 2 * q8K0 2 = 2 • q8K0 2 := by
    let reps : Fin 2 → Q8 := fun | 0 => Q8.one | 1 => Q8.j
    rw [q8K0, q8Simple, mackey_mul_of_reps (q8Pair 2) (q8Pair 2) reps
      (by intro g; dsimp only [q8Pair]; revert g; decide)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by dsimp only [q8Pair] at hh₁ hh₂; fin_cases i <;> fin_cases j <;> (revert hne h₁ hh₁ h₂ hh₂; decide)),
      Fin.sum_univ_two, two_nsmul]
    have hmk : ∀ i : Fin 2, Quotient.mk (ostrikSetoid Q8) (TwoRepK0.mackeyPair (q8Pair 2) (q8Pair 2) (reps i)) = q8Simple 2 := fun i =>
      Quotient.sound (ostrikEquiv_mackey_triv (reps i) 1 (by ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf]; fin_cases i <;> (revert x; decide)))
    rw [hmk 0, hmk 1]; rfl
  have h23 : q8K0 2 * q8K0 3 = q8K0 1 := by
    rw [q8K0, q8K0, q8Simple, q8Simple, mackey_mul_of_reps (q8Pair 2) (q8Pair 3) (fun _ : Unit => Q8.one)
      (by intro g; dsimp only [q8Pair]; revert g; decide) (fun _ _ h => absurd rfl h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]; congr 1
    exact Quotient.sound (ostrikEquiv_mackey_triv Q8.one 1 (by ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf]; revert x; decide))
  have h00 : q8K0 0 * q8K0 0 = 8 • q8K0 0 := by
    rw [q8K0, q8Simple, mackey_mul_of_reps (q8Pair 0) (q8Pair 0) (id : Q8 → Q8)
      (fun g => ⟨g, 1, by dsimp [q8Pair]; decide, 1, by dsimp [q8Pair]; decide, by simp⟩)
      (fun x y hne h₁ hh₁ h₂ hh₂ => by dsimp only [q8Pair] at hh₁ hh₂; revert x y hne h₁ hh₁ h₂ hh₂; decide)]
    have hmk : ∀ g : Q8, Quotient.mk (ostrikSetoid Q8) (TwoRepK0.mackeyPair (q8Pair 0) (q8Pair 0) g) = q8Simple 0 := fun g =>
      Quotient.sound (ostrikEquiv_mackey_triv g 1 (by ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf]; revert g x; decide))
    simp_rw [hmk]; rw [Finset.sum_const, Finset.card_univ, show Fintype.card Q8 = 8 by decide]; rfl
  exact ⟨h1, h22, h23, h00⟩

/-! ### 3. Higher-Symmetry Separation (`2Rep(D₈) ≄ 2Rep(Q₈)`) & Master Theorem -/

/-- **Higher-Categorical Separation of `2Rep(D₈)` and `2Rep(Q₈)`:**
`2Rep(D₈)` has `11` simple surfaces and `2` invertible surfaces (`H²(D₈, U(1)) ≅ ℤ₂`), whereas
`2Rep(Q₈)` has `6` simple surfaces and `1` invertible surface (`H²(Q₈, U(1)) = 1`). Consequently
`SimpleTwoRep D8 ≄ SimpleTwoRep Q8` and `TwoRepK0 D8 ≄+* TwoRepK0 Q8` as fusion 2-rings. -/
theorem twoRep_d8_q8_separation :
    Nonempty (SimpleTwoRep D8 ≃ Fin 11) ∧ Nonempty (SimpleTwoRep Q8 ≃ Fin 6) ∧
    Nonempty ((TwoRepK0 D8)ˣ ≃ Fin 2) ∧ Nonempty ((TwoRepK0 Q8)ˣ ≃ Fin 1) ∧
    ¬ Nonempty (SimpleTwoRep D8 ≃ SimpleTwoRep Q8) ∧
    ¬ Nonempty (TwoRepK0 D8 ≃+* TwoRepK0 Q8) := by
  refine ⟨⟨(Equiv.ofBijective d8Simple d8Simple_bijective).symm⟩,
    ⟨(Equiv.ofBijective q8Simple q8Simple_bijective).symm⟩,
    ⟨TwoRepK0.unitsEquivH2.toEquiv.trans d8H2Equiv.symm⟩,
    ⟨TwoRepK0.unitsEquivH2.toEquiv.trans q8H2Equiv.symm⟩, ?_, ?_⟩
  · rintro ⟨e⟩
    have hc := Fintype.card_congr (((Equiv.ofBijective d8Simple d8Simple_bijective).trans e).trans
      (Equiv.ofBijective q8Simple q8Simple_bijective).symm)
    simp at hc
  · rintro ⟨f⟩
    have he : Fin 2 ≃ Fin 1 :=
      (((d8H2Equiv.trans TwoRepK0.unitsEquivH2.symm.toEquiv).trans
        (Units.mapEquiv f.toMulEquiv).toEquiv).trans
        TwoRepK0.unitsEquivH2.toEquiv).trans q8H2Equiv.symm
    have hc := Fintype.card_congr he; simp at hc

/-- **Master Theorem for 3+1D Non-Invertible Higher 2-Representation Symmetries `2Rep(G)`:**
Unites the general finite-group Mackey 2-fusion ring (`TwoRepK0 G`, `dim₂`, `(TwoRepK0 G)ˣ ≃* H²(G, U(1))`),
complete concrete classifications and fusion tables for `2Rep(ℤ₂)`, `2Rep(ℤ₂ × ℤ₂)` (with SPT absorption),
`2Rep(S₃)` (all 16 fusion rules, SymTFT bijection, faithful `4 × 4` fusion matrices, PF eigenvector
`(1, 2, 3, 6)`, endomorphism ranks `(3, 3, 2, 1)`, and condensation projectors), `2Rep(D₈)` (11 simple,
2 invertible, SymTFT bijection), `2Rep(Q₈)` (6 simple, 1 invertible, SymTFT bijection), and the exact
non-isomorphism `2Rep(D₈) ≄ 2Rep(Q₈)`. -/
theorem two_rep_g_higher_fusion_master :
    (Function.Bijective z2Simple ∧ z2K0 1 * z2K0 1 = 2 • z2K0 1) ∧
    (Function.Bijective v4Simple ∧ v4K0 1 * v4K0 1 = 1 ∧
      v4K0 1 * v4K0 2 = v4K0 2 ∧ v4K0 1 * v4K0 3 = v4K0 3 ∧
      v4K0 1 * v4K0 4 = v4K0 4 ∧ v4K0 1 * v4K0 5 = v4K0 5) ∧
    (Function.Bijective s3Simple ∧
      (∀ a b : Fin 4, s3K0 a * s3K0 b = ∑ c : Fin 4, s3FusionCoeff a b c • s3K0 c) ∧
      (∀ a : Fin 4, (s3FusionMat a).mulVec s3DimVec = s3DimVec a • s3DimVec) ∧
      Nonempty (SimpleTwoRep SymTFTS3.S3 ≃ {n : SymTFTS3.S3Anyon → ℕ // SymTFTS3.IsLagrangianVector n})) ∧
    (Function.Bijective d8Simple ∧ Nonempty ((TwoRepK0 D8)ˣ ≃ Fin 2) ∧
      d8K0 10 * d8K0 10 = 1 ∧ d8K0 10 * d8K0 5 = d8K0 6 ∧ d8K0 10 * d8K0 4 = d8K0 4 ∧
      Nonempty (SimpleTwoRep D8 ≃ {n : SymTFTD8.D8Anyon → ℕ // SymTFTD8.IsLagrangianVector n})) ∧
    (Function.Bijective q8Simple ∧ Nonempty ((TwoRepK0 Q8)ˣ ≃ Fin 1) ∧
      q8K0 2 * q8K0 2 = 2 • q8K0 2 ∧ q8K0 2 * q8K0 3 = q8K0 1 ∧
      Nonempty (SimpleTwoRep Q8 ≃ {n : Q8Anyon → ℕ // RepQ8.IsLagrangianVector n})) ∧
    (¬ Nonempty (SimpleTwoRep D8 ≃ SimpleTwoRep Q8) ∧
      ¬ Nonempty (TwoRepK0 D8 ≃+* TwoRepK0 Q8)) :=
  ⟨⟨twoRepZ2_classification_and_fusion.1, twoRepZ2_classification_and_fusion.2.2.2⟩,
   ⟨twoRepV4_classification_and_fusion.1, twoRepV4_classification_and_fusion.2.1.2,
    twoRepV4_classification_and_fusion.2.2.1.1, twoRepV4_classification_and_fusion.2.2.1.2.1,
    twoRepV4_classification_and_fusion.2.2.1.2.2.1, twoRepV4_classification_and_fusion.2.2.1.2.2.2⟩,
   ⟨s3Simple_bijective, twoRepS3_matrix_pf_and_condensation.1,
    twoRepS3_matrix_pf_and_condensation.2.2.2.1, ⟨twoRepS3_equiv_symTFTS3_lagrangian⟩⟩,
   ⟨d8Simple_bijective, twoRep_d8_q8_separation.2.2.1, twoRepD8_fusion_and_spt.2.1,
    twoRepD8_fusion_and_spt.2.2.1, twoRepD8_fusion_and_spt.2.2.2.2, ⟨twoRepD8_equiv_symTFTD8_lagrangian⟩⟩,
   ⟨q8Simple_bijective, twoRep_d8_q8_separation.2.2.2.1, twoRepQ8_fusion.2.1,
    twoRepQ8_fusion.2.2.1, ⟨twoRepQ8_equiv_symTFTQ8_lagrangian⟩⟩,
   ⟨twoRep_d8_q8_separation.2.2.2.2.1, twoRep_d8_q8_separation.2.2.2.2.2⟩⟩

end EverythingIsALie.GeneralizedSymmetries.TwoRepG
