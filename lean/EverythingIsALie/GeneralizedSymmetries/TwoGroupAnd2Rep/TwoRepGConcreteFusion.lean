/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoRepGMackeyBase

/-!
# Concrete Non-Invertible 2-Fusion Rings: `2Rep(ℤ₂)` and `2Rep(ℤ₂ × ℤ₂)` (with SPT Absorption)

Builds reusable concrete tools on top of `TwoRepGMackeyBase` and proves complete classifications
and exact 2-fusion tables for `2Rep(ℤ₂)` and `2Rep(ℤ₂ × ℤ₂)`:
1. **Reusable Tools:** `V₄` cohomology dichotomy (`v4_h2_dichotomy`: `H²(V₄, U(1)) ≅ ℤ₂`),
   `subgroupOfFinset` (decidable subgroups from explicit `Finset`s), `mackey_mul_of_reps`, and the
   general 3+1D subgroup-condensation projector `condensationProj H` on `ℂ^G` satisfying
   `P_Hᴴ = P_H`, `P_H² = P_H`, and `tr(P_H) = [G : H] = dim₂(H)`.
2. **`2Rep(ℤ₂)`:** Exact 2-element classification `{1, C}` with `C ⊠ C = 2 C` and `dim₂ = (1, 2)`.
3. **`2Rep(ℤ₂ × ℤ₂)`:** Exact 6-element classification `{1, V_SPT, C_a, C_b, C_ab, C_1}` with
   `V_SPT = (ℤ₂², ψ_AKLT)`, `V_SPT ⊠ V_SPT = 1`, non-invertible condensation rules
   (`C_a² = 2 C_a`, `C_a ⊠ C_b = C_1`, `C_1² = 4 C_1`), and **exact SPT absorption**
   `V_SPT ⊠ C_H = C_H` for every proper subgroup `H < ℤ₂²`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.TwoRepG

open scoped Matrix

/-! ### 1. Reusable Helpers: `V₄` 2-Cohomology, `subgroupOfFinset`, & Condensation Projectors -/

/-- Build a subgroup directly from a `Finset` closed under `1`, `*`, `⁻¹`. -/
def subgroupOfFinset {G : Type*} [Group G] (S : Finset G)
    (h1 : (1 : G) ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G where
  carrier := {x | x ∈ S}
  one_mem' := h1
  mul_mem' := fun ha hb => hm _ ha _ hb
  inv_mem' := fun ha => hi _ ha

theorem mem_subgroupOfFinset {G : Type*} [Group G] (S : Finset G)
    (h1 : (1 : G) ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) (x : G) :
    x ∈ subgroupOfFinset S h1 hm hi ↔ x ∈ S := Iff.rfl

instance instDecidableMemSubgroupOfFinset {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (h1 : (1 : G) ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) :
    DecidablePred (· ∈ subgroupOfFinset S h1 hm hi) := fun x =>
  decidable_of_iff (x ∈ S) (mem_subgroupOfFinset S h1 hm hi x).symm

theorem card_subgroupOfFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (h1 : (1 : G) ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) :
    Fintype.card (subgroupOfFinset S h1 hm hi) = S.card := by
  have h : (Finset.univ : Finset (subgroupOfFinset S h1 hm hi)).card = S.card :=
    Finset.card_bij (fun x _ => x.1) (fun x _ => x.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
  simpa using h

theorem v4_comm_ratio_sq {H : Type*} [Group H] {a b : H}
    (ha2 : a * a = 1) (hab : a * b = b * a) {ψ : H → H → ℂ} (hψ : Is2CocycleMult ψ) :
    (ψ a b * star (ψ b a)) ^ 2 = 1 := by
  have c1 := hψ.cocycle a a b; rw [ha2, hψ.norm_left, mul_one] at c1
  have c2 := hψ.cocycle a b a; rw [← hab] at c2
  have c3 := hψ.cocycle b a a; rw [ha2, hψ.norm_right, ← hab, one_mul] at c3
  have hsq : ψ a b ^ 2 * ψ (a * b) a = ψ b a ^ 2 * ψ (a * b) a := by
    calc ψ a b ^ 2 * ψ (a * b) a = ψ a b * (ψ a b * ψ (a * b) a) := by ring
      _ = ψ a b * (ψ a (a * b) * ψ b a) := by rw [c2]
      _ = (ψ a (a * b) * ψ a b) * ψ b a := by ring
      _ = ψ a a * ψ b a := by rw [← c1]
      _ = (ψ b a * ψ (a * b) a) * ψ b a := by rw [← c3]
      _ = ψ b a ^ 2 * ψ (a * b) a := by ring
  have u_aba := unit_mul_star (hψ.unit (a * b) a)
  have hsq2 : ψ a b ^ 2 = ψ b a ^ 2 := by
    have h0 := congrArg (· * star (ψ (a * b) a)) hsq
    calc ψ a b ^ 2 = ψ a b ^ 2 * (ψ (a * b) a * star (ψ (a * b) a)) := by rw [u_aba, mul_one]
      _ = ψ a b ^ 2 * ψ (a * b) a * star (ψ (a * b) a) := by ring
      _ = ψ b a ^ 2 * ψ (a * b) a * star (ψ (a * b) a) := h0
      _ = ψ b a ^ 2 * (ψ (a * b) a * star (ψ (a * b) a)) := by ring
      _ = ψ b a ^ 2 := by rw [u_aba, mul_one]
  calc (ψ a b * star (ψ b a)) ^ 2 = ψ a b ^ 2 * star (ψ b a) ^ 2 := by ring
    _ = (ψ b a * star (ψ b a)) ^ 2 := by rw [hsq2]; ring
    _ = 1 := by rw [unit_mul_star (hψ.unit b a), one_pow]

theorem v4_is2Coboundary_of_symm {H : Type*} [Group H] [DecidableEq H] {a b : H}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hab : a * b = b * a)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hneq : a ≠ b)
    (hcov : ∀ x : H, x = 1 ∨ x = a ∨ x = b ∨ x = a * b)
    {ψ : H → H → ℂ} (hψ : Is2CocycleMult ψ) (hsym : ψ a b = ψ b a) :
    Is2CoboundaryMult ψ := by
  have hab1 : a * b ≠ 1 := fun h => hneq (by calc a = a * (b * b) := by rw [hb2, mul_one]
    _ = (a * b) * b := by rw [mul_assoc]
    _ = b := by rw [h, one_mul])
  have hab_a : a * b ≠ a := fun h => hb1 (mul_left_cancel (a := a) (by simpa using h))
  have hab_b : a * b ≠ b := fun h => ha1 (mul_right_cancel (b := b) (by simpa using h))
  rcases exists_unit_pow_eq (hψ.unit a a) (by decide : 0 < 2) with ⟨u, hu, hu2⟩
  rcases exists_unit_pow_eq (hψ.unit b b) (by decide : 0 < 2) with ⟨v, hv, hv2⟩
  let ε : H → ℂ := fun x =>
    if x = 1 then 1 else if x = a then u else if x = b then v else u * v * star (ψ a b)
  have hε_unit : ∀ x, ‖ε x‖ = 1 := fun x => by dsimp [ε]; split_ifs <;> simp [hu, hv, hψ.unit]
  have hε1 : ε 1 = 1 := by simp [ε]
  have hεa : ε a = u := by simp [ε, ha1]
  have hεb : ε b = v := by simp [ε, hb1, hneq.symm]
  have hεab : ε (a * b) = u * v * star (ψ a b) := by simp [ε, hab1, hab_a, hab_b]
  let φ : Cocycle2Mult H := Cocycle2Mult.gauge ⟨ψ, hψ⟩ ε hε_unit hε1
  have hφ_aa : φ.val a a = 1 := by
    change ψ a a * star (ε a * ε a * star (ε (a * a))) = 1
    rw [ha2, hεa, hε1, star_one, mul_one, ← pow_two, hu2]; exact unit_mul_star (hψ.unit a a)
  have hφ_bb : φ.val b b = 1 := by
    change ψ b b * star (ε b * ε b * star (ε (b * b))) = 1
    rw [hb2, hεb, hε1, star_one, mul_one, ← pow_two, hv2]; exact unit_mul_star (hψ.unit b b)
  have hφ_ab : φ.val a b = 1 := by
    change ψ a b * star (ε a * ε b * star (ε (a * b))) = 1
    rw [hεa, hεb, hεab]; simp only [star_mul, star_star]
    calc _ = (ψ a b * star (ψ a b)) * (u * star u) * (v * star v) := by ring
      _ = 1 := by rw [unit_mul_star (hψ.unit a b), unit_mul_star hu, unit_mul_star hv]; ring
  have hφ_ba : φ.val b a = 1 := by
    change ψ b a * star (ε b * ε a * star (ε (b * a))) = 1
    rw [← hab, ← hsym, mul_comm (ε b) (ε a)]; exact hφ_ab
  have hφ_a_ab : φ.val a (a * b) = 1 := by
    have c := φ.isCocycle.cocycle a a b
    rw [hφ_aa, ha2, φ.isCocycle.norm_left, hφ_ab, one_mul, mul_one] at c; exact c.symm
  have hφ_b_ab : φ.val b (a * b) = 1 := by
    have c := φ.isCocycle.cocycle b b a
    rw [hφ_bb, hb2, φ.isCocycle.norm_left, hφ_ba, ← hab, one_mul, mul_one] at c; exact c.symm
  have hφ_ab_a : φ.val (a * b) a = 1 := by
    have c := φ.isCocycle.cocycle a b a; rw [hφ_ab, ← hab, hφ_a_ab, hφ_ba, one_mul, mul_one] at c; exact c
  have hφ_ab_b : φ.val (a * b) b = 1 := by
    have c := φ.isCocycle.cocycle a b b; rw [hφ_ab, hb2, φ.isCocycle.norm_right, hφ_bb, one_mul, mul_one] at c; exact c
  have hφ_ab_ab : φ.val (a * b) (a * b) = 1 := by
    have c := φ.isCocycle.cocycle a b (a * b)
    have hbab : b * (a * b) = a := by rw [hab, ← mul_assoc, hb2, one_mul]
    rw [hφ_ab, hbab, hφ_aa, hφ_b_ab, one_mul, mul_one] at c; exact c
  refine ⟨ε, hε_unit, fun x y => ?_⟩
  have hφ1 : φ.val x y = 1 := by
    rcases hcov x with rfl | rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl | rfl
    all_goals first | exact φ.isCocycle.norm_left _ | exact φ.isCocycle.norm_right _ | assumption
  change ψ x y = 1 * coboundary2Mult ε x y; rw [one_mul]
  exact unit_eq_of_mul_star_eq_one
    (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε_unit, mul_one]) hφ1

/-- Complete dichotomy for `H²(H, U(1)) ≅ ℤ₂` on any Klein four-group `H = {1, a, b, a*b}`. -/
theorem v4_h2_dichotomy {H : Type*} [Group H] [DecidableEq H] {a b : H}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hab : a * b = b * a)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hneq : a ≠ b)
    (hcov : ∀ x : H, x = 1 ∨ x = a ∨ x = b ∨ x = a * b)
    (ψ_nt : Cocycle2Mult H) (hnt : ψ_nt.val a b * star (ψ_nt.val b a) = -1) :
    (∀ ψ : Cocycle2Mult H,
      Is2CohomologousMult ψ.val (1 : Cocycle2Mult H).val ∨ Is2CohomologousMult ψ.val ψ_nt.val) ∧
    ¬ Is2CohomologousMult ψ_nt.val (1 : Cocycle2Mult H).val := by
  refine ⟨fun ψ => ?_, fun h => ?_⟩
  · rcases sq_eq_one_iff.mp (v4_comm_ratio_sq ha2 hab ψ.isCocycle) with h1 | hm1
    · exact Or.inl (v4_is2Coboundary_of_symm ha2 hb2 hab ha1 hb1 hneq hcov ψ.isCocycle
        (unit_eq_of_mul_star_eq_one (ψ.isCocycle.unit b a) h1))
    · right
      let φ : Cocycle2Mult H := ψ * ψ_nt⁻¹
      have hφr : φ.val a b * star (φ.val b a) = 1 := by
        change (ψ.val a b * star (ψ_nt.val a b)) * star (ψ.val b a * star (ψ_nt.val b a)) = 1
        calc _ = (ψ.val a b * star (ψ.val b a)) * star (ψ_nt.val a b * star (ψ_nt.val b a)) := by
              simp only [star_mul, star_star]; ring
          _ = (-1) * star (-1 : ℂ) := by rw [hm1, hnt]
          _ = 1 := by simp
      rcases v4_is2Coboundary_of_symm ha2 hb2 hab ha1 hb1 hneq hcov φ.isCocycle
          (unit_eq_of_mul_star_eq_one (φ.isCocycle.unit b a) hφr) with ⟨ε, hε, heq⟩
      refine ⟨ε, hε, fun x y => ?_⟩
      have h0 := heq x y; change ψ.val x y * star (ψ_nt.val x y) = 1 * coboundary2Mult ε x y at h0
      rw [one_mul] at h0
      calc ψ.val x y = (ψ.val x y * star (ψ_nt.val x y)) * ψ_nt.val x y := by
            rw [mul_assoc, unit_star_mul (ψ_nt.isCocycle.unit x y), mul_one]
        _ = ψ_nt.val x y * coboundary2Mult ε x y := by rw [h0, mul_comm]
  · have := comm_ratio_eq_of_cohomologous h hab
    rw [hnt] at this; change (-1 : ℂ) = 1 * star (1 : ℂ) at this; norm_num at this

/-- Convenience Mackey helper from explicit double-coset cover and disjointness. -/
theorem mackey_mul_of_reps {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι]
    (p₁ p₂ : OstrikPair G) (reps : ι → G)
    (hsurj : ∀ g : G, ∃ i : ι, ∃ h₁ ∈ p₁.H, ∃ h₂ ∈ p₂.H, h₁ * reps i * h₂ = g)
    (hinj : ∀ i j : ι, i ≠ j → ∀ h₁ ∈ p₁.H, ∀ h₂ ∈ p₂.H, h₁ * reps i * h₂ ≠ reps j) :
    TwoRepK0.ofSimple (Quotient.mk (ostrikSetoid G) p₁) *
      TwoRepK0.ofSimple (Quotient.mk (ostrikSetoid G) p₂) =
      ∑ i : ι, TwoRepK0.ofSimple (Quotient.mk (ostrikSetoid G) (TwoRepK0.mackeyPair p₁ p₂ (reps i))) :=
  TwoRepK0.mackey_mul_simple_of_equiv p₁ p₂ reps
    ⟨fun i j hij => by
       by_contra hne; rcases Quotient.exact hij with ⟨h₁, hh₁, h₂, hh₂, heq⟩
       exact hinj i j hne h₁ hh₁ h₂ hh₂ heq,
     fun d => Quotient.inductionOn d fun g =>
       let ⟨i, h₁, hh₁, h₂, hh₂, heq⟩ := hsurj g; ⟨i, Quotient.sound ⟨h₁, hh₁, h₂, hh₂, heq⟩⟩⟩

theorem ostrikEquiv_triv_of_conj {G : Type*} [Group G] {H₁ H₂ : Subgroup G} (g : G)
    (hH : conjSubgroup g H₁ = H₂) : OstrikEquiv ⟨H₁, 1⟩ ⟨H₂, 1⟩ :=
  ⟨g, hH, fun _ => 1, fun _ => by simp, fun _ _ => by simp [coboundary2Mult]; rfl⟩

theorem ostrikEquiv_mackey_triv {G : Type*} [Group G] {H₁ H₂ H₀ : Subgroup G} (r g : G)
    (hH : conjSubgroup g (H₁ ⊓ conjSubgroup r H₂) = H₀) :
    OstrikEquiv (TwoRepK0.mackeyPair ⟨H₁, 1⟩ ⟨H₂, 1⟩ r) ⟨H₀, 1⟩ :=
  ⟨g, hH, fun _ => 1, fun _ => by simp, fun _ _ => by
    change ((1 : ℂ) * 1) = (1 : ℂ) * coboundary2Mult (fun _ => 1) _ _
    simp [coboundary2Mult]⟩

theorem ostrikEquiv_triv_of_coboundary {G : Type*} [Group G] (p : OstrikPair G) {H₀ : Subgroup G}
    (g : G) (hH : conjSubgroup g p.H = H₀) (hcob : Is2CoboundaryMult p.ψ.val) :
    OstrikEquiv p ⟨H₀, 1⟩ :=
  (ostrikEquiv_equivalence G).trans (ostrikEquiv_of_same_subgroup (ψ₂ := 1) hcob)
    (ostrikEquiv_triv_of_conj g hH)

/-- Concrete 3+1D subgroup-condensation projector `P_H` on `ℂ^G`:
`P_Hᴴ = P_H`, `P_H² = P_H`, and `tr(P_H) = [G : H] = dim₂(H)`. -/
noncomputable def condensationProj {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] : Matrix G G ℂ :=
  Matrix.of fun g₁ g₂ => if g₁⁻¹ * g₂ ∈ H then (1 / (Fintype.card H : ℂ)) else 0

theorem condensationProj_spec {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    (condensationProj H)ᴴ = condensationProj H ∧
    condensationProj H * condensationProj H = condensationProj H ∧
    Matrix.trace (condensationProj H) = (H.index : ℂ) := by
  have hH0 : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · ext g₁ g₂; simp only [Matrix.conjTranspose_apply, condensationProj, Matrix.of_apply]
    have hiff : g₂⁻¹ * g₁ ∈ H ↔ g₁⁻¹ * g₂ ∈ H := by rw [show g₂⁻¹ * g₁ = (g₁⁻¹ * g₂)⁻¹ by group, H.inv_mem_iff]
    by_cases h1 : g₂⁻¹ * g₁ ∈ H
    · simp [h1, hiff.mp h1]
    · have h2 : g₁⁻¹ * g₂ ∉ H := fun h => h1 (hiff.mpr h)
      simp [h1, h2]
  · ext g₁ g₂; rw [Matrix.mul_apply]; simp only [condensationProj, Matrix.of_apply]
    split_ifs with h12
    · have hfilt : (Finset.univ.filter fun k : G => g₁⁻¹ * k ∈ H ∧ k⁻¹ * g₂ ∈ H).card = Fintype.card H :=
        Finset.card_bij (fun k hk => ⟨g₁⁻¹ * k, (Finset.mem_filter.mp hk).2.1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => mul_left_cancel (congrArg Subtype.val h))
          (fun h _ => ⟨g₁ * h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h.2], by
            rw [show (g₁ * h.1)⁻¹ * g₂ = h.1⁻¹ * (g₁⁻¹ * g₂) by group]; exact H.mul_mem (H.inv_mem h.2) h12⟩,
            Subtype.ext (by simp)⟩)
      have hsum : (∑ k : G, (if g₁⁻¹ * k ∈ H then (1 / (Fintype.card H : ℂ)) else 0) *
            (if k⁻¹ * g₂ ∈ H then (1 / (Fintype.card H : ℂ)) else 0)) =
          ∑ _k ∈ Finset.univ.filter (fun k : G => g₁⁻¹ * k ∈ H ∧ k⁻¹ * g₂ ∈ H),
            (1 / ((Fintype.card H : ℂ) ^ 2)) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : g₁⁻¹ * k ∈ H <;> by_cases h2 : k⁻¹ * g₂ ∈ H <;> simp [h1, h2]; ring
      rw [hsum, Finset.sum_const, nsmul_eq_mul, hfilt]; field_simp [hH0]
    · refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : g₁⁻¹ * k ∈ H <;> by_cases h2 : k⁻¹ * g₂ ∈ H
      · exact absurd (by simpa [mul_assoc] using H.mul_mem h1 h2) h12
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  · simp only [Matrix.trace, Matrix.diag_apply, condensationProj, Matrix.of_apply, inv_mul_cancel, H.one_mem, ↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlag : (H.index : ℂ) * (Fintype.card H : ℂ) = (Fintype.card G : ℂ) := by
      exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using H.index_mul_card : H.index * Fintype.card H = Fintype.card G)
    field_simp [hH0]; rw [mul_comm]; exact hlag.symm

/-! ### 2. Concrete Fusion Ring `2Rep(ℤ₂)` -/

abbrev Z2 := Multiplicative (ZMod 2)
def z2Pair : Fin 2 → OstrikPair Z2 | 0 => ⟨⊤, 1⟩ | 1 => ⟨⊥, 1⟩
def z2Simple (i : Fin 2) : SimpleTwoRep Z2 := Quotient.mk (ostrikSetoid Z2) (z2Pair i)
noncomputable def z2K0 (i : Fin 2) : TwoRepK0 Z2 := TwoRepK0.ofSimple (z2Simple i)

/-- Complete 2-element classification of `2Rep(ℤ₂)` and exact `C ⊠ C = 2 C` fusion. -/
theorem twoRepZ2_classification_and_fusion :
    Function.Bijective z2Simple ∧
    (TwoRepK0.dim2 (z2K0 0) = 1 ∧ TwoRepK0.dim2 (z2K0 1) = 2) ∧
    (z2K0 0 = 1 ∧ z2K0 1 * z2K0 1 = 2 • z2K0 1) := by
  classical
  have hd0 : TwoRepK0.dim2 (z2K0 0) = 1 := by rw [z2K0, TwoRepK0.dim2_ofSimple]; exact Subgroup.index_top
  have hd1 : TwoRepK0.dim2 (z2K0 1) = 2 := by
    rw [z2K0, TwoRepK0.dim2_ofSimple]; change (⊥ : Subgroup Z2).index = 2
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card]; decide
  have hbij : Function.Bijective z2Simple := by
    refine ⟨fun i j hij => ?_, fun s => Quotient.inductionOn s fun p => ?_⟩
    · have hd : TwoRepK0.dim2 (z2K0 i) = TwoRepK0.dim2 (z2K0 j) := by
        rw [z2K0, z2K0, TwoRepK0.dim2_ofSimple, TwoRepK0.dim2_ofSimple, hij]
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [hd0, hd1] at hd)
    · by_cases h1 : Multiplicative.ofAdd (1 : ZMod 2) ∈ p.H
      · have htop : p.H = ⊤ := by
          ext x; simp only [Subgroup.mem_top, iff_true]
          rcases (by decide : ∀ u : Z2, u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 2)) x with rfl | rfl
          · exact p.H.one_mem
          · exact h1
        have hcard2 : Fintype.card p.H = 2 := by
          have : Fintype.card p.H = Fintype.card (⊤ : Subgroup Z2) := Fintype.card_congr (Equiv.setCongr (congrArg SetLike.coe htop))
          rw [this]; exact (Fintype.card_congr Subgroup.topEquiv.toEquiv).trans (by decide)
        have hcyc : Is2CoboundaryMult p.ψ.val := is2CoboundaryMult_of_cyclic ⟨Multiplicative.ofAdd 1, htop ▸ trivial⟩
          (fun x => by
            rcases (by decide : ∀ u : Z2, u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 2)) x.1 with h0 | h1'
            · exact ⟨⟨0, Fintype.card_pos⟩, Subtype.ext h0⟩
            · exact ⟨⟨1, by omega⟩, Subtype.ext (by simp [h1'])⟩) p.ψ.isCocycle
        exact ⟨0, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : Z2) (by ext x; simp [mem_conjSubgroup_iff, htop]) hcyc)).symm⟩
      · have hbot : p.H = ⊥ := by
          ext x; simp only [Subgroup.mem_bot]
          rcases (by decide : ∀ u : Z2, u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 2)) x with rfl | rfl
          · simp [p.H.one_mem]
          · simp [h1, show (Multiplicative.ofAdd (1 : ZMod 2) : Z2) ≠ 1 by decide]
        have hcyc : Is2CoboundaryMult p.ψ.val := is2CoboundaryMult_of_cyclic (1 : p.H)
          (fun x => ⟨⟨0, Fintype.card_pos⟩, Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ x.2))⟩) p.ψ.isCocycle
        exact ⟨1, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : Z2) (by ext x; simp [mem_conjSubgroup_iff, hbot]) hcyc)).symm⟩
  have h1eq : z2K0 0 = 1 := TwoRepK0.ofSimple_topSimple_one
  have hCC : z2K0 1 * z2K0 1 = 2 • z2K0 1 := by
    let reps : Fin 2 → Z2 := fun | 0 => 1 | 1 => Multiplicative.ofAdd 1
    rw [z2K0, z2Simple, mackey_mul_of_reps (z2Pair 1) (z2Pair 1) reps
      (fun g => by rcases (by decide : ∀ u : Z2, u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 2)) g with rfl | rfl
                   · exact ⟨0, 1, rfl, 1, rfl, by simp [reps]⟩
                   · exact ⟨1, 1, rfl, 1, rfl, by simp [reps]⟩)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by
        rw [Subgroup.mem_bot.mp hh₁, Subgroup.mem_bot.mp hh₂, one_mul, mul_one]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | (dsimp [reps]; decide)),
      Fin.sum_univ_two, two_nsmul]
    have hmk : ∀ i : Fin 2, Quotient.mk (ostrikSetoid Z2) (TwoRepK0.mackeyPair (z2Pair 1) (z2Pair 1) (reps i)) = z2Simple 1 := fun i =>
      Quotient.sound (ostrikEquiv_mackey_triv (reps i) (1 : Z2) (by ext x; simp [mem_conjSubgroup_iff]))
    rw [hmk 0, hmk 1]; rfl
  exact ⟨hbij, ⟨hd0, hd1⟩, ⟨h1eq, hCC⟩⟩

/-! ### 3. Concrete Fusion Ring `2Rep(ℤ₂ × ℤ₂)` and Exact SPT Absorption -/

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
def v4a : V4 := Multiplicative.ofAdd (1, 0)
def v4b : V4 := Multiplicative.ofAdd (0, 1)
def v4ab : V4 := Multiplicative.ofAdd (1, 1)

/-- The nontrivial AKLT 2-cocycle `ψ_AKLT((x₁,x₂), (y₁,y₂)) = (-1)^{x₁ y₂}` in `H²(ℤ₂², U(1))`. -/
def psiAKLT : Cocycle2Mult V4 where
  val x y := if (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd y).2 = 1 then -1 else 1
  isCocycle :=
    { unit := fun _ _ => by split_ifs <;> simp
      norm_left := fun _ => by simp
      norm_right := fun _ => by simp
      cocycle := fun x y z => by
        have hz : (1 : ZMod 2) + 1 = 0 := by decide
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        rcases (by decide : ∀ u : V4, u = 1 ∨ u = v4a ∨ u = v4b ∨ u = v4ab) x with rfl | rfl | rfl | rfl <;>
        rcases (by decide : ∀ u : V4, u = 1 ∨ u = v4a ∨ u = v4b ∨ u = v4ab) y with rfl | rfl | rfl | rfl <;>
        rcases (by decide : ∀ u : V4, u = 1 ∨ u = v4a ∨ u = v4b ∨ u = v4ab) z with rfl | rfl | rfl | rfl <;>
        simp [v4a, v4b, v4ab, hz, h01] }

abbrev subV4a : Subgroup V4 := subgroupOfFinset ({1, v4a} : Finset V4) (by decide) (by decide) (by decide)
abbrev subV4b : Subgroup V4 := subgroupOfFinset ({1, v4b} : Finset V4) (by decide) (by decide) (by decide)
abbrev subV4ab : Subgroup V4 := subgroupOfFinset ({1, v4ab} : Finset V4) (by decide) (by decide) (by decide)

/-- The 6 simple surfaces of `2Rep(ℤ₂ × ℤ₂)`:
`0: 1`, `1: V_SPT = (⊤, ψ_AKLT)`, `2: C_a`, `3: C_b`, `4: C_ab`, `5: C_1`. -/
def v4Pair : Fin 6 → OstrikPair V4
  | 0 => ⟨⊤, 1⟩ | 1 => ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) psiAKLT⟩
  | 2 => ⟨subV4a, 1⟩ | 3 => ⟨subV4b, 1⟩ | 4 => ⟨subV4ab, 1⟩ | 5 => ⟨⊥, 1⟩
def v4Simple (i : Fin 6) : SimpleTwoRep V4 := Quotient.mk (ostrikSetoid V4) (v4Pair i)
noncomputable def v4K0 (i : Fin 6) : TwoRepK0 V4 := TwoRepK0.ofSimple (v4Simple i)

private lemma v4_subgroup_cases (H : Subgroup V4) :
    H = ⊤ ∨ H = subV4a ∨ H = subV4b ∨ H = subV4ab ∨ H = ⊥ := by
  have hcov : ∀ x : V4, x = 1 ∨ x = v4a ∨ x = v4b ∨ x = v4ab := by decide
  have ha1 : v4a ≠ 1 := by decide
  have hb1 : v4b ≠ 1 := by decide
  have hab1 : v4ab ≠ 1 := by decide
  have hab' : v4a ≠ v4b := by decide
  have haab : v4a ≠ v4ab := by decide
  have hbab : v4b ≠ v4ab := by decide
  by_cases ha : v4a ∈ H <;> by_cases hb : v4b ∈ H <;> by_cases hab : v4ab ∈ H
  · left; ext x; simp only [Subgroup.mem_top, iff_true]; rcases hcov x with rfl | rfl | rfl | rfl <;> first | exact H.one_mem | assumption
  · exact absurd (H.mul_mem ha hb) hab
  · exact absurd (by simpa [show v4a * v4ab = v4b by decide] using H.mul_mem ha hab) hb
  · right; left; ext x; rw [subV4a, mem_subgroupOfFinset]
    rcases hcov x with rfl | rfl | rfl | rfl <;> simp [ha, hb, hab, H.one_mem, ha1, hb1, hab1, hab'.symm, haab.symm]
  · exact absurd (by simpa [show v4b * v4ab = v4a by decide] using H.mul_mem hb hab) ha
  · right; right; left; ext x; rw [subV4b, mem_subgroupOfFinset]
    rcases hcov x with rfl | rfl | rfl | rfl <;> simp [ha, hb, hab, H.one_mem, ha1, hb1, hab1, hab', hbab.symm]
  · right; right; right; left; ext x; rw [subV4ab, mem_subgroupOfFinset]
    rcases hcov x with rfl | rfl | rfl | rfl <;> simp [ha, hb, hab, H.one_mem, ha1, hb1, hab1, haab, hbab]
  · right; right; right; right; ext x; simp only [Subgroup.mem_bot]
    rcases hcov x with rfl | rfl | rfl | rfl <;> simp [ha, hb, hab, H.one_mem, ha1, hb1, hab1]

private lemma v4_proper_cyclic (H : Subgroup V4) (hH : H = subV4a ∨ H = subV4b ∨ H = subV4ab ∨ H = ⊥)
    (ψ : Cocycle2Mult H) : Is2CoboundaryMult ψ.val := by
  rcases hH with rfl | rfl | rfl | rfl
  · have hc : Fintype.card subV4a = 2 := by rw [card_subgroupOfFinset]; decide
    exact is2CoboundaryMult_of_cyclic ⟨v4a, by decide⟩ (fun x => by
      have hx : x.1 ∈ ({1, v4a} : Finset V4) := x.2
      rcases Finset.mem_insert.mp hx with h0 | h1
      · exact ⟨⟨0, Fintype.card_pos⟩, Subtype.ext h0⟩
      · exact ⟨⟨1, by omega⟩, Subtype.ext (by simp [Finset.mem_singleton.mp h1])⟩) ψ.isCocycle
  · have hc : Fintype.card subV4b = 2 := by rw [card_subgroupOfFinset]; decide
    exact is2CoboundaryMult_of_cyclic ⟨v4b, by decide⟩ (fun x => by
      have hx : x.1 ∈ ({1, v4b} : Finset V4) := x.2
      rcases Finset.mem_insert.mp hx with h0 | h1
      · exact ⟨⟨0, Fintype.card_pos⟩, Subtype.ext h0⟩
      · exact ⟨⟨1, by omega⟩, Subtype.ext (by simp [Finset.mem_singleton.mp h1])⟩) ψ.isCocycle
  · have hc : Fintype.card subV4ab = 2 := by rw [card_subgroupOfFinset]; decide
    exact is2CoboundaryMult_of_cyclic ⟨v4ab, by decide⟩ (fun x => by
      have hx : x.1 ∈ ({1, v4ab} : Finset V4) := x.2
      rcases Finset.mem_insert.mp hx with h0 | h1
      · exact ⟨⟨0, Fintype.card_pos⟩, Subtype.ext h0⟩
      · exact ⟨⟨1, by omega⟩, Subtype.ext (by simp [Finset.mem_singleton.mp h1])⟩) ψ.isCocycle
  · exact is2CoboundaryMult_of_cyclic (1 : (⊥ : Subgroup V4))
      (fun x => ⟨⟨0, Fintype.card_pos⟩, Subtype.ext (Subgroup.mem_bot.mp x.2)⟩) ψ.isCocycle

/-- **Complete Classification of `2Rep(ℤ₂ × ℤ₂)` (6 simple surfaces, 2 invertible) & Exact SPT
Absorption:** `V_SPT ⊠ V_SPT = 1`, `V_SPT ⊠ C_H = C_H` for every proper subgroup `H < ℤ₂²`,
and non-invertible condensation rules `C_a² = 2 C_a`, `C_a ⊠ C_b = C_1`, `C_1² = 4 C_1`. -/
theorem twoRepV4_classification_and_fusion :
    Function.Bijective v4Simple ∧
    (v4K0 0 = 1 ∧ v4K0 1 * v4K0 1 = 1) ∧
    (v4K0 1 * v4K0 2 = v4K0 2 ∧ v4K0 1 * v4K0 3 = v4K0 3 ∧
      v4K0 1 * v4K0 4 = v4K0 4 ∧ v4K0 1 * v4K0 5 = v4K0 5) ∧
    (v4K0 2 * v4K0 2 = 2 • v4K0 2 ∧ v4K0 2 * v4K0 3 = v4K0 5 ∧ v4K0 5 * v4K0 5 = 4 • v4K0 5) := by
  have hdich := v4_h2_dichotomy (a := v4a) (b := v4b) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) psiAKLT (by norm_num [psiAKLT, v4a, v4b])
  have hbij : Function.Bijective v4Simple := by
    refine ⟨fun i j hij => ?_, fun s => Quotient.inductionOn s fun p => ?_⟩
    · rcases Quotient.exact hij with ⟨g, hH, ε, hε, heq⟩
      have hsub_eq : (v4Pair i).H = (v4Pair j).H := by
        rw [← hH]; ext x; rw [mem_conjSubgroup_iff, show g⁻¹ * x * g = x by rw [mul_comm _ g, mul_inv_cancel_left]]
      have hiff : ∀ x : V4, x ∈ (v4Pair i).H ↔ x ∈ (v4Pair j).H := fun x => by rw [hsub_eq]
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | (exfalso; simp only [v4Pair, Subgroup.mem_top, Subgroup.mem_bot, mem_subgroupOfFinset] at hiff; revert hiff; decide)
        | skip
      · exfalso; apply hdich.2; apply is2CohomologousMult_symm
        exact ⟨fun x => ε ⟨x, trivial⟩, fun x => hε ⟨x, trivial⟩, fun a b => by
          have h0 := heq ⟨a, trivial⟩ ⟨b, trivial⟩
          change (1 : ℂ) = psiAKLT.val a b * (ε ⟨a, trivial⟩ * ε ⟨b, trivial⟩ * star (ε ⟨a * b, trivial⟩)) at h0
          exact h0⟩
      · exfalso; apply hdich.2
        exact ⟨fun x => ε ⟨x, trivial⟩, fun x => hε ⟨x, trivial⟩, fun a b => by
          have h0 := heq ⟨a, trivial⟩ ⟨b, trivial⟩
          change psiAKLT.val (g⁻¹ * a * g) (g⁻¹ * b * g) =
            (1 : ℂ) * (ε ⟨a, trivial⟩ * ε ⟨b, trivial⟩ * star (ε ⟨a * b, trivial⟩)) at h0
          change psiAKLT.val a b =
            (1 : ℂ) * (ε ⟨a, trivial⟩ * ε ⟨b, trivial⟩ * star (ε ⟨a * b, trivial⟩))
          simpa [show g⁻¹ * a * g = a by rw [mul_comm _ g, mul_inv_cancel_left],
            show g⁻¹ * b * g = b by rw [mul_comm _ g, mul_inv_cancel_left]] using h0⟩
    · rcases v4_subgroup_cases p.H with htop | ha | hb | hab | hbot
      · let ψG : Cocycle2Mult V4 :=
          ⟨fun a b => p.ψ.val ⟨a, htop ▸ trivial⟩ ⟨b, htop ▸ trivial⟩,
           ⟨fun _ _ => p.ψ.isCocycle.unit _ _, fun _ => p.ψ.isCocycle.norm_left _,
            fun _ => p.ψ.isCocycle.norm_right _, fun _ _ _ => p.ψ.isCocycle.cocycle _ _ _⟩⟩
        rcases hdich.1 ψG with ⟨ε, hε, heq⟩ | ⟨ε, hε, heq⟩
        · exact ⟨0, (Quotient.sound (show OstrikEquiv p (v4Pair 0) from ⟨(1 : V4),
            by ext x; simp [v4Pair, mem_conjSubgroup_iff, htop],
            fun x => ε x.1, fun x => hε x.1, fun a b => by
              have h0 := heq a.1 b.1
              change p.ψ.val ⟨a.1, _⟩ ⟨b.1, _⟩ = (1 : ℂ) * (ε a.1 * ε b.1 * star (ε (a.1 * b.1))) at h0
              change p.ψ.val ⟨(1 : V4)⁻¹ * a.1 * 1, _⟩ ⟨(1 : V4)⁻¹ * b.1 * 1, _⟩ =
                (1 : ℂ) * (ε a.1 * ε b.1 * star (ε (a.1 * b.1)))
              simpa using h0⟩)).symm⟩
        · exact ⟨1, (Quotient.sound (show OstrikEquiv p (v4Pair 1) from ⟨(1 : V4),
            by ext x; simp [v4Pair, mem_conjSubgroup_iff, htop],
            fun x => ε x.1, fun x => hε x.1, fun a b => by
              have h0 := heq a.1 b.1
              change p.ψ.val ⟨a.1, _⟩ ⟨b.1, _⟩ = psiAKLT.val a.1 b.1 * (ε a.1 * ε b.1 * star (ε (a.1 * b.1))) at h0
              change p.ψ.val ⟨(1 : V4)⁻¹ * a.1 * 1, _⟩ ⟨(1 : V4)⁻¹ * b.1 * 1, _⟩ =
                psiAKLT.val a.1 b.1 * (ε a.1 * ε b.1 * star (ε (a.1 * b.1)))
              simpa using h0⟩)).symm⟩
      · exact ⟨2, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : V4) (by ext x; simp [mem_conjSubgroup_iff, ha])
          (v4_proper_cyclic p.H (Or.inl ha) p.ψ))).symm⟩
      · exact ⟨3, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : V4) (by ext x; simp [mem_conjSubgroup_iff, hb])
          (v4_proper_cyclic p.H (Or.inr (Or.inl hb)) p.ψ))).symm⟩
      · exact ⟨4, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : V4) (by ext x; simp [mem_conjSubgroup_iff, hab])
          (v4_proper_cyclic p.H (Or.inr (Or.inr (Or.inl hab))) p.ψ))).symm⟩
      · exact ⟨5, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : V4) (by ext x; simp [mem_conjSubgroup_iff, hbot])
          (v4_proper_cyclic p.H (Or.inr (Or.inr (Or.inr hbot))) p.ψ))).symm⟩
  have h1eq : v4K0 0 = 1 := TwoRepK0.ofSimple_topSimple_one
  have hSPT2 : v4K0 1 * v4K0 1 = 1 := by
    change TwoRepK0.ofSimple (TwoRepK0.topSimple ⟦psiAKLT⟧) * TwoRepK0.ofSimple (TwoRepK0.topSimple ⟦psiAKLT⟧) = 1
    rw [TwoRepK0.ofSimple_topSimple_mul, ← TwoRepK0.ofSimple_topSimple_one]; congr 2; apply Quotient.sound
    exact ⟨fun _ => 1, fun _ => by simp, fun a b => by
      change psiAKLT.val a b * psiAKLT.val a b = 1 * coboundary2Mult (fun _ => 1) a b
      simp only [psiAKLT, coboundary2Mult, star_one, mul_one]; split_ifs <;> norm_num⟩
  have hAbsorb : ∀ (i : Fin 6) (hi : (v4Pair i).H = subV4a ∨ (v4Pair i).H = subV4b ∨ (v4Pair i).H = subV4ab ∨ (v4Pair i).H = ⊥),
      (v4Pair i).ψ = 1 → v4K0 1 * v4K0 i = v4K0 i := fun i hi hψ1 => by
    rw [v4K0, v4K0, v4Simple, v4Simple, mackey_mul_of_reps (v4Pair 1) (v4Pair i) (fun _ : Unit => (1 : V4))
      (fun g => ⟨(), g, trivial, 1, (v4Pair i).H.one_mem, by simp⟩) (fun _ _ h => absurd rfl h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]; congr 1; apply Quotient.sound
    have hH : conjSubgroup (1 : V4) (TwoRepK0.mackeyPair (v4Pair 1) (v4Pair i) 1).H = (v4Pair i).H := by
      ext x; simp [TwoRepK0.mackeyPair, v4Pair, mem_conjSubgroup_iff]
    have hHeq : (TwoRepK0.mackeyPair (v4Pair 1) (v4Pair i) 1).H = (v4Pair i).H := by
      ext x; simp [TwoRepK0.mackeyPair, v4Pair, mem_conjSubgroup_iff]
    have hcob := v4_proper_cyclic _ (by rwa [hHeq]) (TwoRepK0.mackeyPair (v4Pair 1) (v4Pair i) 1).ψ
    have hfin := ostrikEquiv_triv_of_coboundary (TwoRepK0.mackeyPair (v4Pair 1) (v4Pair i) 1) (1 : V4) hH hcob
    have hpeq : (⟨(v4Pair i).H, 1⟩ : OstrikPair V4) = v4Pair i := by rw [← hψ1]
    rwa [hpeq] at hfin
  have hCa2 : v4K0 2 * v4K0 2 = 2 • v4K0 2 := by
    let reps : Fin 2 → V4 := fun | 0 => 1 | 1 => v4b
    rw [v4K0, v4Simple, mackey_mul_of_reps (v4Pair 2) (v4Pair 2) reps
      (fun g => by
        dsimp only [v4Pair]
        rcases (by decide : ∀ u : V4, u = 1 ∨ u = v4a ∨ u = v4b ∨ u = v4ab) g with rfl | rfl | rfl | rfl
        · exact ⟨0, 1, by decide, 1, by decide, by decide⟩
        · exact ⟨0, v4a, by decide, 1, by decide, by decide⟩
        · exact ⟨1, 1, by decide, 1, by decide, by decide⟩
        · exact ⟨1, v4a, by decide, 1, by decide, by decide⟩)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by
        dsimp only [v4Pair] at hh₁ hh₂
        fin_cases i <;> fin_cases j <;> (revert hne h₁ hh₁ h₂ hh₂; decide)),
      Fin.sum_univ_two, two_nsmul]
    have hmk : ∀ i : Fin 2, Quotient.mk (ostrikSetoid V4) (TwoRepK0.mackeyPair (v4Pair 2) (v4Pair 2) (reps i)) = v4Simple 2 := fun i =>
      Quotient.sound (ostrikEquiv_mackey_triv (reps i) (1 : V4) (by
        ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf]
        fin_cases i <;> (revert x; decide)))
    rw [hmk 0, hmk 1]; rfl
  have hCab : v4K0 2 * v4K0 3 = v4K0 5 := by
    rw [v4K0, v4K0, v4Simple, v4Simple, mackey_mul_of_reps (v4Pair 2) (v4Pair 3) (fun _ : Unit => (1 : V4))
      (fun g => by
        dsimp only [v4Pair]
        rcases (by decide : ∀ u : V4, u = 1 ∨ u = v4a ∨ u = v4b ∨ u = v4ab) g with rfl | rfl | rfl | rfl
        · exact ⟨(), 1, by decide, 1, by decide, by decide⟩
        · exact ⟨(), v4a, by decide, 1, by decide, by decide⟩
        · exact ⟨(), 1, by decide, v4b, by decide, by decide⟩
        · exact ⟨(), v4a, by decide, v4b, by decide, by decide⟩)
      (fun _ _ h => absurd rfl h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]; congr 1
    exact Quotient.sound (ostrikEquiv_mackey_triv (1 : V4) (1 : V4) (by
      ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf, Subgroup.mem_bot]; revert x; decide))
  have hC12 : v4K0 5 * v4K0 5 = 4 • v4K0 5 := by
    rw [v4K0, v4Simple, mackey_mul_of_reps (v4Pair 5) (v4Pair 5) (id : V4 → V4)
      (fun g => ⟨g, 1, rfl, 1, rfl, by simp⟩)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by rw [Subgroup.mem_bot.mp hh₁, Subgroup.mem_bot.mp hh₂]; simpa using hne)]
    have hmk : ∀ g : V4, Quotient.mk (ostrikSetoid V4) (TwoRepK0.mackeyPair (v4Pair 5) (v4Pair 5) g) = v4Simple 5 := fun g =>
      Quotient.sound (ostrikEquiv_mackey_triv g (1 : V4) (by ext x; simp [mem_conjSubgroup_iff]))
    simp_rw [hmk]; rw [Finset.sum_const, Finset.card_univ, show Fintype.card V4 = 4 by decide]; rfl
  exact ⟨hbij, ⟨h1eq, hSPT2⟩,
    ⟨hAbsorb 2 (Or.inl rfl) rfl, hAbsorb 3 (Or.inr (Or.inl rfl)) rfl,
     hAbsorb 4 (Or.inr (Or.inr (Or.inl rfl))) rfl, hAbsorb 5 (Or.inr (Or.inr (Or.inr rfl))) rfl⟩,
    ⟨hCa2, hCab, hC12⟩⟩

end EverythingIsALie.GeneralizedSymmetries.TwoRepG
