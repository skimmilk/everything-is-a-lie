/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoRepGConcreteFusion
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTS3

/-!
# Concrete Non-Invertible 2-Fusion Ring `2Rep(S₃)`, `SymTFT` Bridge, & Matrix Realization

Establishes the complete structure of the 3+1D non-invertible higher 2-representation symmetry
`2Rep(S₃)` directly inside `TwoRepK0 S3`:
1. **`H²(S₃, U(1)) = 1` (`s3_h2_trivial`):** Proves every normalized `U(1)`-valued 2-cocycle on
   `S₃` is a 2-coboundary.
2. **Complete 4-Surface Classification (`s3Simple_bijective`, `s3K0_dims`):** Classifies all 4 simple
   surfaces `{1, D₂, D₃, D₆}` corresponding to the 4 subgroup conjugacy classes `{S₃, ℤ₃, ℤ₂, 1}`
   with exact 2-dimensions `(1, 2, 3, 6)`.
3. **Complete `4 × 4` Non-Invertible 2-Fusion Table (`twoRepS3_fusion_table`):** Proves all 16
   products in `TwoRepK0 S3`, including `D₂ ⊠ D₂ = 2 D₂`, `D₂ ⊠ D₃ = D₆`, `D₂ ⊠ D₆ = 2 D₆`,
   **`D₃ ⊠ D₃ = D₃ ⊕ D₆`**, `D₃ ⊠ D₆ = 3 D₆`, and `D₆ ⊠ D₆ = 6 D₆`.
4. **SymTFT Davydov Bridge (`twoRepS3_equiv_symTFTS3_lagrangian`):** Exact 4-element bijection
   between `SimpleTwoRep S3` and the 4 bosonic Lagrangian boundaries of `Z(Vec_{S₃}) = 𝒟(S₃)`.
5. **Faithful `4 × 4` Matrix Representation, Perron–Frobenius `(1, 2, 3, 6)`, Endomorphism Ranks
   `(3, 3, 2, 1)`, & 3+1D Condensation Projectors (`twoRepS3_matrix_pf_and_condensation`).**
-/

namespace EverythingIsALie.GeneralizedSymmetries.TwoRepG

open EverythingIsALie.GeneralizedSymmetries.SymTFTS3
open scoped Matrix

/-! ### 1. Semidirect Parametrization of `S₃` and Triviality `H²(S₃, U(1)) = 1` -/

local instance instDecidableMemTop {G : Type*} [Group G] : DecidablePred (· ∈ (⊤ : Subgroup G)) :=
  fun _ => isTrue trivial

local instance instDecidableMemBot {G : Type*} [Group G] [DecidableEq G] :
    DecidablePred (· ∈ (⊥ : Subgroup G)) :=
  fun x => decidable_of_iff (x = 1) Subgroup.mem_bot.symm

/-- Canonical semidirect parametrization `ℤ₃ ⋊ ℤ₂ ≃ S₃`, `(i, j) ↦ r^i s^j`. -/
def s3Elem (p : ZMod 3 × ZMod 2) : S3 := cycle3 ^ p.1.val * (if p.2 = 0 then 1 else swap01)

private lemma s3Elem_bijective : Function.Bijective s3Elem := by
  refine ⟨by decide, fun g => ?_⟩
  revert g; decide

private lemma s3Elem_mul (i k : ZMod 3) (j l : ZMod 2) :
    s3Elem (i, j) * s3Elem (k, l) = s3Elem (if j = 0 then i + k else i - k, j + l) := by
  revert i k j l; decide

private lemma s3_decomp (g : S3) :
    g = 1 ∨ g = cycle3 ∨ g = cycle3 ^ 2 ∨ g = swap01 ∨ g = cycle3 * swap01 ∨ g = cycle3 ^ 2 * swap01 := by
  revert g; decide

/-- Subgroup representatives `ℤ₃` and `ℤ₂` in `S₃`. -/
abbrev subS3Z3 : Subgroup S3 :=
  subgroupOfFinset ({1, cycle3, cycle3 ^ 2} : Finset S3) (by decide) (by decide) (by decide)

abbrev subS3Z2 : Subgroup S3 :=
  subgroupOfFinset ({1, swap01} : Finset S3) (by decide) (by decide) (by decide)

/-- **`H²(S₃, U(1)) = 1`:** Every normalized `U(1)`-valued 2-cocycle on `S₃` is a 2-coboundary. -/
theorem s3_h2_trivial {ψ : S3 → S3 → ℂ} (hψ : Is2CocycleMult ψ) : Is2CoboundaryMult ψ := by
  classical
  let r := cycle3; let s := swap01
  have hcycR : Is2CoboundaryMult (Cocycle2Mult.pullback subS3Z3.subtype ⟨ψ, hψ⟩).val :=
    is2CoboundaryMult_of_cyclic ⟨r, by decide⟩ (fun x => by
      have hc : Fintype.card subS3Z3 = 3 := by rw [card_subgroupOfFinset]; decide
      have hx : x.1 ∈ ({1, cycle3, cycle3 ^ 2} : Finset S3) := x.2
      have hx' : x.1 = 1 ∨ x.1 = r ∨ x.1 = r ^ 2 := by simpa [r] using hx
      rcases hx' with h0 | h1 | h2
      · exact ⟨⟨0, Fintype.card_pos⟩, Subtype.ext h0⟩
      · exact ⟨⟨1, by omega⟩, Subtype.ext (by simp [h1])⟩
      · exact ⟨⟨2, by omega⟩, Subtype.ext (by simp [h2])⟩)
      (Cocycle2Mult.pullback subS3Z3.subtype ⟨ψ, hψ⟩).isCocycle
  rcases hcycR with ⟨ε₀, hε₀, hε₀_eq⟩
  have hε₀1 : ε₀ 1 = 1 := by
    have h0 := hε₀_eq 1 1; change ψ 1 1 = 1 * (ε₀ 1 * ε₀ 1 * star (ε₀ 1)) at h0
    rw [hψ.norm_left, one_mul, mul_assoc, unit_mul_star (hε₀ 1), mul_one] at h0; exact h0.symm
  let ε₁ : S3 → ℂ := fun x => if hx : x ∈ subS3Z3 then ε₀ ⟨x, hx⟩ else 1
  have hε₁_u : ∀ x, ‖ε₁ x‖ = 1 := fun x => by dsimp [ε₁]; split_ifs <;> simp [hε₀]
  have hε₁_1 : ε₁ 1 = 1 := by simp only [ε₁, subS3Z3.one_mem, ↓reduceDIte]; exact hε₀1
  let ψ₁ : Cocycle2Mult S3 := Cocycle2Mult.gauge ⟨ψ, hψ⟩ ε₁ hε₁_u hε₁_1
  have hψ₁_R : ∀ a b : S3, a ∈ subS3Z3 → b ∈ subS3Z3 → ψ₁.val a b = 1 := fun a b ha hb => by
    have h0 := hε₀_eq ⟨a, ha⟩ ⟨b, hb⟩; change ψ a b = 1 * coboundary2Mult ε₀ ⟨a, ha⟩ ⟨b, hb⟩ at h0; rw [one_mul] at h0
    change ψ a b * star (ε₁ a * ε₁ b * star (ε₁ (a * b))) = 1
    simp only [ε₁, ha, hb, subS3Z3.mul_mem ha hb, ↓reduceDIte]
    rw [h0]; exact unit_mul_star (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε₀, mul_one])
  rcases exists_unit_pow_eq (ψ₁.isCocycle.unit s s) (by decide : 0 < 2) with ⟨u, hu, hu2⟩
  let e := Equiv.ofBijective s3Elem s3Elem_bijective
  let ε₂ : S3 → ℂ := fun x =>
    if (e.symm x).2 = 0 then 1 else u * star (ψ₁.val (r ^ (e.symm x).1.val) s)
  have hε₂_u : ∀ x, ‖ε₂ x‖ = 1 := fun x => by dsimp [ε₂]; split_ifs <;> simp [hu, ψ₁.isCocycle.unit]
  have hε₂_0 : ∀ i : ZMod 3, ε₂ (s3Elem (i, 0)) = 1 := fun i => by
    have hs : e.symm (s3Elem (i, 0)) = (i, 0) := e.symm_apply_apply (i, 0)
    simp [ε₂, hs]
  have hε₂_1 : ∀ i : ZMod 3, ε₂ (s3Elem (i, 1)) = u * star (ψ₁.val (r ^ i.val) s) := fun i => by
    have hs : e.symm (s3Elem (i, 1)) = (i, 1) := e.symm_apply_apply (i, 1)
    simp [ε₂, hs]
  have hε₂_one : ε₂ 1 = 1 := by simpa [s3Elem] using hε₂_0 0
  let φ : Cocycle2Mult S3 := Cocycle2Mult.gauge ψ₁ ε₂ hε₂_u hε₂_one
  have hmemR : ∀ i : ZMod 3, s3Elem (i, 0) ∈ subS3Z3 := by decide
  have hφ_R : ∀ i k : ZMod 3, φ.val (s3Elem (i, 0)) (s3Elem (k, 0)) = 1 := fun i k => by
    change ψ₁.val _ _ * star (ε₂ (s3Elem (i, 0)) * ε₂ (s3Elem (k, 0)) * star (ε₂ (s3Elem (i, 0) * s3Elem (k, 0)))) = 1
    rw [hψ₁_R _ _ (hmemR i) (hmemR k), s3Elem_mul]; simp only [↓reduceIte, add_zero, hε₂_0]; simp
  have hs3_01 : s3Elem (0, 1) = s := by decide
  have hs3_10 : s3Elem (1, 0) = r := by decide
  have hε₂_s : ε₂ s = u := by
    have h0 := hε₂_1 0; rw [hs3_01] at h0; simpa [ψ₁.isCocycle.norm_left] using h0
  have hφ_rs : ∀ i : ZMod 3, φ.val (s3Elem (i, 0)) s = 1 := fun i => by
    have hmul : s3Elem (i, 0) * s = s3Elem (i, 1) := by rw [← hs3_01, s3Elem_mul]; simp
    have hri : s3Elem (i, 0) = r ^ i.val := by simp [s3Elem, r]
    change ψ₁.val _ _ * star (ε₂ (s3Elem (i, 0)) * ε₂ s * star (ε₂ (s3Elem (i, 0) * s))) = 1
    rw [hmul, hε₂_0, hε₂_s, hε₂_1, hri]
    simp only [one_mul, star_mul, star_star]
    calc _ = (ψ₁.val (r ^ i.val) s * star (ψ₁.val (r ^ i.val) s)) * (u * star u) := by ring
      _ = 1 := by rw [unit_mul_star (ψ₁.isCocycle.unit _ _), unit_mul_star hu, mul_one]
  have hφ_ss : φ.val s s = 1 := by
    change ψ₁.val s s * star (ε₂ s * ε₂ s * star (ε₂ (s * s))) = 1
    rw [show s * s = 1 by decide, hε₂_one, hε₂_s, star_one, mul_one, ← pow_two, hu2]
    exact unit_mul_star (ψ₁.isCocycle.unit s s)
  have hφ_left0 : ∀ (i k : ZMod 3) (l : ZMod 2), φ.val (s3Elem (i, 0)) (s3Elem (k, l)) = 1 := fun i k l => by
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) l with rfl | rfl
    · exact hφ_R i k
    · have c := φ.isCocycle.cocycle (s3Elem (i, 0)) (s3Elem (k, 0)) s
      have hm1 : s3Elem (i, 0) * s3Elem (k, 0) = s3Elem (i + k, 0) := by simpa using s3Elem_mul i k 0 0
      have hm2 : s3Elem (k, 0) * s = s3Elem (k, 1) := by rw [← hs3_01, s3Elem_mul]; simp
      rw [hφ_R i k, hm1, hφ_rs (i + k), hm2, hφ_rs k, one_mul, mul_one] at c; exact c.symm
  have hφ_shift : ∀ (i : ZMod 3) (x : S3), φ.val (s3Elem (i, 1)) x = φ.val s x := fun i x => by
    have hmul : s3Elem (i, 0) * s = s3Elem (i, 1) := by rw [← hs3_01, s3Elem_mul]; simp
    have c := φ.isCocycle.cocycle (s3Elem (i, 0)) s x
    rcases s3Elem_bijective.2 (s * x) with ⟨⟨k, l⟩, hkl⟩
    rw [hφ_rs i, hmul, ← hkl, hφ_left0 i k l, one_mul, one_mul] at c; exact c
  let α : ℂ := φ.val s r
  have hα_u : ‖α‖ = 1 := φ.isCocycle.unit s r
  have hφ_sr : ∀ k : ZMod 3, φ.val s (s3Elem (k, 0)) = α ^ k.val := by
    have h0 : φ.val s (s3Elem (0, 0)) = 1 := by simpa [s3Elem] using φ.isCocycle.norm_right s
    have h1 : φ.val s (s3Elem (1, 0)) = α := by rw [hs3_10]
    have h2 : φ.val s (s3Elem (2, 0)) = α ^ 2 := by
      have c := φ.isCocycle.cocycle s r r
      have hsr : s * r = s3Elem (2, 1) := by decide
      have hr2 : r * r = s3Elem (2, 0) := by decide
      have hrr : φ.val r r = 1 := by rw [← hs3_10]; exact hφ_R 1 1
      rw [hsr, hφ_shift 2 r, hr2, hrr, mul_one, ← pow_two] at c
      exact c.symm
    intro k; rcases (by decide : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2) k with rfl | rfl | rfl
    · simpa using h0
    · simpa [show (1 : ZMod 3).val = 1 by decide] using h1
    · simpa [show (2 : ZMod 3).val = 2 by decide] using h2
  have hα3 : α ^ 3 = 1 := by
    have c := φ.isCocycle.cocycle s r (r ^ 2)
    have hsr : s * r = s3Elem (2, 1) := by decide
    have hr2 : r ^ 2 = s3Elem (2, 0) := by decide
    have hrr2 : φ.val r (s3Elem (2, 0)) = 1 := by rw [← hs3_10]; exact hφ_R 1 2
    rw [hsr, hφ_shift 2 (r ^ 2), hr2, hφ_sr 2, show r * s3Elem (2, 0) = 1 by decide, φ.isCocycle.norm_right,
      hrr2, mul_one] at c
    calc α ^ 3 = α * α ^ (2 : ZMod 3).val := by rw [show (2 : ZMod 3).val = 2 by decide]; ring
      _ = 1 := c
  have hφ_left1 : ∀ (i k : ZMod 3) (l : ZMod 2), φ.val (s3Elem (i, 1)) (s3Elem (k, l)) = α ^ k.val := fun i k l => by
    rw [hφ_shift i]
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) l with rfl | rfl
    · exact hφ_sr k
    · have c := φ.isCocycle.cocycle s (s3Elem (k, 0)) s
      have hsk : s * s3Elem (k, 0) = s3Elem (-k, 1) := by rw [← hs3_01, s3Elem_mul]; simp
      have hks : s3Elem (k, 0) * s = s3Elem (k, 1) := by rw [← hs3_01, s3Elem_mul]; simp
      rw [hsk, hφ_shift (-k) s, hφ_ss, hks, hφ_rs k, mul_one, mul_one] at c
      rw [← c, hφ_sr k]
  let γ : ℂ := α ^ 2
  have hγ_u : ‖γ‖ = 1 := by simp [γ, hα_u]
  have hγ3 : γ ^ 3 = 1 := by calc γ ^ 3 = (α ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hα3]; ring
  have hγpow : ∀ m : ZMod 3, ∀ n : ℕ, (m : ZMod 3) = (n : ZMod 3) → γ ^ m.val = γ ^ n := fun m n hmn => by
    have hd : m.val = n % 3 := by
      have := congrArg ZMod.val hmn; simpa [ZMod.val_natCast] using this
    have hnm : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    conv_rhs => rw [hnm]
    rw [hd, pow_add, pow_mul, hγ3, one_pow, one_mul]
  let δ : S3 → ℂ := fun x => γ ^ (e.symm x).1.val
  have hδ_u : ∀ x, ‖δ x‖ = 1 := fun x => by simp [δ, hγ_u]
  have hδ_eval : ∀ (i : ZMod 3) (j : ZMod 2), δ (s3Elem (i, j)) = γ ^ i.val := fun i j => by
    simp [δ, show e.symm (s3Elem (i, j)) = (i, j) from e.symm_apply_apply (i, j)]
  have hφ_cob : ∀ x y : S3, φ.val x y = coboundary2Mult δ x y := fun x y => by
    rcases s3Elem_bijective.2 x with ⟨⟨i, j⟩, rfl⟩; rcases s3Elem_bijective.2 y with ⟨⟨k, l⟩, rfl⟩
    unfold coboundary2Mult; rw [s3Elem_mul, hδ_eval i j, hδ_eval k l]
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) j with rfl | rfl
    · simp only [↓reduceIte, hδ_eval, hφ_left0]
      have hsum : γ ^ (i + k).val = γ ^ (i.val + k.val) := hγpow (i + k) (i.val + k.val) (by simp)
      rw [hsum, pow_add, star_mul]
      calc (1 : ℂ) = (γ ^ i.val * star (γ ^ i.val)) * (γ ^ k.val * star (γ ^ k.val)) := by
            rw [unit_mul_star (by simp [hγ_u]), unit_mul_star (by simp [hγ_u]), mul_one]
        _ = _ := by ring
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, hδ_eval, hφ_left1]
      have hsub : γ ^ (i - k).val * γ ^ k.val = γ ^ i.val := by
        rw [← pow_add, ← hγpow ((i - k) + k) ((i - k).val + k.val) (by simp), sub_add_cancel]
      have hst : star (γ ^ (i - k).val) = γ ^ k.val * star (γ ^ i.val) := by
        apply unit_eq_of_mul_star_eq_one (by simp [hγ_u])
        rw [star_mul, star_star, ← hsub]
        calc _ = (γ ^ (i - k).val * star (γ ^ (i - k).val)) * (γ ^ k.val * star (γ ^ k.val)) := by ring
          _ = 1 := by rw [unit_mul_star (by simp [hγ_u]), unit_mul_star (by simp [hγ_u]), mul_one]
      rw [hst]
      have h2k : γ ^ k.val * γ ^ k.val = α ^ k.val := by
        calc γ ^ k.val * γ ^ k.val = (α ^ 4) ^ k.val := by dsimp [γ]; ring
          _ = (α ^ 3 * α) ^ k.val := by ring
          _ = α ^ k.val := by rw [hα3, one_mul]
      calc α ^ k.val = (γ ^ k.val * γ ^ k.val) * (γ ^ i.val * star (γ ^ i.val)) := by
            rw [h2k, unit_mul_star (by simp [hγ_u]), mul_one]
        _ = _ := by ring
  refine ⟨fun x => δ x * ε₂ x * ε₁ x, fun x => by simp only [norm_mul, hδ_u, hε₂_u, hε₁_u, mul_one], fun a b => ?_⟩
  have h1 : ψ₁.val a b = φ.val a b * coboundary2Mult ε₂ a b :=
    unit_eq_of_mul_star_eq_one (by unfold coboundary2Mult; simp only [norm_mul, norm_star, φ.isCocycle.unit, hε₂_u, mul_one])
      (by change ψ₁.val a b * star (ψ₁.val a b * star (coboundary2Mult ε₂ a b) * coboundary2Mult ε₂ a b) = 1
          rw [mul_assoc, unit_star_mul (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε₂_u, mul_one]), mul_one]
          exact unit_mul_star (ψ₁.isCocycle.unit a b))
  have h2 : ψ a b = ψ₁.val a b * coboundary2Mult ε₁ a b :=
    unit_eq_of_mul_star_eq_one (by unfold coboundary2Mult; simp only [norm_mul, norm_star, ψ₁.isCocycle.unit, hε₁_u, mul_one])
      (by change ψ a b * star (ψ a b * star (coboundary2Mult ε₁ a b) * coboundary2Mult ε₁ a b) = 1
          rw [mul_assoc, unit_star_mul (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε₁_u, mul_one]), mul_one]
          exact unit_mul_star (hψ.unit a b))
  change ψ a b = 1 * coboundary2Mult (fun x => δ x * ε₂ x * ε₁ x) a b
  rw [h2, h1, hφ_cob a b]; unfold coboundary2Mult; simp only [star_mul]; ring

/-! ### 2. Complete Classification & All 16 Non-Invertible 2-Fusion Rules of `2Rep(S₃)` -/

/-- The 4 simple surfaces of `2Rep(S₃)`: `0: 1`, `1: D₂`, `2: D₃`, `3: D₆`. -/
def s3Pair : Fin 4 → OstrikPair S3
  | 0 => ⟨⊤, 1⟩ | 1 => ⟨subS3Z3, 1⟩ | 2 => ⟨subS3Z2, 1⟩ | 3 => ⟨⊥, 1⟩
def s3Simple (i : Fin 4) : SimpleTwoRep S3 := Quotient.mk (ostrikSetoid S3) (s3Pair i)
noncomputable def s3K0 (i : Fin 4) : TwoRepK0 S3 := TwoRepK0.ofSimple (s3Simple i)

private lemma s3_subgroup_conj (H : Subgroup S3) :
    H = ⊤ ∨ H = subS3Z3 ∨ (∃ g : S3, conjSubgroup g H = subS3Z2) ∨ H = ⊥ := by
  by_cases hr : cycle3 ∈ H
  · have hr2 : cycle3 ^ 2 ∈ H := by rw [pow_two]; exact H.mul_mem hr hr
    by_cases hs : swap01 ∈ H ∨ cycle3 * swap01 ∈ H ∨ cycle3 ^ 2 * swap01 ∈ H
    · left; ext x; simp only [Subgroup.mem_top, iff_true]
      have hs0 : swap01 ∈ H := by
        rcases hs with h | h | h
        · exact h
        · simpa [show cycle3 ^ 2 * (cycle3 * swap01) = swap01 by decide] using H.mul_mem hr2 h
        · simpa [show cycle3 * (cycle3 ^ 2 * swap01) = swap01 by decide] using H.mul_mem hr h
      rcases s3_decomp x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact H.one_mem
      · exact hr
      · exact hr2
      · exact hs0
      · exact H.mul_mem hr hs0
      · exact H.mul_mem hr2 hs0
    · right; left; ext x; rw [subS3Z3, mem_subgroupOfFinset]; push Not at hs
      rcases s3_decomp x with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [H.one_mem]
      · simp [hr]
      · simp [hr2]
      · simp [hs.1, show swap01 ∉ ({1, cycle3, cycle3 ^ 2} : Finset S3) by decide]
      · simp [hs.2.1, show cycle3 * swap01 ∉ ({1, cycle3, cycle3 ^ 2} : Finset S3) by decide]
      · simp [hs.2.2, show cycle3 ^ 2 * swap01 ∉ ({1, cycle3, cycle3 ^ 2} : Finset S3) by decide]
  · have hr2 : cycle3 ^ 2 ∉ H := fun h => hr (by simpa [show cycle3 ^ 2 * cycle3 ^ 2 = cycle3 by decide] using H.mul_mem h h)
    have hcase : ∀ (g s₀ : S3), s₀ ∈ H → (∀ t : S3, t ∈ H → t = 1 ∨ t = s₀) →
        g * s₀ * g⁻¹ = swap01 → conjSubgroup g H = subS3Z2 := fun g s₀ hs₀ hall hconj => by
      ext x; rw [mem_conjSubgroup_iff, subS3Z2, mem_subgroupOfFinset]
      constructor
      · intro hx; rcases hall _ hx with h1 | h2
        · have hx1 : x = 1 := by calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
            _ = 1 := by rw [h1]; simp
          rw [hx1]; decide
        · have hxs : x = swap01 := by calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
            _ = swap01 := by rw [h2, hconj]
          rw [hxs]; decide
      · intro hx; rcases Finset.mem_insert.mp hx with rfl | h2
        · simp [H.one_mem]
        · rw [Finset.mem_singleton.mp h2, ← hconj]; simpa [mul_assoc] using hs₀
    by_cases h1 : swap01 ∈ H
    · right; right; left; refine ⟨1, hcase 1 swap01 h1 (fun t ht => ?_) (by decide)⟩
      rcases s3_decomp t with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd ht hr
      · exact absurd ht hr2
      · exact Or.inr rfl
      · exact absurd (by simpa [show (cycle3 * swap01) * swap01 = cycle3 by decide] using H.mul_mem ht h1) hr
      · exact absurd (by simpa [show (cycle3 ^ 2 * swap01) * swap01 = cycle3 ^ 2 by decide] using H.mul_mem ht h1) hr2
    · by_cases h2 : cycle3 * swap01 ∈ H
      · right; right; left; refine ⟨cycle3, hcase cycle3 (cycle3 * swap01) h2 (fun t ht => ?_) (by decide)⟩
        rcases s3_decomp t with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd ht hr
        · exact absurd ht hr2
        · exact absurd ht h1
        · exact Or.inr rfl
        · exact absurd (by simpa [show (cycle3 ^ 2 * swap01) * (cycle3 * swap01) = cycle3 by decide] using H.mul_mem ht h2) hr
      · by_cases h3 : cycle3 ^ 2 * swap01 ∈ H
        · right; right; left; refine ⟨cycle3 ^ 2, hcase (cycle3 ^ 2) (cycle3 ^ 2 * swap01) h3 (fun t ht => ?_) (by decide)⟩
          rcases s3_decomp t with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd ht hr
          · exact absurd ht hr2
          · exact absurd ht h1
          · exact absurd ht h2
          · exact Or.inr rfl
        · right; right; right; ext x; simp only [Subgroup.mem_bot]
          rcases s3_decomp x with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [H.one_mem]
          · simp [hr, show cycle3 ≠ 1 by decide]
          · simp [hr2, show cycle3 ^ 2 ≠ 1 by decide]
          · simp [h1, show swap01 ≠ 1 by decide]
          · simp [h2, show cycle3 * swap01 ≠ 1 by decide]
          · simp [h3, show cycle3 ^ 2 * swap01 ≠ 1 by decide]

/-- Exact 2-dimensions `(1, 2, 3, 6)` of the 4 simple surfaces of `2Rep(S₃)`. -/
theorem s3K0_dims :
    TwoRepK0.dim2 (s3K0 0) = 1 ∧ TwoRepK0.dim2 (s3K0 1) = 2 ∧
    TwoRepK0.dim2 (s3K0 2) = 3 ∧ TwoRepK0.dim2 (s3K0 3) = 6 := by
  have hcard : Fintype.card S3 = 6 := by decide
  refine ⟨by rw [s3K0, TwoRepK0.dim2_ofSimple]; exact Subgroup.index_top, ?_, ?_, ?_⟩
  · rw [s3K0, TwoRepK0.dim2_ofSimple]; change subS3Z3.index = 2
    have h := subS3Z3.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, card_subgroupOfFinset] at h
    rw [show ({1, cycle3, cycle3 ^ 2} : Finset S3).card = 3 by decide] at h
    omega
  · rw [s3K0, TwoRepK0.dim2_ofSimple]; change subS3Z2.index = 3
    have h := subS3Z2.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, card_subgroupOfFinset] at h
    rw [show ({1, swap01} : Finset S3).card = 2 by decide] at h
    omega
  · rw [s3K0, TwoRepK0.dim2_ofSimple]; change (⊥ : Subgroup S3).index = 6
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, hcard]

/-- Complete 4-element classification of `SimpleTwoRep S3`. -/
theorem s3Simple_bijective : Function.Bijective s3Simple := by
  classical
  rcases s3K0_dims with ⟨d0, d1, d2, d3⟩
  refine ⟨fun i j hij => ?_, fun s => Quotient.inductionOn s fun p => ?_⟩
  · have hd : TwoRepK0.dim2 (s3K0 i) = TwoRepK0.dim2 (s3K0 j) := by
      rw [s3K0, s3K0, TwoRepK0.dim2_ofSimple, TwoRepK0.dim2_ofSimple, hij]
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [d0, d1, d2, d3] at hd)
  · rcases s3_subgroup_conj p.H with htop | hz3 | ⟨g, hz2⟩ | hbot
    · have hcob : Is2CoboundaryMult p.ψ.val := by
        let ψG : S3 → S3 → ℂ := fun a b => p.ψ.val ⟨a, htop ▸ trivial⟩ ⟨b, htop ▸ trivial⟩
        rcases s3_h2_trivial (ψ := ψG) ⟨fun _ _ => p.ψ.isCocycle.unit _ _, fun _ => p.ψ.isCocycle.norm_left _,
          fun _ => p.ψ.isCocycle.norm_right _, fun _ _ _ => p.ψ.isCocycle.cocycle _ _ _⟩ with ⟨ε, hε, heq⟩
        exact ⟨fun x => ε x.1, fun x => hε x.1, fun a b => heq a.1 b.1⟩
      exact ⟨0, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : S3) (by ext x; simp [mem_conjSubgroup_iff, htop]) hcob)).symm⟩
    · have hc3 : Fintype.card p.H = 3 := by
        have : Fintype.card p.H = Fintype.card subS3Z3 := Fintype.card_congr (Equiv.setCongr (congrArg SetLike.coe hz3))
        rw [this, card_subgroupOfFinset]; decide
      have hcob : Is2CoboundaryMult p.ψ.val := is2CoboundaryMult_of_cyclic ⟨cycle3, hz3 ▸ (by decide : cycle3 ∈ subS3Z3)⟩
        (fun x => by
          have hx : x.1 ∈ subS3Z3 := hz3 ▸ x.2
          have hx' : x.1 = 1 ∨ x.1 = cycle3 ∨ x.1 = cycle3 ^ 2 := by
            simpa [mem_subgroupOfFinset] using hx
          rcases hx' with h0 | h1 | h2
          · exact ⟨⟨0, Fintype.card_pos⟩, Subtype.ext h0⟩
          · exact ⟨⟨1, by omega⟩, Subtype.ext (by simp [h1])⟩
          · exact ⟨⟨2, by omega⟩, Subtype.ext (by simp [h2])⟩) p.ψ.isCocycle
      exact ⟨1, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : S3) (by ext x; simp [mem_conjSubgroup_iff, hz3]) hcob)).symm⟩
    · have hcard2 : Fintype.card p.H = 2 := by
        have hi : p.H.index = subS3Z2.index := by rw [← hz2]; exact (Subgroup.index_map_equiv p.H (MulAut.conj g)).symm
        have hd2 : subS3Z2.index = 3 := by have h := d2; rw [s3K0, TwoRepK0.dim2_ofSimple] at h; exact h
        have hl := p.H.index_mul_card
        rw [hi, hd2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, show Fintype.card S3 = 6 by decide] at hl
        omega
      have hgen : g⁻¹ * swap01 * g ∈ p.H := mem_of_conjSubgroup_eq hz2 (by decide)
      have hcob : Is2CoboundaryMult p.ψ.val := is2CoboundaryMult_of_cyclic ⟨g⁻¹ * swap01 * g, hgen⟩
        (fun x => by
          have hx2 : g * x.1 * g⁻¹ ∈ ({1, swap01} : Finset S3) := conj_mem_of_conjSubgroup_eq hz2 x.2
          rcases Finset.mem_insert.mp hx2 with h0 | h1
          · exact ⟨⟨0, Fintype.card_pos⟩, Subtype.ext (by calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
              _ = 1 := by rw [h0]; simp)⟩
          · exact ⟨⟨1, by omega⟩, Subtype.ext (by simp; calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
              _ = g⁻¹ * swap01 * g := by rw [Finset.mem_singleton.mp h1])⟩) p.ψ.isCocycle
      exact ⟨2, (Quotient.sound (ostrikEquiv_triv_of_coboundary p g hz2 hcob)).symm⟩
    · have hcob : Is2CoboundaryMult p.ψ.val := is2CoboundaryMult_of_cyclic (1 : p.H)
        (fun x => ⟨⟨0, Fintype.card_pos⟩, Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ x.2))⟩) p.ψ.isCocycle
      exact ⟨3, (Quotient.sound (ostrikEquiv_triv_of_coboundary p (1 : S3) (by ext x; simp [mem_conjSubgroup_iff, hbot]) hcob)).symm⟩

/-- **Complete `4 × 4` Non-Invertible 2-Fusion Table of `2Rep(S₃)`:**
`1` is the unit, `D₂² = 2 D₂`, `D₂ ⊠ D₃ = D₆`, `D₂ ⊠ D₆ = 2 D₆`, **`D₃ ⊠ D₃ = D₃ ⊕ D₆`**,
`D₃ ⊠ D₆ = 3 D₆`, and `D₆ ⊠ D₆ = 6 D₆`. -/
theorem twoRepS3_fusion_table :
    s3K0 0 = 1 ∧ s3K0 1 * s3K0 1 = 2 • s3K0 1 ∧ s3K0 1 * s3K0 2 = s3K0 3 ∧
    s3K0 1 * s3K0 3 = 2 • s3K0 3 ∧ s3K0 2 * s3K0 2 = s3K0 2 + s3K0 3 ∧
    s3K0 2 * s3K0 3 = 3 • s3K0 3 ∧ s3K0 3 * s3K0 3 = 6 • s3K0 3 := by
  have h1 : s3K0 0 = 1 := TwoRepK0.ofSimple_topSimple_one
  have h11 : s3K0 1 * s3K0 1 = 2 • s3K0 1 := by
    let reps : Fin 2 → S3 := fun | 0 => 1 | 1 => swap01
    rw [s3K0, s3Simple, mackey_mul_of_reps (s3Pair 1) (s3Pair 1) reps
      (by intro g; dsimp only [s3Pair]; revert g; decide)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by dsimp only [s3Pair] at hh₁ hh₂; fin_cases i <;> fin_cases j <;> (revert hne h₁ hh₁ h₂ hh₂; decide)),
      Fin.sum_univ_two, two_nsmul]
    have hmk : ∀ i : Fin 2, Quotient.mk (ostrikSetoid S3) (TwoRepK0.mackeyPair (s3Pair 1) (s3Pair 1) (reps i)) = s3Simple 1 := fun i =>
      Quotient.sound (ostrikEquiv_mackey_triv (reps i) (1 : S3) (by
        ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf]
        fin_cases i <;> (revert x; decide)))
    rw [hmk 0, hmk 1]; rfl
  have h12 : s3K0 1 * s3K0 2 = s3K0 3 := by
    rw [s3K0, s3K0, s3Simple, s3Simple, mackey_mul_of_reps (s3Pair 1) (s3Pair 2) (fun _ : Unit => (1 : S3))
      (by intro g; dsimp only [s3Pair]; revert g; decide) (fun _ _ h => absurd rfl h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]; congr 1
    exact Quotient.sound (ostrikEquiv_mackey_triv (1 : S3) (1 : S3) (by
      ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf, Subgroup.mem_bot]; revert x; decide))
  have h13 : s3K0 1 * s3K0 3 = 2 • s3K0 3 := by
    let reps : Fin 2 → S3 := fun | 0 => 1 | 1 => swap01
    rw [s3K0, s3K0, s3Simple, s3Simple, mackey_mul_of_reps (s3Pair 1) (s3Pair 3) reps
      (by intro g; dsimp only [s3Pair]; revert g; decide)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by dsimp only [s3Pair] at hh₁ hh₂; fin_cases i <;> fin_cases j <;> (revert hne h₁ hh₁ h₂ hh₂; decide)),
      Fin.sum_univ_two, two_nsmul]
    have hmk : ∀ i : Fin 2, Quotient.mk (ostrikSetoid S3) (TwoRepK0.mackeyPair (s3Pair 1) (s3Pair 3) (reps i)) = s3Simple 3 := fun i =>
      Quotient.sound (ostrikEquiv_mackey_triv (reps i) (1 : S3) (by
        ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf, Subgroup.mem_bot]
        fin_cases i <;> (revert x; decide)))
    rw [hmk 0, hmk 1]; rfl
  have h22 : s3K0 2 * s3K0 2 = s3K0 2 + s3K0 3 := by
    let reps : Fin 2 → S3 := fun | 0 => 1 | 1 => cycle3
    rw [s3K0, s3Simple, mackey_mul_of_reps (s3Pair 2) (s3Pair 2) reps
      (by intro g; dsimp only [s3Pair]; revert g; decide)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by dsimp only [s3Pair] at hh₁ hh₂; fin_cases i <;> fin_cases j <;> (revert hne h₁ hh₁ h₂ hh₂; decide)),
      Fin.sum_univ_two]
    have h0 : Quotient.mk (ostrikSetoid S3) (TwoRepK0.mackeyPair (s3Pair 2) (s3Pair 2) (reps 0)) = s3Simple 2 :=
      Quotient.sound (ostrikEquiv_mackey_triv (reps 0) (1 : S3) (by
        ext x; simp only [reps, mem_conjSubgroup_iff, Subgroup.mem_inf]; revert x; decide))
    have h1' : Quotient.mk (ostrikSetoid S3) (TwoRepK0.mackeyPair (s3Pair 2) (s3Pair 2) (reps 1)) = s3Simple 3 :=
      Quotient.sound (ostrikEquiv_mackey_triv (reps 1) (1 : S3) (by
        ext x; simp only [reps, mem_conjSubgroup_iff, Subgroup.mem_inf, Subgroup.mem_bot]; revert x; decide))
    rw [h0, h1']; rfl
  have h23 : s3K0 2 * s3K0 3 = 3 • s3K0 3 := by
    let reps : Fin 3 → S3 := fun | 0 => 1 | 1 => cycle3 | 2 => cycle3 ^ 2
    rw [s3K0, s3K0, s3Simple, s3Simple, mackey_mul_of_reps (s3Pair 2) (s3Pair 3) reps
      (by intro g; dsimp only [s3Pair]; revert g; decide)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by dsimp only [s3Pair] at hh₁ hh₂; fin_cases i <;> fin_cases j <;> (revert hne h₁ hh₁ h₂ hh₂; decide))]
    have hmk : ∀ i : Fin 3, Quotient.mk (ostrikSetoid S3) (TwoRepK0.mackeyPair (s3Pair 2) (s3Pair 3) (reps i)) = s3Simple 3 := fun i =>
      Quotient.sound (ostrikEquiv_mackey_triv (reps i) (1 : S3) (by
        ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_inf, Subgroup.mem_bot]
        fin_cases i <;> (revert x; decide)))
    simp_rw [hmk]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have h33 : s3K0 3 * s3K0 3 = 6 • s3K0 3 := by
    rw [s3K0, s3Simple, mackey_mul_of_reps (s3Pair 3) (s3Pair 3) (id : S3 → S3)
      (fun g => ⟨g, 1, rfl, 1, rfl, by simp⟩)
      (fun i j hne h₁ hh₁ h₂ hh₂ => by rw [Subgroup.mem_bot.mp hh₁, Subgroup.mem_bot.mp hh₂]; simpa using hne)]
    have hmk : ∀ g : S3, Quotient.mk (ostrikSetoid S3) (TwoRepK0.mackeyPair (s3Pair 3) (s3Pair 3) g) = s3Simple 3 := fun g =>
      Quotient.sound (ostrikEquiv_mackey_triv g (1 : S3) (by ext x; simp [mem_conjSubgroup_iff]))
    simp_rw [hmk]; rw [Finset.sum_const, Finset.card_univ, show Fintype.card S3 = 6 by decide]; rfl
  exact ⟨h1, h11, h12, h13, h22, h23, h33⟩

/-! ### 3. SymTFT Bijection, Faithful `4 × 4` Fusion Matrices, PF Eigenvector, & Endomorphism Ranks -/

/-- Exact 4-element bijection between `SimpleTwoRep S3` and the 4 bosonic Lagrangian boundaries
of `Z(Vec_{S₃}) = 𝒟(S₃)`. -/
noncomputable def twoRepS3_equiv_symTFTS3_lagrangian :
    SimpleTwoRep S3 ≃ {n : S3Anyon → ℕ // SymTFTS3.IsLagrangianVector n} :=
  let e1 : SimpleTwoRep S3 ≃ Fin 4 := (Equiv.ofBijective s3Simple s3Simple_bijective).symm
  let lag4 : Fin 4 → {n : S3Anyon → ℕ // SymTFTS3.IsLagrangianVector n}
    | 0 => ⟨L_S3, (SymTFTS3.isLagrangianVector_iff L_S3).mpr (Or.inr (Or.inl rfl))⟩
    | 1 => ⟨L_Z3, (SymTFTS3.isLagrangianVector_iff L_Z3).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 2 => ⟨L_Z2, (SymTFTS3.isLagrangianVector_iff L_Z2).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
    | 3 => ⟨L_triv, (SymTFTS3.isLagrangianVector_iff L_triv).mpr (Or.inl rfl)⟩
  e1.trans (Equiv.ofBijective lag4
    ⟨fun i j h => by
       have hv := congrArg Subtype.val h; rcases SymTFTS3.lagrangian_four_distinct with ⟨a, b, c, d, e, f⟩
       fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hv (by assumption) | exact absurd hv.symm (by assumption),
     fun ⟨n, hn⟩ => by
       rcases (SymTFTS3.isLagrangianVector_iff n).mp hn with rfl | rfl | rfl | rfl
       · exact ⟨3, rfl⟩
       · exact ⟨0, rfl⟩
       · exact ⟨1, rfl⟩
       · exact ⟨2, rfl⟩⟩)

def s3FusionCoeff (a b c : Fin 4) : ℕ :=
  match a, b, c with
  | 0, 0, 0 | 0, 1, 1 | 0, 2, 2 | 0, 3, 3 | 1, 0, 1 | 2, 0, 2 | 3, 0, 3 => 1
  | 1, 1, 1 => 2 | 1, 2, 3 | 2, 1, 3 => 1 | 1, 3, 3 | 3, 1, 3 => 2
  | 2, 2, 2 | 2, 2, 3 => 1 | 2, 3, 3 | 3, 2, 3 => 3 | 3, 3, 3 => 6 | _, _, _ => 0

def s3FusionMat (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun b c => s3FusionCoeff a b c
def s3DimVec : Fin 4 → ℕ | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 6

/-- Number of conjugacy classes of a finite subgroup `H` (= rank of `End_{2Rep(G)}(H, 1) = Rep(H)`). -/
def endRepRank {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] : ℕ :=
  (Finset.univ.filter fun p : G × G => p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 * p.2 = p.2 * p.1).card /
    (Finset.univ.filter fun g : G => g ∈ H).card

/-- **Matrix Realization, Perron–Frobenius Eigenvector `(1, 2, 3, 6)`, Endomorphism Ranks
`(3, 3, 2, 1)`, & 3+1D Condensation Projectors of `2Rep(S₃)`.** -/
theorem twoRepS3_matrix_pf_and_condensation :
    (∀ a b : Fin 4, s3K0 a * s3K0 b = ∑ c : Fin 4, s3FusionCoeff a b c • s3K0 c) ∧
    (∀ a b : Fin 4, s3FusionMat a * s3FusionMat b = ∑ c : Fin 4, s3FusionCoeff a b c • s3FusionMat c) ∧
    Function.Injective s3FusionMat ∧
    (∀ a : Fin 4, (s3FusionMat a).mulVec s3DimVec = s3DimVec a • s3DimVec) ∧
    (endRepRank (⊤ : Subgroup S3) = 3 ∧ endRepRank subS3Z3 = 3 ∧
      endRepRank subS3Z2 = 2 ∧ endRepRank (⊥ : Subgroup S3) = 1) ∧
    (Matrix.trace (condensationProj (⊤ : Subgroup S3)) = 1 ∧
      Matrix.trace (condensationProj subS3Z3) = 2 ∧
      Matrix.trace (condensationProj subS3Z2) = 3 ∧
      Matrix.trace (condensationProj (⊥ : Subgroup S3)) = 6) := by
  rcases twoRepS3_fusion_table with ⟨h0, h11, h12, h13, h22, h23, h33⟩
  have hmul : ∀ a b : Fin 4, s3K0 a * s3K0 b = ∑ c : Fin 4, s3FusionCoeff a b c • s3K0 c := by
    intro a b; rw [Fin.sum_univ_four]
    match a, b with
    | 0, 0 => simp [s3FusionCoeff, h0]
    | 0, 1 => simp [s3FusionCoeff, h0]
    | 0, 2 => simp [s3FusionCoeff, h0]
    | 0, 3 => simp [s3FusionCoeff, h0]
    | 1, 0 => simp [s3FusionCoeff, h0]
    | 1, 1 => simpa [s3FusionCoeff] using h11
    | 1, 2 => simpa [s3FusionCoeff] using h12
    | 1, 3 => simpa [s3FusionCoeff] using h13
    | 2, 0 => simp [s3FusionCoeff, h0]
    | 2, 1 => rw [mul_comm]; simpa [s3FusionCoeff] using h12
    | 2, 2 => simpa [s3FusionCoeff] using h22
    | 2, 3 => simpa [s3FusionCoeff] using h23
    | 3, 0 => simp [s3FusionCoeff, h0]
    | 3, 1 => rw [mul_comm]; simpa [s3FusionCoeff] using h13
    | 3, 2 => rw [mul_comm]; simpa [s3FusionCoeff] using h23
    | 3, 3 => simpa [s3FusionCoeff] using h33
  have hmat : ∀ a b : Fin 4, s3FusionMat a * s3FusionMat b = ∑ c : Fin 4, s3FusionCoeff a b c • s3FusionMat c := by
    intro a b; ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, s3FusionMat, Matrix.of_apply, smul_eq_mul]
    revert a b i j; decide
  have hinj : Function.Injective s3FusionMat := fun a b hab => by
    have h0' : s3FusionMat a 0 a = s3FusionMat b 0 a := congrFun (congrFun hab 0) a
    revert a b h0'; decide
  have hpf : ∀ a : Fin 4, (s3FusionMat a).mulVec s3DimVec = s3DimVec a • s3DimVec := fun a => by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, s3FusionMat, Matrix.of_apply]
    revert a i; decide
  have hend : endRepRank (⊤ : Subgroup S3) = 3 ∧ endRepRank subS3Z3 = 3 ∧
      endRepRank subS3Z2 = 2 ∧ endRepRank (⊥ : Subgroup S3) = 1 := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  rcases s3K0_dims with ⟨d0, d1, d2, d3⟩
  rw [s3K0, TwoRepK0.dim2_ofSimple] at d0 d1 d2 d3
  have ht0 : Matrix.trace (condensationProj (⊤ : Subgroup S3)) = 1 := by
    rw [(condensationProj_spec (⊤ : Subgroup S3)).2.2]; exact_mod_cast d0
  have ht1 : Matrix.trace (condensationProj subS3Z3) = 2 := by
    rw [(condensationProj_spec subS3Z3).2.2]; exact_mod_cast d1
  have ht2 : Matrix.trace (condensationProj subS3Z2) = 3 := by
    rw [(condensationProj_spec subS3Z2).2.2]; exact_mod_cast d2
  have ht3 : Matrix.trace (condensationProj (⊥ : Subgroup S3)) = 6 := by
    rw [(condensationProj_spec (⊥ : Subgroup S3)).2.2]; exact_mod_cast d3
  exact ⟨hmul, hmat, hinj, hpf, hend, ht0, ht1, ht2, ht3⟩

end EverythingIsALie.GeneralizedSymmetries.TwoRepG
