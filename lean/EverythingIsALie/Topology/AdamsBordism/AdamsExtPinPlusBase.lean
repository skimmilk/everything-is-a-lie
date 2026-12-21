/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1Algebra
import Mathlib.Tactic

/-!
# `Pin⁺` Thom Cohomology `𝒜(1)`-Module and Minimal Free `𝒜(1)`-Resolution

Constructs the concrete `𝒜(1)`-module `M_{Pin⁺} = H*(M(ℝ - γ₁); 𝔽₂) ≅ H*(M(3 γ₁); 𝔽₂)` and its
exact minimal free `𝒜(1)`-resolution through homological degree `S = 5` and internal degree `T = 11`:

1. **`pinPlusMod : GradedA1Module`:**
   Degreewise `𝔽₂` with canonical generator `pinPlusGen t`, `Sq¹(e_t) = (t + 3) e_{t+1}`, and
   `Sq²(e_t) = C(t + 3, 2) e_{t+2}`, verified to satisfy all `𝒜(1)` Adem relations.
2. **Sparse `𝒜(1)`-Differentials & Finite Coordinate Exactness Certification:**
   `freeA1Monom`, `DiffSpec`, `diffOfSpec`, minimality criterion `diffOfSpec_minimal`, and exact
   coordinate evaluation `toCoord_diffOfSpec` / `pinPlusD0_eq_evalD0Coord`.
3. **Exact Minimal Free `𝒜(1)`-Resolution (`pinPlusRes : MinimalA1Resolution pinPlusMod 5 11`):**
   Generators `s = 0: [0, 4, 8]`, `s = 1: [3, 5, 9]`, `s = 2: [5, 6, 10]`, `s = 3: [7, 11]`,
   `s = 4, 5: []`, with certified surjectivity of `d₀`, exactness in every `t ≤ 11`, and minimality.
-/

namespace EverythingIsALie.Topology.AdamsExtPinPlus

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra

/-! ### Part 1: The `Pin⁺` Thom Cohomology `𝒜(1)`-Module `M_{Pin⁺}` -/

/-- Scalar action of `Sq¹` on degree `t` of `M_{Pin⁺}`: `(t + 3) mod 2`. -/
def pinPlusSq1Coeff (t : ℕ) : ZMod 2 := ((t + 3 : ℕ) : ZMod 2)

/-- Scalar action of `Sq²` on degree `t` of `M_{Pin⁺}`: `C(t + 3, 2) mod 2`. -/
def pinPlusSq2Coeff (t : ℕ) : ZMod 2 := ((Nat.choose (t + 3) 2 : ℕ) : ZMod 2)

private lemma nat_cast_zmod2_eq_mod (n : ℕ) : ((n : ℕ) : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

private lemma pinPlusSq1Coeff_mod4 (t : ℕ) : pinPlusSq1Coeff t = pinPlusSq1Coeff (t % 4) := by
  simp only [pinPlusSq1Coeff]
  rw [nat_cast_zmod2_eq_mod (t + 3), nat_cast_zmod2_eq_mod (t % 4 + 3)]; congr 1; omega

private lemma choose_two_add_four_mod2 (m : ℕ) :
    Nat.choose (m + 4) 2 % 2 = Nat.choose m 2 % 2 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h : (m + 4) * (m + 4 - 1) = m * (m - 1) + 2 * (4 * m + 6) := by
    cases m with
    | zero => norm_num
    | succ k => rw [show k + 1 + 4 - 1 = k + 4 by omega, show k + 1 - 1 = k by omega]; ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]; omega

private lemma pinPlusSq2Coeff_mod4 (t : ℕ) : pinPlusSq2Coeff t = pinPlusSq2Coeff (t % 4) := by
  simp only [pinPlusSq2Coeff]
  rw [nat_cast_zmod2_eq_mod (Nat.choose (t + 3) 2),
    nat_cast_zmod2_eq_mod (Nat.choose (t % 4 + 3) 2)]
  congr 1
  have hper : ∀ q r : ℕ, Nat.choose (4 * q + r + 3) 2 % 2 = Nat.choose (r + 3) 2 % 2 := fun q r => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) + r + 3 = (4 * q + r + 3) + 4 by omega, choose_two_add_four_mod2, ih]
  conv_lhs => rw [← Nat.div_add_mod t 4]
  exact hper (t / 4) (t % 4)

private lemma pinPlus_sq1_sq1_coeff (t : ℕ) : pinPlusSq1Coeff (t + 1) * pinPlusSq1Coeff t = 0 := by
  rw [pinPlusSq1Coeff_mod4 (t + 1), pinPlusSq1Coeff_mod4 t,
    show (t + 1) % 4 = (t % 4 + 1) % 4 by omega]
  have hlt : t % 4 < 4 := Nat.mod_lt t (by norm_num)
  interval_cases (t % 4) <;> decide

private lemma pinPlus_sq2_sq2_coeff (t : ℕ) :
    pinPlusSq2Coeff (t + 2) * pinPlusSq2Coeff t =
      pinPlusSq1Coeff (t + 3) * (pinPlusSq2Coeff (t + 1) * pinPlusSq1Coeff t) := by
  rw [pinPlusSq2Coeff_mod4 (t + 2), pinPlusSq2Coeff_mod4 t, pinPlusSq1Coeff_mod4 (t + 3),
    pinPlusSq2Coeff_mod4 (t + 1), pinPlusSq1Coeff_mod4 t,
    show (t + 1) % 4 = (t % 4 + 1) % 4 by omega, show (t + 2) % 4 = (t % 4 + 2) % 4 by omega,
    show (t + 3) % 4 = (t % 4 + 3) % 4 by omega]
  have hlt : t % 4 < 4 := Nat.mod_lt t (by norm_num)
  interval_cases (t % 4) <;> decide

/-- The `𝒜(1)`-module `M_{Pin⁺} = H*(M(ℝ - γ₁); 𝔽₂) ≅ H*(M(3 γ₁); 𝔽₂)`. -/
def pinPlusMod : GradedA1Module where
  carrier _ := ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t := ((t + 3 : ℕ) : ZMod 2) • LinearMap.id
  actSq2 t := ((Nat.choose (t + 3) 2 : ℕ) : ZMod 2) • LinearMap.id
  sq1_sq1 t x := by
    change pinPlusSq1Coeff (t + 1) * (pinPlusSq1Coeff t * x) = 0
    rw [← mul_assoc, pinPlus_sq1_sq1_coeff, zero_mul]
  sq2_sq2 t x := by
    change pinPlusSq2Coeff (t + 2) * (pinPlusSq2Coeff t * x) =
      pinPlusSq1Coeff (t + 3) * (pinPlusSq2Coeff (t + 1) * (pinPlusSq1Coeff t * x))
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (pinPlusSq1Coeff (t + 3)),
      pinPlus_sq2_sq2_coeff]

/-- Canonical degree-`t` generator `e_t ∈ M_{Pin⁺}^t` (representing `U · x^t`). -/
def pinPlusGen (t : ℕ) : pinPlusMod.carrier t := (1 : ZMod 2)

private lemma pinPlusMod_actSq1_gen (t : ℕ) :
    pinPlusMod.actSq1 t (pinPlusGen t) = pinPlusSq1Coeff t • pinPlusGen (t + 1) := rfl

private lemma pinPlusMod_actSq2_gen (t : ℕ) :
    pinPlusMod.actSq2 t (pinPlusGen t) = pinPlusSq2Coeff t • pinPlusGen (t + 2) := rfl

/-- Explicit low-degree Steenrod actions on `M_{Pin⁺}` (`t = 0..4`):
`Sq¹ e₀ = e₁, Sq² e₀ = e₂; Sq¹ e₁ = Sq² e₁ = 0; Sq¹ e₂ = e₃, Sq² e₂ = 0;
Sq¹ e₃ = 0, Sq² e₃ = e₅; Sq¹ e₄ = e₅, Sq² e₄ = e₆`. -/
theorem pinPlusMod_low_actions :
    (pinPlusMod.actSq1 0 (pinPlusGen 0) = pinPlusGen 1 ∧
      pinPlusMod.actSq2 0 (pinPlusGen 0) = pinPlusGen 2) ∧
    (pinPlusMod.actSq1 1 (pinPlusGen 1) = 0 ∧ pinPlusMod.actSq2 1 (pinPlusGen 1) = 0) ∧
    (pinPlusMod.actSq1 2 (pinPlusGen 2) = pinPlusGen 3 ∧ pinPlusMod.actSq2 2 (pinPlusGen 2) = 0) ∧
    (pinPlusMod.actSq1 3 (pinPlusGen 3) = 0 ∧ pinPlusMod.actSq2 3 (pinPlusGen 3) = pinPlusGen 5) ∧
    (pinPlusMod.actSq1 4 (pinPlusGen 4) = pinPlusGen 5 ∧
      pinPlusMod.actSq2 4 (pinPlusGen 4) = pinPlusGen 6) := by
  simp only [pinPlusMod_actSq1_gen, pinPlusMod_actSq2_gen]
  refine ⟨⟨by rw [show pinPlusSq1Coeff 0 = 1 by decide, one_smul],
           by rw [show pinPlusSq2Coeff 0 = 1 by decide, one_smul]⟩,
          ⟨by rw [show pinPlusSq1Coeff 1 = 0 by decide, zero_smul],
           by rw [show pinPlusSq2Coeff 1 = 0 by decide, zero_smul]⟩,
          ⟨by rw [show pinPlusSq1Coeff 2 = 1 by decide, one_smul],
           by rw [show pinPlusSq2Coeff 2 = 0 by decide, zero_smul]⟩,
          ⟨by rw [show pinPlusSq1Coeff 3 = 0 by decide, zero_smul],
           by rw [show pinPlusSq2Coeff 3 = 1 by decide, one_smul]⟩,
          ⟨by rw [show pinPlusSq1Coeff 4 = 1 by decide, one_smul],
           by rw [show pinPlusSq2Coeff 4 = 1 by decide, one_smul]⟩⟩

/-! ### Part 2: Sparse `𝒜(1)`-Differentials & Exact Minimal Free Resolution (`S = 5, T = 11`) -/

/-- Single basis monomial `e_b · g_i` in `(freeA1Sum L).carrier t`. -/
def freeA1Monom (L : List ℕ) (i : Fin L.length) (b : Fin 8) (t : ℕ) : (freeA1Sum L).carrier t :=
  fun j b' => if j = i ∧ b'.1 = b then 1 else 0

private lemma freeA1Sum_castDeg_apply (L : List ℕ) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (w : (freeA1Sum L).carrier t₁) (i : Fin L.length)
    (b : { b : Fin 8 // L.get i + basisDeg b = t₂ }) :
    (freeA1Sum L).castDeg h w i b = w i ⟨b.1, h ▸ b.2⟩ := by subst h; rfl

private lemma freeA1Sum_actBasis_monom (L : List ℕ) (i : Fin L.length) (b a : Fin 8)
    (t₀ : ℕ) (hb : L.get i + basisDeg b = t₀) (j : Fin L.length)
    (b' : { c : Fin 8 // L.get j + basisDeg c = t₀ + basisDeg a }) :
    ((freeA1Sum L).actBasis a t₀ (freeA1Monom L i b t₀)) j b' =
      if j = i ∧ basisMul a b = some b'.1 then 1 else 0 := by
  rw [freeA1Sum_actBasis, freeA1Gen_actBasis]; simp only [freeA1ActFun, freeA1Monom]
  by_cases hji : j = i
  · subst hji; rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp
    · intro x _ hx; simp [show x.1 ≠ b from fun h => hx (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (by simp [hji])]; exact Finset.sum_eq_zero fun _ _ => by simp [hji]

private lemma freeA1Sum_listSum_apply (L : List ℕ) (t : ℕ) (xs : List ((freeA1Sum L).carrier t))
    (i : Fin L.length) (b : { c : Fin 8 // L.get i + basisDeg c = t }) :
    xs.sum i b = (xs.map fun w => w i b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.sum_cons, List.map_cons]; exact congrArg (x i b + ·) ih

private lemma freeA1Sum_finsetSum_apply {α : Type*} (L : List ℕ) (t : ℕ) (s : Finset α)
    (F : α → (freeA1Sum L).carrier t) (i : Fin L.length)
    (b : { c : Fin 8 // L.get i + basisDeg c = t }) :
    (∑ x ∈ s, F x) i b = ∑ x ∈ s, F x i b := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (F a i b + ·) ih

/-- Sparse specification of an `𝒜(1)`-homomorphism `F(L₁) → F(L₂)`. -/
abbrev DiffSpec (L₁ L₂ : List ℕ) := Fin L₁.length → List (Fin L₂.length × Fin 8)

/-- Build the `𝒜(1)`-homomorphism `F(L₁) → F(L₂)` determined by a sparse specification. -/
def diffOfSpec {L₁ L₂ : List ℕ} (spec : DiffSpec L₁ L₂) : A1Hom (freeA1Sum L₁) (freeA1Sum L₂) :=
  (freeA1SumHomEquiv L₁ (freeA1Sum L₂)).symm fun j =>
    ((spec j).map fun p => freeA1Monom L₂ p.1 p.2 (L₁.get j)).sum

private lemma diffOfSpec_minimal {L₁ L₂ : List ℕ} (spec : DiffSpec L₁ L₂)
    (hmin : ∀ j p, p ∈ spec j → p.2 ≠ 0) : IsMinimalDiff (diffOfSpec spec) := by
  intro j i h
  change ((freeA1SumHomEquiv L₁ (freeA1Sum L₂)) (diffOfSpec spec) j) i ⟨0, h⟩ = 0
  rw [diffOfSpec, LinearEquiv.apply_symm_apply, freeA1Sum_listSum_apply, List.map_map]
  have hnil : ∀ (l : List (Fin L₂.length × Fin 8)), (∀ q ∈ l, q.2 ≠ 0) →
      (l.map fun q => freeA1Monom L₂ q.1 q.2 (L₁.get j) i ⟨0, h⟩).sum = 0 := by
    intro l hl; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, freeA1Monom, Ne.symm (hl a (List.mem_cons_self ..)),
        and_false, ↓reduceIte, zero_add]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  exact hnil (spec j) (hmin j)

private lemma diffOfSpec_apply {L₁ L₂ : List ℕ} (spec : DiffSpec L₁ L₂)
    (hdeg : ∀ j p, p ∈ spec j → L₂.get p.1 + basisDeg p.2 = L₁.get j) (t : ℕ)
    (v : (freeA1Sum L₁).carrier t) (i₂ : Fin L₂.length)
    (b₂ : { b : Fin 8 // L₂.get i₂ + basisDeg b = t }) :
    (diffOfSpec spec).toFun t v i₂ b₂ =
      ∑ j : Fin L₁.length, ∑ b₁ : { b : Fin 8 // L₁.get j + basisDeg b = t },
        v j b₁ * (((spec j).map fun p =>
          if i₂ = p.1 ∧ basisMul b₁.1 p.2 = some b₂.1 then (1 : ZMod 2) else 0).sum) := by
  change (∑ j : Fin L₁.length, ∑ b₁ : { b : Fin 8 // L₁.get j + basisDeg b = t },
    v j b₁ • (freeA1Sum L₂).castDeg b₁.2 ((freeA1Sum L₂).actBasis b₁.1 (L₁.get j)
      (((spec j).map fun p => freeA1Monom L₂ p.1 p.2 (L₁.get j)).sum))) i₂ b₂ = _
  rw [freeA1Sum_finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [freeA1Sum_finsetSum_apply]
  refine Finset.sum_congr rfl fun ⟨b₁, hb₁⟩ _ => ?_
  change v j ⟨b₁, hb₁⟩ * ((freeA1Sum L₂).castDeg hb₁ ((freeA1Sum L₂).actBasis b₁ (L₁.get j)
    (((spec j).map fun p => freeA1Monom L₂ p.1 p.2 (L₁.get j)).sum)) i₂ b₂) = _
  congr 1
  rw [freeA1Sum_castDeg_apply, map_list_sum, freeA1Sum_listSum_apply, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p hp =>
    freeA1Sum_actBasis_monom L₂ p.1 p.2 b₁ (L₁.get j) (hdeg j p hp) i₂ ⟨b₂.1, hb₁ ▸ b₂.2⟩)

/-- Computable `𝒜(1)`-basis scalar action on `M_{Pin⁺}` in degree `d`. -/
def pinPlusActBasisCoeff : Fin 8 → ℕ → ZMod 2
  | 0, _ => 1 | 1, d => pinPlusSq1Coeff d | 2, d => pinPlusSq2Coeff d
  | 3, d => pinPlusSq2Coeff d * pinPlusSq1Coeff (d + 2)
  | 4, d => pinPlusSq1Coeff d * pinPlusSq2Coeff (d + 1)
  | 5, d => pinPlusSq1Coeff d * pinPlusSq2Coeff (d + 1) * pinPlusSq1Coeff (d + 3)
  | 6, d => pinPlusSq2Coeff d * pinPlusSq1Coeff (d + 2) * pinPlusSq2Coeff (d + 3)
  | 7, d => pinPlusSq2Coeff d * pinPlusSq1Coeff (d + 2) *
      pinPlusSq2Coeff (d + 3) * pinPlusSq1Coeff (d + 5)

private lemma pinPlusMod_actBasis_gen (b : Fin 8) (d : ℕ) :
    pinPlusMod.actBasis b d (pinPlusGen d) =
      pinPlusActBasisCoeff b d • pinPlusGen (d + basisDeg b) := by
  fin_cases b
  · exact (one_smul (ZMod 2) (pinPlusGen d)).symm
  · exact pinPlusMod_actSq1_gen d
  · exact pinPlusMod_actSq2_gen d
  · change pinPlusMod.actSq1 (d + 2) (pinPlusMod.actSq2 d (pinPlusGen d)) = _
    rw [pinPlusMod_actSq2_gen, map_smul, pinPlusMod_actSq1_gen, smul_smul]; rfl
  · change pinPlusMod.actSq2 (d + 1) (pinPlusMod.actSq1 d (pinPlusGen d)) = _
    rw [pinPlusMod_actSq1_gen, map_smul, pinPlusMod_actSq2_gen, smul_smul]; rfl
  · change pinPlusMod.actSq1 (d + 3) (pinPlusMod.actSq2 (d + 1) (pinPlusMod.actSq1 d (pinPlusGen d))) = _
    rw [pinPlusMod_actSq1_gen, map_smul, pinPlusMod_actSq2_gen, smul_smul, map_smul,
      pinPlusMod_actSq1_gen, smul_smul]; rfl
  · change pinPlusMod.actSq2 (d + 3) (pinPlusMod.actSq1 (d + 2) (pinPlusMod.actSq2 d (pinPlusGen d))) = _
    rw [pinPlusMod_actSq2_gen, map_smul, pinPlusMod_actSq1_gen, smul_smul, map_smul,
      pinPlusMod_actSq2_gen, smul_smul]; rfl
  · change pinPlusMod.actSq1 (d + 5) (pinPlusMod.actSq2 (d + 3)
      (pinPlusMod.actSq1 (d + 2) (pinPlusMod.actSq2 d (pinPlusGen d)))) = _
    rw [pinPlusMod_actSq2_gen, map_smul, pinPlusMod_actSq1_gen, smul_smul, map_smul,
      pinPlusMod_actSq2_gen, smul_smul, map_smul, pinPlusMod_actSq1_gen, smul_smul]; rfl

private lemma pinPlusMod_castDeg_smul {t₁ t₂ : ℕ} (h : t₁ = t₂) (c : ZMod 2) :
    (pinPlusMod.castDeg h (c • pinPlusGen t₁) : ZMod 2) = c := by subst h; exact mul_one c

/-- Generator degree lists of the minimal free `𝒜(1)`-resolution of `M_{Pin⁺}` (`S = 5, T = 11`). -/
def pinPlusGens : ℕ → List ℕ
  | 0 => [0, 4, 8] | 1 => [3, 5, 9] | 2 => [5, 6, 10] | 3 => [7, 11] | _ => []

/-- Augmentation `d₀ : F([0, 4, 8]) → M_{Pin⁺}` sending each generator to `e_d`. -/
def pinPlusD0 : A1Hom (freeA1Sum (pinPlusGens 0)) pinPlusMod :=
  (freeA1SumHomEquiv (pinPlusGens 0) pinPlusMod).symm (fun i => pinPlusGen ((pinPlusGens 0).get i))

private lemma pinPlusD0_apply (t : ℕ) (v : (freeA1Sum (pinPlusGens 0)).carrier t) :
    (pinPlusD0.toFun t v : ZMod 2) =
      ∑ i : Fin (pinPlusGens 0).length,
        ∑ b : { b : Fin 8 // (pinPlusGens 0).get i + basisDeg b = t },
          v i b * pinPlusActBasisCoeff b.1 ((pinPlusGens 0).get i) := by
  change (∑ i : Fin (pinPlusGens 0).length,
    ∑ b : { b : Fin 8 // (pinPlusGens 0).get i + basisDeg b = t },
      v i b • pinPlusMod.castDeg b.2 (pinPlusMod.actBasis b.1 ((pinPlusGens 0).get i)
        (pinPlusGen ((pinPlusGens 0).get i))) : ZMod 2) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pinPlusMod_actBasis_gen]; exact congrArg (v i b * ·) (pinPlusMod_castDeg_smul b.2 _)

/-- Sparse differential specifications for `d₀, d₁, d₂` in the minimal resolution of `M_{Pin⁺}`. -/
def pinPlusSpec0 : DiffSpec [3, 5, 9] [0, 4, 8]
  | 0 => [(0, 4)] | 1 => [(0, 6), (1, 1)] | 2 => [(1, 6), (2, 1)]

def pinPlusSpec1 : DiffSpec [5, 6, 10] [3, 5, 9]
  | 0 => [(0, 2)] | 1 => [(0, 4), (1, 1)] | 2 => [(1, 6), (2, 1)]

def pinPlusSpec2 : DiffSpec [7, 11] [5, 6, 10]
  | 0 => [(0, 2), (1, 1)] | 1 => [(1, 6), (2, 1)]

/-- Differentials `d_s : F_{s+1} → F_s` of the minimal resolution of `M_{Pin⁺}`. -/
def pinPlusDiff : ∀ s : ℕ, A1Hom (freeA1Sum (pinPlusGens (s + 1))) (freeA1Sum (pinPlusGens s))
  | 0 => diffOfSpec pinPlusSpec0 | 1 => diffOfSpec pinPlusSpec1
  | 2 => diffOfSpec pinPlusSpec2 | _ => 0

/-! ### Part 3: Finite Coordinate Certification of Exactness (`t ≤ 11`) -/

private def freeBasisList (L : List ℕ) (t : ℕ) :
    List (Σ i : Fin L.length, { b : Fin 8 // L.get i + basisDeg b = t }) :=
  (List.finRange L.length).flatMap fun i =>
    (List.finRange 8).filterMap fun b =>
      if h : L.get i + basisDeg b = t then some ⟨i, ⟨b, h⟩⟩ else none

private lemma mem_freeBasisList (L : List ℕ) (t : ℕ)
    (x : Σ i : Fin L.length, { b : Fin 8 // L.get i + basisDeg b = t }) :
    x ∈ freeBasisList L t := by
  simp only [freeBasisList, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨x.1, x.2.1, by rw [dif_pos x.2.2]⟩

private lemma nodup_freeBasisList (L : List ℕ) (t : ℕ) : (freeBasisList L t).Nodup := by
  unfold freeBasisList; rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange 8).filterMap (f := fun b : Fin 8 =>
      if h : L.get i + basisDeg b = t then
        some (⟨i, ⟨b, h⟩⟩ : Σ j : Fin L.length, { c : Fin 8 // L.get j + basisDeg c = t })
      else none) ?_, ?_⟩
  · intro a b c ha hb; split_ifs at ha hb with h1 h2
    · have hEq : (⟨i, ⟨a, h1⟩⟩ : Σ j : Fin L.length, { c : Fin 8 // L.get j + basisDeg c = t }) =
          ⟨i, ⟨b, h2⟩⟩ := (Option.mem_some_iff.mp ha).trans (Option.mem_some_iff.mp hb).symm
      exact congrArg (fun x : Σ _ : Fin L.length, { b : Fin 8 // _ } => x.2.1) hEq
    · exact absurd hb (Option.not_mem_none c)
    · exact absurd ha (Option.not_mem_none c)
    · exact absurd ha (Option.not_mem_none c)
  · refine (List.nodup_finRange L.length).pairwise_of_forall_ne fun i _ j _ hij => ?_
    dsimp only [Function.onFun]; rw [List.disjoint_left]; intro x hxi hxj
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hxi hxj
    rcases hxi with ⟨a, ha⟩; rcases hxj with ⟨b, hb⟩; split_ifs at ha hb with h1 h2
    exact hij ((congrArg Sigma.fst (Option.some.inj ha).symm).symm.trans
      (congrArg Sigma.fst (Option.some.inj hb).symm))

private def toCoord (L : List ℕ) (t : ℕ) (v : (freeA1Sum L).carrier t) :
    Fin (freeBasisList L t).length → ZMod 2 :=
  fun k => let p := (freeBasisList L t).get k; v p.1 p.2

private def fromCoord (L : List ℕ) (t : ℕ) (c : Fin (freeBasisList L t).length → ZMod 2) :
    (freeA1Sum L).carrier t :=
  fun i b => ∑ k : Fin (freeBasisList L t).length,
    if (freeBasisList L t).get k = ⟨i, b⟩ then c k else 0

private lemma fromCoord_zero (L : List ℕ) (t : ℕ) : fromCoord L t 0 = 0 := by
  funext i b; simp only [fromCoord, Pi.zero_apply, ite_self, Finset.sum_const_zero]; rfl

private lemma toCoord_fromCoord (L : List ℕ) (t : ℕ)
    (c : Fin (freeBasisList L t).length → ZMod 2) : toCoord L t (fromCoord L t c) = c := by
  funext k; simp only [toCoord, fromCoord]; rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    rw [if_neg fun h => hk' ((List.nodup_iff_injective_get.mp (nodup_freeBasisList L t)) h)]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma fromCoord_toCoord (L : List ℕ) (t : ℕ) (v : (freeA1Sum L).carrier t) :
    fromCoord L t (toCoord L t v) = v := by
  funext i b; simp only [fromCoord, toCoord]
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp (mem_freeBasisList L t ⟨i, b⟩)
  rw [Finset.sum_eq_single k]
  · rw [if_pos hk]
    exact congrArg (fun p : Σ j : Fin L.length, { c : Fin 8 // L.get j + basisDeg c = t } =>
      v p.1 p.2) hk
  · intro k' _ hk'
    rw [if_neg fun h => hk' ((List.nodup_iff_injective_get.mp (nodup_freeBasisList L t))
      (h.trans hk.symm))]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma sum_freeBasisList (L : List ℕ) (t : ℕ)
    (F : (Σ i : Fin L.length, { b : Fin 8 // L.get i + basisDeg b = t }) → ZMod 2) :
    (∑ i : Fin L.length, ∑ b : { b : Fin 8 // L.get i + basisDeg b = t }, F ⟨i, b⟩) =
      ∑ k : Fin (freeBasisList L t).length, F ((freeBasisList L t).get k) := by
  rw [← Fintype.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨(freeBasisList L t).idxOf p,
      List.idxOf_lt_length_of_mem (mem_freeBasisList L t p)⟩) (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ h => by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_freeBasisList L t p₁))
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_freeBasisList L t p₂))
      rw [← h1, ← h2]
      exact congrArg (fun k : Fin (freeBasisList L t).length => (freeBasisList L t).get k) h)
    (fun k _ => ⟨(freeBasisList L t).get k, Finset.mem_univ _, Fin.ext (by
      have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.get_mem _ k))
      exact (List.Nodup.getElem_inj_iff (nodup_freeBasisList L t)).mp hget)⟩)
    (fun p _ => by
      change F p = F ((freeBasisList L t)[(freeBasisList L t).idxOf p]'(
        List.idxOf_lt_length_of_mem (mem_freeBasisList L t p)))
      rw [List.getElem_idxOf])

private def natToVec (n : ℕ) (m : ℕ) : Fin n → ZMod 2 := fun k => ((m / 2 ^ k.1) % 2 : ℕ)

private lemma natToVec_surj (n : ℕ) (v : Fin n → ZMod 2) :
    ∃ m : Fin (2 ^ n), natToVec n m.1 = v := by
  induction n with
  | zero => exact ⟨⟨0, by norm_num⟩, funext fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨⟨m, hm⟩, hmv⟩ := ih (fun k : Fin n => v k.succ)
    have hv0 : (v 0).val < 2 := ZMod.val_lt (v 0)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    refine ⟨⟨(v 0).val + 2 * m, by omega⟩, funext fun k => Fin.cases ?_ (fun k' => ?_) k⟩
    · simp only [natToVec, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv0, ZMod.natCast_zmod_val]
    · have hk := congrFun hmv k'
      simp only [natToVec, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at hk ⊢
      rw [show ((v 0).val + 2 * m) / 2 = m by omega, hk]

private def evalSpecCoord {L₁ L₂ : List ℕ} (spec : DiffSpec L₁ L₂) (t : ℕ)
    (u : Fin (freeBasisList L₁ t).length → ZMod 2) :
    Fin (freeBasisList L₂ t).length → ZMod 2 := fun k₂ =>
  let p₂ := (freeBasisList L₂ t).get k₂
  ∑ k₁ : Fin (freeBasisList L₁ t).length,
    let p₁ := (freeBasisList L₁ t).get k₁
    u k₁ * (((spec p₁.1).map fun q =>
      if p₂.1 = q.1 ∧ basisMul p₁.2.1 q.2 = some p₂.2.1 then (1 : ZMod 2) else 0).sum)

private lemma toCoord_diffOfSpec {L₁ L₂ : List ℕ} (spec : DiffSpec L₁ L₂)
    (hdeg : ∀ j p, p ∈ spec j → L₂.get p.1 + basisDeg p.2 = L₁.get j) (t : ℕ)
    (v : (freeA1Sum L₁).carrier t) :
    toCoord L₂ t ((diffOfSpec spec).toFun t v) = evalSpecCoord spec t (toCoord L₁ t v) := by
  funext k₂; simp only [toCoord, evalSpecCoord]; rw [diffOfSpec_apply spec hdeg t v]
  exact sum_freeBasisList L₁ t (fun p₁ => v p₁.1 p₁.2 * (((spec p₁.1).map fun q =>
    if ((freeBasisList L₂ t).get k₂).1 = q.1 ∧
      basisMul p₁.2.1 q.2 = some ((freeBasisList L₂ t).get k₂).2.1 then (1 : ZMod 2) else 0).sum))

private def evalD0Coord (t : ℕ)
    (v : Fin (freeBasisList (pinPlusGens 0) t).length → ZMod 2) : ZMod 2 :=
  ∑ k : Fin (freeBasisList (pinPlusGens 0) t).length,
    let p := (freeBasisList (pinPlusGens 0) t).get k
    v k * pinPlusActBasisCoeff p.2.1 ((pinPlusGens 0).get p.1)

private lemma pinPlusD0_eq_evalD0Coord (t : ℕ) (v : (freeA1Sum (pinPlusGens 0)).carrier t) :
    (pinPlusD0.toFun t v : ZMod 2) = evalD0Coord t (toCoord (pinPlusGens 0) t v) := by
  rw [pinPlusD0_apply]
  exact sum_freeBasisList (pinPlusGens 0) t
    (fun p => v p.1 p.2 * pinPlusActBasisCoeff p.2.1 ((pinPlusGens 0).get p.1))

private lemma exact_step_of_natToVec {L₁ L₂ : List ℕ} {M : GradedA1Module}
    (f : A1Hom (freeA1Sum L₁) (freeA1Sum L₂)) (g : A1Hom (freeA1Sum L₂) M) (t : ℕ)
    {C : Type*} [AddCommMonoid C] (toC : M.carrier t → C) (htoC : ∀ y, toC y = 0 ↔ y = 0)
    (evalF : (Fin (freeBasisList L₁ t).length → ZMod 2) → (Fin (freeBasisList L₂ t).length → ZMod 2))
    (evalG : (Fin (freeBasisList L₂ t).length → ZMod 2) → C)
    (hf : ∀ u, toCoord L₂ t (f.toFun t u) = evalF (toCoord L₁ t u))
    (hg : ∀ v, toC (g.toFun t v) = evalG (toCoord L₂ t v))
    (hcomp : ∀ m : Fin (2 ^ (freeBasisList L₁ t).length), evalG (evalF (natToVec _ m.1)) = 0)
    (hker : ∀ m : Fin (2 ^ (freeBasisList L₂ t).length), evalG (natToVec _ m.1) = 0 →
      ∃ n : Fin (2 ^ (freeBasisList L₁ t).length), evalF (natToVec _ n.1) = natToVec _ m.1) :
    LinearMap.range (f.toFun t) = LinearMap.ker (g.toFun t) := by
  ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩; rw [← htoC, hg, hf]
    obtain ⟨m, hm⟩ := natToVec_surj _ (toCoord L₁ t u); rw [← hm]; exact hcomp m
  · intro hv
    have hgv : evalG (toCoord L₂ t v) = 0 := by rw [← hg, (htoC _).mpr hv]
    obtain ⟨m, hm⟩ := natToVec_surj _ (toCoord L₂ t v); rw [← hm] at hgv
    obtain ⟨n, hn⟩ := hker m hgv
    refine ⟨fromCoord L₁ t (natToVec _ n.1), ?_⟩
    rw [← fromCoord_toCoord L₂ t (f.toFun t _), ← fromCoord_toCoord L₂ t v]
    congr 1; rw [hf, toCoord_fromCoord, hn, hm]

private lemma toCoord_eq_zero_iff (L : List ℕ) (t : ℕ) (y : (freeA1Sum L).carrier t) :
    toCoord L t y = 0 ↔ y = 0 :=
  ⟨fun h => by rw [← fromCoord_toCoord L t y, h, fromCoord_zero], fun h => by rw [h]; rfl⟩

private lemma pinPlusSpec0_deg : ∀ j p, p ∈ pinPlusSpec0 j →
    ([0, 4, 8] : List ℕ).get p.1 + basisDeg p.2 = ([3, 5, 9] : List ℕ).get j := by decide
private lemma pinPlusSpec1_deg : ∀ j p, p ∈ pinPlusSpec1 j →
    ([3, 5, 9] : List ℕ).get p.1 + basisDeg p.2 = ([5, 6, 10] : List ℕ).get j := by decide
private lemma pinPlusSpec2_deg : ∀ j p, p ∈ pinPlusSpec2 j →
    ([5, 6, 10] : List ℕ).get p.1 + basisDeg p.2 = ([7, 11] : List ℕ).get j := by decide

private lemma pinPlusD0_surj_all : ∀ t ≤ 11, Function.Surjective (pinPlusD0.toFun t) := by
  have hcheck : ∀ t : Fin 12, ∀ y : ZMod 2,
      ∃ m : Fin (2 ^ (freeBasisList (pinPlusGens 0) t.1).length),
        evalD0Coord t.1 (natToVec _ m.1) = y := by decide
  intro t ht y; obtain ⟨m, hm⟩ := hcheck ⟨t, by omega⟩ y
  exact ⟨fromCoord (pinPlusGens 0) t (natToVec _ m.1), by
    rw [pinPlusD0_eq_evalD0Coord, toCoord_fromCoord, hm]⟩

private lemma pinPlus_exact_zero : ExactA1Step (pinPlusDiff 0) pinPlusD0 11 := by
  have hcomp : ∀ t : Fin 12, ∀ m : Fin (2 ^ (freeBasisList [3, 5, 9] t.1).length),
      evalD0Coord t.1 (evalSpecCoord pinPlusSpec0 t.1 (natToVec _ m.1)) = 0 := by decide
  have hker : ∀ t : Fin 12, ∀ m : Fin (2 ^ (freeBasisList [0, 4, 8] t.1).length),
      evalD0Coord t.1 (natToVec _ m.1) = 0 →
      ∃ n : Fin (2 ^ (freeBasisList [3, 5, 9] t.1).length),
        evalSpecCoord pinPlusSpec0 t.1 (natToVec _ n.1) = natToVec _ m.1 := by decide
  intro t ht
  exact exact_step_of_natToVec (pinPlusDiff 0) pinPlusD0 t (fun y : pinPlusMod.carrier t => (y : ZMod 2))
    (fun _ => Iff.rfl) (evalSpecCoord pinPlusSpec0 t) (evalD0Coord t)
    (toCoord_diffOfSpec pinPlusSpec0 pinPlusSpec0_deg t) (pinPlusD0_eq_evalD0Coord t)
    (hcomp ⟨t, by omega⟩) (hker ⟨t, by omega⟩)

private lemma pinPlus_exact_one : ExactA1Step (pinPlusDiff 1) (pinPlusDiff 0) 11 := by
  have hcomp : ∀ t : Fin 12, ∀ m : Fin (2 ^ (freeBasisList [5, 6, 10] t.1).length),
      evalSpecCoord pinPlusSpec0 t.1 (evalSpecCoord pinPlusSpec1 t.1 (natToVec _ m.1)) = 0 := by decide
  have hker : ∀ t : Fin 12, ∀ m : Fin (2 ^ (freeBasisList [3, 5, 9] t.1).length),
      evalSpecCoord pinPlusSpec0 t.1 (natToVec _ m.1) = 0 →
      ∃ n : Fin (2 ^ (freeBasisList [5, 6, 10] t.1).length),
        evalSpecCoord pinPlusSpec1 t.1 (natToVec _ n.1) = natToVec _ m.1 := by decide
  intro t ht
  exact exact_step_of_natToVec (pinPlusDiff 1) (pinPlusDiff 0) t (toCoord [0, 4, 8] t)
    (toCoord_eq_zero_iff [0, 4, 8] t) (evalSpecCoord pinPlusSpec1 t) (evalSpecCoord pinPlusSpec0 t)
    (toCoord_diffOfSpec pinPlusSpec1 pinPlusSpec1_deg t)
    (toCoord_diffOfSpec pinPlusSpec0 pinPlusSpec0_deg t)
    (hcomp ⟨t, by omega⟩) (hker ⟨t, by omega⟩)

private lemma pinPlus_exact_two : ExactA1Step (pinPlusDiff 2) (pinPlusDiff 1) 11 := by
  have hcomp : ∀ t : Fin 12, ∀ m : Fin (2 ^ (freeBasisList [7, 11] t.1).length),
      evalSpecCoord pinPlusSpec1 t.1 (evalSpecCoord pinPlusSpec2 t.1 (natToVec _ m.1)) = 0 := by decide
  have hker : ∀ t : Fin 12, ∀ m : Fin (2 ^ (freeBasisList [5, 6, 10] t.1).length),
      evalSpecCoord pinPlusSpec1 t.1 (natToVec _ m.1) = 0 →
      ∃ n : Fin (2 ^ (freeBasisList [7, 11] t.1).length),
        evalSpecCoord pinPlusSpec2 t.1 (natToVec _ n.1) = natToVec _ m.1 := by decide
  intro t ht
  exact exact_step_of_natToVec (pinPlusDiff 2) (pinPlusDiff 1) t (toCoord [3, 5, 9] t)
    (toCoord_eq_zero_iff [3, 5, 9] t) (evalSpecCoord pinPlusSpec2 t) (evalSpecCoord pinPlusSpec1 t)
    (toCoord_diffOfSpec pinPlusSpec2 pinPlusSpec2_deg t)
    (toCoord_diffOfSpec pinPlusSpec1 pinPlusSpec1_deg t)
    (hcomp ⟨t, by omega⟩) (hker ⟨t, by omega⟩)

private lemma pinPlus_exact_three : ExactA1Step (pinPlusDiff 3) (pinPlusDiff 2) 11 := by
  have hker : ∀ t : Fin 12, ∀ m : Fin (2 ^ (freeBasisList [7, 11] t.1).length),
      evalSpecCoord pinPlusSpec2 t.1 (natToVec _ m.1) = 0 →
      natToVec (freeBasisList [7, 11] t.1).length m.1 = 0 := by decide
  intro t ht; ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, pinPlusDiff]
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨_, rfl⟩; change (diffOfSpec pinPlusSpec2).toFun t 0 = 0; exact map_zero _
  · let v' : (freeA1Sum [7, 11]).carrier t := v
    have h0 : evalSpecCoord pinPlusSpec2 t (toCoord [7, 11] t v') = 0 := by
      rw [← toCoord_diffOfSpec pinPlusSpec2 pinPlusSpec2_deg t v',
        show (diffOfSpec pinPlusSpec2).toFun t v' = 0 from hv]; rfl
    obtain ⟨m, hm⟩ := natToVec_surj _ (toCoord [7, 11] t v'); rw [← hm] at h0
    have hvm : toCoord [7, 11] t v' = 0 := by rw [← hm, hker ⟨t, by omega⟩ m h0]
    refine ⟨0, ?_⟩; change (0 : (freeA1Sum [7, 11]).carrier t) = v'
    rw [← fromCoord_toCoord [7, 11] t v', hvm, fromCoord_zero]

/-- **Exact minimal free `𝒜(1)`-resolution of `M_{Pin⁺}` through `S = 5, T = 11`.** -/
def pinPlusRes : MinimalA1Resolution pinPlusMod 5 11 where
  gens := pinPlusGens
  d0 := pinPlusD0
  d := pinPlusDiff
  d0_surj := pinPlusD0_surj_all
  exact_zero _ := pinPlus_exact_zero
  exact_succ s hs := by
    match s with
    | 0 => exact pinPlus_exact_one
    | 1 => exact pinPlus_exact_two
    | 2 => exact pinPlus_exact_three
    | 3 =>
      intro t _; ext v
      have hv0 : v = 0 := funext fun i => Fin.elim0 i
      subst hv0; simp [pinPlusDiff]
    | s + 4 => omega
  minimal s hs := by
    match s with
    | 0 => exact diffOfSpec_minimal pinPlusSpec0 (by decide)
    | 1 => exact diffOfSpec_minimal pinPlusSpec1 (by decide)
    | 2 => exact diffOfSpec_minimal pinPlusSpec2 (by decide)
    | 3 => intro j; exact Fin.elim0 j
    | 4 => intro j; exact Fin.elim0 j
    | s + 5 => omega

end EverythingIsALie.Topology.AdamsExtPinPlus
