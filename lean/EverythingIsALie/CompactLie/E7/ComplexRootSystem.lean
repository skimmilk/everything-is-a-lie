/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.ComplexRootSystemCore
import EverythingIsALie.CompactLie.E7.MaximalTorusConjugacy
import EverythingIsALie.CompactLie.E6.ComplexWeylBridge

/-!
# Weyl Group Identification `W(E₇)`, Universal `ComplexWeylCharacterTheorem` Bridge, and Master Landmark

Builds on `E7ComplexRootSystemCore`, `CompactE7MaximalTorusConjugacy`, and `E6ComplexWeylBridge` to establish:
1. Simple-reflection generation `e7Refl_closure_eq_top : Subgroup.closure (Set.range e7Refl) = ⊤`
   for all `2,903,040` elements of `W(E₇)`.
2. Exact Weyl group isomorphism
   `e7WeylGroupEquiv : E7Weyl ≃* (IsKilling.rootSystem e7CartanC).weylGroup` matching the action
   on weights (`e7WeylGroupEquiv_smul`) and signs (`e7WeylGroupEquiv_sign`).
3. Universal `ComplexWeylCharacterTheorem` bridge `e7_irred_formalChar_and_dim`: for EVERY
   finite-dimensional irreducible `E7C`-module `M` of dominant highest weight
   `e7LatWt (e7DomWeight lam)`,
   - `evalE7Torus ψ (formalChar e7CartanC M) * e7WeylDenom ψ = weylAlt e7CompactWeylData (e7Rho + e7DomWeight lam) ψ`,
   - `(Module.finrank ℂ M : ℂ) = weylDim e7PosBase (e7LatWt (e7DomWeight lam))`,
   - `Module.finrank ℂ M = e7WeylDim lam`.
4. Combined flagship theorem `compact_e7_root_system_and_torus_conjugacy_master`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Simple-Reflection Generation of `W(E₇)` (`2,903,040` Elements) -/

private def e7Word : List (Fin 7) → E7Weyl
  | [] => 1
  | k :: ks => e7Refl k * e7Word ks

private def e7WordAct : List (Fin 7) → (Fin 7 → ℤ) → (Fin 7 → ℤ)
  | [], v => v
  | k :: ks, v => let u := e7WordAct ks v; u - u k • e7SimpleRoot k

private lemma e7Word_smul (w : List (Fin 7)) (v : Fin 7 → ℤ) : e7Word w • v = e7WordAct w v := by
  induction w with
  | nil => simp [e7Word, e7WordAct]
  | cons k ks ih => rw [e7Word, mul_smul, ih, e7Refl_mulVec]; rfl

private def e7Word6 : List (Fin 6) → E6Weyl
  | [] => 1
  | k :: ks => e6Refl k * e7Word6 ks

private def e7WordAct6 : List (Fin 6) → (Fin 6 → ℤ) → (Fin 6 → ℤ)
  | [], v => v
  | k :: ks, v => let u := e7WordAct6 ks v; u - u k • e6SimpleRoot k

private lemma e7Word6_smul (w : List (Fin 6)) (v : Fin 6 → ℤ) : e7Word6 w • v = e7WordAct6 w v := by
  induction w with
  | nil => simp [e7Word6, e7WordAct6]
  | cons k ks ih => rw [e7Word6, mul_smul, ih, e6Refl_mulVec]; rfl

private def e7NegWord : List (Fin 7) :=
  [6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]

private def e6BarWords : Fin 27 → List (Fin 6) :=
  ![[], [5], [4, 5], [3, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5], [2, 1, 3, 4, 5],
    [0, 2, 3, 4, 5], [0, 2, 1, 3, 4, 5], [3, 2, 1, 3, 4, 5], [3, 0, 2, 1, 3, 4, 5],
    [4, 3, 2, 1, 3, 4, 5], [2, 3, 0, 2, 1, 3, 4, 5], [4, 3, 0, 2, 1, 3, 4, 5],
    [5, 4, 3, 2, 1, 3, 4, 5], [4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 4, 3, 0, 2, 1, 3, 4, 5],
    [3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]]

/-- **The 7 simple reflections `e7Refl 0 .. e7Refl 6` generate all 2,903,040 elements of `W(E₇)`.** -/
theorem e7Refl_closure_eq_top : Subgroup.closure (Set.range e7Refl) = ⊤ := by
  set S : Subgroup E7Weyl := Subgroup.closure (Set.range e7Refl)
  have hr (i : Fin 7) : e7Refl i ∈ S := Subgroup.subset_closure ⟨i, rfl⟩
  have hword (w : List (Fin 7)) : e7Word w ∈ S := by
    induction w with
    | nil => exact one_mem _
    | cons k ks ih => exact mul_mem (hr k) ih
  have hstab (A : E6Weyl) : e7Stab A ∈ S := by
    have hA : A ∈ Subgroup.closure (Set.range e6Refl) := by rw [CompactE6Haar.e6Refl_closure_eq_top]; trivial
    refine Subgroup.closure_induction (p := fun u _ => e7Stab u ∈ S) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨k, rfl⟩
      have heq : e7Stab (e6Refl k) = e7Refl k.castSucc := by fin_cases k <;> decide
      rw [heq]; exact hr k.castSucc
    · rw [e7Stab_one]; exact one_mem _
    · intro a b _ _ ha hb; rw [e7Stab_mul]; exact mul_mem ha hb
    · intro a _ ha; rw [← e7Stab_inv]; exact inv_mem ha
  have hneg : CompactE7.e7NegOne ∈ S := by
    have hact : e7Word e7NegWord • e7Omega6 = -e7Omega6 := by rw [e7Word_smul]; decide
    have hfix : ((e7Word e7NegWord)⁻¹ * CompactE7.e7NegOne) • e7Omega6 = e7Omega6 := by
      rw [mul_smul, e7NegOne_smul, ← hact, inv_smul_smul]
    obtain ⟨A, hA⟩ := e7Weyl_eq_stab_of_fix_omega6 hfix
    rw [show CompactE7.e7NegOne = e7Word e7NegWord * e7Stab A by rw [← hA, mul_inv_cancel_left]]
    exact mul_mem (hword e7NegWord) (hstab A)
  have hsurj : ∀ x ∈ e6Weights27List, ∃ i : Fin 27, e7WordAct6 (e6BarWords i) ![0, 0, 0, 0, 0, 1] = -x := by decide
  have hs6 : e7Refl 6 • e7Omega6 = ![0, 0, 0, 0, 0, 1, -1] := by rw [e7Refl_mulVec]; decide
  have hp6 : e7Proj6 ![0, 0, 0, 0, 0, 1, -1] = ![0, 0, 0, 0, 0, 1] := by decide
  have hq6 : e7ChargeQ ![0, 0, 0, 0, 0, 1, -1] = 1 := by decide
  rw [eq_top_iff]; intro M _
  have hmem := e7Weyl_mem_weights56 M (List.mem_toFinset.mpr (by decide) : e7Omega6 ∈ e7Weights56)
  rw [e7Weights56, List.mem_toFinset, e7Weights56List] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
  rcases hmem with ((heq | ⟨x, hx, heq⟩) | ⟨x, hx, heq⟩) | heq
  · obtain ⟨A, rfl⟩ := e7Weyl_eq_stab_of_fix_omega6 heq; exact hstab A
  · obtain ⟨i, hi⟩ := hsurj x hx
    let C : E7Weyl := e7Stab (e7Word6 (e6BarWords i)) * e7Refl 6
    have hC : C • e7Omega6 = M • e7Omega6 := by
      rw [← heq]; simp only [C, mul_smul, hs6, e7Stab_smul, e7StabAct, hp6, hq6, e7Word6_smul, hi]
    obtain ⟨A, hA⟩ := e7Weyl_eq_stab_of_fix_omega6 (N := C⁻¹ * M) (by rw [mul_smul, ← hC, inv_smul_smul])
    rw [show M = C * e7Stab A by rw [← hA, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (hstab _) (hr 6)) (hstab A)
  · obtain ⟨i, hi⟩ := hsurj x hx
    let C : E7Weyl := CompactE7.e7NegOne * e7Stab (e7Word6 (e6BarWords i)) * e7Refl 6
    have hC : C • e7Omega6 = M • e7Omega6 := by
      rw [← heq]; simp only [C, mul_smul, hs6, e7Stab_smul, e7StabAct, hp6, hq6, e7Word6_smul, hi, e7NegOne_smul]
      exact e7Proj6_chargeQ_injective
        (by ext k; simp [e7Proj6, e7FromE6Q])
        (by have hz : e6CenterCharge x = 1 := (e6Weights27_props x (List.mem_toFinset.mpr hx)).2
            have hq1 : e7ChargeQ (e7FromE6Q (-x) 1) = 1 := e7ChargeQ_e7FromE6Q (by rw [map_neg, neg_neg, hz]; rfl)
            have hq2 : e7ChargeQ (e7FromE6Q x (-1)) = -1 := e7ChargeQ_e7FromE6Q (by rw [hz]; decide)
            rw [show e7ChargeQ (-e7FromE6Q (-x) 1) = -e7ChargeQ (e7FromE6Q (-x) 1) by simpa using e7ChargeQ_smul (-1) _, hq1, hq2])
    obtain ⟨A, hA⟩ := e7Weyl_eq_stab_of_fix_omega6 (N := C⁻¹ * M) (by rw [mul_smul, ← hC, inv_smul_smul])
    rw [show M = C * e7Stab A by rw [← hA, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (mul_mem hneg (hstab _)) (hr 6)) (hstab A)
  · obtain ⟨A, hA⟩ := e7Weyl_eq_stab_of_fix_omega6 (N := CompactE7.e7NegOne⁻¹ * M)
      (by rw [mul_smul, heq, e7NegOne_inv, e7NegOne_smul, neg_neg])
    rw [show M = CompactE7.e7NegOne * e7Stab A by rw [← hA, mul_inv_cancel_left]]
    exact mul_mem hneg (hstab A)

/-! ### 2. Exact Weyl Group Isomorphism `E7Weyl ≃* (IsKilling.rootSystem e7CartanC).weylGroup` -/

private abbrev e7WG := (IsKilling.rootSystem e7CartanC).weylGroup

private lemma e7WG_ext {g₁ g₂ : e7WG} (h : ∀ x : Fin 7 → ℤ, g₁ • e7LatWt x = g₂ • e7LatWt x) : g₁ = g₂ :=
  Subtype.ext <| RootPairing.Equiv.weightHom_injective (IsKilling.rootSystem e7CartanC) <| LinearEquiv.ext fun μ => by
    rw [e7Dual_eq_sum_latWt μ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul]; exact congrArg (_ • ·) (h _)

private lemma e7WG_ofIdx_smul (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) (x : Fin 7 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem e7CartanC) (e7MkRoot c hc)) • e7LatWt x =
      e7LatWt x - e7LatWt x (IsKilling.coroot (e7MkRoot c hc).1) • e7LatWt c := LinearMap.ext fun _ => rfl

private lemma e7SimpleRefl_wg_smul (i : Fin 7) (x : Fin 7 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem e7CartanC) (e7SimpleRoot' i)) • e7LatWt x = e7LatWt (e7Refl i • x) := by
  rw [e7SimpleRoot', e7WG_ofIdx_smul, ← e7SimpleRoot', e7SimpleRoot_coroot_pairing, e7Refl_mulVec]
  simp only [sub_eq_add_neg, e7LatWt_add, e7LatWt_neg, e7LatWt_zsmul]

private def e7RootReflMat (c : Fin 7 → ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - ((e7Gram *ᵥ c) j / 2) * c i

private lemma e7RootReflMat_mulVec (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) (x : Fin 7 → ℤ) :
    e7RootReflMat c *ᵥ x = x - ((x ⬝ᵥ (e7Gram *ᵥ c)) / 2) • c := funext fun i => by
  have hlin : (x ⬝ᵥ (e7Gram *ᵥ c)) / 2 = ∑ j : Fin 7, x j * ((e7Gram *ᵥ c) j / 2) := by
    have h2 : (2 : ℤ) * ∑ j : Fin 7, x j * ((e7Gram *ᵥ c) j / 2) = x ⬝ᵥ (e7Gram *ᵥ c) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
        rw [mul_left_comm, Int.mul_ediv_cancel' (e7Roots_dvd2 c hc j)]
    rw [← h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  change ∑ j : Fin 7, ((if i = j then 1 else 0) - ((e7Gram *ᵥ c) j / 2) * c i) * x j = _
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hlin, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma e7RootReflMat_orth (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) :
    (e7RootReflMat c)ᵀ * e7Gram * e7RootReflMat c = e7Gram := by
  have hnorm : c ⬝ᵥ (e7Gram *ᵥ c) = 4 := (e7_root_and_weight_cards.2.2.2.2.2.2.1 c hc).1
  have hsym : e7Gramᵀ = e7Gram := by decide
  have hdot_sym (x y : Fin 7 → ℤ) : x ⬝ᵥ (e7Gram *ᵥ y) = y ⬝ᵥ (e7Gram *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  have hq2 (x : Fin 7 → ℤ) : 2 * ((x ⬝ᵥ (e7Gram *ᵥ c)) / 2) = x ⬝ᵥ (e7Gram *ᵥ c) :=
    Int.mul_ediv_cancel' (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e7Roots_dvd2 c hc j) _)
  refine Matrix.ext fun i j => ?_
  have hpair (x y : Fin 7 → ℤ) : (e7RootReflMat c *ᵥ x) ⬝ᵥ (e7Gram *ᵥ (e7RootReflMat c *ᵥ y)) = x ⬝ᵥ (e7Gram *ᵥ y) := by
    rw [e7RootReflMat_mulVec c hc x, e7RootReflMat_mulVec c hc y, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hnorm]
    have hcy : c ⬝ᵥ (e7Gram *ᵥ y) = y ⬝ᵥ (e7Gram *ᵥ c) := hdot_sym c y
    have hqx := hq2 x; have hqy := hq2 y
    rw [hcy]; linear_combination ((y ⬝ᵥ (e7Gram *ᵥ c)) / 2) * hqx + ((x ⬝ᵥ (e7Gram *ᵥ c)) / 2) * hqy
  have hij := hpair (Pi.single i 1) (Pi.single j 1)
  have htr : (e7RootReflMat c *ᵥ Pi.single i 1) ⬝ᵥ (e7Gram *ᵥ (e7RootReflMat c *ᵥ Pi.single j 1)) =
      Pi.single i 1 ⬝ᵥ (((e7RootReflMat c)ᵀ * e7Gram * e7RootReflMat c) *ᵥ Pi.single j 1) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [htr] at hij; simpa [Matrix.mulVec_single, dotProduct_single] using hij

private lemma e7Refl_exists_weyl (α : e7CartanC.root) :
    ∃ w : E7Weyl, ∀ x : Fin 7 → ℤ, (weylGroup.ofIdx (IsKilling.rootSystem e7CartanC) α) • e7LatWt x = e7LatWt (w • x) := by
  obtain ⟨c, hc, rfl⟩ := e7Root_eq_mkRoot α
  let w : E7Weyl := ⟨e7RootReflMat c, e7RootReflMat_orth c hc⟩
  refine ⟨w, fun x => ?_⟩
  rw [e7WG_ofIdx_smul, e7_pairing_coroot]
  have hdiv : (2 : ℤ) ∣ x ⬝ᵥ (e7Gram *ᵥ c) := Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e7Roots_dvd2 c hc j) _
  have hq : (((x ⬝ᵥ (e7Gram *ᵥ c)) / 2 : ℤ) : ℂ) = ((x ⬝ᵥ (e7Gram *ᵥ c) : ℤ) : ℂ) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]; exact_mod_cast Int.ediv_mul_cancel hdiv
  change _ = e7LatWt (e7RootReflMat c *ᵥ x)
  rw [e7RootReflMat_mulVec c hc x]; simp only [sub_eq_add_neg, e7LatWt_add, e7LatWt_neg, e7LatWt_zsmul, hq]

private lemma e7_weylGroup_equiv_aux {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (lat : (Fin 7 → ℤ) → M) (hlat_inj : Function.Injective lat)
    (hext : ∀ (g₁ g₂ : P.weylGroup), (∀ x : Fin 7 → ℤ, g₁ • lat x = g₂ • lat x) → g₁ = g₂)
    (hgen : ∀ i : Fin 7, ∃ g : P.weylGroup, ∀ x : Fin 7 → ℤ, g • lat x = lat (e7Refl i • x))
    (hrefl : ∀ α : ι, ∃ w : E7Weyl, ∀ x : Fin 7 → ℤ, (weylGroup.ofIdx P α) • lat x = lat (w • x)) :
    ∃ e : E7Weyl ≃* P.weylGroup, ∀ (w : E7Weyl) (c : Fin 7 → ℤ), (e w) • lat c = lat (w • c) := by
  have hw_ex (w : E7Weyl) : ∃ g : P.weylGroup, ∀ x : Fin 7 → ℤ, g • lat x = lat (w • x) := by
    let S : Subgroup E7Weyl :=
      { carrier := {u | ∃ g : P.weylGroup, ∀ x : Fin 7 → ℤ, g • lat x = lat (u • x)}
        one_mem' := ⟨1, fun x => by rw [one_smul, one_smul]⟩
        mul_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, fun x => by rw [mul_smul, mul_smul, h₂, h₁]⟩
        inv_mem' := fun {u} ⟨g, hg⟩ => ⟨g⁻¹, fun x => by have h := hg (u⁻¹ • x); rw [smul_inv_smul] at h; rw [← h, inv_smul_smul]⟩ }
    have hle : (⊤ : Subgroup E7Weyl) ≤ S := by
      rw [← e7Refl_closure_eq_top, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact hgen i
    exact hle (Subgroup.mem_top w)
  have hg_ex (g : P.weylGroup) : ∃ w : E7Weyl, ∀ x : Fin 7 → ℤ, g • lat x = lat (w • x) := by
    rcases g with ⟨g, hg⟩
    induction hg using RootPairing.weylGroup.induction with
    | mem α => exact hrefl α
    | one => exact ⟨1, fun x => by change (1 : P.weylGroup) • lat x = lat ((1 : E7Weyl) • x); rw [one_smul, one_smul]⟩
    | mul g₁ g₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, fun x => by change (⟨g₁, h₁⟩ * ⟨g₂, h₂⟩ : P.weylGroup) • lat x = _; rw [mul_smul, mul_smul, hw₂, hw₁]⟩
  have hweyl_ext {w₁ w₂ : E7Weyl} (h : ∀ x : Fin 7 → ℤ, lat (w₁ • x) = lat (w₂ • x)) : w₁ = w₂ :=
    E7Weyl.ext <| Matrix.ext_of_mulVec_single fun j => hlat_inj (h (Pi.single j 1))
  let f : E7Weyl →* P.weylGroup :=
    { toFun := fun w => (hw_ex w).choose
      map_one' := hext _ _ fun x => by rw [(hw_ex 1).choose_spec, one_smul, one_smul]
      map_mul' := fun u v => hext _ _ fun x => by
        rw [(hw_ex (u * v)).choose_spec, mul_smul, mul_smul, (hw_ex v).choose_spec, (hw_ex u).choose_spec] }
  have hf (w : E7Weyl) (x : Fin 7 → ℤ) : f w • lat x = lat (w • x) := (hw_ex w).choose_spec x
  exact ⟨MulEquiv.ofBijective f
    ⟨fun u v h => hweyl_ext fun x => by rw [← hf u, ← hf v, h],
     fun g => by obtain ⟨w, hw⟩ := hg_ex g; exact ⟨w, hext _ _ fun x => (hf w x).trans (hw x).symm⟩⟩, hf⟩

private lemma e7WeylGroupEquiv_exists :
    ∃ e : E7Weyl ≃* e7WG, ∀ (w : E7Weyl) (c : Fin 7 → ℤ), (e w) • e7LatWt c = e7LatWt (w • c) :=
  e7_weylGroup_equiv_aux (IsKilling.rootSystem e7CartanC) e7LatWt e7LatWt_injective
    (fun _ _ h => e7WG_ext h) (fun i => ⟨weylGroup.ofIdx _ (e7SimpleRoot' i), e7SimpleRefl_wg_smul i⟩) e7Refl_exists_weyl

/-- **Exact Weyl Group Isomorphism:** `E7Weyl ≃* (IsKilling.rootSystem e7CartanC).weylGroup`. -/
def e7WeylGroupEquiv : E7Weyl ≃* e7WG := e7WeylGroupEquiv_exists.choose
lemma e7WeylGroupEquiv_smul (w : E7Weyl) (c : Fin 7 → ℤ) : (e7WeylGroupEquiv w) • e7LatWt c = e7LatWt (w • c) :=
  e7WeylGroupEquiv_exists.choose_spec w c

lemma e7WeylGroupEquiv_sign (w : E7Weyl) : weylSign (IsKilling.rootSystem e7CartanC) (e7WeylGroupEquiv w) = (e7WeylSign w : ℤ) := by
  have hw : w ∈ Subgroup.closure (Set.range e7Refl) := by rw [e7Refl_closure_eq_top]; trivial
  have hsign1 : weylSign (IsKilling.rootSystem e7CartanC) 1 = 1 := by
    unfold weylSign; rw [show LinearMap.det (RootPairing.Equiv.weightHom (IsKilling.rootSystem e7CartanC) (1 : e7WG).1).toLinearMap = 1 from LinearMap.det_id]; norm_num
  have hgen (i : Fin 7) : e7WeylGroupEquiv (e7Refl i) = weylGroup.ofIdx (IsKilling.rootSystem e7CartanC) (e7SimpleRoot' i) :=
    e7WG_ext fun x => (e7WeylGroupEquiv_smul (e7Refl i) x).trans (e7SimpleRefl_wg_smul i x).symm
  refine Subgroup.closure_induction (p := fun u _ => weylSign (IsKilling.rootSystem e7CartanC) (e7WeylGroupEquiv u) = (e7WeylSign u : ℤ))
    (by rintro _ ⟨i, rfl⟩; rw [hgen i, weylSign_ofIdx, e7Refl_sign]; simp)
    (by rw [map_one, hsign1, map_one]; simp)
    (fun a b _ _ ha hb => by rw [map_mul, weylSign_mul, ha, hb, map_mul, Units.val_mul])
    (fun a _ ha => by
      have h1 : weylSign (IsKilling.rootSystem e7CartanC) (e7WeylGroupEquiv a) * weylSign (IsKilling.rootSystem e7CartanC) (e7WeylGroupEquiv a⁻¹) = 1 := by
        rw [← weylSign_mul, ← map_mul, mul_inv_cancel, map_one, hsign1]
      have h2 : (e7WeylSign a : ℤ) * (e7WeylSign a⁻¹ : ℤ) = 1 := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; simp
      rw [ha] at h1; rcases Int.units_eq_one_or (e7WeylSign a) with hs | hs <;> simp [hs] at h1 h2 ⊢ <;> omega) hw

/-! ### 3. Torus Evaluation, Universal `ComplexWeylCharacterTheorem` Bridge, and Master Landmark -/

def e7DomWeight (lam : Fin 7 → ℕ) : Fin 7 → ℤ := fun i => (lam i : ℤ)
def e7TorusLie (ψ : Fin 7 → ℝ) : e7CartanC := Complex.I • e7CartanH' (fun k => (ψ k : ℂ))
def evalE7Torus (ψ : Fin 7 → ℝ) : AddMonoidAlgebra ℤ (Module.Dual ℂ e7CartanC) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ e7CartanC)
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (e7TorusLie ψ)), map_one' := by simp, map_mul' := fun _ _ => by simp [Complex.exp_add] }

lemma evalE7Torus_single (ψ : Fin 7 → ℝ) (μ : Module.Dual ℂ e7CartanC) (c : ℤ) :
    evalE7Torus ψ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (e7TorusLie ψ)) := by simp [evalE7Torus]

lemma evalE7Torus_latWt (ψ : Fin 7 → ℝ) (c : Fin 7 → ℤ) :
    Complex.exp (e7LatWt c (e7TorusLie ψ)) = torusChar 7 c ψ := by
  have htc : torusChar 7 c ψ = Complex.exp ((((∑ i : Fin 7, (c i : ℝ) * ψ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_seven, Fin.sum_univ_seven, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htc]; congr 1
  rw [e7TorusLie, map_smul, e7LatWt, e7WtFun_cartanH', smul_eq_mul]
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]; ring

/-- **Universal `E₇` Complex Weyl Character & Dimension Bridge:** for EVERY finite-dimensional
irreducible `E7C`-module `M` of dominant highest weight `e7LatWt (e7DomWeight lam)`,
`evalE7Torus ψ (formalChar e7CartanC M) * e7WeylDenom ψ = weylAlt e7CompactWeylData (e7Rho + e7DomWeight lam) ψ`,
`(Module.finrank ℂ M : ℂ) = weylDim e7PosBase (e7LatWt (e7DomWeight lam))`, and `Module.finrank ℂ M = e7WeylDim lam`. -/
theorem e7_irred_formalChar_and_dim {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule E7C M] [LieModule ℂ E7C M] [LieModule.IsIrreducible ℂ E7C M]
    {lam : Fin 7 → ℕ} {v : M} (hv : IsHighestWeightVector e7PosBase v (e7LatWt (e7DomWeight lam))) :
    (∀ ψ : Fin 7 → ℝ, evalE7Torus ψ (formalChar e7CartanC M) * e7WeylDenom ψ =
        weylAlt e7CompactWeylData (e7Rho + e7DomWeight lam) ψ) ∧
    (Module.finrank ℂ M : ℂ) = weylDim e7PosBase (e7LatWt (e7DomWeight lam)) ∧
    Module.finrank ℂ M = e7WeylDim lam := by
  have : Finite e7WG := finite_weylGroup_charZero (H := e7CartanC)
  let _ : Fintype e7WG := Fintype.ofFinite _
  obtain ⟨hW, -, hdim⟩ := complex_weyl_character_and_dimension_formula e7PosBase hv
  have hevalAlt (s : Fin 7 → ℤ) (ψ : Fin 7 → ℝ) :
      evalE7Torus ψ (WeylDimension.weylAlt (IsKilling.rootSystem e7CartanC) (e7LatWt s)) = weylAlt e7CompactWeylData s ψ := by
    unfold WeylDimension.weylAlt; rw [map_sum]; symm; unfold weylAlt
    refine Fintype.sum_equiv e7WeylGroupEquiv.toEquiv _ _ fun w => ?_
    change ((e7WeylSign w : ℤ) : ℂ) * torusChar 7 (w • s) ψ =
      evalE7Torus ψ (weylSign (IsKilling.rootSystem e7CartanC) (e7WeylGroupEquiv w) • AddMonoidAlgebra.single ((e7WeylGroupEquiv w) • e7LatWt s) 1)
    rw [e7WeylGroupEquiv_sign, e7WeylGroupEquiv_smul, map_zsmul, evalE7Torus_single, zsmul_eq_mul, Int.cast_one, one_mul, evalE7Torus_latWt]
  refine ⟨fun ψ => ?_, hdim, ?_⟩
  · have hev := congrArg (evalE7Torus ψ) hW
    rw [map_mul, weylRho_e7_eq, ← e7LatWt_add, add_comm (e7DomWeight lam) e7Rho, hevalAlt, hevalAlt, mul_comm] at hev
    exact hev
  · have hprod : weylDim e7PosBase (e7LatWt (e7DomWeight lam)) =
        (((e7PosRootsList.map fun α => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ α)) / 2).prod : ℤ) : ℂ) /
        (((e7PosRootsList.map fun α => (e7Rho ⬝ᵥ (e7Gram *ᵥ α)) / 2).prod : ℤ) : ℂ) := by
      have hbij : ∏ α ∈ posRoots e7PosBase,
          ((e7LatWt (e7DomWeight lam) + weylRho e7PosBase) ((IsKilling.rootSystem e7CartanC).coroot α)) /
          ((weylRho e7PosBase) ((IsKilling.rootSystem e7CartanC).coroot α)) =
          ∏ c ∈ e7PosRoots, ((((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ c)) / 2 : ℤ) : ℂ) /
            (((e7Rho ⬝ᵥ (e7Gram *ᵥ c)) / 2 : ℤ) : ℂ) := by
        symm
        refine Finset.prod_bij (fun c hc => e7MkRoot c (e7PosRoots_subset c hc))
          (fun c hc => (e7PosRoots_iff_mem_posRoots c (e7PosRoots_subset c hc)).mpr hc)
          (fun c₁ _ c₂ _ h => e7LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : e7CartanC.root => (r.1 : e7CartanC → ℂ)) h) H))
          (fun α hα => by obtain ⟨c, hc, rfl⟩ := e7Root_eq_mkRoot α; exact ⟨c, (e7PosRoots_iff_mem_posRoots c hc).mp hα, rfl⟩)
          fun c hc => ?_
        have hsum_eq : e7DomWeight lam + e7Rho = fun i => (lam i : ℤ) + 1 := funext fun i => by fin_cases i <;> simp [e7DomWeight, e7Rho]
        have hdiv1 : (2 : ℤ) ∣ (fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ c) :=
          Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e7Roots_dvd2 c (e7PosRoots_subset c hc) j) _
        have hdiv2 : (2 : ℤ) ∣ e7Rho ⬝ᵥ (e7Gram *ᵥ c) :=
          Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e7Roots_dvd2 c (e7PosRoots_subset c hc) j) _
        have hq1 : ((((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ c)) / 2 : ℤ) : ℂ) = (((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ c) : ℤ) : ℂ) / 2 := by
          rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]; exact_mod_cast Int.ediv_mul_cancel hdiv1
        have hq2 : (((e7Rho ⬝ᵥ (e7Gram *ᵥ c)) / 2 : ℤ) : ℂ) = ((e7Rho ⬝ᵥ (e7Gram *ᵥ c) : ℤ) : ℂ) / 2 := by
          rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]; exact_mod_cast Int.ediv_mul_cancel hdiv2
        rw [weylRho_e7_eq, ← e7LatWt_add, hsum_eq]
        change _ = (e7LatWt _ (IsKilling.coroot (e7MkRoot c _).1)) / (e7LatWt e7Rho (IsKilling.coroot (e7MkRoot c _).1))
        rw [e7_pairing_coroot, e7_pairing_coroot, hq1, hq2]
      unfold weylDim
      change ∏ α ∈ posRoots e7PosBase,
        ((e7LatWt (e7DomWeight lam) + weylRho e7PosBase) ((IsKilling.rootSystem e7CartanC).coroot α)) /
        ((weylRho e7PosBase) ((IsKilling.rootSystem e7CartanC).coroot α)) = _
      rw [hbij, Finset.prod_div_distrib, ← Int.cast_prod, ← Int.cast_prod]
      rw [e7PosRoots, List.prod_toFinset _ e7PosRootsList_nodup, List.prod_toFinset _ e7PosRootsList_nodup]
    rw [hprod] at hdim
    set num : ℤ := (e7PosRootsList.map fun α => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ α)) / 2).prod
    set den : ℤ := (e7PosRootsList.map fun α => (e7Rho ⬝ᵥ (e7Gram *ᵥ α)) / 2).prod
    have hden_ne : den ≠ 0 := List.prod_ne_zero (by
      intro h0; obtain ⟨α, hα, hα0⟩ := List.mem_map.mp h0
      have hpos := e7PosRoots_height_pos α (List.mem_toFinset.mpr hα)
      have hsum : (e7Rho ⬝ᵥ (e7Gram *ᵥ α)) / 2 = ∑ j : Fin 7, (e7Gram *ᵥ α) j / 2 := by
        have h2 : (2 : ℤ) * ∑ j : Fin 7, (e7Gram *ᵥ α) j / 2 = e7Rho ⬝ᵥ (e7Gram *ᵥ α) := by
          rw [Finset.mul_sum]; simp only [e7Rho, dotProduct, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
          have hd (j : Fin 7) := Int.mul_ediv_cancel' (e7Roots_dvd2 α (e7PosRoots_subset α (List.mem_toFinset.mpr hα)) j)
          linarith [hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
        rw [← h2, Int.mul_ediv_cancel_left _ (by norm_num)]
      omega)
    have hmulC : ((Module.finrank ℂ M : ℤ) : ℂ) * (den : ℂ) = (num : ℂ) := by
      have hneC : (den : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hden_ne
      simpa using (eq_div_iff hneC).mp hdim
    have hmulZ : (Module.finrank ℂ M : ℤ) * den = num := Int.cast_injective (α := ℂ) (by simpa using hmulC)
    change Module.finrank ℂ M = (num / den).toNat
    rw [← hmulZ, Int.mul_ediv_cancel _ hden_ne, Int.toNat_natCast]

/-- **Flagship `E₇` Master Landmark:** packages unconditional connectedness, path-connectedness,
exponential surjectivity, full-group and dominant-chamber maximal-torus conjugacy, class-function
determination on `T⁷`, complex Lie algebra `E7C` (`finrank = 133`, `[IsKilling ℂ E7C]`, 126 roots),
`e7WittU133` unitary diagonalization, `weylRho e7PosBase = e7LatWt e7Rho`, `E7Weyl ≃* weylGroup`,
and the universal `ComplexWeylCharacterTheorem` bridge. -/
theorem compact_e7_root_system_and_torus_conjugacy_master :
    ConnectedSpace CompactE7 ∧
    PathConnectedSpace CompactE7 ∧
    (∀ g : CompactE7, ∃ X : E7LieAlg, e7Exp X 1 = g) ∧
    (∀ g : CompactE7, ∃ (h : CompactE7) (ψ : Fin 7 → ℝ), h * g * h⁻¹ = e7TorusAngle ψ) ∧
    (∀ g : CompactE7, ∃ (h : CompactE7) (ψ : Fin 7 → ℝ),
      IsDominantE7Cartan ψ ∧ h * g * h⁻¹ = e7TorusAngle ψ) ∧
    Module.finrank ℂ E7C = 133 ∧
    Fintype.card e7CartanC.root = 126 ∧
    weylRho e7PosBase = e7LatWt e7Rho ∧
    (∀ (w : E7Weyl) (c : Fin 7 → ℤ),
      (e7WeylGroupEquiv w) • e7LatWt c = e7LatWt (w • c) ∧
      weylSign (IsKilling.rootSystem e7CartanC) (e7WeylGroupEquiv w) = (e7WeylSign w : ℤ)) ∧
    (∀ ψ : Fin 7 → ℝ,
      e7WittU133ᴴ * (e7AdO133 (e7TorusAngle ψ)).1.map Complex.ofReal * e7WittU133 =
        Matrix.diagonal (fun k => torusChar 7 (e7Wt133Int k) ψ)) ∧
    ((∀ ψ : Fin 7 → ℝ, e7FlipJ ≠ e7TorusAngle ψ) ∧
      (∀ ψ : Fin 7 → ℝ, e7SeventhRefl ≠ e7TorusAngle ψ)) :=
  ⟨compactE7_isConnected, compactE7_isPathConnected, e7Exp_surjective,
   compactE7_maximal_torus_conjugacy, compactE7_maximal_torus_conjugacy_dominant,
   finrank_E7C, card_e7Root, weylRho_e7_eq,
   fun w c => ⟨e7WeylGroupEquiv_smul w c, e7WeylGroupEquiv_sign w⟩,
   e7StdMat133_torus,
   ⟨e7FlipJ_not_in_torus, e7SeventhRefl_not_in_torus⟩⟩

end
end EverythingIsALie.CompactLie.E7Haar
