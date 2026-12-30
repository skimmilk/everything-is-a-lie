/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.AdamsBordism.FullSMQuotientAdamsBase

/-!
# Full Standard Model Quotient Minimal `𝒜(1)`-Resolutions and Stem-5 Adams `Ext`

Proves bijectivity of `fullSMDecompHom q` through degree `9` for all four full Standard Model
global quotients `G_Γ = (SU(3) × SU(2) × U(1)) / Γ`, builds the exact minimal free
`𝒜(1)`-resolutions `fullSMRes q : MinimalA1Resolution (fullSMMod q) 5 9`, and proves the
exact stem-5 `Ext_{𝒜(1)}` dichotomy:
- `Γ ∈ {1, ℤ₃}`: `Ext^{1, 6}_{𝒜(1)}(H̃*(BG_Γ; 𝔽₂), 𝔽₂) ≃ₗ 𝔽₂` and `Ext^{s, s+5} = 0` for
  `s ≠ 1` (`s < 5`), total order `2`;
- `Γ ∈ {ℤ₂, ℤ₆}`: `Ext^{s, s+5}_{𝒜(1)}(H̃*(BG_Γ; 𝔽₂), 𝔽₂) = 0` for all `s < 5`, total order `1`.
-/

namespace SymmetryPhysics.Topology.FullSMQuotientAdams

open scoped BigOperators
open SymmetryPhysics.CompactLie
open SymmetryPhysics.Topology.SteenrodA1Algebra
open SymmetryPhysics.Topology.AdamsExtGaugeGroups

/-! ### 1. Bijectivity of `fullSMDecompHom q` Through Degree `9` -/

private lemma directSumA1_sub {A B : GradedA1Module} {t : ℕ}
    (hA : Subsingleton (A.carrier t)) (hB : Subsingleton (B.carrier t)) :
    Subsingleton ((directSumA1 A B).carrier t) :=
  @instSubsingletonProd _ _ hA hB

private lemma suspC_sub {k t : ℕ} (h0 : t ≠ k) (h2 : t ≠ k + 2) :
    Subsingleton ((suspend k cEtaMod).carrier t) :=
  ⟨fun _ _ => funext fun ⟨_⟩ => funext fun ⟨h⟩ => by omega⟩

private lemma suspT_sub {k t : ℕ} (h0 : t ≠ k) :
    Subsingleton ((suspend k trivialA1Module).carrier t) :=
  ⟨fun _ _ => funext fun ⟨_⟩ => funext fun ⟨_⟩ => by omega⟩

private lemma fullSMDecompHom_bijective_odd_or_zero (q : SMGlobalQuotient) {t : ℕ}
    (ht : t = 0 ∨ t % 2 = 1) : Function.Bijective ((fullSMDecompHom q).toFun t) := by
  have : IsEmpty (FullSMMonomial t) := ⟨fun ⟨⟨a, b, c, d⟩, h1, h2⟩ => by dsimp only at h1 h2; omega⟩
  have hsubCod : Subsingleton ((fullSMMod q).carrier t) := ⟨fun _ _ => funext fun p => isEmptyElim p⟩
  have hC : ∀ k, 0 < k → k % 2 = 0 → Subsingleton ((suspend k cEtaMod).carrier t) := fun k hk1 hk2 =>
    suspC_sub (by omega) (by omega)
  have hT : ∀ k, 0 < k → k % 2 = 0 → Subsingleton ((suspend k trivialA1Module).carrier t) := fun k hk1 hk2 =>
    suspT_sub (by omega)
  have hsubDom : Subsingleton ((smDecompMod (hasZ2Factor q)).carrier t) := by
    cases hasZ2Factor q
    · exact directSumA1_sub
        (directSumA1_sub (hC 2 (by decide) rfl)
          (directSumA1_sub (hC 4 (by decide) rfl) (hT 4 (by decide) rfl)))
        (directSumA1_sub (directSumA1_sub (hC 6 (by decide) rfl)
            (directSumA1_sub (hC 6 (by decide) rfl) (hC 6 (by decide) rfl)))
          (directSumA1_sub (directSumA1_sub (hC 8 (by decide) rfl) (hT 8 (by decide) rfl))
            (directSumA1_sub (hC 8 (by decide) rfl) (hT 8 (by decide) rfl))))
    · exact directSumA1_sub
        (directSumA1_sub (hC 2 (by decide) rfl)
          (directSumA1_sub (hC 4 (by decide) rfl) (hC 4 (by decide) rfl)))
        (directSumA1_sub (directSumA1_sub (hC 6 (by decide) rfl) (hC 6 (by decide) rfl))
          (directSumA1_sub (directSumA1_sub (hC 8 (by decide) rfl) (hC 8 (by decide) rfl))
            (directSumA1_sub (hT 8 (by decide) rfl)
              (directSumA1_sub (hC 8 (by decide) rfl) (hT 8 (by decide) rfl)))))
  exact ⟨fun _ _ _ => hsubDom.elim _ _, fun y => ⟨0, hsubCod.elim _ y⟩⟩

private lemma fullSMMonomial_cases_2 (p : FullSMMonomial 2) : p.1 = ⟨1, 0, 0, 0⟩ := by
  rcases p with ⟨⟨a, b, c, d⟩, h1, h2⟩; dsimp only at h1 h2
  have h : a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma fullSMMonomial_cases_4 (p : FullSMMonomial 4) :
    p.1 = ⟨2, 0, 0, 0⟩ ∨ p.1 = ⟨0, 1, 0, 0⟩ ∨ p.1 = ⟨0, 0, 0, 1⟩ := by
  rcases p with ⟨⟨a, b, c, d⟩, h1, h2⟩; dsimp only at h1 h2
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 1 := by omega
  have hc : c = 0 := by omega
  have hd : d ≤ 1 := by omega
  subst hc; interval_cases a <;> interval_cases b <;> interval_cases d <;> first | omega | simp

private lemma fullSMMonomial_cases_6 (p : FullSMMonomial 6) :
    p.1 = ⟨3, 0, 0, 0⟩ ∨ p.1 = ⟨1, 1, 0, 0⟩ ∨ p.1 = ⟨1, 0, 0, 1⟩ ∨ p.1 = ⟨0, 0, 1, 0⟩ := by
  rcases p with ⟨⟨a, b, c, d⟩, h1, h2⟩; dsimp only at h1 h2
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  have hd : d ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> first | omega | simp

private lemma fullSMMonomial_cases_8 (p : FullSMMonomial 8) :
    p.1 = ⟨4, 0, 0, 0⟩ ∨ p.1 = ⟨2, 1, 0, 0⟩ ∨ p.1 = ⟨2, 0, 0, 1⟩ ∨ p.1 = ⟨1, 0, 1, 0⟩ ∨
    p.1 = ⟨0, 2, 0, 0⟩ ∨ p.1 = ⟨0, 1, 0, 1⟩ ∨ p.1 = ⟨0, 0, 0, 2⟩ := by
  rcases p with ⟨⟨a, b, c, d⟩, h1, h2⟩; dsimp only at h1 h2
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 1 := by omega
  have hd : d ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> first | omega | simp

private lemma bijective_of_left_right_inv {α β : Type*} (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : Function.Bijective f :=
  ⟨fun a b h => by rw [← hl a, ← hl b, h], fun y => ⟨g y, hr y⟩⟩

private lemma zmod2_add_cancel_left (a b : ZMod 2) : a + b + a = b := by fin_cases a <;> fin_cases b <;> rfl
private lemma zmod2_add_cancel_mid (a b : ZMod 2) : a + (b + a) = b := by fin_cases a <;> fin_cases b <;> rfl

private lemma fullSMDecompHom_eval2_F (q : SMGlobalQuotient) (hz2 : hasZ2Factor q = false)
    (x : (smDecompMod false).carrier 2) (p : FullSMMonomial 2) :
    (fullSMDecompHomZ2False q hz2).toFun 2 x p =
      (x.1.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 1 0 0 0 p := by
  dsimp only [fullSMDecompHomZ2False, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 6 by decide,
    show (2 : ℕ) ≠ 8 by decide, show (2 : ℕ) ≠ 10 by decide, add_zero]; rfl

private lemma fullSMDecompHom_eval2_T (q : SMGlobalQuotient)
    (x : (smDecompMod true).carrier 2) (p : FullSMMonomial 2) :
    (fullSMDecompHomZ2True q).toFun 2 x p =
      (x.1.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 1 0 0 0 p := by
  dsimp only [fullSMDecompHomZ2True, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 6 by decide,
    show (2 : ℕ) ≠ 8 by decide, show (2 : ℕ) ≠ 10 by decide, add_zero]; rfl

private lemma fullSMDecompHom_eval4_F (q : SMGlobalQuotient) (hz2 : hasZ2Factor q = false)
    (x : (smDecompMod false).carrier 4) (p : FullSMMonomial 4) :
    (fullSMDecompHomZ2False q hz2).toFun 4 x p =
      (x.1.1 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 2 (smBasis q 1 0 0 0) p +
      ((x.1.2.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 0 1 0 0 p +
       (x.1.2.2 ⟨le_rfl⟩ ⟨rfl⟩) * smBasis q 0 0 0 1 p) := by
  dsimp only [fullSMDecompHomZ2False, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 6 by decide,
    show (4 : ℕ) ≠ 8 by decide, show (4 : ℕ) ≠ 10 by decide, add_zero]; rfl

private lemma fullSMDecompHom_eval4_T (q : SMGlobalQuotient)
    (x : (smDecompMod true).carrier 4) (p : FullSMMonomial 4) :
    (fullSMDecompHomZ2True q).toFun 4 x p =
      (x.1.1 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 2 (smBasis q 1 0 0 0) p +
      ((x.1.2.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 0 1 0 0 p +
       (x.1.2.2 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 0 0 0 1 p) := by
  dsimp only [fullSMDecompHomZ2True, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 6 by decide,
    show (4 : ℕ) ≠ 8 by decide, show (4 : ℕ) ≠ 10 by decide, add_zero]; rfl

private lemma fullSMDecompHom_eval6_F (q : SMGlobalQuotient) (hz2 : hasZ2Factor q = false)
    (x : (smDecompMod false).carrier 6) (p : FullSMMonomial 6) :
    (fullSMDecompHomZ2False q hz2).toFun 6 x p =
      (x.1.2.1 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 4 (smBasis q 0 1 0 0) p +
      ((x.2.1.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 3 0 0 0 p +
       ((x.2.1.2.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 1 1 0 0 p +
        (x.2.1.2.2 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 1 0 0 1 p)) := by
  dsimp only [fullSMDecompHomZ2False, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide,
    show (6 : ℕ) ≠ 8 by decide, show (6 : ℕ) ≠ 10 by decide, add_zero, zero_add]; rfl

private lemma fullSMDecompHom_eval6_T (q : SMGlobalQuotient)
    (x : (smDecompMod true).carrier 6) (p : FullSMMonomial 6) :
    (fullSMDecompHomZ2True q).toFun 6 x p =
      ((x.1.2.1 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 4 (smBasis q 0 1 0 0) p +
       (x.1.2.2 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 4 (smBasis q 0 0 0 1) p) +
      ((x.2.1.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 3 0 0 0 p +
       (x.2.1.2 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 1 1 0 0 p) := by
  dsimp only [fullSMDecompHomZ2True, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide,
    show (6 : ℕ) ≠ 8 by decide, show (6 : ℕ) ≠ 10 by decide, add_zero, zero_add]; rfl

private lemma fullSMDecompHom_eval8_F (q : SMGlobalQuotient) (hz2 : hasZ2Factor q = false)
    (x : (smDecompMod false).carrier 8) (p : FullSMMonomial 8) :
    (fullSMDecompHomZ2False q hz2).toFun 8 x p =
      ((x.2.1.1 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 6 (smBasis q 3 0 0 0) p +
       ((x.2.1.2.1 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 6 (smBasis q 1 1 0 0) p +
        (x.2.1.2.2 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 6 (smBasis q 1 0 0 1) p)) +
      (((x.2.2.1.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 2 1 0 0 p +
        (x.2.2.1.2 ⟨le_rfl⟩ ⟨rfl⟩) * smBasis q 0 2 0 0 p) +
       ((x.2.2.2.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 0 1 0 1 p +
        (x.2.2.2.2 ⟨le_rfl⟩ ⟨rfl⟩) * smBasis q 0 0 0 2 p)) := by
  dsimp only [fullSMDecompHomZ2False, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 4 by decide,
    show (8 : ℕ) ≠ 6 by decide, add_zero, zero_add]; rfl

private lemma fullSMDecompHom_eval8_T (q : SMGlobalQuotient)
    (x : (smDecompMod true).carrier 8) (p : FullSMMonomial 8) :
    (fullSMDecompHomZ2True q).toFun 8 x p =
      ((x.2.1.1 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 6 (smBasis q 3 0 0 0) p +
       (x.2.1.2 ⟨by decide⟩ ⟨Or.inr rfl⟩) * fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) 6 (smBasis q 1 1 0 0) p) +
      (((x.2.2.1.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 2 1 0 0 p +
        (x.2.2.1.2 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 2 0 0 1 p) +
       ((x.2.2.2.1 ⟨le_rfl⟩ ⟨rfl⟩) * smBasis q 0 2 0 0 p +
        ((x.2.2.2.2.1 ⟨le_rfl⟩ ⟨Or.inl rfl⟩) * smBasis q 0 1 0 1 p +
         (x.2.2.2.2.2 ⟨le_rfl⟩ ⟨rfl⟩) * smBasis q 0 0 0 2 p))) := by
  dsimp only [fullSMDecompHomZ2True, sumA1Hom, mkCEtaHom, mkTrivHom]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dite_true, dite_false,
    show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 4 by decide,
    show (8 : ℕ) ≠ 6 by decide, add_zero, zero_add]; rfl

private lemma fullSMDecompHom_bijective_2 (q : SMGlobalQuotient) :
    Function.Bijective ((fullSMDecompHom q).toFun 2) := by
  have hC4 := suspC_sub (k := 4) (t := 2) (by decide) (by decide)
  have hT4 := suspT_sub (k := 4) (t := 2) (by decide)
  have hC6 := suspC_sub (k := 6) (t := 2) (by decide) (by decide)
  have hC8 := suspC_sub (k := 8) (t := 2) (by decide) (by decide)
  have hT8 := suspT_sub (k := 8) (t := 2) (by decide)
  have hS1F := directSumA1_sub hC4 hT4
  have hS1T := directSumA1_sub hC4 hC4
  have hS2F := directSumA1_sub (directSumA1_sub hC6 (directSumA1_sub hC6 hC6))
    (directSumA1_sub (directSumA1_sub hC8 hT8) (directSumA1_sub hC8 hT8))
  have hS2T := directSumA1_sub (directSumA1_sub hC6 hC6)
    (directSumA1_sub (directSumA1_sub hC8 hC8) (directSumA1_sub hT8 (directSumA1_sub hC8 hT8)))
  cases q
  · change Function.Bijective ((fullSMDecompHomZ2False .trivial rfl).toFun 2)
    refine bijective_of_left_right_inv _ (fun f => ((fun _ _ => f ⟨⟨1, 0, 0, 0⟩, by decide⟩, 0), 0)) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (hS1F.elim _ _)) (hS2F.elim _ _)
      rcases h with h | h; swap; · omega
      dsimp only; rw [fullSMDecompHom_eval2_F .trivial rfl]; change _ * (1 : ZMod 2) = _; rw [mul_one]
    · intro f; funext ⟨e, hp1, hp2⟩
      have h : e = ⟨1, 0, 0, 0⟩ := fullSMMonomial_cases_2 ⟨e, hp1, hp2⟩; subst h
      exact (fullSMDecompHom_eval2_F .trivial rfl _ _).trans (by change _ * (1 : ZMod 2) = _; rw [mul_one])
  · change Function.Bijective ((fullSMDecompHomZ2True .z2).toFun 2)
    refine bijective_of_left_right_inv _ (fun f => ((fun _ _ => f ⟨⟨1, 0, 0, 0⟩, by decide⟩, 0), 0)) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (hS1T.elim _ _)) (hS2T.elim _ _)
      rcases h with h | h; swap; · omega
      dsimp only; rw [fullSMDecompHom_eval2_T .z2]; change _ * (1 : ZMod 2) = _; rw [mul_one]
    · intro f; funext ⟨e, hp1, hp2⟩
      have h : e = ⟨1, 0, 0, 0⟩ := fullSMMonomial_cases_2 ⟨e, hp1, hp2⟩; subst h
      exact (fullSMDecompHom_eval2_T .z2 _ _).trans (by change _ * (1 : ZMod 2) = _; rw [mul_one])
  · change Function.Bijective ((fullSMDecompHomZ2False .z3 rfl).toFun 2)
    refine bijective_of_left_right_inv _ (fun f => ((fun _ _ => f ⟨⟨1, 0, 0, 0⟩, by decide⟩, 0), 0)) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (hS1F.elim _ _)) (hS2F.elim _ _)
      rcases h with h | h; swap; · omega
      dsimp only; rw [fullSMDecompHom_eval2_F .z3 rfl]; change _ * (1 : ZMod 2) = _; rw [mul_one]
    · intro f; funext ⟨e, hp1, hp2⟩
      have h : e = ⟨1, 0, 0, 0⟩ := fullSMMonomial_cases_2 ⟨e, hp1, hp2⟩; subst h
      exact (fullSMDecompHom_eval2_F .z3 rfl _ _).trans (by change _ * (1 : ZMod 2) = _; rw [mul_one])
  · change Function.Bijective ((fullSMDecompHomZ2True .z6).toFun 2)
    refine bijective_of_left_right_inv _ (fun f => ((fun _ _ => f ⟨⟨1, 0, 0, 0⟩, by decide⟩, 0), 0)) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (hS1T.elim _ _)) (hS2T.elim _ _)
      rcases h with h | h; swap; · omega
      dsimp only; rw [fullSMDecompHom_eval2_T .z6]; change _ * (1 : ZMod 2) = _; rw [mul_one]
    · intro f; funext ⟨e, hp1, hp2⟩
      have h : e = ⟨1, 0, 0, 0⟩ := fullSMMonomial_cases_2 ⟨e, hp1, hp2⟩; subst h
      exact (fullSMDecompHom_eval2_T .z6 _ _).trans (by change _ * (1 : ZMod 2) = _; rw [mul_one])

private lemma fullSMDecompHom_bijective_4 (q : SMGlobalQuotient) :
    Function.Bijective ((fullSMDecompHom q).toFun 4) := by
  have hC6 := suspC_sub (k := 6) (t := 4) (by decide) (by decide)
  have hC8 := suspC_sub (k := 8) (t := 4) (by decide) (by decide)
  have hT8 := suspT_sub (k := 8) (t := 4) (by decide)
  have hS2F := directSumA1_sub (directSumA1_sub hC6 (directSumA1_sub hC6 hC6))
    (directSumA1_sub (directSumA1_sub hC8 hT8) (directSumA1_sub hC8 hT8))
  have hS2T := directSumA1_sub (directSumA1_sub hC6 hC6)
    (directSumA1_sub (directSumA1_sub hC8 hC8) (directSumA1_sub hT8 (directSumA1_sub hC8 hT8)))
  cases q <;>
  · first
      | (change Function.Bijective ((fullSMDecompHomZ2False _ rfl).toFun 4)
         refine bijective_of_left_right_inv _
           (fun f => ((fun _ _ => f ⟨⟨2, 0, 0, 0⟩, by decide⟩,
                       (fun _ _ => f ⟨⟨0, 1, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨0, 0, 0, 1⟩, by decide⟩)), 0)) ?_ ?_
         · intro x
           refine Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)
             (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_))) (hS2F.elim _ _)
           · (rcases h with h | h) <;> first | omega |
               (dsimp only; rw [fullSMDecompHom_eval4_F _ rfl]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
           · (rcases h with h | h) <;> first | omega |
               (dsimp only; rw [fullSMDecompHom_eval4_F _ rfl]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
           · dsimp only; rw [fullSMDecompHom_eval4_F _ rfl]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]
         · intro f; funext ⟨e, hp1, hp2⟩
           rcases fullSMMonomial_cases_4 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl <;>
           · refine (fullSMDecompHom_eval4_F _ rfl _ _).trans ?_
             simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
      | (change Function.Bijective ((fullSMDecompHomZ2True _).toFun 4)
         refine bijective_of_left_right_inv _
           (fun f => ((fun _ _ => f ⟨⟨2, 0, 0, 0⟩, by decide⟩,
                       (fun _ _ => f ⟨⟨0, 1, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨0, 0, 0, 1⟩, by decide⟩)), 0)) ?_ ?_
         · intro x
           refine Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)
             (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_))) (hS2T.elim _ _)
           · (rcases h with h | h) <;> first | omega |
               (dsimp only; rw [fullSMDecompHom_eval4_T]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
           · (rcases h with h | h) <;> first | omega |
               (dsimp only; rw [fullSMDecompHom_eval4_T]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
           · (rcases h with h | h) <;> first | omega |
               (dsimp only; rw [fullSMDecompHom_eval4_T]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
         · intro f; funext ⟨e, hp1, hp2⟩
           rcases fullSMMonomial_cases_4 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl <;>
           · refine (fullSMDecompHom_eval4_T _ _ _).trans ?_
             simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])

private lemma fullSMDecompHom_bijective_6 (q : SMGlobalQuotient) :
    Function.Bijective ((fullSMDecompHom q).toFun 6) := by
  have hC2 := suspC_sub (k := 2) (t := 6) (by decide) (by decide)
  have hT4 := suspT_sub (k := 4) (t := 6) (by decide)
  have hC8 := suspC_sub (k := 8) (t := 6) (by decide) (by decide)
  have hT8 := suspT_sub (k := 8) (t := 6) (by decide)
  have hS8F := directSumA1_sub (directSumA1_sub hC8 hT8) (directSumA1_sub hC8 hT8)
  have hS8T := directSumA1_sub (directSumA1_sub hC8 hC8) (directSumA1_sub hT8 (directSumA1_sub hC8 hT8))
  cases q
  · change Function.Bijective ((fullSMDecompHomZ2False .trivial rfl).toFun 6)
    refine bijective_of_left_right_inv _
      (fun f => ((0, (fun _ _ => f ⟨⟨0, 0, 1, 0⟩, by decide⟩, 0)),
                 ((fun _ _ => f ⟨⟨3, 0, 0, 0⟩, by decide⟩,
                   (fun _ _ => f ⟨⟨1, 1, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨1, 0, 0, 1⟩, by decide⟩)), 0))) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (hC2.elim _ _) (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (hT4.elim _ _)))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)
          (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_))) (hS8F.elim _ _)) <;>
      · (rcases h with h | h) <;> first | omega |
          (dsimp only; rw [fullSMDecompHom_eval6_F .trivial rfl]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
    · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_6 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl <;>
      · refine (fullSMDecompHom_eval6_F .trivial rfl _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]
  · change Function.Bijective ((fullSMDecompHomZ2True .z2).toFun 6)
    refine bijective_of_left_right_inv _
      (fun f => ((0, (fun _ _ => f ⟨⟨0, 0, 1, 0⟩, by decide⟩, fun _ _ => f ⟨⟨1, 0, 0, 1⟩, by decide⟩)),
                 ((fun _ _ => f ⟨⟨3, 0, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨1, 1, 0, 0⟩, by decide⟩), 0))) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (hC2.elim _ _)
        (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)) (hS8T.elim _ _)) <;>
      · (rcases h with h | h) <;> first | omega |
          (dsimp only; rw [fullSMDecompHom_eval6_T .z2]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
    · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_6 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl <;>
      · refine (fullSMDecompHom_eval6_T .z2 _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]
  · change Function.Bijective ((fullSMDecompHomZ2False .z3 rfl).toFun 6)
    refine bijective_of_left_right_inv _
      (fun f => ((0, (fun _ _ => f ⟨⟨0, 0, 1, 0⟩, by decide⟩, 0)),
                 ((fun _ _ => f ⟨⟨3, 0, 0, 0⟩, by decide⟩,
                   (fun _ _ => f ⟨⟨1, 1, 0, 0⟩, by decide⟩ + f ⟨⟨0, 0, 1, 0⟩, by decide⟩,
                    fun _ _ => f ⟨⟨1, 0, 0, 1⟩, by decide⟩)), 0))) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (hC2.elim _ _) (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (hT4.elim _ _)))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)
          (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_))) (hS8F.elim _ _)) <;>
      · (rcases h with h | h) <;> first | omega |
          (dsimp only; simp only [fullSMDecompHom_eval6_F .z3 rfl]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor];
           try exact zmod2_add_cancel_left _ _)
    · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_6 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl <;>
      · refine (fullSMDecompHom_eval6_F .z3 rfl _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]
        try exact zmod2_add_cancel_mid _ _
  · change Function.Bijective ((fullSMDecompHomZ2True .z6).toFun 6)
    refine bijective_of_left_right_inv _
      (fun f => ((0, (fun _ _ => f ⟨⟨0, 0, 1, 0⟩, by decide⟩, fun _ _ => f ⟨⟨1, 0, 0, 1⟩, by decide⟩)),
                 ((fun _ _ => f ⟨⟨3, 0, 0, 0⟩, by decide⟩,
                   fun _ _ => f ⟨⟨1, 1, 0, 0⟩, by decide⟩ + f ⟨⟨0, 0, 1, 0⟩, by decide⟩), 0))) ?_ ?_
    · intro x
      refine Prod.ext (Prod.ext (hC2.elim _ _)
        (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)) (hS8T.elim _ _)) <;>
      · (rcases h with h | h) <;> first | omega |
          (dsimp only; simp only [fullSMDecompHom_eval6_T .z6]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor];
           try exact zmod2_add_cancel_left _ _)
    · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_6 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl <;>
      · refine (fullSMDecompHom_eval6_T .z6 _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]
        try exact zmod2_add_cancel_mid _ _

private lemma fullSMDecompHom_bijective_8_trivial :
    Function.Bijective ((fullSMDecompHom .trivial).toFun 8) := by
  change Function.Bijective ((fullSMDecompHomZ2False .trivial rfl).toFun 8)
  have hS1F := directSumA1_sub (suspC_sub (k := 2) (t := 8) (by decide) (by decide))
    (directSumA1_sub (suspC_sub (k := 4) (t := 8) (by decide) (by decide)) (suspT_sub (k := 4) (t := 8) (by decide)))
  refine bijective_of_left_right_inv _
    (fun f => (0, ((fun _ _ => f ⟨⟨4, 0, 0, 0⟩, by decide⟩,
                    (fun _ _ => f ⟨⟨1, 0, 1, 0⟩, by decide⟩, fun _ _ => f ⟨⟨2, 0, 0, 1⟩, by decide⟩)),
                   ((fun _ _ => f ⟨⟨2, 1, 0, 0⟩, by decide⟩ + f ⟨⟨1, 0, 1, 0⟩, by decide⟩,
                     fun _ _ => f ⟨⟨0, 2, 0, 0⟩, by decide⟩),
                    (fun _ _ => f ⟨⟨0, 1, 0, 1⟩, by decide⟩, fun _ _ => f ⟨⟨0, 0, 0, 2⟩, by decide⟩))))) ?_ ?_
  · intro x
    refine Prod.ext (hS1F.elim _ _)
      (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)
        (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_))
          (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_)))) <;>
    · (try (rcases h with h | h)) <;>
      first | omega |
        (dsimp only; simp only [fullSMDecompHom_eval8_F .trivial rfl]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor];
         try exact zmod2_add_cancel_left _ _)
  · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_8 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine (fullSMDecompHom_eval8_F .trivial rfl _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]
      try exact zmod2_add_cancel_mid _ _

private lemma fullSMDecompHom_bijective_8_z2 :
    Function.Bijective ((fullSMDecompHom .z2).toFun 8) := by
  change Function.Bijective ((fullSMDecompHomZ2True .z2).toFun 8)
  have hS1T := directSumA1_sub (suspC_sub (k := 2) (t := 8) (by decide) (by decide))
    (directSumA1_sub (suspC_sub (k := 4) (t := 8) (by decide) (by decide)) (suspC_sub (k := 4) (t := 8) (by decide) (by decide)))
  refine bijective_of_left_right_inv _
    (fun f => (0, ((fun _ _ => f ⟨⟨4, 0, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨1, 0, 1, 0⟩, by decide⟩),
                   ((fun _ _ => f ⟨⟨2, 1, 0, 0⟩, by decide⟩ + f ⟨⟨1, 0, 1, 0⟩, by decide⟩,
                     fun _ _ => f ⟨⟨2, 0, 0, 1⟩, by decide⟩),
                    (fun _ _ => f ⟨⟨0, 2, 0, 0⟩, by decide⟩,
                     (fun _ _ => f ⟨⟨0, 1, 0, 1⟩, by decide⟩, fun _ _ => f ⟨⟨0, 0, 0, 2⟩, by decide⟩)))))) ?_ ?_
  · intro x
    refine Prod.ext (hS1T.elim _ _)
      (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_))
          (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_)
            (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_))))) <;>
    · (try (rcases h with h | h)) <;>
      first | omega |
        (dsimp only; simp only [fullSMDecompHom_eval8_T .z2]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor];
         try exact zmod2_add_cancel_left _ _)
  · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_8 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine (fullSMDecompHom_eval8_T .z2 _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]
      try exact zmod2_add_cancel_mid _ _

private lemma fullSMDecompHom_bijective_8_z3 :
    Function.Bijective ((fullSMDecompHom .z3).toFun 8) := by
  change Function.Bijective ((fullSMDecompHomZ2False .z3 rfl).toFun 8)
  have hS1F := directSumA1_sub (suspC_sub (k := 2) (t := 8) (by decide) (by decide))
    (directSumA1_sub (suspC_sub (k := 4) (t := 8) (by decide) (by decide)) (suspT_sub (k := 4) (t := 8) (by decide)))
  refine bijective_of_left_right_inv _
    (fun f => (0, ((fun _ _ => f ⟨⟨4, 0, 0, 0⟩, by decide⟩,
                    (fun _ _ => f ⟨⟨1, 0, 1, 0⟩, by decide⟩, fun _ _ => f ⟨⟨2, 0, 0, 1⟩, by decide⟩)),
                   ((fun _ _ => f ⟨⟨2, 1, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨0, 2, 0, 0⟩, by decide⟩),
                    (fun _ _ => f ⟨⟨0, 1, 0, 1⟩, by decide⟩, fun _ _ => f ⟨⟨0, 0, 0, 2⟩, by decide⟩))))) ?_ ?_
  · intro x
    refine Prod.ext (hS1F.elim _ _)
      (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)
        (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_)))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_))
          (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_)))) <;>
    · (try (rcases h with h | h)) <;>
      first | omega |
        (dsimp only; rw [fullSMDecompHom_eval8_F .z3 rfl]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
  · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_8 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine (fullSMDecompHom_eval8_F .z3 rfl _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]

private lemma fullSMDecompHom_bijective_8_z6 :
    Function.Bijective ((fullSMDecompHom .z6).toFun 8) := by
  change Function.Bijective ((fullSMDecompHomZ2True .z6).toFun 8)
  have hS1T := directSumA1_sub (suspC_sub (k := 2) (t := 8) (by decide) (by decide))
    (directSumA1_sub (suspC_sub (k := 4) (t := 8) (by decide) (by decide)) (suspC_sub (k := 4) (t := 8) (by decide) (by decide)))
  refine bijective_of_left_right_inv _
    (fun f => (0, ((fun _ _ => f ⟨⟨4, 0, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨1, 0, 1, 0⟩, by decide⟩),
                   ((fun _ _ => f ⟨⟨2, 1, 0, 0⟩, by decide⟩, fun _ _ => f ⟨⟨2, 0, 0, 1⟩, by decide⟩),
                    (fun _ _ => f ⟨⟨0, 2, 0, 0⟩, by decide⟩,
                     (fun _ _ => f ⟨⟨0, 1, 0, 1⟩, by decide⟩, fun _ _ => f ⟨⟨0, 0, 0, 2⟩, by decide⟩)))))) ?_ ?_
  · intro x
    refine Prod.ext (hS1T.elim _ _)
      (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_))
        (Prod.ext (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_))
          (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_)
            (Prod.ext (funext fun ⟨_⟩ => funext fun ⟨h⟩ => ?_) (funext fun ⟨_⟩ => funext fun ⟨_⟩ => ?_))))) <;>
    · (try (rcases h with h | h)) <;>
      first | omega |
        (dsimp only; rw [fullSMDecompHom_eval8_T .z6]; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor])
  · intro f; funext ⟨e, hp1, hp2⟩; rcases fullSMMonomial_cases_8 ⟨e, hp1, hp2⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine (fullSMDecompHom_eval8_T .z6 _ _).trans ?_; simp [smBasis, fullSMSq2Fun, fullSMSq2Term1, fullSMSq2Term2, sq2Parity, hasZ3Factor, hasZ2Factor]

private lemma fullSMDecompHom_bijective_8 (q : SMGlobalQuotient) :
    Function.Bijective ((fullSMDecompHom q).toFun 8) := by
  cases q
  · exact fullSMDecompHom_bijective_8_trivial
  · exact fullSMDecompHom_bijective_8_z2
  · exact fullSMDecompHom_bijective_8_z3
  · exact fullSMDecompHom_bijective_8_z6

/-- `fullSMDecompHom q` is bijective in every degree `t ≤ 9` for all four `q : SMGlobalQuotient`. -/
theorem fullSMDecompHom_bijective (q : SMGlobalQuotient) (t : ℕ) (ht : t ≤ 9) :
    Function.Bijective ((fullSMDecompHom q).toFun t) := by
  have hmod : t = 0 ∨ t % 2 = 1 ∨ t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8 := by omega
  rcases hmod with rfl | hodd | rfl | rfl | rfl | rfl
  · exact fullSMDecompHom_bijective_odd_or_zero q (Or.inl rfl)
  · exact fullSMDecompHom_bijective_odd_or_zero q (Or.inr hodd)
  · exact fullSMDecompHom_bijective_2 q
  · exact fullSMDecompHom_bijective_4 q
  · exact fullSMDecompHom_bijective_6 q
  · exact fullSMDecompHom_bijective_8 q

/-- Minimal `𝒜(1)`-resolution of the algebraic model `fullSMMod q` through `S = 5, T = 9`. -/
def fullSMRes (q : SMGlobalQuotient) : MinimalA1Resolution (fullSMMod q) 5 9 :=
  transportRes (fullSMDecompHom q) (fullSMDecompHom_bijective q) (smDecompRes (hasZ2Factor q))

/-! ### 2. Stem-5 Adams `Ext_{𝒜(1)}` Classification (`s < 5`) & Sanity Checks -/

/-- Exact `Ext^{s, s+5}_{𝒜(1)}(fullSMMod q, 𝔽₂)` dimensions for `s < 5` across all four `q`. -/
theorem fullSM_ext_stem5 (q : SMGlobalQuotient) (s : ℕ) (hs : s < 5) :
    Module.finrank (ZMod 2) ((fullSMRes q).ext s (s + 5)) =
      if hasZ2Factor q = false ∧ s = 1 then 1 else 0 := by
  rw [(fullSMRes q).ext_finrank s hs]
  cases q <;> interval_cases s <;> decide

/-- Stem-5 Adams `E₂`-page order `2^(∑_{s<5} dim Ext^{s, s+5})` summed over filtrations `s < 5`
for each algebraic full SM quotient model. -/
noncomputable def fullSMStem5Order (q : SMGlobalQuotient) : ℕ :=
  2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) ((fullSMRes q).ext s (s + 5)))

/-- **Full Standard Model Quotient Algebraic `𝒜(1)`-Adams Stem-5 Dichotomy (`s < 5`):**
- `Γ = 1` (`SU(3) × SU(2) × U(1)`): stem-5 `Ext` (`s < 5`) is `ℤ₂` at `(s, t) = (1, 6)`, order `2`;
- `Γ = ℤ₂` (`SU(3) × U(2)`): stem-5 `Ext` (`s < 5`) vanishes identically, order `1`;
- `Γ = ℤ₃` (`U(3) × SU(2)`): stem-5 `Ext` (`s < 5`) is `ℤ₂` at `(s, t) = (1, 6)`, order `2`;
- `Γ = ℤ₆` (`S(U(3) × U(2))`): stem-5 `Ext` (`s < 5`) vanishes identically, order `1`. -/
theorem fullSM_stem5_dichotomy :
    (fullSMStem5Order .trivial = 2 ∧
      Nonempty ((fullSMRes .trivial).ext 1 6 ≃ₗ[ZMod 2] ZMod 2) ∧
      ∀ s < 5, s ≠ 1 → Subsingleton ((fullSMRes .trivial).ext s (s + 5))) ∧
    (fullSMStem5Order .z2 = 1 ∧
      ∀ s < 5, Subsingleton ((fullSMRes .z2).ext s (s + 5))) ∧
    (fullSMStem5Order .z3 = 2 ∧
      Nonempty ((fullSMRes .z3).ext 1 6 ≃ₗ[ZMod 2] ZMod 2) ∧
      ∀ s < 5, s ≠ 1 → Subsingleton ((fullSMRes .z3).ext s (s + 5))) ∧
    (fullSMStem5Order .z6 = 1 ∧
      ∀ s < 5, Subsingleton ((fullSMRes .z6).ext s (s + 5))) := by
  have hord : ∀ q, fullSMStem5Order q = if hasZ2Factor q then 1 else 2 := fun q => by
    unfold fullSMStem5Order
    rw [Finset.sum_congr rfl fun s hs => fullSM_ext_stem5 q s (Finset.mem_range.mp hs)]
    cases q <;> decide
  have hsub : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V],
      Module.finrank (ZMod 2) V = 0 → Subsingleton V :=
    fun h => (Module.finrank_zero_iff (R := ZMod 2)).mp h
  refine ⟨⟨hord .trivial,
      ⟨LinearEquiv.ofFinrankEq _ _ (by rw [fullSM_ext_stem5 .trivial 1 (by decide)]; simp [hasZ2Factor])⟩,
      fun s hs hne => hsub (by rw [fullSM_ext_stem5 .trivial s hs]; simp [hasZ2Factor, hne])⟩,
    ⟨hord .z2, fun s hs => hsub (by rw [fullSM_ext_stem5 .z2 s hs]; simp [hasZ2Factor])⟩,
    ⟨hord .z3,
      ⟨LinearEquiv.ofFinrankEq _ _ (by rw [fullSM_ext_stem5 .z3 1 (by decide)]; simp [hasZ2Factor])⟩,
      fun s hs hne => hsub (by rw [fullSM_ext_stem5 .z3 s hs]; simp [hasZ2Factor, hne])⟩,
    ⟨hord .z6, fun s hs => hsub (by rw [fullSM_ext_stem5 .z6 s hs]; simp [hasZ2Factor])⟩⟩

/-- Explicit verification of `Sq²` on every Chern generator (`c₁, c₂(3), c₃(3), c₂(2)`) and the
Adem relation `Sq² Sq² = 0` across all four full SM cohomology modules. -/
theorem sanity_fullSM_sq2_and_adem :
    (∀ q, (fullSMMod q).actSq2 2 (smBasis q 1 0 0 0) ⟨⟨2, 0, 0, 0⟩, by decide⟩ = 1) ∧
    (∀ q, (fullSMMod q).actSq2 4 (smBasis q 0 1 0 0) ⟨⟨0, 0, 1, 0⟩, by decide⟩ = 1) ∧
    ((fullSMMod .trivial).actSq2 4 (smBasis .trivial 0 1 0 0) ⟨⟨1, 1, 0, 0⟩, by decide⟩ = 0 ∧
     (fullSMMod .z2).actSq2 4 (smBasis .z2 0 1 0 0) ⟨⟨1, 1, 0, 0⟩, by decide⟩ = 0 ∧
     (fullSMMod .z3).actSq2 4 (smBasis .z3 0 1 0 0) ⟨⟨1, 1, 0, 0⟩, by decide⟩ = 1 ∧
     (fullSMMod .z6).actSq2 4 (smBasis .z6 0 1 0 0) ⟨⟨1, 1, 0, 0⟩, by decide⟩ = 1) ∧
    ((fullSMMod .trivial).actSq2 4 (smBasis .trivial 0 0 0 1) = 0 ∧
     (fullSMMod .z3).actSq2 4 (smBasis .z3 0 0 0 1) = 0 ∧
     (fullSMMod .z2).actSq2 4 (smBasis .z2 0 0 0 1) ⟨⟨1, 0, 0, 1⟩, by decide⟩ = 1 ∧
     (fullSMMod .z6).actSq2 4 (smBasis .z6 0 0 0 1) ⟨⟨1, 0, 0, 1⟩, by decide⟩ = 1) ∧
    (∀ q, (fullSMMod q).actSq2 6 ((fullSMMod q).actSq2 4 (smBasis q 0 1 0 0)) = 0 ∧
          (fullSMMod q).actSq2 6 ((fullSMMod q).actSq2 4 (smBasis q 0 0 0 1)) = 0) :=
  ⟨fun q => by cases q <;> decide,
   fun q => by cases q <;> decide,
   ⟨by decide, by decide, by decide, by decide⟩,
   ⟨smC2Weak_sq2_zero rfl, smC2Weak_sq2_zero rfl, by decide, by decide⟩,
   fun q => ⟨(fullSMMod q).sq2_sq2 4 _, (fullSMMod q).sq2_sq2 4 _⟩⟩

end SymmetryPhysics.Topology.FullSMQuotientAdams
