/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.CompactLie.General.GlobalQuotients
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtGaugeGroups

/-!
# Full Standard Model Quotient Algebraic `𝒜(1)`-Module Models and Decomposition Builders

Constructs algebraic `𝒜(1)`-module models `fullSMMod q` of the reduced mod-2 classifying-space
cohomology `H̃*(BG_Γ; 𝔽₂)` in all degrees for all four full Standard Model global quotients
`G_Γ = (SU(3) × SU(2) × U(1)) / Γ`, together with universal `A1Hom` constructors for `Sq¹ = 0`
modules, the direct-sum `𝒜(1)`-decompositions `smDecompMod` and their minimal resolutions
`smDecompRes` through `S = 5, T = 9`, and the canonical comparison morphisms `fullSMDecompHom q`.
-/

namespace SymmetryPhysics.Topology.FullSMQuotientAdams

open scoped BigOperators
open SymmetryPhysics.CompactLie
open SymmetryPhysics.Topology.SteenrodA1Algebra
open SymmetryPhysics.Topology.AdamsExtGaugeGroups

/-! ### 1. Algebraic `𝒜(1)`-Module Models `fullSMMod q` of `H̃*(BG_Γ; 𝔽₂)` for `Γ ∈ {1, ℤ₂, ℤ₃, ℤ₆}` -/

/-- Exponent quadruple `(a, b, c, d)` for the monomial `c₁^a c₂(3)^b c₃(3)^c c₂(2)^d`. -/
structure SMExp where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

/-- Positive-degree monomials of total cohomological degree `t` in `H̃*(BG_Γ; 𝔽₂)`. -/
abbrev FullSMMonomial (t : ℕ) : Type :=
  { m : SMExp // 0 < m.a + m.b + m.c + m.d ∧ 2 * m.a + 4 * m.b + 6 * m.c + 4 * m.d = t }

/-- Whether `Γ` acts nontrivially on `SU(3)` (`U(3)` factor present: `Γ ∈ {ℤ₃, ℤ₆}`). -/
def hasZ3Factor : SMGlobalQuotient → Bool
  | .trivial | .z2 => false
  | .z3 | .z6 => true

/-- Whether `Γ` acts nontrivially on `SU(2)` (`U(2)` factor present: `Γ ∈ {ℤ₂, ℤ₆}`). -/
def hasZ2Factor : SMGlobalQuotient → Bool
  | .trivial | .z3 => false
  | .z2 | .z6 => true

def sq2Parity (z3 z2 : Bool) (a b c d : ℕ) : ℕ :=
  a + (if z3 then b + c else 0) + (if z2 then d else 0)

def fullSMSq2Term1 (z3 z2 : Bool) (t : ℕ)
    (f : FullSMMonomial t → ZMod 2) (p : FullSMMonomial (t + 2)) : ZMod 2 :=
  if h : 1 ≤ p.1.a ∧ 0 < (p.1.a - 1) + p.1.b + p.1.c + p.1.d ∧
      sq2Parity z3 z2 (p.1.a - 1) p.1.b p.1.c p.1.d % 2 = 1 then
    f ⟨⟨p.1.a - 1, p.1.b, p.1.c, p.1.d⟩, ⟨h.2.1, by dsimp only; have := p.2.2; omega⟩⟩
  else 0

def fullSMSq2Term2 (t : ℕ)
    (f : FullSMMonomial t → ZMod 2) (p : FullSMMonomial (t + 2)) : ZMod 2 :=
  if h : 1 ≤ p.1.c ∧ (p.1.b + 1) % 2 = 1 then
    f ⟨⟨p.1.a, p.1.b + 1, p.1.c - 1, p.1.d⟩,
      ⟨by dsimp only; have := p.2.1; omega, by dsimp only; have := p.2.2; omega⟩⟩
  else 0

def fullSMSq2Fun (z3 z2 : Bool) (t : ℕ)
    (f : FullSMMonomial t → ZMod 2) (p : FullSMMonomial (t + 2)) : ZMod 2 :=
  fullSMSq2Term1 z3 z2 t f p + fullSMSq2Term2 t f p

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private lemma fullSMSq2Fun_sq2_zero (z3 z2 : Bool) (t : ℕ)
    (f : FullSMMonomial t → ZMod 2) (p : FullSMMonomial (t + 2 + 2)) :
    fullSMSq2Fun z3 z2 (t + 2) (fullSMSq2Fun z3 z2 t f) p = 0 := by
  rcases p with ⟨⟨a, b, c, d⟩, hp1, hp2⟩
  have ht11 : fullSMSq2Term1 z3 z2 (t + 2) (fullSMSq2Term1 z3 z2 t f) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ = 0 := by
    simp only [fullSMSq2Term1]
    split_ifs with h1 h2
    · unfold sq2Parity at h1 h2; cases z3 <;> cases z2 <;> simp at h1 h2 <;> omega
    · rfl
    · rfl
  have ht22 : fullSMSq2Term2 (t + 2) (fullSMSq2Term2 t f) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ = 0 := by
    simp only [fullSMSq2Term2]; split_ifs with h1 h2 <;> first | rfl | omega
  have h12 : fullSMSq2Term1 z3 z2 (t + 2) (fullSMSq2Term2 t f) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ =
      fullSMSq2Term2 (t + 2) (fullSMSq2Term1 z3 z2 t f) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ := by
    simp only [fullSMSq2Term1, fullSMSq2Term2]
    by_cases h1 : 1 ≤ a ∧ 0 < a - 1 + b + c + d ∧ sq2Parity z3 z2 (a - 1) b c d % 2 = 1 <;>
    by_cases h2 : 1 ≤ c ∧ (b + 1) % 2 = 1
    · rw [dif_pos h1, dif_pos h2, dif_pos h2, dif_pos]
      unfold sq2Parity at h1 ⊢; cases z3 <;> cases z2 <;> simp at h1 ⊢ <;> omega
    · rw [dif_pos h1, dif_neg h2, dif_neg h2]
    · rw [dif_neg h1, dif_pos h2, dif_neg]
      unfold sq2Parity at h1 ⊢; cases z3 <;> cases z2 <;> simp at h1 ⊢ <;> omega
    · rw [dif_neg h1, dif_neg h2]
  have hlin1 : ∀ g₁ g₂, fullSMSq2Term1 z3 z2 (t + 2) (fun q => g₁ q + g₂ q) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ =
      fullSMSq2Term1 z3 z2 (t + 2) g₁ ⟨⟨a, b, c, d⟩, hp1, hp2⟩ +
      fullSMSq2Term1 z3 z2 (t + 2) g₂ ⟨⟨a, b, c, d⟩, hp1, hp2⟩ := fun _ _ => by
    simp only [fullSMSq2Term1]; split_ifs <;> simp
  have hlin2 : ∀ g₁ g₂, fullSMSq2Term2 (t + 2) (fun q => g₁ q + g₂ q) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ =
      fullSMSq2Term2 (t + 2) g₁ ⟨⟨a, b, c, d⟩, hp1, hp2⟩ +
      fullSMSq2Term2 (t + 2) g₂ ⟨⟨a, b, c, d⟩, hp1, hp2⟩ := fun _ _ => by
    simp only [fullSMSq2Term2]; split_ifs <;> simp
  change fullSMSq2Term1 z3 z2 (t + 2) (fun q => fullSMSq2Term1 z3 z2 t f q + fullSMSq2Term2 t f q) _ +
    fullSMSq2Term2 (t + 2) (fun q => fullSMSq2Term1 z3 z2 t f q + fullSMSq2Term2 t f q) _ = 0
  rw [hlin1, hlin2, ht11, ht22, zero_add, add_zero, h12, zmod2_add_self]

/-- Algebraic `𝒜(1)`-module model of `H̃*(BG_q; 𝔽₂)` in all degrees for each
Standard Model global quotient `q : SMGlobalQuotient`. -/
def fullSMMod (q : SMGlobalQuotient) : GradedA1Module where
  carrier t := FullSMMonomial t → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 _ := 0
  actSq2 t :=
    { toFun := fullSMSq2Fun (hasZ3Factor q) (hasZ2Factor q) t
      map_add' := fun f g => funext fun ⟨⟨a, b, c, d⟩, hp1, hp2⟩ => by
        show fullSMSq2Term1 _ _ t (fun r => f r + g r) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ +
          fullSMSq2Term2 t (fun r => f r + g r) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ =
          (fullSMSq2Term1 _ _ t f ⟨⟨a, b, c, d⟩, hp1, hp2⟩ + fullSMSq2Term2 t f ⟨⟨a, b, c, d⟩, hp1, hp2⟩) +
          (fullSMSq2Term1 _ _ t g ⟨⟨a, b, c, d⟩, hp1, hp2⟩ + fullSMSq2Term2 t g ⟨⟨a, b, c, d⟩, hp1, hp2⟩)
        simp only [fullSMSq2Term1, fullSMSq2Term2]; split_ifs <;> ring
      map_smul' := fun c' f => funext fun ⟨⟨a, b, c, d⟩, hp1, hp2⟩ => by
        show fullSMSq2Term1 _ _ t (fun r => c' * f r) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ +
          fullSMSq2Term2 t (fun r => c' * f r) ⟨⟨a, b, c, d⟩, hp1, hp2⟩ =
          c' * (fullSMSq2Term1 _ _ t f ⟨⟨a, b, c, d⟩, hp1, hp2⟩ + fullSMSq2Term2 t f ⟨⟨a, b, c, d⟩, hp1, hp2⟩)
        simp only [fullSMSq2Term1, fullSMSq2Term2]; split_ifs <;> ring }
  sq1_sq1 _ _ := rfl
  sq2_sq2 t f := funext fun p => fullSMSq2Fun_sq2_zero (hasZ3Factor q) (hasZ2Factor q) t f p

/-- Basis element `c₁^a c₂(3)^b c₃(3)^c c₂(2)^d ∈ H̃^t(BG_q; 𝔽₂)`. -/
def smBasis (q : SMGlobalQuotient) {t : ℕ} (a b c d : ℕ) : (fullSMMod q).carrier t :=
  fun p => if p.1 = ⟨a, b, c, d⟩ then 1 else 0

/-! ### 2. Universal `𝒜(1)`-Homomorphism Builders for `Sq¹ = 0` Modules -/

def mkTrivHom (M : GradedA1Module) (h1 : ∀ u, M.actSq1 u = 0)
    (k : ℕ) (x : M.carrier k) (hx : M.actSq2 k x = 0) :
    A1Hom (suspend k trivialA1Module) M where
  toFun t :=
    { toFun := fun y => if h : t = k then y ⟨by omega⟩ ⟨by omega⟩ • (h ▸ x) else 0
      map_add' := fun _ _ => by split_ifs <;> [exact add_smul _ _ _; exact (add_zero 0).symm]
      map_smul' := fun _ _ => by split_ifs <;> [exact mul_smul _ _ _; exact (smul_zero _).symm] }
  map_sq1 t y := by
    have hs1 : (suspend k trivialA1Module).actSq1 t y = 0 := by
      funext ⟨_⟩; change dite (k ≤ t) _ _ = 0; split_ifs; exact map_zero _; rfl
    rw [hs1, h1 t, LinearMap.zero_apply]
    change (if h : t + 1 = k then (0 : (suspend k trivialA1Module).carrier (t + 1)) ⟨by omega⟩ ⟨by omega⟩ • (h ▸ x) else 0) = 0
    split_ifs <;> [exact zero_smul _ _; rfl]
  map_sq2 t y := by
    have hs2 : (suspend k trivialA1Module).actSq2 t y = 0 := by
      funext ⟨_⟩; change dite (k ≤ t) _ _ = 0; split_ifs; exact map_zero _; rfl
    rw [hs2]
    change (if h : t + 2 = k then (0 : (suspend k trivialA1Module).carrier (t + 2)) ⟨by omega⟩ ⟨by omega⟩ • (h ▸ x) else 0) =
      M.actSq2 t (if h : t = k then y ⟨by omega⟩ ⟨by omega⟩ • (h ▸ x) else 0)
    have hL : (if h : t + 2 = k then (0 : (suspend k trivialA1Module).carrier (t + 2)) ⟨by omega⟩ ⟨by omega⟩ • (h ▸ x) else 0) = 0 := by
      split_ifs <;> [exact zero_smul _ _; rfl]
    rw [hL]; split_ifs with h
    · subst h; rw [map_smul, hx, smul_zero]
    · rw [map_zero]

private lemma suspend_cEta_sq2_eval (k t : ℕ) (y : (suspend k cEtaMod).carrier t)
    (h1 : k ≤ t + 2) (h2 : t + 2 - k = 0 ∨ t + 2 - k = 2) :
    ((suspend k cEtaMod).actSq2 t y) ⟨h1⟩ ⟨h2⟩ =
      if ht : t = k then y ⟨by omega⟩ ⟨Or.inl (by omega)⟩ else 0 := by
  have hcast : ∀ (m : ℕ) (e : t - k + 2 = m) (g : cEtaMod.carrier (t - k + 2)) (hm : m = 0 ∨ m = 2),
      (cEtaMod.castDeg e g) ⟨hm⟩ = g ⟨by omega⟩ := by rintro _ rfl _ _; rfl
  show (if hk : k ≤ t then cEtaMod.castDeg (by omega) (cEtaMod.actSq2 (t - k) (y ⟨hk⟩)) else 0) ⟨h2⟩ = _
  by_cases ht : t = k
  · subst ht; rw [dif_pos le_rfl, dif_pos rfl, hcast]
    show (if h0 : t - t = 0 then _ else 0) = _; rw [dif_pos (Nat.sub_self t)]
  · rw [dif_neg ht]
    by_cases hk : k ≤ t
    · rw [dif_pos hk, hcast]; show (if h0 : t - k = 0 then _ else 0) = 0; rw [dif_neg (by omega)]
    · rw [dif_neg hk]; rfl

def mkCEtaHom (M : GradedA1Module) (h1 : ∀ u, M.actSq1 u = 0)
    (k : ℕ) (x : M.carrier k) : A1Hom (suspend k cEtaMod) M where
  toFun t :=
    { toFun := fun y =>
        if h0 : t = k then y ⟨by omega⟩ ⟨Or.inl (by omega)⟩ • (h0 ▸ x)
        else if h2 : t = k + 2 then y ⟨by omega⟩ ⟨Or.inr (by omega)⟩ • (h2 ▸ M.actSq2 k x)
        else 0
      map_add' := fun _ _ => by split_ifs <;> [exact add_smul _ _ _; exact add_smul _ _ _; exact (add_zero 0).symm]
      map_smul' := fun _ _ => by split_ifs <;> [exact mul_smul _ _ _; exact mul_smul _ _ _; exact (smul_zero _).symm] }
  map_sq1 t y := by
    have hs1 : (suspend k cEtaMod).actSq1 t y = 0 := by
      funext ⟨_⟩; change dite (k ≤ t) _ _ = 0; split_ifs; exact map_zero _; rfl
    rw [hs1, h1 t, LinearMap.zero_apply]
    change (if h0 : t + 1 = k then (0 : (suspend k cEtaMod).carrier (t + 1)) ⟨by omega⟩ ⟨Or.inl (by omega)⟩ • (h0 ▸ x)
      else if h2 : t + 1 = k + 2 then (0 : (suspend k cEtaMod).carrier (t + 1)) ⟨by omega⟩ ⟨Or.inr (by omega)⟩ • (h2 ▸ M.actSq2 k x)
      else 0) = 0
    split_ifs <;> first | exact zero_smul _ _ | rfl
  map_sq2 t y := by
    change (if h0 : t + 2 = k then _ else if h2 : t + 2 = k + 2 then _ else 0) =
      M.actSq2 t (if h0 : t = k then _ else if h2 : t = k + 2 then _ else 0)
    by_cases htk : t = k
    · subst htk
      rw [dif_neg (by omega), dif_pos rfl, dif_pos rfl, suspend_cEta_sq2_eval, dif_pos rfl, map_smul]
    · by_cases htk2 : t = k + 2
      · subst htk2
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl, map_smul]
        have hsq := M.sq2_sq2 k x; rw [hsq, h1 k, LinearMap.zero_apply, map_zero, map_zero, smul_zero]
      · rw [dif_neg htk, dif_neg htk2, map_zero]
        by_cases h0 : t + 2 = k
        · rw [dif_pos h0, suspend_cEta_sq2_eval, dif_neg (by omega), zero_smul]
        · rw [dif_neg h0, dif_neg (by omega)]

def sumA1Hom {A B M : GradedA1Module} (f : A1Hom A M) (g : A1Hom B M) :
    A1Hom (directSumA1 A B) M where
  toFun t :=
    { toFun := fun xy => f.toFun t xy.1 + g.toFun t xy.2
      map_add' := fun x y => by
        change f.toFun t (x.1 + y.1) + g.toFun t (x.2 + y.2) = (f.toFun t x.1 + g.toFun t x.2) + (f.toFun t y.1 + g.toFun t y.2)
        rw [map_add, map_add]; abel
      map_smul' := fun c x => by
        change f.toFun t (c • x.1) + g.toFun t (c • x.2) = c • (f.toFun t x.1 + g.toFun t x.2)
        rw [map_smul, map_smul, smul_add] }
  map_sq1 t xy := by
    change f.toFun (t + 1) (A.actSq1 t xy.1) + g.toFun (t + 1) (B.actSq1 t xy.2) =
      M.actSq1 t (f.toFun t xy.1 + g.toFun t xy.2)
    rw [f.map_sq1, g.map_sq1, map_add]
  map_sq2 t xy := by
    change f.toFun (t + 2) (A.actSq2 t xy.1) + g.toFun (t + 2) (B.actSq2 t xy.2) =
      M.actSq2 t (f.toFun t xy.1 + g.toFun t xy.2)
    rw [f.map_sq2, g.map_sq2, map_add]

/-! ### 3. Direct-Sum `𝒜(1)`-Decompositions and Minimal Resolutions Through `S = 5, T = 9` -/

/-- `𝒜(1)`-module decomposition of `H̃*(BG_Γ; 𝔽₂)` through degree `9`:
- `hasZ2 = false` (`Γ ∈ {1, ℤ₃}`): `Σ² C_η ⊕ Σ⁴ C_η ⊕ Σ⁴ 𝔽₂ ⊕ (Σ⁶ C_η)³ ⊕ (Σ⁸ C_η)² ⊕ (Σ⁸ 𝔽₂)²`;
- `hasZ2 = true`  (`Γ ∈ {ℤ₂, ℤ₆}`): `Σ² C_η ⊕ (Σ⁴ C_η)² ⊕ (Σ⁶ C_η)² ⊕ (Σ⁸ C_η)³ ⊕ (Σ⁸ 𝔽₂)²`. -/
def smDecompMod : Bool → GradedA1Module
  | false =>
    directSumA1
      (directSumA1 (suspend 2 cEtaMod) (directSumA1 (suspend 4 cEtaMod) (suspend 4 trivialA1Module)))
      (directSumA1 (directSumA1 (suspend 6 cEtaMod) (directSumA1 (suspend 6 cEtaMod) (suspend 6 cEtaMod)))
        (directSumA1 (directSumA1 (suspend 8 cEtaMod) (suspend 8 trivialA1Module))
          (directSumA1 (suspend 8 cEtaMod) (suspend 8 trivialA1Module))))
  | true =>
    directSumA1
      (directSumA1 (suspend 2 cEtaMod) (directSumA1 (suspend 4 cEtaMod) (suspend 4 cEtaMod)))
      (directSumA1 (directSumA1 (suspend 6 cEtaMod) (suspend 6 cEtaMod))
        (directSumA1 (directSumA1 (suspend 8 cEtaMod) (suspend 8 cEtaMod))
          (directSumA1 (suspend 8 trivialA1Module) (directSumA1 (suspend 8 cEtaMod) (suspend 8 trivialA1Module)))))

private def cEtaRes9 (k : ℕ) (hk : 1 ≤ k) : MinimalA1Resolution (suspend k cEtaMod) 5 9 :=
  weakenResT (by omega) (suspendRes k cEtaRes)

private def trivRes9 (k : ℕ) (hk : 3 ≤ k) : MinimalA1Resolution (suspend k trivialA1Module) 5 9 :=
  weakenResT (by omega) (suspendRes k (trivRes 5))

/-- Exact minimal `𝒜(1)`-resolution of `smDecompMod hasZ2` through `S = 5, T = 9`. -/
def smDecompRes : (hasZ2 : Bool) → MinimalA1Resolution (smDecompMod hasZ2) 5 9
  | false =>
    directSumRes
      (directSumRes (cEtaRes9 2 (by decide)) (directSumRes (cEtaRes9 4 (by decide)) (trivRes9 4 (by decide))))
      (directSumRes (directSumRes (cEtaRes9 6 (by decide)) (directSumRes (cEtaRes9 6 (by decide)) (cEtaRes9 6 (by decide))))
        (directSumRes (directSumRes (cEtaRes9 8 (by decide)) (trivRes9 8 (by decide)))
          (directSumRes (cEtaRes9 8 (by decide)) (trivRes9 8 (by decide)))))
  | true =>
    directSumRes
      (directSumRes (cEtaRes9 2 (by decide)) (directSumRes (cEtaRes9 4 (by decide)) (cEtaRes9 4 (by decide))))
      (directSumRes (directSumRes (cEtaRes9 6 (by decide)) (cEtaRes9 6 (by decide)))
        (directSumRes (directSumRes (cEtaRes9 8 (by decide)) (cEtaRes9 8 (by decide)))
          (directSumRes (trivRes9 8 (by decide)) (directSumRes (cEtaRes9 8 (by decide)) (trivRes9 8 (by decide))))))

lemma smBasis_sq2_zero_even {q : SMGlobalQuotient} {t : ℕ} (a b c d : ℕ)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0) :
    (fullSMMod q).actSq2 t (smBasis q a b c d) = 0 := by
  funext ⟨⟨a', b', c', d'⟩, hp1, hp2⟩
  change fullSMSq2Term1 (hasZ3Factor q) (hasZ2Factor q) t (smBasis q a b c d) ⟨⟨a', b', c', d'⟩, hp1, hp2⟩ +
    fullSMSq2Term2 t (smBasis q a b c d) ⟨⟨a', b', c', d'⟩, hp1, hp2⟩ = 0
  have h1 : fullSMSq2Term1 (hasZ3Factor q) (hasZ2Factor q) t (smBasis q a b c d) ⟨⟨a', b', c', d'⟩, hp1, hp2⟩ = 0 := by
    simp only [fullSMSq2Term1, smBasis]
    by_cases hcond : 1 ≤ a' ∧ 0 < a' - 1 + b' + c' + d' ∧
        sq2Parity (hasZ3Factor q) (hasZ2Factor q) (a' - 1) b' c' d' % 2 = 1
    · rw [dif_pos hcond]
      by_cases heq : SMExp.mk (a' - 1) b' c' d' = SMExp.mk a b c d
      · rcases SMExp.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
        unfold sq2Parity at hcond
        cases q <;> simp [hasZ3Factor, hasZ2Factor] at hcond <;> omega
      · exact if_neg heq
    · exact dif_neg hcond
  have h2 : fullSMSq2Term2 t (smBasis q a b c d) ⟨⟨a', b', c', d'⟩, hp1, hp2⟩ = 0 := by
    simp only [fullSMSq2Term2, smBasis]
    by_cases hcond : 1 ≤ c' ∧ (b' + 1) % 2 = 1
    · rw [dif_pos hcond]
      by_cases heq : SMExp.mk a' (b' + 1) (c' - 1) d' = SMExp.mk a b c d
      · rcases SMExp.mk.inj heq with ⟨rfl, hbb, rfl, rfl⟩; omega
      · exact if_neg heq
    · exact dif_neg hcond
  rw [h1, h2, add_zero]

lemma smC2Weak_sq2_zero {q : SMGlobalQuotient} (hz2 : hasZ2Factor q = false) :
    (fullSMMod q).actSq2 4 (smBasis q 0 0 0 1) = 0 := by
  funext ⟨⟨a', b', c', d'⟩, hp1, hp2⟩
  change fullSMSq2Term1 (hasZ3Factor q) (hasZ2Factor q) 4 (smBasis q 0 0 0 1) ⟨⟨a', b', c', d'⟩, hp1, hp2⟩ +
    fullSMSq2Term2 4 (smBasis q 0 0 0 1) ⟨⟨a', b', c', d'⟩, hp1, hp2⟩ = 0
  simp only [fullSMSq2Term1, fullSMSq2Term2, smBasis, sq2Parity, hz2]
  split_ifs <;> first | rfl | (simp_all; omega)

def fullSMDecompHomZ2False (q : SMGlobalQuotient) (hz2 : hasZ2Factor q = false) :
    A1Hom (smDecompMod false) (fullSMMod q) :=
  let eC := mkCEtaHom (fullSMMod q) (fun _ => rfl)
  let eT := mkTrivHom (fullSMMod q) (fun _ => rfl)
  sumA1Hom
    (sumA1Hom (eC 2 (smBasis q 1 0 0 0))
      (sumA1Hom (eC 4 (smBasis q 0 1 0 0)) (eT 4 (smBasis q 0 0 0 1) (smC2Weak_sq2_zero hz2))))
    (sumA1Hom
      (sumA1Hom (eC 6 (smBasis q 3 0 0 0))
        (sumA1Hom (eC 6 (smBasis q 1 1 0 0)) (eC 6 (smBasis q 1 0 0 1))))
      (sumA1Hom
        (sumA1Hom (eC 8 (smBasis q 2 1 0 0))
          (eT 8 (smBasis q 0 2 0 0) (smBasis_sq2_zero_even 0 2 0 0 rfl rfl rfl rfl)))
        (sumA1Hom (eC 8 (smBasis q 0 1 0 1))
          (eT 8 (smBasis q 0 0 0 2) (smBasis_sq2_zero_even 0 0 0 2 rfl rfl rfl rfl)))))

def fullSMDecompHomZ2True (q : SMGlobalQuotient) :
    A1Hom (smDecompMod true) (fullSMMod q) :=
  let eC := mkCEtaHom (fullSMMod q) (fun _ => rfl)
  let eT := mkTrivHom (fullSMMod q) (fun _ => rfl)
  sumA1Hom
    (sumA1Hom (eC 2 (smBasis q 1 0 0 0))
      (sumA1Hom (eC 4 (smBasis q 0 1 0 0)) (eC 4 (smBasis q 0 0 0 1))))
    (sumA1Hom
      (sumA1Hom (eC 6 (smBasis q 3 0 0 0)) (eC 6 (smBasis q 1 1 0 0)))
      (sumA1Hom
        (sumA1Hom (eC 8 (smBasis q 2 1 0 0)) (eC 8 (smBasis q 2 0 0 1)))
        (sumA1Hom
          (eT 8 (smBasis q 0 2 0 0) (smBasis_sq2_zero_even 0 2 0 0 rfl rfl rfl rfl))
          (sumA1Hom (eC 8 (smBasis q 0 1 0 1))
            (eT 8 (smBasis q 0 0 0 2) (smBasis_sq2_zero_even 0 0 0 2 rfl rfl rfl rfl))))))

/-- Canonical `𝒜(1)`-module homomorphism `smDecompMod (hasZ2Factor q) → fullSMMod q`. -/
def fullSMDecompHom : (q : SMGlobalQuotient) → A1Hom (smDecompMod (hasZ2Factor q)) (fullSMMod q)
  | .trivial => fullSMDecompHomZ2False .trivial rfl
  | .z2 => fullSMDecompHomZ2True .z2
  | .z3 => fullSMDecompHomZ2False .z3 rfl
  | .z6 => fullSMDecompHomZ2True .z6

end SymmetryPhysics.Topology.FullSMQuotientAdams
