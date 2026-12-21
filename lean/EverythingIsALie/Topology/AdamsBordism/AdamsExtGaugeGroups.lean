/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.AdamsExtGaugeGroupsBase

/-!
# Minimal `𝒜(1)`-Resolutions and Adams `E₂`-Pages for Gauge Classifying Spaces

Constructs the reduced mod-2 classifying-space cohomology `𝒜(1)`-modules and exact minimal
free `𝒜(1)`-resolutions through homological degree `S = 5` and internal degree `T = 10` for:

1. `H̃*(BU(1); 𝔽₂) = 𝔽₂[c₁]_{≥ 1}` (`bu1Mod`, `bu1Res`),
2. `H̃*(BSU(2); 𝔽₂) = 𝔽₂[c₂]_{≥ 1}` (`bsu2Mod`, `bsu2Res`, identical through degree `10` to
   `H̃*(BSp(n); 𝔽₂)`),
3. `H̃*(BSU(3); 𝔽₂) = 𝔽₂[c₂, c₃]_{> 0}` (`bsu3Mod`, `bsu3Res`),
4. `H̃*(BU(2); 𝔽₂) = 𝔽₂[c₁, c₂]_{> 0}` (`bu2Mod`, `bu2Res`, modeling `(SU(2) × U(1))/ℤ₂`).

Computes exact `Ext^{s, s+d}_{𝒜(1)}(M, 𝔽₂)` tables for stems `d = 0..6`, proves injectivity of
`h₀` on the stem-`4` `c₂` tower of `BSU(2)`, proves algebraic `E₂ = E_∞` collapse in stem `5`
(Witten's `ℤ₂` global anomaly for `BSU(2)` via `h₀`-linearity, and vanishing `Ω̃₅^{Spin} = 0`
for `BU(1)`, `BSU(3)`, and `BU(2)` — Davighi–Gripaios–Lohitsiri cancellation), and packages
all results in `adams_ext_gauge_groups_master`.
-/

namespace EverythingIsALie.Topology.AdamsExtGaugeGroups

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra

/-! ### Part 1: The Four Gauge Classifying-Space `𝒜(1)`-Modules -/

/-- `H̃*(BU(1); 𝔽₂) = 𝔽₂[c₁]_{≥ 1}` (`deg c₁ = 2`, `Sq¹ = 0`, `Sq²(c₁^k) = (k mod 2) c₁^{k+1}`). -/
def bu1Mod : GradedA1Module where
  carrier t := PLift (2 ≤ t ∧ t % 2 = 0) → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 _ := 0
  actSq2 t :=
    { toFun := fun f _ => if h : 2 ≤ t ∧ t % 4 = 2 then f ⟨⟨h.1, by omega⟩⟩ else 0
      map_add' := fun _ _ => funext fun _ => by split_ifs <;> rfl
      map_smul' := fun _ _ => funext fun _ => by split_ifs <;> rfl }
  sq1_sq1 _ _ := rfl
  sq2_sq2 t _ := funext fun _ => by
    change (if h2 : 2 ≤ t + 2 ∧ (t + 2) % 4 = 2 then
      (if h1 : 2 ≤ t ∧ t % 4 = 2 then _ else 0) else 0) = 0
    split_ifs <;> [omega; rfl; rfl]

/-- `H̃*(BSU(2); 𝔽₂) = 𝔽₂[c₂]_{≥ 1}` (`deg c₂ = 4`, `Sq¹ = 0`, `Sq² = 0`), identical through
degree `10` to `H̃*(BSp(n); 𝔽₂)`. -/
def bsu2Mod : GradedA1Module where
  carrier t := PLift (4 ≤ t ∧ t % 4 = 0) → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 _ := 0
  actSq2 _ := 0
  sq1_sq1 _ _ := rfl
  sq2_sq2 _ _ := rfl

private def bsu3Sq2Fun (t : ℕ)
    (f : { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 4 * p.1 + 6 * p.2 = t } → ZMod 2)
    (p : { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 4 * p.1 + 6 * p.2 = t + 2 }) : ZMod 2 :=
  if h : 1 ≤ p.1.2 ∧ p.1.1 % 2 = 0 then f ⟨(p.1.1 + 1, p.1.2 - 1), by have := p.2; omega⟩ else 0

/-- `H̃*(BSU(3); 𝔽₂) = 𝔽₂[c₂, c₃]_{> 0}` (`deg c₂ = 4`, `deg c₃ = 6`, `Sq¹ = 0`,
`Sq²(c₂^a c₃^b) = (a mod 2) c₂^{a-1} c₃^{b+1}`). -/
def bsu3Mod : GradedA1Module where
  carrier t := { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 4 * p.1 + 6 * p.2 = t } → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 _ := 0
  actSq2 t :=
    { toFun := bsu3Sq2Fun t
      map_add' := fun _ _ => funext fun p => by show bsu3Sq2Fun t _ p = bsu3Sq2Fun t _ p + bsu3Sq2Fun t _ p; simp only [bsu3Sq2Fun]; split_ifs <;> rfl
      map_smul' := fun c _ => funext fun p => by show bsu3Sq2Fun t _ p = c * bsu3Sq2Fun t _ p; simp only [bsu3Sq2Fun]; split_ifs <;> rfl }
  sq1_sq1 _ _ := rfl
  sq2_sq2 t _ := funext fun p => by show bsu3Sq2Fun (t + 2) (bsu3Sq2Fun t _) p = 0; simp only [bsu3Sq2Fun]; split_ifs <;> [omega; rfl; rfl]

private def bu2Sq2Fun (t : ℕ)
    (f : { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 2 * p.1 + 4 * p.2 = t } → ZMod 2)
    (p : { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 2 * p.1 + 4 * p.2 = t + 2 }) : ZMod 2 :=
  if h : 1 ≤ p.1.1 ∧ 0 < (p.1.1 - 1) + p.1.2 ∧ (p.1.1 + p.1.2) % 2 = 0 then
    f ⟨(p.1.1 - 1, p.1.2), by have := p.2; omega⟩
  else 0

/-- `H̃*(BU(2); 𝔽₂) = 𝔽₂[c₁, c₂]_{> 0}` (`deg c₁ = 2`, `deg c₂ = 4`, `Sq¹ = 0`,
`Sq²(c₁^a c₂^b) = ((a + b) mod 2) c₁^{a+1} c₂^b`). -/
def bu2Mod : GradedA1Module where
  carrier t := { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 2 * p.1 + 4 * p.2 = t } → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 _ := 0
  actSq2 t :=
    { toFun := bu2Sq2Fun t
      map_add' := fun _ _ => funext fun p => by show bu2Sq2Fun t _ p = bu2Sq2Fun t _ p + bu2Sq2Fun t _ p; simp only [bu2Sq2Fun]; split_ifs <;> rfl
      map_smul' := fun c _ => funext fun p => by show bu2Sq2Fun t _ p = c * bu2Sq2Fun t _ p; simp only [bu2Sq2Fun]; split_ifs <;> rfl }
  sq1_sq1 _ _ := rfl
  sq2_sq2 t _ := funext fun p => by show bu2Sq2Fun (t + 2) (bu2Sq2Fun t _) p = 0; simp only [bu2Sq2Fun]; split_ifs <;> [omega; rfl; rfl]

/-! ### Part 2: Exact Minimal `𝒜(1)`-Resolutions Through `S = 5, T = 10` -/

private lemma suspend_actSq1_zero (k : ℕ) (M : GradedA1Module) (h0 : ∀ u, M.actSq1 u = 0) (t : ℕ) :
    (suspend k M).actSq1 t = 0 := by
  refine LinearMap.ext fun y => funext fun ⟨h'⟩ => ?_
  change (if h : k ≤ t then M.castDeg _ (M.actSq1 (t - k) (y ⟨h⟩)) else 0) = 0
  split_ifs <;> simp [h0]

private lemma suspend_actSq2_zero (k : ℕ) (M : GradedA1Module) (h0 : ∀ u, M.actSq2 u = 0) (t : ℕ) :
    (suspend k M).actSq2 t = 0 := by
  refine LinearMap.ext fun y => funext fun ⟨h'⟩ => ?_
  change (if h : k ≤ t then M.castDeg _ (M.actSq2 (t - k) (y ⟨h⟩)) else 0) = 0
  split_ifs <;> simp [h0]

private lemma suspend_cEta_actSq2 (k u : ℕ) (h' : k ≤ u + 2)
    (y : (suspend k cEtaMod).carrier u) (h02 : u + 2 - k = 0 ∨ u + 2 - k = 2) :
    ((suspend k cEtaMod).actSq2 u y) ⟨h'⟩ ⟨h02⟩ =
      if hu : u = k then y ⟨by omega⟩ ⟨Or.inl (by omega)⟩ else 0 := by
  have hcast : ∀ (m : ℕ) (e : u - k + 2 = m) (g : cEtaMod.carrier (u - k + 2)) (hm : m = 0 ∨ m = 2),
      (cEtaMod.castDeg e g) ⟨hm⟩ = g ⟨by omega⟩ := by rintro _ rfl _ _; rfl
  show (if hk : k ≤ u then cEtaMod.castDeg (by omega) (cEtaMod.actSq2 (u - k) (y ⟨hk⟩)) else 0) ⟨h02⟩ = _
  by_cases hu : u = k
  · subst hu; rw [dif_pos (le_refl _), dif_pos rfl, hcast]
    show (if h0 : u - u = 0 then _ else 0) = _; rw [dif_pos (Nat.sub_self u)]
  · rw [dif_neg hu]
    by_cases hk : k ≤ u
    · rw [dif_pos hk, hcast]; show (if h0 : u - k = 0 then _ else 0) = 0; rw [dif_neg (by omega)]
    · rw [dif_neg hk]; rfl

private lemma suspend_bu1_actSq2 (k u : ℕ) (hk : k ≤ u) (h' : k ≤ u + 2)
    (y : (suspend k bu1Mod).carrier u) (h2 : 2 ≤ u + 2 - k ∧ (u + 2 - k) % 2 = 0) :
    ((suspend k bu1Mod).actSq2 u y) ⟨h'⟩ ⟨h2⟩ =
      if hu : 2 ≤ u - k ∧ (u - k) % 4 = 2 then y ⟨hk⟩ ⟨⟨hu.1, by omega⟩⟩ else 0 := by
  have hcast : ∀ (m : ℕ) (e : u - k + 2 = m) (g : bu1Mod.carrier (u - k + 2))
      (hm : 2 ≤ m ∧ m % 2 = 0), (bu1Mod.castDeg e g) ⟨hm⟩ = g ⟨by omega⟩ := by
    rintro _ rfl _ _; rfl
  show (if hk' : k ≤ u then bu1Mod.castDeg (by omega) (bu1Mod.actSq2 (u - k) (y ⟨hk'⟩)) else 0) ⟨h2⟩ = _
  rw [dif_pos hk, hcast]; rfl

/-- Inclusion `Σ² C_η ⊕ Σ⁶ C_η ⊕ Σ¹⁰ C_η → bu1Mod`, bijective through degree `10`. -/
private def bu1DecompHom :
    A1Hom (directSumA1 (suspend 2 cEtaMod) (directSumA1 (suspend 6 cEtaMod) (suspend 10 cEtaMod)))
      bu1Mod where
  toFun t :=
    { toFun := fun x _ =>
        if h : t = 2 ∨ t = 4 then x.1 ⟨by omega⟩ ⟨by omega⟩
        else if h : t = 6 ∨ t = 8 then x.2.1 ⟨by omega⟩ ⟨by omega⟩
        else if h : t = 10 ∨ t = 12 then x.2.2 ⟨by omega⟩ ⟨by omega⟩ else 0
      map_add' := fun _ _ => funext fun _ => by split_ifs <;> rfl
      map_smul' := fun _ _ => funext fun _ => by split_ifs <;> rfl }
  map_sq1 t x := funext fun _ => by
    show (if h : t + 1 = 2 ∨ t + 1 = 4 then ((suspend 2 cEtaMod).actSq1 t x.1) ⟨by omega⟩ ⟨by omega⟩
          else if h : t + 1 = 6 ∨ t + 1 = 8 then ((suspend 6 cEtaMod).actSq1 t x.2.1) ⟨by omega⟩ ⟨by omega⟩
          else if h : t + 1 = 10 ∨ t + 1 = 12 then ((suspend 10 cEtaMod).actSq1 t x.2.2) ⟨by omega⟩ ⟨by omega⟩
          else 0) = 0
    simp only [suspend_actSq1_zero _ cEtaMod (fun _ => rfl)]; split_ifs <;> rfl
  map_sq2 t x := funext fun _ => by
    rcases x with ⟨x1, x21, x22⟩
    show (if h : t + 2 = 2 ∨ t + 2 = 4 then ((suspend 2 cEtaMod).actSq2 t x1) ⟨by omega⟩ ⟨by omega⟩
          else if h : t + 2 = 6 ∨ t + 2 = 8 then ((suspend 6 cEtaMod).actSq2 t x21) ⟨by omega⟩ ⟨by omega⟩
          else if h : t + 2 = 10 ∨ t + 2 = 12 then ((suspend 10 cEtaMod).actSq2 t x22) ⟨by omega⟩ ⟨by omega⟩
          else 0) =
         if h : 2 ≤ t ∧ t % 4 = 2 then
          (if h1 : t = 2 ∨ t = 4 then x1 ⟨by omega⟩ ⟨by omega⟩
           else if h2 : t = 6 ∨ t = 8 then x21 ⟨by omega⟩ ⟨by omega⟩
           else if h3 : t = 10 ∨ t = 12 then x22 ⟨by omega⟩ ⟨by omega⟩ else 0) else 0
    split_ifs <;>
      first | omega | rfl | (rw [suspend_cEta_actSq2]; split_ifs <;> first | rfl | omega)

/-- Exact minimal `𝒜(1)`-resolution of `H̃*(BU(1); 𝔽₂)` through `S = 5, T = 10`. -/
def bu1Res : MinimalA1Resolution bu1Mod 5 10 :=
  transportRes bu1DecompHom (fun t ht => by
    constructor
    · intro x y hxy
      refine Prod.ext (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_)
        (Prod.ext (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_)
                  (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_))
      · have h := congrFun hxy ⟨by omega⟩; simp only [bu1DecompHom] at h; split_ifs at h <;> [exact h; omega; omega; omega]
      · have h := congrFun hxy ⟨by omega⟩; simp only [bu1DecompHom] at h; split_ifs at h <;> [omega; exact h; omega; omega]
      · have h := congrFun hxy ⟨by omega⟩; simp only [bu1DecompHom] at h; split_ifs at h <;> [omega; omega; exact h; omega]
    · intro f
      refine ⟨(fun ⟨h1⟩ ⟨h2⟩ => f ⟨by omega⟩, fun ⟨h1⟩ ⟨h2⟩ => f ⟨by omega⟩,
               fun ⟨h1⟩ ⟨h2⟩ => f ⟨by omega⟩), funext fun ⟨hf⟩ => ?_⟩
      simp only [bu1DecompHom]; split_ifs <;> [rfl; rfl; rfl; omega])
    (directSumRes (suspendRes 2 cEtaRes)
      (directSumRes (weakenResT (by omega) (suspendRes 6 cEtaRes))
                    (weakenResT (by omega) (suspendRes 10 cEtaRes))))

/-- Inclusion `Σ⁴ 𝔽₂ ⊕ Σ⁸ 𝔽₂ → bsu2Mod`, bijective through degree `10`. -/
private def bsu2DecompHom :
    A1Hom (directSumA1 (suspend 4 trivialA1Module) (suspend 8 trivialA1Module)) bsu2Mod where
  toFun t :=
    { toFun := fun x _ =>
        if h : t = 4 then x.1 ⟨by omega⟩ ⟨by omega⟩
        else if h : t = 8 then x.2 ⟨by omega⟩ ⟨by omega⟩ else 0
      map_add' := fun _ _ => funext fun _ => by split_ifs <;> rfl
      map_smul' := fun _ _ => funext fun _ => by split_ifs <;> rfl }
  map_sq1 t x := funext fun _ => by
    show (if h : t + 1 = 4 then ((suspend 4 trivialA1Module).actSq1 t x.1) ⟨by omega⟩ ⟨by omega⟩
          else if h : t + 1 = 8 then ((suspend 8 trivialA1Module).actSq1 t x.2) ⟨by omega⟩ ⟨by omega⟩
          else 0) = 0
    simp only [suspend_actSq1_zero _ trivialA1Module (fun _ => rfl)]; split_ifs <;> rfl
  map_sq2 t x := funext fun _ => by
    show (if h : t + 2 = 4 then ((suspend 4 trivialA1Module).actSq2 t x.1) ⟨by omega⟩ ⟨by omega⟩
          else if h : t + 2 = 8 then ((suspend 8 trivialA1Module).actSq2 t x.2) ⟨by omega⟩ ⟨by omega⟩
          else 0) = 0
    simp only [suspend_actSq2_zero _ trivialA1Module (fun _ => rfl)]; split_ifs <;> rfl

/-- Exact minimal `𝒜(1)`-resolution of `H̃*(BSU(2); 𝔽₂)` through `T = 10` for any `S`. -/
def bsu2ResOfS (S : ℕ) : MinimalA1Resolution bsu2Mod S 10 :=
  transportRes bsu2DecompHom (fun t ht => by
    constructor
    · intro x y hxy
      refine Prod.ext (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_)
                      (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_)
      · have h := congrFun hxy ⟨by omega⟩; simp only [bsu2DecompHom] at h; split_ifs at h <;> [exact h; omega; omega]
      · have h := congrFun hxy ⟨by omega⟩; simp only [bsu2DecompHom] at h; split_ifs at h <;> [omega; exact h; omega]
    · intro f
      refine ⟨(fun ⟨h1⟩ ⟨h2⟩ => f ⟨by omega⟩, fun ⟨h1⟩ ⟨h2⟩ => f ⟨by omega⟩), funext fun ⟨hf⟩ => ?_⟩
      simp only [bsu2DecompHom]; split_ifs <;> [rfl; rfl; omega])
    (directSumRes (suspendRes 4 (trivRes S)) (weakenResT (by omega) (suspendRes 8 (trivRes S))))

private lemma bsu2ResOfS_gens (S s : ℕ) :
    (bsu2ResOfS S).gens s = (trivGens s).map (· + 4) ++ (trivGens s).map (· + 8) := rfl

/-- Exact minimal `𝒜(1)`-resolution of `H̃*(BSU(2); 𝔽₂)` (and `H̃*(BSp(n); 𝔽₂)`) through `S = 5, T = 10`. -/
def bsu2Res : MinimalA1Resolution bsu2Mod 5 10 := bsu2ResOfS 5

private def bsu3DecompFun (t : ℕ)
    (x : (directSumA1 (suspend 4 cEtaMod) (directSumA1 (suspend 8 trivialA1Module) (suspend 10 cEtaMod))).carrier t)
    (p : { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 4 * p.1 + 6 * p.2 = t }) : ZMod 2 :=
  if h : (p.1.1 = 1 ∧ p.1.2 = 0) ∨ (p.1.1 = 0 ∧ p.1.2 = 1) then x.1 ⟨by have := p.2; omega⟩ ⟨by have := p.2; omega⟩
  else if h : p.1.1 = 2 ∧ p.1.2 = 0 then x.2.1 ⟨by have := p.2; omega⟩ ⟨by have := p.2; omega⟩
  else if h : (p.1.1 = 1 ∧ p.1.2 = 1) ∨ (p.1.1 = 0 ∧ p.1.2 = 2) then x.2.2 ⟨by have := p.2; omega⟩ ⟨by have := p.2; omega⟩
  else 0

/-- Inclusion `Σ⁴ C_η ⊕ Σ⁸ 𝔽₂ ⊕ Σ¹⁰ C_η → bsu3Mod`, bijective through degree `10`. -/
private def bsu3DecompHom :
    A1Hom (directSumA1 (suspend 4 cEtaMod) (directSumA1 (suspend 8 trivialA1Module) (suspend 10 cEtaMod)))
      bsu3Mod where
  toFun t :=
    { toFun := bsu3DecompFun t
      map_add' := fun _ _ => funext fun p => by show bsu3DecompFun t _ p = bsu3DecompFun t _ p + bsu3DecompFun t _ p; simp only [bsu3DecompFun]; split_ifs <;> rfl
      map_smul' := fun c _ => funext fun p => by show bsu3DecompFun t _ p = c * bsu3DecompFun t _ p; simp only [bsu3DecompFun]; split_ifs <;> rfl }
  map_sq1 t x := funext fun p => by
    show bsu3DecompFun (t + 1) _ p = 0
    simp only [bsu3DecompFun, directSumA1, suspend_actSq1_zero _ cEtaMod (fun _ => rfl),
      suspend_actSq1_zero _ trivialA1Module (fun _ => rfl)]
    split_ifs <;> rfl
  map_sq2 t x := funext fun p => by
    rcases x with ⟨x1, x21, x22⟩; rcases p with ⟨⟨a, b⟩, hp1, hp2⟩; dsimp only at hp1 hp2
    show (if h : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) then ((suspend 4 cEtaMod).actSq2 t x1) ⟨by omega⟩ ⟨by omega⟩
          else if h : a = 2 ∧ b = 0 then ((suspend 8 trivialA1Module).actSq2 t x21) ⟨by omega⟩ ⟨by omega⟩
          else if h : (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) then ((suspend 10 cEtaMod).actSq2 t x22) ⟨by omega⟩ ⟨by omega⟩
          else 0) = bsu3Sq2Fun t (bsu3DecompFun t (x1, x21, x22)) ⟨(a, b), hp1, hp2⟩
    by_cases h1 : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)
    · rw [dif_pos h1, suspend_cEta_actSq2]; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [dif_neg (by omega)]; simp [bsu3Sq2Fun]
      · rw [dif_pos (by omega)]; simp [bsu3Sq2Fun, bsu3DecompFun]
    · by_cases h2 : a = 2 ∧ b = 0
      · rw [dif_neg h1, dif_pos h2]; rcases h2 with ⟨rfl, rfl⟩
        simp [bsu3Sq2Fun, suspend_actSq2_zero _ trivialA1Module (fun _ => rfl)]; rfl
      · by_cases h3 : (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2)
        · rw [dif_neg h1, dif_neg h2, dif_pos h3, suspend_cEta_actSq2]
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [dif_neg (by omega)]; simp [bsu3Sq2Fun]
          · rw [dif_pos (by omega)]; simp [bsu3Sq2Fun, bsu3DecompFun]
        · rw [dif_neg h1, dif_neg h2, dif_neg h3]; simp only [bsu3Sq2Fun, bsu3DecompFun]
          by_cases hb : 1 ≤ b ∧ a % 2 = 0
          · rw [dif_pos hb, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          · rw [dif_neg hb]

/-- Exact minimal `𝒜(1)`-resolution of `H̃*(BSU(3); 𝔽₂)` through `S = 5, T = 10`. -/
def bsu3Res : MinimalA1Resolution bsu3Mod 5 10 :=
  transportRes bsu3DecompHom (fun t ht => by
    constructor
    · intro x y hxy
      have hfun : ∀ p, bsu3DecompFun t x p = bsu3DecompFun t y p := congrFun hxy
      refine Prod.ext (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_)
        (Prod.ext (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_) (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_))
      · rcases h2 with h2 | h2
        · simpa [bsu3DecompFun] using hfun ⟨(1, 0), by omega⟩
        · simpa [bsu3DecompFun] using hfun ⟨(0, 1), by omega⟩
      · simpa [bsu3DecompFun] using hfun ⟨(2, 0), by omega⟩
      · rcases h2 with h2 | h2
        · simpa [bsu3DecompFun] using hfun ⟨(1, 1), by omega⟩
        · omega
    · intro f
      refine ⟨(fun h1 h2 => if h : t = 4 then f ⟨(1, 0), by omega⟩ else f ⟨(0, 1), by have := h1.down; have := h2.down; omega⟩,
               fun h1 h2 => f ⟨(2, 0), by have := h1.down; have := h2.down; omega⟩,
               fun _ _ => if h : t = 10 then f ⟨(1, 1), by omega⟩ else 0), funext fun p => ?_⟩
      rcases p with ⟨⟨a, b⟩, hp1, hp2⟩
      show bsu3DecompFun t _ ⟨(a, b), hp1, hp2⟩ = f ⟨(a, b), hp1, hp2⟩
      have ha : a ≤ 2 := by omega
      have hb : b ≤ 1 := by omega
      interval_cases a <;> interval_cases b <;> first | omega | (subst hp2; simp [bsu3DecompFun]))
    (directSumRes (weakenResT (by omega) (suspendRes 4 cEtaRes))
      (directSumRes (weakenResT (by omega) (suspendRes 8 (trivRes 5)))
                    (weakenResT (by omega) (suspendRes 10 cEtaRes))))

private def bu2DecompFun (t : ℕ)
    (x : (directSumA1 (directSumA1 bu1Mod (suspend 2 bu1Mod))
                      (directSumA1 (suspend 8 trivialA1Module) (suspend 8 bu1Mod))).carrier t)
    (p : { p : ℕ × ℕ // 0 < p.1 + p.2 ∧ 2 * p.1 + 4 * p.2 = t }) : ZMod 2 :=
  if h0 : p.1.2 = 0 then x.1.1 ⟨by have := p.2; omega⟩
  else if h1 : p.1.2 = 1 then x.1.2 ⟨by have := p.2; omega⟩ ⟨by have := p.2; omega⟩
  else if h2 : p.1.2 = 2 then
    if ha : p.1.1 = 0 then x.2.1 ⟨by have := p.2; omega⟩ ⟨by have := p.2; omega⟩
    else x.2.2 ⟨by have := p.2; omega⟩ ⟨by have := p.2; omega⟩
  else 0

/-- Slice inclusion `(bu1Mod ⊕ Σ² bu1Mod) ⊕ (Σ⁸ 𝔽₂ ⊕ Σ⁸ bu1Mod) → bu2Mod` (`b = 0, 1, 2`),
bijective through degree `10`. -/
private def bu2DecompHom :
    A1Hom (directSumA1 (directSumA1 bu1Mod (suspend 2 bu1Mod))
                       (directSumA1 (suspend 8 trivialA1Module) (suspend 8 bu1Mod)))
      bu2Mod where
  toFun t :=
    { toFun := bu2DecompFun t
      map_add' := fun _ _ => funext fun p => by show bu2DecompFun t _ p = bu2DecompFun t _ p + bu2DecompFun t _ p; simp only [bu2DecompFun]; split_ifs <;> rfl
      map_smul' := fun c _ => funext fun p => by show bu2DecompFun t _ p = c * bu2DecompFun t _ p; simp only [bu2DecompFun]; split_ifs <;> rfl }
  map_sq1 t x := funext fun p => by
    show bu2DecompFun (t + 1) _ p = 0
    simp only [bu2DecompFun, directSumA1, suspend_actSq1_zero _ bu1Mod (fun _ => rfl),
      suspend_actSq1_zero _ trivialA1Module (fun _ => rfl)]
    split_ifs <;> rfl
  map_sq2 t x := funext fun p => by
    rcases x with ⟨⟨x11, x12⟩, ⟨x21, x22⟩⟩; rcases p with ⟨⟨a, b⟩, hp1, hp2⟩
    show bu2DecompFun (t + 2) _ ⟨(a, b), hp1, hp2⟩ =
      bu2Sq2Fun t (bu2DecompFun t ((x11, x12), (x21, x22))) ⟨(a, b), hp1, hp2⟩
    simp only [bu2DecompFun, bu2Sq2Fun]
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceDIte]
      change (if h : 2 ≤ t ∧ t % 4 = 2 then x11 ⟨⟨h.1, by omega⟩⟩ else 0) =
        if h' : 1 ≤ a ∧ 0 < a - 1 + 0 ∧ (a + 0) % 2 = 0 then x11 ⟨by omega⟩ else 0
      split_ifs <;> first | rfl | omega
    · by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceDIte]
        have hk : 2 ≤ t := by omega
        change ((suspend 2 bu1Mod).actSq2 t x12) ⟨by omega⟩ ⟨by omega⟩ =
          if h' : 1 ≤ a ∧ 0 < a - 1 + 1 ∧ (a + 1) % 2 = 0 then x12 ⟨by omega⟩ ⟨by omega⟩ else 0
        rw [suspend_bu1_actSq2 2 t hk]; split_ifs <;> first | rfl | omega
      · by_cases hb2 : b = 2
        · simp only [hb2, ↓reduceDIte]
          by_cases ha0 : a = 0
          · subst ha0; simp only [↓reduceDIte]
            change ((suspend 8 trivialA1Module).actSq2 t x21) ⟨by omega⟩ ⟨by omega⟩ =
              if h' : 1 ≤ 0 ∧ _ then _ else 0
            simp [suspend_actSq2_zero _ trivialA1Module (fun _ => rfl)]; rfl
          · rw [dif_neg ha0]; have hk : 8 ≤ t := by omega
            change ((suspend 8 bu1Mod).actSq2 t x22) ⟨by omega⟩ ⟨by omega⟩ =
              if h' : 1 ≤ a ∧ 0 < a - 1 + 2 ∧ (a + 2) % 2 = 0 then
                (if h0 : a - 1 = 0 then x21 ⟨by omega⟩ ⟨by omega⟩ else x22 ⟨by omega⟩ ⟨by omega⟩) else 0
            rw [suspend_bu1_actSq2 8 t hk]; split_ifs <;> first | rfl | omega
        · simp only [hb0, hb1, hb2, ↓reduceDIte]; split_ifs <;> rfl

/-- Exact minimal `𝒜(1)`-resolution of `H̃*(BU(2); 𝔽₂)` through `S = 5, T = 10`. -/
def bu2Res : MinimalA1Resolution bu2Mod 5 10 :=
  transportRes bu2DecompHom (fun t ht => by
    constructor
    · intro x y hxy
      have hfun : ∀ p, bu2DecompFun t x p = bu2DecompFun t y p := congrFun hxy
      refine Prod.ext (Prod.ext (funext fun ⟨⟨ha, hb⟩⟩ => ?_) (funext fun ⟨h1⟩ => funext fun ⟨⟨h2a, h2b⟩⟩ => ?_))
                      (Prod.ext (funext fun ⟨h1⟩ => funext fun ⟨h2⟩ => ?_) (funext fun ⟨h1⟩ => funext fun ⟨⟨h2a, h2b⟩⟩ => ?_))
      · simpa only [bu2DecompFun, ↓reduceDIte] using hfun ⟨(t / 2, 0), by omega⟩
      · simpa only [bu2DecompFun, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte] using hfun ⟨((t - 4) / 2, 1), by omega⟩
      · simpa only [bu2DecompFun, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte] using hfun ⟨(0, 2), by omega⟩
      · have hne : (t - 8) / 2 ≠ 0 := by omega
        simpa only [bu2DecompFun, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, hne, ↓reduceDIte] using
          hfun ⟨((t - 8) / 2, 2), by omega⟩
    · intro f
      refine ⟨((fun h => f ⟨(t / 2, 0), by have := h.down; omega⟩,
                fun h1 h2 => f ⟨((t - 4) / 2, 1), by have := h1.down; have := h2.down; omega⟩),
               (fun h1 h2 => f ⟨(0, 2), by have := h1.down; have := h2.down; omega⟩,
                fun h1 h2 => f ⟨((t - 8) / 2, 2), by have := h1.down; have := h2.down; omega⟩)),
        funext fun p => ?_⟩
      rcases p with ⟨⟨a, b⟩, hp1, hp2⟩
      show bu2DecompFun t _ ⟨(a, b), hp1, hp2⟩ = f ⟨(a, b), hp1, hp2⟩
      simp only [bu2DecompFun]
      have hb : b ≤ 2 := by omega
      interval_cases b
      · exact congrArg f (Subtype.ext (Prod.ext (show t / 2 = a by omega) rfl))
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
        exact congrArg f (Subtype.ext (Prod.ext (show (t - 4) / 2 = a by omega) rfl))
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
        by_cases ha : a = 0
        · subst ha; rfl
        · simp only [dif_neg ha]; exact congrArg f (Subtype.ext (Prod.ext (show (t - 8) / 2 = a by omega) rfl)))
    (directSumRes (directSumRes bu1Res (weakenResT (by omega) (suspendRes 2 bu1Res)))
      (directSumRes (weakenResT (by omega) (suspendRes 8 (trivRes 5)))
                    (weakenResT (by omega) (suspendRes 8 bu1Res))))

/-! ### Part 3: `Ext` Tables, Stem-`4` `h₀`-Injectivity, Stem-`5` Collapse, and Master Theorem -/

/-- Exact `Ext^{s, s+d}_{𝒜(1)}(H̃*(BU(1); 𝔽₂), 𝔽₂)` table for `s < 5` and stems `d = 0..6`. -/
theorem bu1_ext_table :
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 0)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 1)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 2)) = 1) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 3)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 4)) = if s = 0 then 0 else 1) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 5)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 6)) = if s < 2 then 1 else 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro s hs; rw [bu1Res.ext_finrank s hs]; interval_cases s <;> decide)

/-- Exact `Ext^{s, s+d}_{𝒜(1)}(H̃*(BSU(2); 𝔽₂), 𝔽₂)` table for `s < 5` and stems `d = 0..6`. -/
theorem bsu2_ext_table :
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 0)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 1)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 2)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 3)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 4)) = 1) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 5)) = if s = 1 then 1 else 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 6)) = if s = 2 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro s hs; rw [bsu2Res.ext_finrank s hs]; interval_cases s <;> decide)

/-- Exact `Ext^{s, s+d}_{𝒜(1)}(H̃*(BSU(3); 𝔽₂), 𝔽₂)` table for `s < 5` and stems `d = 0..6`. -/
theorem bsu3_ext_table :
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 0)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 1)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 2)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 3)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 4)) = 1) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 5)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 6)) = if s = 0 then 0 else 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro s hs; rw [bsu3Res.ext_finrank s hs]; interval_cases s <;> decide)

/-- Exact `Ext^{s, s+d}_{𝒜(1)}(H̃*(BU(2); 𝔽₂), 𝔽₂)` table for `s < 5` and stems `d = 0..6`. -/
theorem bu2_ext_table :
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 0)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 1)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 2)) = 1) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 3)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 4)) = if s = 0 then 1 else 2) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 5)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 6)) =
      if s = 0 then 1 else if s = 1 then 2 else 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro s hs; rw [bu2Res.ext_finrank s hs]; interval_cases s <;> decide)

/-- On `bsu2ResOfS S`, `h₀`-multiplication is injective along the entire stem-`4` `c₂` tower. -/
theorem bsu2_h0_injective_stem4 (S s : ℕ) (hs : s + 1 < S) :
    Function.Injective (h0Act (bsu2ResOfS S) s hs (s + 4)) := by
  have hlen_l : ∀ k, 0 < ((trivGens k).map (· + 4)).length := fun k => by
    match k with | 0 | 1 | 2 | _ + 3 => simp [trivGens]
  have hlen_all : ∀ k, 0 < ((bsu2ResOfS S).gens k).length := fun k => by
    rw [bsu2ResOfS_gens]; match k with | 0 | 1 | 2 | _ + 3 => simp [trivGens]
  have hget0 : ∀ k, ((bsu2ResOfS S).gens k).get ⟨0, hlen_all k⟩ = k + 4 := fun k => by
    match k with | 0 | 1 | 2 | _ + 3 => simp [bsu2ResOfS_gens, trivGens]
  have huniq : ∀ i : Fin ((bsu2ResOfS S).gens s).length,
      ((bsu2ResOfS S).gens s).get i = s + 4 → i = ⟨0, hlen_all s⟩ := by
    intro ⟨k, hk⟩ hi; ext
    match s with
    | 0 | 1 | 2 => simp [bsu2ResOfS_gens, trivGens] at hk; interval_cases k <;> simp [bsu2ResOfS_gens, trivGens] at hi ⊢
    | _ + 3 =>
      simp [bsu2ResOfS_gens, trivGens] at hk; interval_cases k
      · rfl
      · exfalso; simp [bsu2ResOfS_gens, trivGens] at hi
  have hd1 : ((bsu2ResOfS S).d s).toFun (((bsu2ResOfS S).gens (s + 1)).get ⟨0, hlen_all (s + 1)⟩)
      (freeA1SumGen ((bsu2ResOfS S).gens (s + 1)) ⟨0, hlen_all (s + 1)⟩) ⟨0, hlen_all s⟩
      ⟨1, by rw [hget0 s, hget0 (s + 1)]; rfl⟩ = 1 :=
    (directSumRes_d_gen_left (suspendRes 4 (trivRes S))
      (weakenResT (by omega) (suspendRes 8 (trivRes S))) s
      ⟨0, hlen_all (s + 1)⟩ (hlen_l (s + 1)) ⟨0, hlen_all s⟩ (hlen_l s) 1
      (by show ((bsu2ResOfS S).gens s).get ⟨0, hlen_all s⟩ + basisDeg 1 =
            ((bsu2ResOfS S).gens (s + 1)).get ⟨0, hlen_all (s + 1)⟩
          rw [hget0 s, hget0 (s + 1)]; rfl)).trans
      ((suspendRes_d_gen 4 (trivRes S) s ⟨0, hlen_l (s + 1)⟩ ⟨0, hlen_l s⟩ 1 _).trans
        (trivRes_d_gen0_sq1 S s))
  rw [injective_iff_map_eq_zero]; intro x hx
  apply (extHomEquiv (bsu2ResOfS S) s (by omega) (s + 4)).injective
  rw [map_zero]; apply (freeA1SumHomEquiv _ _).injective
  funext i ⟨h1⟩ ⟨h2⟩
  have hi0 : i = ⟨0, hlen_all s⟩ := huniq i (by omega)
  subst hi0
  have hx0 : h0CoordFun (bsu2ResOfS S) s (s + 4)
      (extHomEquiv (bsu2ResOfS S) s (by omega) (s + 4) x) ⟨0, hlen_all (s + 1)⟩
      ⟨by rw [hget0 (s + 1)]⟩ ⟨by rw [hget0 (s + 1)]; omega⟩ = 0 := by
    let e := freeA1SumHomEquiv ((bsu2ResOfS S).gens (s + 1)) (suspend (s + 4 + 1) trivialA1Module)
    have h1 := congrArg (extHomEquiv (bsu2ResOfS S) (s + 1) hs (s + 4 + 1)) hx
    rw [map_zero] at h1
    change extHomEquiv (bsu2ResOfS S) (s + 1) hs (s + 4 + 1)
      ((extHomEquiv (bsu2ResOfS S) (s + 1) hs (s + 4 + 1)).symm
        (e.symm (h0CoordFun (bsu2ResOfS S) s (s + 4)
          (extHomEquiv (bsu2ResOfS S) s (by omega) (s + 4) x)))) = 0 at h1
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 := congrArg e h1; rw [map_zero, e.apply_symm_apply] at h2
    exact congrFun (congrFun (congrFun h2 ⟨0, hlen_all (s + 1)⟩)
      ⟨by rw [hget0 (s + 1)]⟩) ⟨by rw [hget0 (s + 1)]; omega⟩
  simp only [h0CoordFun] at hx0
  rw [Finset.sum_eq_single ⟨0, hlen_all s⟩] at hx0
  · rw [dif_pos (by rw [hget0 s, hget0 (s + 1)]; rfl), hd1, one_mul] at hx0; exact hx0
  · intro i' _ hi'; rw [dif_neg]
    intro heq; exact hi' (huniq i' (by rw [hget0 (s + 1)] at heq; simp [basisDeg] at heq; omega))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Algebraic `E₂ = E_∞` collapse in stem `5` for all four gauge groups:**
- For `BU(1)`, `BSU(3)`, and `BU(2)`, `Ext^{s, s+5} = 0` for all `s < 5`, so every incoming and
  outgoing Adams differential in stem `5` vanishes unconditionally (`Ω̃₅^{Spin} = 0`).
- For `BSU(2)` / `BSp(n)`, the unique class in stem `5` sits at `(s, t) = (1, 6)` (`ℤ₂`,
  Witten's global anomaly): no `d_r` (`r ≥ 2`) can enter `(1, 6)` (`s' + r = 1` impossible),
  `h₀` annihilates `(1, 6)` (since `Ext^{2, 7} = 0`), and every `h₀`-linear outgoing
  `d_r : Ext^{1, 6} → Ext^{r+1, r+5}` into the `h₀`-torsion-free stem-`4` tower vanishes. -/
theorem adams_stem5_collapse :
    (∀ s < 5, Subsingleton (bu1Res.ext s (s + 5))) ∧
    (∀ s < 5, Subsingleton (bsu3Res.ext s (s + 5))) ∧
    (∀ s < 5, Subsingleton (bu2Res.ext s (s + 5))) ∧
    (Module.finrank (ZMod 2) (bsu2Res.ext 1 6) = 1 ∧
      ∀ s < 5, s ≠ 1 → Subsingleton (bsu2Res.ext s (s + 5))) ∧
    (∀ r s', 2 ≤ r → s' + r ≠ 1) ∧
    (∀ (S r : ℕ) (_hr : 2 ≤ r) (hS : r + 2 < S),
      ∀ (dr : (bsu2ResOfS S).ext 1 6 →ₗ[ZMod 2] (bsu2ResOfS S).ext (r + 1) (r + 5))
        (dr' : (bsu2ResOfS S).ext 2 7 →ₗ[ZMod 2] (bsu2ResOfS S).ext (r + 2) (r + 6)),
        (∀ x, h0Act (bsu2ResOfS S) (r + 1) (by omega) (r + 5) (dr x) =
          dr' (h0Act (bsu2ResOfS S) 1 (by omega) 6 x)) →
        dr = 0) := by
  have hsub : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V],
      Module.finrank (ZMod 2) V = 0 → Subsingleton V :=
    fun h => (Module.finrank_zero_iff (R := ZMod 2)).mp h
  refine ⟨fun s hs => hsub (bu1_ext_table.2.2.2.2.2.1 s hs),
          fun s hs => hsub (bsu3_ext_table.2.2.2.2.2.1 s hs),
          fun s hs => hsub (bu2_ext_table.2.2.2.2.2.1 s hs),
          ⟨by simpa using bsu2_ext_table.2.2.2.2.2.1 1 (by omega),
           fun s hs hne => hsub (V := bsu2Res.ext s (s + 5))
             (by rw [bsu2_ext_table.2.2.2.2.2.1 s hs, if_neg hne])⟩,
          fun r s' hr => by omega,
          fun S r hr hS dr dr' hlin => ?_⟩
  have hsub27 : Subsingleton ((bsu2ResOfS S).ext 2 7) := hsub (by
    rw [(bsu2ResOfS S).ext_finrank 2 (by omega), bsu2ResOfS_gens]; decide)
  refine LinearMap.ext fun x => ?_
  apply bsu2_h0_injective_stem4 S (r + 1) (by omega)
  have h0 : h0Act (bsu2ResOfS S) 1 (by omega) 6 x = 0 := hsub27.elim _ _
  rw [hlin x, h0, map_zero, LinearMap.zero_apply, map_zero]

/-- Master theorem packaging all four exact `MinimalA1Resolution`s (`BU(1)`, `BSU(2)/BSp(n)`,
`BSU(3)`, `BU(2)`), their stem `0..6` `Ext` tables, stem-`5` `E₂ = E_∞` collapse, Witten's
`ℤ₂` anomaly for `BSU(2)`, and Davighi–Gripaios–Lohitsiri cancellation `Ω̃₅^{Spin}(BU(2)) = 0`. -/
theorem adams_ext_gauge_groups_master :
    (∀ s < 5, Module.finrank (ZMod 2) (bu1Res.ext s (s + 2)) = 1 ∧
      Module.finrank (ZMod 2) (bu1Res.ext s (s + 5)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu2Res.ext s (s + 4)) = 1 ∧
      Module.finrank (ZMod 2) (bsu2Res.ext s (s + 5)) = (if s = 1 then 1 else 0) ∧
      Module.finrank (ZMod 2) (bsu2Res.ext s (s + 6)) = (if s = 2 then 1 else 0)) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bsu3Res.ext s (s + 4)) = 1 ∧
      Module.finrank (ZMod 2) (bsu3Res.ext s (s + 5)) = 0 ∧
      Module.finrank (ZMod 2) (bsu3Res.ext s (s + 6)) = (if s = 0 then 0 else 1)) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (bu2Res.ext s (s + 2)) = 1 ∧
      Module.finrank (ZMod 2) (bu2Res.ext s (s + 4)) = (if s = 0 then 1 else 2) ∧
      Module.finrank (ZMod 2) (bu2Res.ext s (s + 5)) = 0) ∧
    (∀ (r : ℕ) (_hr : 2 ≤ r),
      ∀ (dr : (bsu2ResOfS (r + 3)).ext 1 6 →ₗ[ZMod 2] (bsu2ResOfS (r + 3)).ext (r + 1) (r + 5))
        (dr' : (bsu2ResOfS (r + 3)).ext 2 7 →ₗ[ZMod 2] (bsu2ResOfS (r + 3)).ext (r + 2) (r + 6)),
        (∀ x, h0Act (bsu2ResOfS (r + 3)) (r + 1) (by omega) (r + 5) (dr x) =
          dr' (h0Act (bsu2ResOfS (r + 3)) 1 (by omega) 6 x)) →
        dr = 0) :=
  ⟨fun s hs => ⟨bu1_ext_table.2.2.1 s hs, bu1_ext_table.2.2.2.2.2.1 s hs⟩,
   fun s hs => ⟨bsu2_ext_table.2.2.2.2.1 s hs, bsu2_ext_table.2.2.2.2.2.1 s hs,
     bsu2_ext_table.2.2.2.2.2.2 s hs⟩,
   fun s hs => ⟨bsu3_ext_table.2.2.2.2.1 s hs, bsu3_ext_table.2.2.2.2.2.1 s hs,
     bsu3_ext_table.2.2.2.2.2.2 s hs⟩,
   fun s hs => ⟨bu2_ext_table.2.2.1 s hs, bu2_ext_table.2.2.2.2.1 s hs,
     bu2_ext_table.2.2.2.2.2.1 s hs⟩,
   fun r hr => adams_stem5_collapse.2.2.2.2.2 (r + 3) r hr (by omega)⟩

/-! ### Part 4: Explicit Sanity Checks -/

/-- Sanity check: `Sq²` acts nontrivially on `c₁ ∈ bu1Mod`, `c₂ ∈ bsu3Mod`, and `c₂ ∈ bu2Mod`,
while vanishing on `c₂ ∈ bsu2Mod` and `c₂² ∈ bu2Mod`. -/
theorem sanity_gauge_modules_sq2 :
    (bu1Mod.actSq2 2 (fun _ => 1) ⟨by decide⟩ = 1) ∧
    (bsu2Mod.actSq2 4 (fun _ => 1) = 0) ∧
    (bsu3Mod.actSq2 4 (fun p => if p.1 = (1, 0) then 1 else 0) ⟨(0, 1), by decide⟩ = 1) ∧
    (bu2Mod.actSq2 4 (fun p => if p.1 = (0, 1) then 1 else 0) ⟨(1, 1), by decide⟩ = 1) ∧
    (bu2Mod.actSq2 8 (fun p => if p.1 = (0, 2) then 1 else 0) ⟨(1, 2), by decide⟩ = 0) :=
  ⟨by decide, rfl, by decide, by decide, by decide⟩

/-- Sanity check: `h₀`-multiplication on `bsu2Res` is nonzero on stem `4` (`(0, 4) → (1, 5)`)
and zero on Witten's stem-`5` class (`(1, 6) → (2, 7)`). -/
theorem sanity_bsu2_h0_contrast :
    h0Act bsu2Res 0 (by omega) 4 ≠ 0 ∧ h0Act bsu2Res 1 (by omega) 6 = 0 := by
  constructor
  · intro h0
    have hinj : Function.Injective (h0Act bsu2Res 0 (by omega) 4) :=
      bsu2_h0_injective_stem4 5 0 (by omega)
    have hsub : Subsingleton (bsu2Res.ext 0 4) := ⟨fun a b => hinj (by rw [h0]; rfl)⟩
    have h1 : Module.finrank (ZMod 2) (bsu2Res.ext 0 4) = 1 := bsu2_ext_table.2.2.2.2.1 0 (by omega)
    rw [Module.finrank_zero_of_subsingleton] at h1; omega
  · have hsub27 : Subsingleton (bsu2Res.ext 2 7) :=
      (Module.finrank_zero_iff (R := ZMod 2)).mp (bsu2_ext_table.2.2.2.2.2.1 2 (by omega))
    refine LinearMap.ext fun x => hsub27.elim _ _

end EverythingIsALie.Topology.AdamsExtGaugeGroups
