/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.KitaevSixteenfoldWay
import EverythingIsALie.TQFT.MTC.IsingMTC
import EverythingIsALie.Topology.DiracEta.RP4PinPlusDiracEtaZ16
import EverythingIsALie.Topology.DiracEta.LensSpaceDiracEtaZ16
import EverythingIsALie.Topology.DiracEta.SmithCascadePinDiracEta

/-!
# Kitaev's 16-Fold Way: Fermion-Condensation Stacking (`ℤ₁₆`), `Ising` / Toric Code & `ℝℙ⁴`/`ℝℙ⁵` Bridges

Constructs the relative Deligne product `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂}` for all `16 × 16 = 256` pairs
`ν₁, ν₂ ∈ ℤ₁₆` by first-principles condensation of the diagonal bosonic fermion pair `b = (ψ₁, ψ₂)`,
and bridges the 16-fold way to `IsingMTC`, Toric Code, and the 4D/5D Dirac `η`-invariants:

1. **Deligne Product `ℳ_{ν₁} ⊠ ℳ_{ν₂}`, Diagonal Boson `b = (ψ₁, ψ₂)`, & Local Subcategory `ℒ`:**
   Proves `θ_b = 1`, `d_b = 1`, `b² = (1, 1)`, characterizes local (deconfined) objects `M_{x, b} = 1`
   as same-sector pairs (`NS × NS ∪ R × R`, cardinalities `8, 6, 6, 5`), constructs the `b`-fusion
   involution `bosonAct`, and proves its unique fixed point is `(σ₁, σ₂)` in the `odd × odd` case.
2. **Condensation Quotient, Fixed-Point Splitting, & Uniqueness (`CondensedObj`):** Forms the
   exact `b`-orbit quotient of `ℒ` with two-way splitting of fixed points (`(σ₁, σ₂) ↦ v_+ ⊕ v_-`),
   proves that symmetry, unitarity, and `(S T)³ = (θ_{σ₁} θ_{σ₂}) S²` uniquely fix the split
   fixed-point `S`-block to `±(1/2)(θ_{σ₁} θ_{σ₂})⁻²`, and proves exact equality of cardinalities,
   quantum dimensions, twists `T`, modular `S`-matrices, and Verlinde fusion rules with `ℳ_{ν₁ + ν₂}`
   for all `ν₁, ν₂ : ZMod 16` (realizing the Witt / minimal-modular-extension group `ℤ₁₆`).
3. **Cross-Library Bridges & Master Theorem (`kitaev_sixteenfold_way_master`):** Identifies `ν = 1`
   with `IsingMTC`, `ν = 0` with the Toric Code, and `kitaev16ChiralPhase ν = exp(2πi ν / 16)` with
   the 4D `ℝℙ⁴` `Pin⁺` and 5D `ℝℙ⁵` `Spin-ℤ₄` Dai–Freed Dirac `η`-phases.
-/

namespace EverythingIsALie.TQFT.SixteenfoldWay

open scoped Matrix BigOperators

/-! ### 1. Deligne Product `ℳ_{ν₁} ⊠ ℳ_{ν₂}`, Diagonal Boson `b = (ψ₁, ψ₂)`, & Local Subcategory -/

/-- Simple objects of the Deligne tensor product `ℳ_{ν₁} ⊠ ℳ_{ν₂}`. -/
abbrev ProdParityObj (p₁ p₂ : Bool) : Type := KitaevParityObj p₁ × KitaevParityObj p₂
abbrev ProdObj (ν₁ ν₂ : ZMod 16) : Type := ProdParityObj (isEven16 ν₁) (isEven16 ν₂)

def prodOneAux (p₁ p₂ : Bool) : ProdParityObj p₁ p₂ := (kitaev16OneAux p₁, kitaev16OneAux p₂)
def prodBosonAux (p₁ p₂ : Bool) : ProdParityObj p₁ p₂ := (kitaev16PsiAux p₁, kitaev16PsiAux p₂)
def prodNAux (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) (x y z : ProdParityObj p₁ p₂) : ℕ :=
  kitaev16NAux p₁ ν₁ x.1 y.1 z.1 * kitaev16NAux p₂ ν₂ x.2 y.2 z.2
noncomputable def prodDimAux (p₁ p₂ : Bool) (x : ProdParityObj p₁ p₂) : ℝ :=
  kitaev16DimAux p₁ x.1 * kitaev16DimAux p₂ x.2
noncomputable def prodTwistAux (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) (x : ProdParityObj p₁ p₂) : ℂ :=
  kitaev16TwistAux p₁ ν₁ x.1 * kitaev16TwistAux p₂ ν₂ x.2
noncomputable def prodSAux (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) :
    Matrix (ProdParityObj p₁ p₂) (ProdParityObj p₁ p₂) ℂ :=
  Matrix.of fun x y => kitaev16SAux p₁ ν₁ x.1 y.1 * kitaev16SAux p₂ ν₂ x.2 y.2

abbrev prodOne (ν₁ ν₂ : ZMod 16) : ProdObj ν₁ ν₂ := prodOneAux (isEven16 ν₁) (isEven16 ν₂)
abbrev diagBoson (ν₁ ν₂ : ZMod 16) : ProdObj ν₁ ν₂ := prodBosonAux (isEven16 ν₁) (isEven16 ν₂)
abbrev prodN (ν₁ ν₂ : ZMod 16) := prodNAux (isEven16 ν₁) (isEven16 ν₂) ν₁ ν₂
noncomputable abbrev prodDim (ν₁ ν₂ : ZMod 16) := prodDimAux (isEven16 ν₁) (isEven16 ν₂)
noncomputable abbrev prodTwist (ν₁ ν₂ : ZMod 16) := prodTwistAux (isEven16 ν₁) (isEven16 ν₂) ν₁ ν₂
noncomputable abbrev prodS (ν₁ ν₂ : ZMod 16) := prodSAux (isEven16 ν₁) (isEven16 ν₂) ν₁ ν₂

/-- The diagonal fermion pair `b = (ψ₁, ψ₂)` is a spin-`+1`, dimension-`1`, order-`2` boson in `ℳ_{ν₁} ⊠ ℳ_{ν₂}`. -/
theorem diagBoson_properties (ν₁ ν₂ : ZMod 16) :
    prodTwist ν₁ ν₂ (diagBoson ν₁ ν₂) = 1 ∧ prodDim ν₁ ν₂ (diagBoson ν₁ ν₂) = 1 ∧
    ∀ y : ProdObj ν₁ ν₂, prodN ν₁ ν₂ (diagBoson ν₁ ν₂) (diagBoson ν₁ ν₂) y =
      if y = prodOne ν₁ ν₂ then 1 else 0 := by
  have h1 := kitaev16_transparent_fermion ν₁; have h2 := kitaev16_transparent_fermion ν₂
  refine ⟨by change kitaev16Twist ν₁ (kitaev16Psi ν₁) * kitaev16Twist ν₂ (kitaev16Psi ν₂) = 1; rw [h1.1, h2.1]; norm_num,
          by change kitaev16Dim ν₁ (kitaev16Psi ν₁) * kitaev16Dim ν₂ (kitaev16Psi ν₂) = 1; rw [h1.2.1, h2.2.1]; norm_num,
          fun ⟨y1, y2⟩ => ?_⟩
  change kitaev16N ν₁ (kitaev16Psi ν₁) (kitaev16Psi ν₁) y1 * kitaev16N ν₂ (kitaev16Psi ν₂) (kitaev16Psi ν₂) y2 =
    if (y1, y2) = (kitaev16One ν₁, kitaev16One ν₂) then 1 else 0
  rw [h1.2.2.1 y1, h2.2.2.1 y2]; simp only [Prod.mk.injEq]
  by_cases hy1 : y1 = kitaev16One ν₁ <;> by_cases hy2 : y2 = kitaev16One ν₂ <;> simp [hy1, hy2]

/-- `ℤ₂` fermion-parity sector: `true` for NS (`{1, ψ}`), `false` for R-vortices (`{v₁, v₂}` or `{σ}`). -/
def isNS : (p : Bool) → KitaevParityObj p → Bool
  | true, .one => true | true, .psi => true | true, .v1 => false | true, .v2 => false
  | false, .one => true | false, .psi => true | false, .sigma => false

/-- Deconfined (local) objects in `ℳ_{ν₁} ⊠ ℳ_{ν₂}`: trivial monodromy `S_{x, b} = S_{1, x}` with `b = (ψ₁, ψ₂)`. -/
def IsLocalAux (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) (x : ProdParityObj p₁ p₂) : Prop :=
  prodSAux p₁ p₂ ν₁ ν₂ x (prodBosonAux p₁ p₂) = prodSAux p₁ p₂ ν₁ ν₂ (prodOneAux p₁ p₂) x

abbrev IsLocal (ν₁ ν₂ : ZMod 16) (x : ProdObj ν₁ ν₂) : Prop :=
  IsLocalAux (isEven16 ν₁) (isEven16 ν₂) ν₁ ν₂ x

private lemma s_psi_eq_sign (p : Bool) (ν : ZMod 16) (a : KitaevParityObj p) :
    kitaev16SAux p ν a (kitaev16PsiAux p) =
      (if isNS p a then (1 : ℂ) else -1) * kitaev16SAux p ν (kitaev16OneAux p) a := by
  cases p
  · cases a <;> simp [kitaev16SAux, kitaev16PsiAux, kitaev16OneAux, isNS, oddS_eval]
  · cases a <;> simp [kitaev16SAux, kitaev16PsiAux, kitaev16OneAux, isNS, evenS_eval]

private lemma s_one_ne_zero (p : Bool) (ν : ZMod 16) (a : KitaevParityObj p) :
    kitaev16SAux p ν (kitaev16OneAux p) a ≠ 0 := by
  have h2 := sqrt2_ne_zero_C
  cases p
  · cases a <;> simp [kitaev16SAux, kitaev16OneAux, oddS_eval, h2]
  · cases a <;> simp [kitaev16SAux, kitaev16OneAux, evenS_eval]

/-- Local (deconfined) objects are precisely same-sector pairs (`NS × NS` and `R × R`). -/
theorem isLocalAux_iff (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) (x : ProdParityObj p₁ p₂) :
    IsLocalAux p₁ p₂ ν₁ ν₂ x ↔ isNS p₁ x.1 = isNS p₂ x.2 := by
  unfold IsLocalAux prodSAux prodBosonAux prodOneAux
  simp only [Matrix.of_apply, s_psi_eq_sign]
  have hne : kitaev16SAux p₁ ν₁ (kitaev16OneAux p₁) x.1 *
      kitaev16SAux p₂ ν₂ (kitaev16OneAux p₂) x.2 ≠ 0 :=
    mul_ne_zero (s_one_ne_zero p₁ ν₁ x.1) (s_one_ne_zero p₂ ν₂ x.2)
  rw [show (if isNS p₁ x.1 = true then (1 : ℂ) else -1) * kitaev16SAux p₁ ν₁ (kitaev16OneAux p₁) x.1 *
      ((if isNS p₂ x.2 = true then (1 : ℂ) else -1) * kitaev16SAux p₂ ν₂ (kitaev16OneAux p₂) x.2) =
      ((if isNS p₁ x.1 = true then (1 : ℂ) else -1) * (if isNS p₂ x.2 = true then (1 : ℂ) else -1)) *
        (kitaev16SAux p₁ ν₁ (kitaev16OneAux p₁) x.1 * kitaev16SAux p₂ ν₂ (kitaev16OneAux p₂) x.2) by ring]
  constructor
  · intro h
    have h1 : (if isNS p₁ x.1 = true then (1 : ℂ) else -1) * (if isNS p₂ x.2 = true then (1 : ℂ) else -1) = 1 :=
      mul_right_cancel₀ hne (by simpa using h)
    cases h1' : isNS p₁ x.1 <;> cases h2' : isNS p₂ x.2 <;> simp [h1', h2'] at h1 ⊢ <;> norm_num at h1
  · intro h; rw [h]; cases isNS p₂ x.2 <;> simp

/-- Fusion action of the transparent fermion `ψ` on `ℳ_ν` and of the condensed boson `b = (ψ₁, ψ₂)` on `ℳ_{ν₁} ⊠ ℳ_{ν₂}`. -/
def psiActAux : (p : Bool) → KitaevParityObj p → KitaevParityObj p
  | true, .one => .psi | true, .psi => .one | true, .v1 => .v2 | true, .v2 => .v1
  | false, .one => .psi | false, .psi => .one | false, .sigma => .sigma

def bosonActAux (p₁ p₂ : Bool) (x : ProdParityObj p₁ p₂) : ProdParityObj p₁ p₂ :=
  (psiActAux p₁ x.1, psiActAux p₂ x.2)
abbrev bosonAct (ν₁ ν₂ : ZMod 16) := bosonActAux (isEven16 ν₁) (isEven16 ν₂)

lemma psiActAux_involutive (p : Bool) (a : KitaevParityObj p) : psiActAux p (psiActAux p a) = a := by cases p <;> cases a <;> rfl
lemma bosonActAux_involutive (p₁ p₂ : Bool) (x : ProdParityObj p₁ p₂) : bosonActAux p₁ p₂ (bosonActAux p₁ p₂ x) = x :=
  Prod.ext (psiActAux_involutive p₁ x.1) (psiActAux_involutive p₂ x.2)
lemma psiActAux_isNS (p : Bool) (a : KitaevParityObj p) : isNS p (psiActAux p a) = isNS p a := by cases p <;> cases a <;> rfl
lemma psiActAux_dim (p : Bool) (a : KitaevParityObj p) : kitaev16DimAux p (psiActAux p a) = kitaev16DimAux p a := by cases p <;> cases a <;> rfl
lemma psiActAux_twist (p : Bool) (ν : ZMod 16) (a : KitaevParityObj p) :
    kitaev16TwistAux p ν (psiActAux p a) = (if isNS p a then (-1 : ℂ) else 1) * kitaev16TwistAux p ν a := by
  cases p <;> cases a <;> simp [psiActAux, kitaev16TwistAux, evenTwist, oddTwist, isNS]
lemma psiActAux_S (p : Bool) (ν : ZMod 16) (a b : KitaevParityObj p) :
    kitaev16SAux p ν (psiActAux p a) b = (if isNS p b then (1 : ℂ) else -1) * kitaev16SAux p ν a b := by
  cases p <;> cases a <;> cases b <;> simp [psiActAux, kitaev16SAux, evenS_eval, oddS_eval, isNS]

/-- `bosonAct` is exact fusion with `b = (ψ₁, ψ₂)`, preserves `Local`, `dim`, `twist`, and `S` on local objects,
and fixes `x` iff both factors are odd and `x = (σ, σ)`. -/
theorem bosonAct_spec (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) (x y : ProdParityObj p₁ p₂) :
    (prodNAux p₁ p₂ ν₁ ν₂ x (prodBosonAux p₁ p₂) y = if y = bosonActAux p₁ p₂ x then 1 else 0) ∧
    (prodDimAux p₁ p₂ (bosonActAux p₁ p₂ x) = prodDimAux p₁ p₂ x) ∧
    (isNS p₁ x.1 = isNS p₂ x.2 → prodTwistAux p₁ p₂ ν₁ ν₂ (bosonActAux p₁ p₂ x) = prodTwistAux p₁ p₂ ν₁ ν₂ x) ∧
    (isNS p₁ y.1 = isNS p₂ y.2 → prodSAux p₁ p₂ ν₁ ν₂ (bosonActAux p₁ p₂ x) y = prodSAux p₁ p₂ ν₁ ν₂ x y) ∧
    (isNS p₁ x.1 = isNS p₂ x.2 → prodSAux p₁ p₂ ν₁ ν₂ x (bosonActAux p₁ p₂ y) = prodSAux p₁ p₂ ν₁ ν₂ x y) := by
  have hN1 : ∀ (p : Bool) (ν : ZMod 16) (a c : KitaevParityObj p),
      kitaev16NAux p ν a (kitaev16PsiAux p) c = if c = psiActAux p a then 1 else 0 := by
    intro p ν a c; cases p
    · cases a <;> cases c <;> simp [kitaev16NAux, kitaev16PsiAux, psiActAux, oddN]
    · cases a <;> cases c <;>
        simp [kitaev16NAux, kitaev16PsiAux, psiActAux, evenN, evenMul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold prodNAux prodBosonAux bosonActAux
    rw [hN1 p₁ ν₁ x.1 y.1, hN1 p₂ ν₂ x.2 y.2]
    rcases y with ⟨y1, y2⟩; simp only [Prod.mk.injEq]
    by_cases h1 : y1 = psiActAux p₁ x.1 <;> by_cases h2 : y2 = psiActAux p₂ x.2 <;> simp [h1, h2]
  · simp [prodDimAux, bosonActAux, psiActAux_dim]
  · intro hx; unfold prodTwistAux bosonActAux
    rw [psiActAux_twist, psiActAux_twist, hx]
    cases isNS p₂ x.2 <;> simp
  · intro hy; unfold prodSAux bosonActAux
    simp only [Matrix.of_apply, psiActAux_S, hy]
    cases isNS p₂ y.2 <;> simp
  · intro hx; unfold prodSAux bosonActAux; simp only [Matrix.of_apply]
    have hsym : ∀ (p : Bool) (ν : ZMod 16) (a b : KitaevParityObj p),
        kitaev16SAux p ν a b = kitaev16SAux p ν b a := fun p ν a b => by
      cases p
      · exact congrFun (congrFun (oddS_symm ν) b) a
      · exact congrFun (congrFun (evenS_symm ν) b) a
    rw [hsym p₁ ν₁ x.1 (psiActAux p₁ y.1), hsym p₂ ν₂ x.2 (psiActAux p₂ y.2),
      psiActAux_S, psiActAux_S, hx, hsym p₁ ν₁ y.1 x.1, hsym p₂ ν₂ y.2 x.2]
    cases isNS p₂ x.2 <;> simp

/-! ### 2. Condensation Quotient, Fixed-Point Splitting, Uniqueness, & Stacking `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂} ≃ ℳ_{ν₁ + ν₂}` -/

/-- Local (deconfined) simple objects of `ℳ_{ν₁} ⊠ ℳ_{ν₂}` (`8`, `6`, `6`, or `5` objects). -/
abbrev LocalObjAux (p₁ p₂ : Bool) : Type := { x : ProdParityObj p₁ p₂ // isNS p₁ x.1 = isNS p₂ x.2 }

theorem localObj_card (p₁ p₂ : Bool) :
    Fintype.card (LocalObjAux p₁ p₂) =
      match p₁, p₂ with | true, true => 8 | true, false => 6 | false, true => 6 | false, false => 5 := by
  cases p₁ <;> cases p₂ <;> decide

/-- Condensation equivalence relation `x ≈ y ↔ y = x ∨ y = b ⊗ x` on local objects. -/
def condSetoid (p₁ p₂ : Bool) : Setoid (LocalObjAux p₁ p₂) where
  r x y := y.1 = x.1 ∨ y.1 = bosonActAux p₁ p₂ x.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {x y} h => by
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, bosonActAux_involutive])
      trans := fun {x y z} hxy hyz => by
        rcases hxy with h1 | h1 <;> rcases hyz with h2 | h2
        · exact Or.inl (h2.trans h1)
        · exact Or.inr (by rw [h2, h1])
        · exact Or.inr (h2.trans h1)
        · exact Or.inl (by rw [h2, h1, bosonActAux_involutive]) }

instance (p₁ p₂ : Bool) : DecidableRel (condSetoid p₁ p₂).r :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Quotient of local objects by `b = (ψ₁, ψ₂)`-fusion orbits. -/
abbrev CondOrbitAux (p₁ p₂ : Bool) : Type := Quotient (condSetoid p₁ p₂)

/-- Fixed-point detector on `b`-orbits: `true` iff `b ⊗ x = x` (precisely `[(σ₁, σ₂)]` for `odd × odd`). -/
def isFixedOrbitAux (p₁ p₂ : Bool) : CondOrbitAux p₁ p₂ → Bool :=
  Quotient.lift (fun x => decide (bosonActAux p₁ p₂ x.1 = x.1)) fun x y hxy => by
    rcases hxy with h | h
    · have : y = x := Subtype.ext h; subst this; rfl
    · have h1 : bosonActAux p₁ p₂ y.1 = x.1 := by rw [h, bosonActAux_involutive]
      by_cases hx : bosonActAux p₁ p₂ x.1 = x.1
      · have hy : bosonActAux p₁ p₂ y.1 = y.1 := by rw [h1, h, hx]
        simp [hx, hy]
      · have hy : bosonActAux p₁ p₂ y.1 ≠ y.1 := fun heq => hx (by rw [← h, ← heq, h1])
        simp [hx, hy]

/-- Simple objects of the fermion-condensed product `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂}`:
each free `b`-orbit gives one object `(q, true)`, and each fixed-point orbit splits into two `(q, true)` and `(q, false)`. -/
abbrev CondensedObjAux (p₁ p₂ : Bool) : Type :=
  { q : CondOrbitAux p₁ p₂ × Bool // q.2 = true ∨ isFixedOrbitAux p₁ p₂ q.1 = true }

abbrev CondensedObj (ν₁ ν₂ : ZMod 16) : Type := CondensedObjAux (isEven16 ν₁) (isEven16 ν₂)

private def mkCond (p₁ p₂ : Bool) (x : ProdParityObj p₁ p₂) (hx : isNS p₁ x.1 = isNS p₂ x.2)
    (s : Bool) (hs : s = true ∨ isFixedOrbitAux p₁ p₂ (Quotient.mk (condSetoid p₁ p₂) ⟨x, hx⟩) = true) :
    CondensedObjAux p₁ p₂ := ⟨(Quotient.mk (condSetoid p₁ p₂) ⟨x, hx⟩, s), hs⟩

/-- Vacuum object `[(1, 1)]` of `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂}`. -/
def condOneAux (p₁ p₂ : Bool) : CondensedObjAux p₁ p₂ :=
  mkCond p₁ p₂ (prodOneAux p₁ p₂) (by cases p₁ <;> cases p₂ <;> rfl) true (Or.inl rfl)

/-- Quantum dimension of a condensed simple object (`d_x` on free orbits, `d_x / 2` on split fixed points). -/
noncomputable def condDimAux (p₁ p₂ : Bool) (c : CondensedObjAux p₁ p₂) : ℝ :=
  Quotient.liftOn c.1.1
    (fun x => if bosonActAux p₁ p₂ x.1 = x.1 then prodDimAux p₁ p₂ x.1 / 2 else prodDimAux p₁ p₂ x.1)
    fun x y hxy => by
      have hdim := (bosonAct_spec p₁ p₂ 0 0 x.1 x.1).2.1
      rcases hxy with h | h
      · have : y = x := Subtype.ext h; subst this; rfl
      · have hfix : (bosonActAux p₁ p₂ y.1 = y.1) ↔ (bosonActAux p₁ p₂ x.1 = x.1) := by
          rw [h, bosonActAux_involutive]; exact ⟨Eq.symm, Eq.symm⟩
        by_cases hx : bosonActAux p₁ p₂ x.1 = x.1
        · rw [if_pos hx, if_pos (hfix.mpr hx), h, hdim]
        · rw [if_neg hx, if_neg (mt hfix.mp hx), h, hdim]

/-- Topological spin `θ` descended from `ℳ_{ν₁} ⊠ ℳ_{ν₂}` to `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂}`. -/
noncomputable def condTwistAux (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) (c : CondensedObjAux p₁ p₂) : ℂ :=
  Quotient.liftOn c.1.1 (fun x => prodTwistAux p₁ p₂ ν₁ ν₂ x.1) fun x y hxy => by
    rcases hxy with h | h
    · simp [h]
    · rw [h]; exact ((bosonAct_spec p₁ p₂ ν₁ ν₂ x.1 x.1).2.2.1 x.2).symm

/-- Modular `S`-matrix of `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂}` from simple-current condensation and fixed-point resolution. -/
noncomputable def condSAux (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) :
    Matrix (CondensedObjAux p₁ p₂) (CondensedObjAux p₁ p₂) ℂ :=
  Matrix.of fun c₁ c₂ =>
    Quotient.liftOn₂ c₁.1.1 c₂.1.1
      (fun x y =>
        if bosonActAux p₁ p₂ x.1 = x.1 then
          if bosonActAux p₁ p₂ y.1 = y.1 then
            (1 / 2 : ℂ) * (prodSAux p₁ p₂ ν₁ ν₂ x.1 y.1 +
              (if c₁.1.2 = c₂.1.2 then (1 : ℂ) else -1) * (prodTwistAux p₁ p₂ ν₁ ν₂ x.1)⁻¹ ^ 2)
          else prodSAux p₁ p₂ ν₁ ν₂ x.1 y.1
        else
          if bosonActAux p₁ p₂ y.1 = y.1 then prodSAux p₁ p₂ ν₁ ν₂ x.1 y.1
          else 2 * prodSAux p₁ p₂ ν₁ ν₂ x.1 y.1)
      fun x₁ y₁ x₂ y₂ hx hy => by
        have hfx : (bosonActAux p₁ p₂ x₂.1 = x₂.1) ↔ (bosonActAux p₁ p₂ x₁.1 = x₁.1) := by
          rcases hx with h | h
          · simp [h]
          · rw [h, bosonActAux_involutive]; exact ⟨Eq.symm, Eq.symm⟩
        have hfy : (bosonActAux p₁ p₂ y₂.1 = y₂.1) ↔ (bosonActAux p₁ p₂ y₁.1 = y₁.1) := by
          rcases hy with h | h
          · simp [h]
          · rw [h, bosonActAux_involutive]; exact ⟨Eq.symm, Eq.symm⟩
        have ht : prodTwistAux p₁ p₂ ν₁ ν₂ x₂.1 = prodTwistAux p₁ p₂ ν₁ ν₂ x₁.1 := by
          rcases hx with h | h; · simp [h]
          · rw [h]; exact (bosonAct_spec p₁ p₂ ν₁ ν₂ x₁.1 x₁.1).2.2.1 x₁.2
        have hS1 : prodSAux p₁ p₂ ν₁ ν₂ x₂.1 y₁.1 = prodSAux p₁ p₂ ν₁ ν₂ x₁.1 y₁.1 := by
          rcases hx with h | h; · simp [h]
          · rw [h]; exact (bosonAct_spec p₁ p₂ ν₁ ν₂ x₁.1 y₁.1).2.2.2.1 y₁.2
        have hS2 : prodSAux p₁ p₂ ν₁ ν₂ x₂.1 y₂.1 = prodSAux p₁ p₂ ν₁ ν₂ x₂.1 y₁.1 := by
          rcases hy with h | h; · simp [h]
          · rw [h]; exact (bosonAct_spec p₁ p₂ ν₁ ν₂ x₂.1 y₁.1).2.2.2.2 x₂.2
        simp only [hfx, hfy, ht, hS2, hS1]

noncomputable abbrev condDim (ν₁ ν₂ : ZMod 16) := condDimAux (isEven16 ν₁) (isEven16 ν₂)
noncomputable abbrev condTwist (ν₁ ν₂ : ZMod 16) := condTwistAux (isEven16 ν₁) (isEven16 ν₂) ν₁ ν₂
noncomputable abbrev condS (ν₁ ν₂ : ZMod 16) := condSAux (isEven16 ν₁) (isEven16 ν₂) ν₁ ν₂
noncomputable abbrev condT (ν₁ ν₂ : ZMod 16) : Matrix (CondensedObj ν₁ ν₂) (CondensedObj ν₁ ν₂) ℂ :=
  Matrix.diagonal (condTwist ν₁ ν₂)
abbrev condOne (ν₁ ν₂ : ZMod 16) := condOneAux (isEven16 ν₁) (isEven16 ν₂)

/-- Verlinde fusion coefficients of the condensed theory `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂}`. -/
noncomputable def condVerlinde (ν₁ ν₂ : ZMod 16) (a b c : CondensedObj ν₁ ν₂) : ℂ :=
  ∑ x : CondensedObj ν₁ ν₂,
    condS ν₁ ν₂ a x * condS ν₁ ν₂ b x * star (condS ν₁ ν₂ c x) / condS ν₁ ν₂ (condOne ν₁ ν₂) x

/-- **Uniqueness of the Fixed-Point `S`-Matrix Resolution:** For the split fixed point
`(σ₁, σ₂) ↦ v_+ ⊕ v_-` with spin `α = θ_{σ₁} θ_{σ₂} ≠ 0`, any symmetric unitary modular `S`-matrix
extending the free-orbit rows `{1, ψ}` and satisfying `(S T)³ = α S²` has the unique vortex block
`S_{v_+, v_+} = S_{v_-, v_-} = (1/2) α⁻²` and `S_{v_+, v_-} = -(1/2) α⁻²`. -/
theorem fixed_point_S_block_unique {α : ℂ} (hα : α ≠ 0) (a b c : ℂ) :
    let S : Matrix EvenAnyon EvenAnyon ℂ := Matrix.of fun i j => (1 / 2 : ℂ) *
      match i, j with
      | .one, _ | _, .one | .psi, .psi => 1
      | .psi, .v1 | .psi, .v2 | .v1, .psi | .v2, .psi => -1
      | .v1, .v1 => a | .v1, .v2 | .v2, .v1 => b | .v2, .v2 => c
    let T : Matrix EvenAnyon EvenAnyon ℂ := Matrix.diagonal fun i =>
      match i with | .one => 1 | .psi => -1 | .v1 => α | .v2 => α
    Sᴴ * S = 1 → (S * T) ^ 3 = α • (S * S) → a = α⁻¹ ^ 2 ∧ b = -(α⁻¹ ^ 2) ∧ c = α⁻¹ ^ 2 := by
  intro S T hU hST3
  have h01 : (Sᴴ * S) .one .v1 = 0 := by rw [hU]; rfl
  have h02 : (Sᴴ * S) .one .v2 = 0 := by rw [hU]; rfl
  have h11 : (Sᴴ * S) .v1 .v1 = 1 := by rw [hU]; rfl
  simp only [Matrix.mul_apply, sum_evenAnyon, Matrix.conjTranspose_apply, S, Matrix.of_apply,
    star_mul', star_div₀, star_one, star_ofNat, star_neg] at h01 h02 h11
  have hb : b = -a := by linear_combination 4 * h01
  have hc : c = a := by linear_combination 4 * h02 - 4 * h01
  rw [hb] at h11
  have ha0 : a ≠ 0 := by intro h0; rw [h0] at h11; simp at h11; norm_num at h11
  have h3 := congrFun (congrFun hST3 .v1) .v1
  rw [pow_succ, pow_two] at h3
  simp only [Matrix.mul_apply, sum_evenAnyon, Matrix.smul_apply, smul_eq_mul, S, T,
    Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, reduceCtorEq, mul_zero, add_zero, zero_add,
    hb, hc] at h3
  have heq : a ^ 2 * α * (a * α ^ 2 - 1) = 0 := by linear_combination 2 * h3
  have hfac : a * α ^ 2 - 1 = 0 :=
    (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (pow_ne_zero 2 ha0) hα)
  have ha : a = α⁻¹ ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hα)
    rw [show α⁻¹ ^ 2 * α ^ 2 = 1 by field_simp [hα]]; linear_combination hfac
  exact ⟨ha, by rw [hb, ha], by rw [hc, ha]⟩

/-- Canonical classification map from local pairs + split bit to `KitaevParityObj (p₁ == p₂)`. -/
private def condToObjLocal : (p₁ p₂ : Bool) → LocalObjAux p₁ p₂ → Bool → KitaevParityObj (p₁ == p₂)
  | true, true, ⟨(.one, .one), _⟩, _ | true, true, ⟨(.psi, .psi), _⟩, _ => .one
  | true, true, ⟨(.one, .psi), _⟩, _ | true, true, ⟨(.psi, .one), _⟩, _ => .psi
  | true, true, ⟨(.v1, .v1), _⟩, _ | true, true, ⟨(.v2, .v2), _⟩, _ => .v1
  | true, true, ⟨(.v1, .v2), _⟩, _ | true, true, ⟨(.v2, .v1), _⟩, _ => .v2
  | true, false, ⟨(.one, .one), _⟩, _ | true, false, ⟨(.psi, .psi), _⟩, _ => .one
  | true, false, ⟨(.one, .psi), _⟩, _ | true, false, ⟨(.psi, .one), _⟩, _ => .psi
  | true, false, ⟨(.v1, .sigma), _⟩, _ | true, false, ⟨(.v2, .sigma), _⟩, _ => .sigma
  | false, true, ⟨(.one, .one), _⟩, _ | false, true, ⟨(.psi, .psi), _⟩, _ => .one
  | false, true, ⟨(.one, .psi), _⟩, _ | false, true, ⟨(.psi, .one), _⟩, _ => .psi
  | false, true, ⟨(.sigma, .v1), _⟩, _ | false, true, ⟨(.sigma, .v2), _⟩, _ => .sigma
  | false, false, ⟨(.one, .one), _⟩, _ | false, false, ⟨(.psi, .psi), _⟩, _ => .one
  | false, false, ⟨(.one, .psi), _⟩, _ | false, false, ⟨(.psi, .one), _⟩, _ => .psi
  | false, false, ⟨(.sigma, .sigma), _⟩, true => .v1
  | false, false, ⟨(.sigma, .sigma), _⟩, false => .v2

private def objToCondAux : (p₁ p₂ : Bool) → KitaevParityObj (p₁ == p₂) → CondensedObjAux p₁ p₂
  | true, true, .one => mkCond true true (.one, .one) rfl true (Or.inl rfl)
  | true, true, .psi => mkCond true true (.one, .psi) rfl true (Or.inl rfl)
  | true, true, .v1 => mkCond true true (.v1, .v1) rfl true (Or.inl rfl)
  | true, true, .v2 => mkCond true true (.v1, .v2) rfl true (Or.inl rfl)
  | true, false, .one => mkCond true false (.one, .one) rfl true (Or.inl rfl)
  | true, false, .psi => mkCond true false (.one, .psi) rfl true (Or.inl rfl)
  | true, false, .sigma => mkCond true false (.v1, .sigma) rfl true (Or.inl rfl)
  | false, true, .one => mkCond false true (.one, .one) rfl true (Or.inl rfl)
  | false, true, .psi => mkCond false true (.one, .psi) rfl true (Or.inl rfl)
  | false, true, .sigma => mkCond false true (.sigma, .v1) rfl true (Or.inl rfl)
  | false, false, .one => mkCond false false (.one, .one) rfl true (Or.inl rfl)
  | false, false, .psi => mkCond false false (.one, .psi) rfl true (Or.inl rfl)
  | false, false, .v1 => mkCond false false (.sigma, .sigma) rfl true (Or.inl rfl)
  | false, false, .v2 => mkCond false false (.sigma, .sigma) rfl false (Or.inr rfl)

/-- Canonical bijection `CondensedObjAux p₁ p₂ ≃ KitaevParityObj (p₁ == p₂)`. -/
def condEquivAux (p₁ p₂ : Bool) : CondensedObjAux p₁ p₂ ≃ KitaevParityObj (p₁ == p₂) where
  toFun c := Quotient.liftOn c.1.1 (fun x => condToObjLocal p₁ p₂ x c.1.2) fun x y hxy => by
    rcases hxy with h | h
    · have : y = x := Subtype.ext h; subst this; rfl
    · have hy : y = ⟨bosonActAux p₁ p₂ x.1, by
          have := x.2; simpa [bosonActAux, psiActAux_isNS] using this⟩ := Subtype.ext h
      subst hy; rcases x with ⟨⟨x1, x2⟩, hx⟩
      cases p₁ <;> cases p₂ <;> cases x1 <;> cases x2 <;>
        (try simp [isNS] at hx) <;> cases c.1.2 <;> rfl
  invFun := objToCondAux p₁ p₂
  left_inv c := by
    rcases c with ⟨⟨q, s⟩, hs⟩
    revert hs
    refine Quotient.inductionOn q fun x hs => ?_
    rcases x with ⟨⟨x1, x2⟩, hx⟩
    cases p₁ <;> cases p₂ <;> cases x1 <;> cases x2 <;> (try simp [isNS] at hx) <;>
      cases s <;> (try simp [isFixedOrbitAux, bosonActAux, psiActAux] at hs) <;>
      apply Subtype.ext <;> apply Prod.ext <;>
      first | rfl | (exact Quotient.sound (Or.inr rfl))
  right_inv a := by cases p₁ <;> cases p₂ <;> cases a <;> rfl

/-- Canonical equivalence `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂} ≃ ℳ_{ν₁ + ν₂}` on simple objects for all `ν₁, ν₂ : ZMod 16`. -/
def condEquiv (ν₁ ν₂ : ZMod 16) : CondensedObj ν₁ ν₂ ≃ KitaevObj (ν₁ + ν₂) :=
  (condEquivAux (isEven16 ν₁) (isEven16 ν₂)).trans
    (Equiv.cast (congrArg KitaevParityObj (isEven16_add ν₁ ν₂).symm))

private lemma cond_data_aux (p₁ p₂ : Bool) (ν₁ ν₂ : ZMod 16) :
    (∀ a : KitaevParityObj (p₁ == p₂),
      condDimAux p₁ p₂ ((condEquivAux p₁ p₂).symm a) = kitaev16DimAux (p₁ == p₂) a) ∧
    (∀ a : KitaevParityObj (p₁ == p₂),
      condTwistAux p₁ p₂ ν₁ ν₂ ((condEquivAux p₁ p₂).symm a) = kitaev16TwistAux (p₁ == p₂) (ν₁ + ν₂) a) ∧
    (∀ a b : KitaevParityObj (p₁ == p₂),
      condSAux p₁ p₂ ν₁ ν₂ ((condEquivAux p₁ p₂).symm a) ((condEquivAux p₁ p₂).symm b) =
        kitaev16SAux (p₁ == p₂) (ν₁ + ν₂) a b) ∧
    (condEquivAux p₁ p₂).symm (kitaev16OneAux (p₁ == p₂)) = condOneAux p₁ p₂ := by
  have hzadd : zeta16Pow (ν₁ + ν₂) = zeta16Pow ν₁ * zeta16Pow ν₂ := zeta16Pow_add ν₁ ν₂
  have hzinv : (zeta16Pow (ν₁ + ν₂))⁻¹ ^ 2 = (zeta16Pow ν₁)⁻¹ ^ 2 * (zeta16Pow ν₂)⁻¹ ^ 2 := by
    rw [hzadd, mul_inv, mul_pow]
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by rw [← sq, sqrt2_sq_C]
  have hsq2R : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq, sqrt2_sq]
  cases p₁ <;> cases p₂
  · change (∀ a : EvenAnyon, condDimAux false false ((condEquivAux false false).symm a) = evenDim a) ∧
      (∀ a : EvenAnyon, condTwistAux false false ν₁ ν₂ ((condEquivAux false false).symm a) = evenTwist (ν₁ + ν₂) a) ∧
      (∀ a b : EvenAnyon, condSAux false false ν₁ ν₂ ((condEquivAux false false).symm a) ((condEquivAux false false).symm b) = evenS (ν₁ + ν₂) a b) ∧
      (condEquivAux false false).symm .one = condOneAux false false
    refine ⟨fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condDimAux, prodDimAux, bosonActAux, psiActAux, kitaev16DimAux, oddDim, evenDim, hsq2R],
      fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condTwistAux, prodTwistAux, kitaev16TwistAux, oddTwist, evenTwist, hzadd],
      fun a b => by cases a <;> cases b <;>
        simp only [condEquivAux, Equiv.coe_fn_symm_mk, objToCondAux, mkCond, condSAux, Matrix.of_apply,
          Quotient.liftOn₂_mk, prodSAux, prodTwistAux, bosonActAux, psiActAux, kitaev16SAux,
          kitaev16TwistAux, oddS_eval, evenS_eval, oddTwist, reduceCtorEq, Prod.mk.injEq, and_self,
          ↓reduceIte, Bool.false_eq_true, hzadd] <;>
        first | ring1 | linear_combination (1 / 4 : ℂ) * hsq2 | linear_combination -(1 / 4 : ℂ) * hsq2, rfl⟩
  · change (∀ a : OddAnyon, condDimAux false true ((condEquivAux false true).symm a) = oddDim a) ∧
      (∀ a : OddAnyon, condTwistAux false true ν₁ ν₂ ((condEquivAux false true).symm a) = oddTwist (ν₁ + ν₂) a) ∧
      (∀ a b : OddAnyon, condSAux false true ν₁ ν₂ ((condEquivAux false true).symm a) ((condEquivAux false true).symm b) = oddS (ν₁ + ν₂) a b) ∧
      (condEquivAux false true).symm .one = condOneAux false true
    refine ⟨fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condDimAux, prodDimAux, bosonActAux, psiActAux, kitaev16DimAux, oddDim, evenDim],
      fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condTwistAux, prodTwistAux, kitaev16TwistAux, oddTwist, evenTwist, hzadd],
      fun a b => by cases a <;> cases b <;>
        simp only [condEquivAux, Equiv.coe_fn_symm_mk, objToCondAux, mkCond, condSAux, Matrix.of_apply,
          Quotient.liftOn₂_mk, prodSAux, bosonActAux, psiActAux, kitaev16SAux, oddS_eval, evenS_eval,
          reduceCtorEq, Prod.mk.injEq, and_self, and_false, ↓reduceIte] <;> ring, rfl⟩
  · change (∀ a : OddAnyon, condDimAux true false ((condEquivAux true false).symm a) = oddDim a) ∧
      (∀ a : OddAnyon, condTwistAux true false ν₁ ν₂ ((condEquivAux true false).symm a) = oddTwist (ν₁ + ν₂) a) ∧
      (∀ a b : OddAnyon, condSAux true false ν₁ ν₂ ((condEquivAux true false).symm a) ((condEquivAux true false).symm b) = oddS (ν₁ + ν₂) a b) ∧
      (condEquivAux true false).symm .one = condOneAux true false
    refine ⟨fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condDimAux, prodDimAux, bosonActAux, psiActAux, kitaev16DimAux, oddDim, evenDim],
      fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condTwistAux, prodTwistAux, kitaev16TwistAux, oddTwist, evenTwist, hzadd],
      fun a b => by cases a <;> cases b <;>
        simp only [condEquivAux, Equiv.coe_fn_symm_mk, objToCondAux, mkCond, condSAux, Matrix.of_apply,
          Quotient.liftOn₂_mk, prodSAux, bosonActAux, psiActAux, kitaev16SAux, oddS_eval, evenS_eval,
          reduceCtorEq, Prod.mk.injEq, and_self, false_and, ↓reduceIte] <;> ring, rfl⟩
  · change (∀ a : EvenAnyon, condDimAux true true ((condEquivAux true true).symm a) = evenDim a) ∧
      (∀ a : EvenAnyon, condTwistAux true true ν₁ ν₂ ((condEquivAux true true).symm a) = evenTwist (ν₁ + ν₂) a) ∧
      (∀ a b : EvenAnyon, condSAux true true ν₁ ν₂ ((condEquivAux true true).symm a) ((condEquivAux true true).symm b) = evenS (ν₁ + ν₂) a b) ∧
      (condEquivAux true true).symm .one = condOneAux true true
    refine ⟨fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condDimAux, prodDimAux, bosonActAux, psiActAux, kitaev16DimAux, evenDim],
      fun a => by cases a <;> simp [condEquivAux, objToCondAux, mkCond, condTwistAux, prodTwistAux, kitaev16TwistAux, evenTwist, hzadd],
      fun a b => by cases a <;> cases b <;>
        simp only [condEquivAux, Equiv.coe_fn_symm_mk, objToCondAux, mkCond, condSAux, Matrix.of_apply,
          Quotient.liftOn₂_mk, prodSAux, bosonActAux, psiActAux, kitaev16SAux, evenS_eval,
          reduceCtorEq, Prod.mk.injEq, and_self, ↓reduceIte, hzinv] <;> ring, rfl⟩

/-- **Fermion-Condensation Stacking Theorem (`ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂} ≃ ℳ_{ν₁ + ν₂}`):**
For ALL `16 × 16 = 256` pairs `ν₁, ν₂ ∈ ℤ₁₆`, condensing the diagonal boson `b = (ψ₁, ψ₂)` yields
a modular theory with the exact same simple-object count, quantum dimensions, topological spins `T`,
modular `S`-matrix, Verlinde fusion coefficients, and additive chiral phase `ℤ₁₆` as `ℳ_{ν₁ + ν₂}`. -/
theorem kitaev16_fermion_condensation_stacking (ν₁ ν₂ : ZMod 16) :
    Fintype.card (CondensedObj ν₁ ν₂) = Fintype.card (KitaevObj (ν₁ + ν₂)) ∧
    (∀ a : KitaevObj (ν₁ + ν₂), condDim ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) = kitaev16Dim (ν₁ + ν₂) a) ∧
    (∀ a : KitaevObj (ν₁ + ν₂), condTwist ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) = kitaev16Twist (ν₁ + ν₂) a) ∧
    (∀ a b : KitaevObj (ν₁ + ν₂),
      condS ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) ((condEquiv ν₁ ν₂).symm b) = kitaev16S (ν₁ + ν₂) a b) ∧
    (∀ a b c : KitaevObj (ν₁ + ν₂),
      condVerlinde ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) ((condEquiv ν₁ ν₂).symm b) ((condEquiv ν₁ ν₂).symm c) =
        (kitaev16N (ν₁ + ν₂) a b c : ℂ)) ∧
    kitaev16ChiralPhase ν₁ * kitaev16ChiralPhase ν₂ = kitaev16ChiralPhase (ν₁ + ν₂) := by
  have hcast : ∀ (p₁ p₂ p₁₂ : Bool) (h : p₁₂ = (p₁ == p₂)),
      let e : CondensedObjAux p₁ p₂ ≃ KitaevParityObj p₁₂ :=
        (condEquivAux p₁ p₂).trans (Equiv.cast (congrArg KitaevParityObj h.symm))
      (∀ a : KitaevParityObj p₁₂, condDimAux p₁ p₂ (e.symm a) = kitaev16DimAux p₁₂ a) ∧
      (∀ a : KitaevParityObj p₁₂, condTwistAux p₁ p₂ ν₁ ν₂ (e.symm a) = kitaev16TwistAux p₁₂ (ν₁ + ν₂) a) ∧
      (∀ a b : KitaevParityObj p₁₂, condSAux p₁ p₂ ν₁ ν₂ (e.symm a) (e.symm b) = kitaev16SAux p₁₂ (ν₁ + ν₂) a b) ∧
      e.symm (kitaev16OneAux p₁₂) = condOneAux p₁ p₂ := by
    intro p₁ p₂ p₁₂ h; subst h; simpa using cond_data_aux p₁ p₂ ν₁ ν₂
  obtain ⟨hdim, htw, hS, hone⟩ := hcast (isEven16 ν₁) (isEven16 ν₂) (isEven16 (ν₁ + ν₂)) (isEven16_add ν₁ ν₂)
  refine ⟨Fintype.card_congr (condEquiv ν₁ ν₂), hdim, htw, hS, fun a b c => ?_, (zeta16Pow_add ν₁ ν₂).symm⟩
  unfold condVerlinde; rw [← Equiv.sum_comp (condEquiv ν₁ ν₂).symm]
  have hterm : ∀ x : KitaevObj (ν₁ + ν₂),
      condS ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) ((condEquiv ν₁ ν₂).symm x) *
      condS ν₁ ν₂ ((condEquiv ν₁ ν₂).symm b) ((condEquiv ν₁ ν₂).symm x) *
      star (condS ν₁ ν₂ ((condEquiv ν₁ ν₂).symm c) ((condEquiv ν₁ ν₂).symm x)) /
      condS ν₁ ν₂ (condOne ν₁ ν₂) ((condEquiv ν₁ ν₂).symm x) =
      kitaev16S (ν₁ + ν₂) a x * kitaev16S (ν₁ + ν₂) b x * star (kitaev16S (ν₁ + ν₂) c x) /
        kitaev16S (ν₁ + ν₂) (kitaev16One (ν₁ + ν₂)) x := fun x => by
    dsimp only [condS, condOne, condEquiv]
    rw [← hone, hS a x, hS b x, hS c x, hS (kitaev16OneAux (isEven16 (ν₁ + ν₂))) x]
  simp_rw [hterm]; exact kitaev16_verlinde (ν₁ + ν₂) a b c

/-! ### 3. Exact Cross-Library Bridges (`IsingMTC`, Toric Code, `ℝℙ⁴` `Pin⁺`, `ℝℙ⁵` `Spin-ℤ₄`) & Master Theorem -/

/-- Canonical equivalence identifying `ℳ_1` (`OddAnyon`) with `NonGroupMTC.IsingObj`. -/
def kitaev1ToIsing : KitaevObj 1 ≃ NonGroupMTC.IsingObj where
  toFun | .one => .one | .psi => .psi | .sigma => .sigma
  invFun | .one => .one | .psi => .psi | .sigma => .sigma
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

/-- **Exact Bridge to `IsingMTC`:** `ℳ_1` matches `isingN`, `isingDim`, `isingTwist`, `isingS`, `isingT` identically. -/
theorem kitaev16_one_eq_isingMTC :
    (∀ a b c : KitaevObj 1, kitaev16N 1 a b c = NonGroupMTC.isingN (kitaev1ToIsing a) (kitaev1ToIsing b) (kitaev1ToIsing c)) ∧
    (∀ a : KitaevObj 1, kitaev16Dim 1 a = NonGroupMTC.isingDim (kitaev1ToIsing a)) ∧
    (∀ a : KitaevObj 1, kitaev16Twist 1 a = NonGroupMTC.isingTwist (kitaev1ToIsing a)) ∧
    (∀ a b : KitaevObj 1, kitaev16S 1 a b = NonGroupMTC.isingS (kitaev1ToIsing a) (kitaev1ToIsing b)) ∧
    (∀ a b : KitaevObj 1, kitaev16T 1 a b = NonGroupMTC.isingT (kitaev1ToIsing a) (kitaev1ToIsing b)) := by
  refine ⟨fun a b c => by cases a <;> cases b <;> cases c <;> rfl,
    fun a => by cases a <;> rfl,
    fun a => by change oddTwist 1 a = NonGroupMTC.isingTwist (kitaev1ToIsing a)
                cases a <;> simp [oddTwist, NonGroupMTC.isingTwist, kitaev1ToIsing, zeta16Pow_one],
    fun a b => by change oddS 1 a b = NonGroupMTC.isingS (kitaev1ToIsing a) (kitaev1ToIsing b)
                  cases a <;> cases b <;> simp [oddS_eval, NonGroupMTC.isingS_eval, kitaev1ToIsing],
    fun a b => by change oddT 1 a b = NonGroupMTC.isingT (kitaev1ToIsing a) (kitaev1ToIsing b)
                  cases a <;> cases b <;>
                    simp [oddT, NonGroupMTC.isingT, oddTwist, NonGroupMTC.isingTwist,
                      kitaev1ToIsing, zeta16Pow_one]⟩

/-- **Exact Toric Code Summary (`ν = 0`):** 4 Abelian anyons, `ℤ₂ × ℤ₂` fusion, spins `(1, -1, 1, 1)`,
standard Toric Code `S`-matrix, and exactly two distinct bosonic Lagrangian boundaries `1 ⊕ v₁`, `1 ⊕ v₂`. -/
theorem kitaev16_zero_toric_code :
    Fintype.card (KitaevObj 0) = 4 ∧
    (∀ a b : EvenAnyon, evenToZ2xZ2 (evenMul true a b) = evenToZ2xZ2 a + evenToZ2xZ2 b) ∧
    (kitaev16Twist 0 (.one : EvenAnyon) = 1 ∧ kitaev16Twist 0 (.psi : EvenAnyon) = -1 ∧
      kitaev16Twist 0 (.v1 : EvenAnyon) = 1 ∧ kitaev16Twist 0 (.v2 : EvenAnyon) = 1) ∧
    (∀ v : KitaevObj 0 → ℕ, IsLagrangian16 0 v ↔ v = toricElectricBoundary ∨ v = toricMagneticBoundary) ∧
    toricElectricBoundary ≠ toricMagneticBoundary :=
  ⟨by decide, fun a b => (evenMul_group_isomorphisms a b).1,
    ⟨rfl, rfl, zeta16Pow_zero, zeta16Pow_zero⟩, kitaev16_zero_lagrangian_classify,
    fun h => by have := congrFun h .v1; simp [toricElectricBoundary, toricMagneticBoundary] at this⟩

/-- **Exact `ℤ₁₆` Anomaly-Inflow Bridge to 4D `ℝℙ⁴` `Pin⁺` and 5D `ℝℙ⁵` `Spin-ℤ₄` Dirac `η`-Invariants:**
For every `ν : ZMod 16`, the 2+1D chiral central charge phase `exp(2πi ν / 16)` equals the 4D `ℝℙ⁴` `Pin⁺`
Dai–Freed phase `rp4PinPlusDaiFreedPhase ν` identically and equals the conjugate (orientation-reversed)
5D `ℝℙ⁵` `Spin-ℤ₄` Dai–Freed phase `rp5DaiFreedPhase (-ν)` = `star (rp5DaiFreedPhase ν)`. -/
theorem kitaev16_chiral_phase_eq_rp4_and_rp5 (ν : ZMod 16) :
    kitaev16ChiralPhase ν = Topology.RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase (ν.val : ℤ) ∧
    kitaev16ChiralPhase ν = Topology.SmithCascadePin.rp5DaiFreedPhase (-(ν.val : ℤ)) ∧
    star (kitaev16ChiralPhase ν) = Topology.SmithCascadePin.rp5DaiFreedPhase (ν.val : ℤ) ∧
    star (kitaev16ChiralPhase ν) = Complex.exp (2 * Real.pi * Complex.I * (Topology.wwwDaiFreedPhase ν.val : ℂ)) ∧
    (kitaev16ChiralPhase ν = 1 ↔ ν = 0) ∧
    (Topology.RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase (ν.val : ℤ) = 1 ↔ ν = 0) ∧
    (Topology.SmithCascadePin.rp5DaiFreedPhase (ν.val : ℤ) = 1 ↔ ν = 0) := by
  have hrp4 : kitaev16ChiralPhase ν = Topology.RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase (ν.val : ℤ) := by
    unfold kitaev16ChiralPhase zeta16Pow Topology.RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase
    rw [Topology.RP4PinPlusDiracEta.etaPinPlusRP4_eq]; congr 1; push_cast; ring
  have hrp5_neg : kitaev16ChiralPhase ν = Topology.SmithCascadePin.rp5DaiFreedPhase (-(ν.val : ℤ)) := by
    unfold kitaev16ChiralPhase zeta16Pow Topology.SmithCascadePin.rp5DaiFreedPhase
    rw [Topology.etaDaiFreedRP5_eq]; congr 1; push_cast; ring
  have hrp5_star : star (kitaev16ChiralPhase ν) = Topology.SmithCascadePin.rp5DaiFreedPhase (ν.val : ℤ) := by
    rw [kitaev16ChiralPhase, zeta16Pow_star, zeta16Pow, ← Complex.exp_neg,
      Topology.SmithCascadePin.rp5DaiFreedPhase, Topology.etaDaiFreedRP5_eq]
    congr 1; push_cast; ring
  have hwww : star (kitaev16ChiralPhase ν) = Complex.exp (2 * Real.pi * Complex.I * (Topology.wwwDaiFreedPhase ν.val : ℂ)) := by
    rw [hrp5_star, Topology.SmithCascadePin.rp5DaiFreedPhase, Topology.wwwDaiFreedPhase]
    congr 1; push_cast; ring
  have h0 : kitaev16ChiralPhase ν = 1 ↔ ν = 0 := zeta16Pow_eq_one_iff ν
  have h0_rp4 : Topology.RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase (ν.val : ℤ) = 1 ↔ ν = 0 := by
    rw [← hrp4]; exact h0
  have h0_rp5 : Topology.SmithCascadePin.rp5DaiFreedPhase (ν.val : ℤ) = 1 ↔ ν = 0 := by
    rw [← hrp5_star, show star (kitaev16ChiralPhase ν) = 1 ↔ kitaev16ChiralPhase ν = 1 from
      ⟨fun h => by simpa using congrArg star h, fun h => by rw [h, star_one]⟩]
    exact h0
  exact ⟨hrp4, hrp5_neg, hrp5_star, hwww, h0, h0_rp4, h0_rp5⟩

/-- **Master Theorem for Kitaev's 16-Fold Way:** Unites all 16 minimal modular extensions `ℳ_ν` of `sVec`,
their modular `(S, T)` relations, Verlinde integrality, transparent fermion, exact gapped-boundary
classification (`ν = 0`), exact fermion-condensation stacking `ℳ_{ν₁} ⊠_{sVec} ℳ_{ν₂} ≃ ℳ_{ν₁ + ν₂}`
with unique fixed-point `S`-block resolution, and bridges to `IsingMTC`, Toric Code, `ℝℙ⁴`, and `ℝℙ⁵`. -/
theorem kitaev_sixteenfold_way_master :
    (∀ ν : ZMod 16,
      (kitaev16S ν)ᵀ = kitaev16S ν ∧
      (kitaev16S ν)ᴴ * kitaev16S ν = 1 ∧
      kitaev16S ν * kitaev16S ν = kitaev16ChargeConj ν ∧
      (kitaev16S ν * kitaev16T ν) ^ 3 =
        Complex.exp (2 * Real.pi * Complex.I * (ν.val : ℂ) / 16) • (kitaev16S ν * kitaev16S ν) ∧
      (∀ a b c : KitaevObj ν,
        ∑ x : KitaevObj ν, kitaev16S ν a x * kitaev16S ν b x * star (kitaev16S ν c x) /
          kitaev16S ν (kitaev16One ν) x = (kitaev16N ν a b c : ℂ)) ∧
      ((∃ v : KitaevObj ν → ℕ, IsLagrangian16 ν v) ↔ ν = 0)) ∧
    (∀ ν₁ ν₂ : ZMod 16,
      Fintype.card (CondensedObj ν₁ ν₂) = Fintype.card (KitaevObj (ν₁ + ν₂)) ∧
      (∀ a : KitaevObj (ν₁ + ν₂), condDim ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) = kitaev16Dim (ν₁ + ν₂) a) ∧
      (∀ a : KitaevObj (ν₁ + ν₂), condTwist ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) = kitaev16Twist (ν₁ + ν₂) a) ∧
      (∀ a b : KitaevObj (ν₁ + ν₂),
        condS ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) ((condEquiv ν₁ ν₂).symm b) = kitaev16S (ν₁ + ν₂) a b) ∧
      (∀ a b c : KitaevObj (ν₁ + ν₂),
        condVerlinde ν₁ ν₂ ((condEquiv ν₁ ν₂).symm a) ((condEquiv ν₁ ν₂).symm b) ((condEquiv ν₁ ν₂).symm c) =
          (kitaev16N (ν₁ + ν₂) a b c : ℂ)) ∧
      kitaev16ChiralPhase ν₁ * kitaev16ChiralPhase ν₂ = kitaev16ChiralPhase (ν₁ + ν₂)) ∧
    (∀ ν : ZMod 16,
      kitaev16ChiralPhase ν = Topology.RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase (ν.val : ℤ) ∧
      star (kitaev16ChiralPhase ν) = Topology.SmithCascadePin.rp5DaiFreedPhase (ν.val : ℤ)) :=
  ⟨fun ν => ⟨kitaev16S_symm ν, kitaev16S_unitary ν, kitaev16S_sq_eq_chargeConj ν,
      kitaev16_modular_ST3 ν, kitaev16_verlinde ν, kitaev16_lagrangian_iff ν⟩,
   kitaev16_fermion_condensation_stacking,
   fun ν => ⟨(kitaev16_chiral_phase_eq_rp4_and_rp5 ν).1, (kitaev16_chiral_phase_eq_rp4_and_rp5 ν).2.2.1⟩⟩

end EverythingIsALie.TQFT.SixteenfoldWay
