/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# Global Form Classification of the Standard Model & DSZ Line-Operator Lattice

Formalizes the exact global topology of the Standard Model gauge group
`G_SM = (SU(3)_c × SU(2)_L × U(1)_Y) / Γ` for `Γ ≤ ℤ₆`:

1. **Four Global Quotients:** `SMGlobalQuotient` (`1, ℤ₂, ℤ₃, ℤ₆`) in exact bijection with
   `{d : ℕ // d ∣ 6}`.
2. **Matter-Survival Predicate & Chinese Remainder Theorem:** Exact congruence conditions
   `survivesSMQuotient q triality su2Dim y6`, proving `.z6 ↔ .z2 ∧ .z3`, poset monotonicity,
   closure under conjugation and tensor-product charge addition, universal survival of all
   SM fermions and the Higgs doublet, and sharp separation by zero-hypercharge exotics
   `(3, 1, 0)` (KSVZ triplet) and `(1, 2, 0)` (inert/wino doublet).
3. **GUT Embedding Selection Theorem:** Every SM multiplet inside `SU(5)` (`5̄ ⊕ 10 ⊕ 24`),
   `SO(10)` (`16`), and `E₆` (`27`) satisfies `survivesSMQuotient .z6`, so faithful embedding
   into `SU(5)` without fractional-charge exotics selects `Γ = ℤ₆`.
4. **Dirac–Schwinger–Zwanziger (DSZ) Line-Operator Pairing:** Mutual locality modulo 6 on
   `LineOperatorCharge { e3 m3 e2 m2 : ℤ }` and exact classification of purely electric
   Wilson lines surviving each global quotient.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
/-! ### 1. The Four Global Quotients `Γ ≤ ℤ₆` -/

/-- The four valid central quotient subgroups `Γ ≤ ℤ₆ ⊂ Z(SU(3) × SU(2) × U(1))`
for the Standard Model Lie algebra `𝔰𝔲(3) ⊕ 𝔰𝔲(2) ⊕ 𝔲(1)`. -/
inductive SMGlobalQuotient where
  | trivial
  | z2
  | z3
  | z6
  deriving DecidableEq, Repr

namespace SMGlobalQuotient

/-- Group order `|Γ| ∈ {1, 2, 3, 6}`. -/
def order : SMGlobalQuotient → ℕ
  | .trivial => 1
  | .z2 => 2
  | .z3 => 3
  | .z6 => 6

theorem smGlobalQuotient_order_divides_six (q : SMGlobalQuotient) : q.order ∣ 6 := by
  cases q <;> decide

/-- Exact bijection between the four SM global forms and the divisors of 6. -/
def smGlobalQuotient_equiv_divisorsSix : SMGlobalQuotient ≃ {d : ℕ // d ∣ 6} where
  toFun q := ⟨q.order, smGlobalQuotient_order_divides_six q⟩
  invFun x :=
    if x.1 = 1 then .trivial
    else if x.1 = 2 then .z2
    else if x.1 = 3 then .z3
    else .z6
  left_inv q := by
    cases q <;> rfl
  right_inv x := by
    rcases x with ⟨d, hd⟩
    have hle : d ≤ 6 := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> first | (exfalso; revert hd; decide) | simp [order]

end SMGlobalQuotient

/-! ### 2. Exact Matter-Survival Predicate, CRT Equivalence, & Hierarchy -/

/-- Exact representation-survival predicate for `(triality, su2Dim, y6)` where `Y = y6 / 6`:
- `.trivial`: all integer `y6` survive;
- `.z2`: acts trivially under `γ³ = (I₃, -I₂, -1)`, i.e. `y6 - 3(su2Dim - 1) ≡ 0 [ZMOD 2]`;
- `.z3`: acts trivially under `γ² = (ω I₃, I₂, e^{2πi/3})`, i.e. `y6 + 2·triality ≡ 0 [ZMOD 3]`;
- `.z6`: acts trivially under `γ = (ω I₃, -I₂, e^{2πi/6})`, i.e.
  `y6 + 2·triality - 3(su2Dim - 1) ≡ 0 [ZMOD 6]`. -/
def survivesSMQuotient : SMGlobalQuotient → ℤ → ℤ → ℤ → Prop
  | .trivial, _, _, _ => True
  | .z2, _, su2Dim, y6 => (y6 - 3 * (su2Dim - 1)) ≡ 0 [ZMOD 2]
  | .z3, triality, _, y6 => (y6 + 2 * triality) ≡ 0 [ZMOD 3]
  | .z6, triality, su2Dim, y6 => (y6 + 2 * triality - 3 * (su2Dim - 1)) ≡ 0 [ZMOD 6]

instance (q : SMGlobalQuotient) (t d y : ℤ) : Decidable (survivesSMQuotient q t d y) := by
  cases q <;> unfold survivesSMQuotient <;> infer_instance

/-- **Chinese Remainder Theorem Equivalence:**
A representation survives the full `ℤ₆` quotient iff it survives both `ℤ₂` and `ℤ₃`. -/
theorem survivesSMQuotient_z6_iff_z2_and_z3 (t d y : ℤ) :
    survivesSMQuotient .z6 t d y ↔
      survivesSMQuotient .z2 t d y ∧ survivesSMQuotient .z3 t d y := by
  unfold survivesSMQuotient Int.ModEq
  omega

/-- **Monotone Quotient Hierarchy:** If `|Γ₁| ∣ |Γ₂|` then every representation surviving
the larger quotient `Γ₂` also survives the smaller quotient `Γ₁`. -/
theorem survivesSMQuotient_mono {q₁ q₂ : SMGlobalQuotient} (hdiv : q₁.order ∣ q₂.order)
    (t d y : ℤ) (h : survivesSMQuotient q₂ t d y) :
    survivesSMQuotient q₁ t d y := by
  cases q₁ <;> cases q₂
  all_goals first
    | exact trivial
    | exact h
    | exact ((survivesSMQuotient_z6_iff_z2_and_z3 t d y).mp h).1
    | exact ((survivesSMQuotient_z6_iff_z2_and_z3 t d y).mp h).2
    | (exfalso; revert hdiv; decide)

/-- Explicit hierarchy chains `.z6 → .z2 ∧ .z3` and `q → .trivial`. -/
theorem survivesSMQuotient_hierarchy (t d y : ℤ) :
    (survivesSMQuotient .z6 t d y →
      survivesSMQuotient .z2 t d y ∧ survivesSMQuotient .z3 t d y) ∧
    (∀ q : SMGlobalQuotient, survivesSMQuotient q t d y → survivesSMQuotient .trivial t d y) := by
  refine ⟨fun h => (survivesSMQuotient_z6_iff_z2_and_z3 t d y).mp h, fun _ _ => trivial⟩

/-- Quotient survival is closed under complex conjugation `(t, d, y6) ↦ (-t, d, -y6)`. -/
theorem survivesSMQuotient_conj (q : SMGlobalQuotient) (t d y : ℤ)
    (h : survivesSMQuotient q t d y) :
    survivesSMQuotient q (-t) d (-y) := by
  cases q <;> unfold survivesSMQuotient Int.ModEq at h ⊢ <;> omega

/-- Quotient survival is closed under tensor-product charge addition
`(t₁ + t₂, d₁ + d₂ - 1, y₁ + y₂)` (since `2j = d - 1` adds modulo 2 in `SU(2)`). -/
theorem survivesSMQuotient_tensor (q : SMGlobalQuotient) (t₁ d₁ y₁ t₂ d₂ y₂ : ℤ)
    (h₁ : survivesSMQuotient q t₁ d₁ y₁) (h₂ : survivesSMQuotient q t₂ d₂ y₂) :
    survivesSMQuotient q (t₁ + t₂) (d₁ + d₂ - 1) (y₁ + y₂) := by
  cases q <;> unfold survivesSMQuotient Int.ModEq at h₁ h₂ ⊢ <;> omega

/-! ### 3. SM Matter Spectrum & Separating Exotic Witnesses -/

/-- A Standard Model representation specified by `(triality, su2Dim, y6)` where `Y = y6 / 6`. -/
structure SMChargeTriple where
  triality : ℤ
  su2Dim : ℤ
  y6 : ℤ
  deriving DecidableEq, Repr

/-- Standard Model chiral fermions (`Q_L, u_R^c, d_R^c, L_L, e_R^c, ν_R^c`) and Higgs `H`. -/
def smFermionsAndHiggs : List SMChargeTriple :=
  [ ⟨1, 2, 1⟩,    -- Q_L   = (3, 2)_{+1/6}
    ⟨2, 1, -4⟩,   -- u_R^c = (3̄, 1)_{-2/3}
    ⟨2, 1, 2⟩,    -- d_R^c = (3̄, 1)_{+1/3}
    ⟨0, 2, -3⟩,   -- L_L   = (1, 2)_{-1/2}
    ⟨0, 1, 6⟩,    -- e_R^c = (1, 1)_{+1}
    ⟨0, 1, 0⟩,    -- ν_R^c = (1, 1)_0
    ⟨0, 2, 3⟩ ]   -- H     = (1, 2)_{+1/2}

/-- Every Standard Model fermion multiplet and the Higgs doublet survives all four global
quotients `Γ ∈ {1, ℤ₂, ℤ₃, ℤ₆}`. -/
theorem sm_matter_survives_all_quotients :
    ∀ q : SMGlobalQuotient, ∀ m ∈ smFermionsAndHiggs,
      survivesSMQuotient q m.triality m.su2Dim m.y6 := by
  intro q m hm
  have hz6 : survivesSMQuotient .z6 m.triality m.su2Dim m.y6 := by
    simp only [smFermionsAndHiggs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact survivesSMQuotient_mono (SMGlobalQuotient.smGlobalQuotient_order_divides_six q)
    m.triality m.su2Dim m.y6 hz6

/-- Sharp separation of the four global forms by zero-hypercharge exotics:
- KSVZ color triplet `(3, 1, 0)` survives `ℤ₂` (and `1`) yet FAILS `ℤ₃` and `ℤ₆`;
- Inert/wino weak doublet `(1, 2, 0)` survives `ℤ₃` (and `1`) yet FAILS `ℤ₂` and `ℤ₆`. -/
theorem exotic_separators_distinguish_quotients :
    (survivesSMQuotient .trivial 1 1 0 ∧
     survivesSMQuotient .z2 1 1 0 ∧
     ¬ survivesSMQuotient .z3 1 1 0 ∧
     ¬ survivesSMQuotient .z6 1 1 0) ∧
    (survivesSMQuotient .trivial 0 2 0 ∧
     ¬ survivesSMQuotient .z2 0 2 0 ∧
     survivesSMQuotient .z3 0 2 0 ∧
     ¬ survivesSMQuotient .z6 0 2 0) := by
  decide

/-! ### 4. GUT Embedding Selection Theorem (`SU(5) ⊂ SO(10) ⊂ E₆`) -/

/-- All SM multiplets in `5̄_SU(5) = (3̄,1)_{+1/3} ⊕ (1,2)_{-1/2}`. -/
def su5Rep5barCharges : List SMChargeTriple :=
  [ ⟨2, 1, 2⟩, ⟨0, 2, -3⟩ ]

/-- All SM multiplets in `5_SU(5) = (3,1)_{-1/3} ⊕ (1,2)_{+1/2}`. -/
def su5Rep5Charges : List SMChargeTriple :=
  [ ⟨1, 1, -2⟩, ⟨0, 2, 3⟩ ]

/-- All SM multiplets in `10_SU(5) = (3,2)_{+1/6} ⊕ (3̄,1)_{-2/3} ⊕ (1,1)_{+1}`. -/
def su5Rep10Charges : List SMChargeTriple :=
  [ ⟨1, 2, 1⟩, ⟨2, 1, -4⟩, ⟨0, 1, 6⟩ ]

/-- All SM multiplets in `24_SU(5) = (8,1)_0 ⊕ (1,3)_0 ⊕ (1,1)_0 ⊕ (3,2)_{-5/6} ⊕ (3̄,2)_{+5/6}`. -/
def su5Rep24Charges : List SMChargeTriple :=
  [ ⟨0, 1, 0⟩, ⟨0, 3, 0⟩, ⟨0, 1, 0⟩, ⟨1, 2, -5⟩, ⟨2, 2, 5⟩ ]

/-- All SM multiplets in `5̄ ⊕ 10 ⊕ 24` of minimal `SU(5)`. -/
def su5MinimalSpectrumCharges : List SMChargeTriple :=
  su5Rep5barCharges ++ su5Rep10Charges ++ su5Rep24Charges

/-- All SM multiplets in `16_SO(10) = 10 ⊕ 5̄ ⊕ 1`. -/
def so10Rep16Charges : List SMChargeTriple :=
  su5Rep10Charges ++ su5Rep5barCharges ++ [⟨0, 1, 0⟩]

/-- All SM multiplets in `27_E6 = 16 ⊕ (5 ⊕ 5̄) ⊕ 1`. -/
def e6Rep27Charges : List SMChargeTriple :=
  so10Rep16Charges ++ su5Rep5Charges ++ su5Rep5barCharges ++ [⟨0, 1, 0⟩]

/-- **GUT Embedding Selection Theorem:**
Every Standard Model multiplet in minimal `SU(5)` (`5̄ ⊕ 10 ⊕ 24`), `SO(10)` (`16`), and
`E₆` (`27`) faithfully realizes the maximal central quotient `Γ = ℤ₆`. Because `survivesSMQuotient .z6`
is closed under conjugation and tensor-product charge addition, every representation generated by
`SU(5)` multiplets satisfies `.z6`, excluding `.z6`-violating exotics such as `(3, 1, 0)` and
`(1, 2, 0)` from any faithful `SU(5)` embedding. -/
theorem gut_embedding_selects_z6 :
    (∀ m ∈ su5MinimalSpectrumCharges, survivesSMQuotient .z6 m.triality m.su2Dim m.y6) ∧
    (∀ m ∈ so10Rep16Charges, survivesSMQuotient .z6 m.triality m.su2Dim m.y6) ∧
    (∀ m ∈ e6Rep27Charges, survivesSMQuotient .z6 m.triality m.su2Dim m.y6) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    simp only [su5MinimalSpectrumCharges, su5Rep5barCharges, su5Rep10Charges, su5Rep24Charges,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro m hm
    simp only [so10Rep16Charges, su5Rep10Charges, su5Rep5barCharges,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro m hm
    simp only [e6Rep27Charges, so10Rep16Charges, su5Rep10Charges, su5Rep5barCharges,
      su5Rep5Charges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### 5. Dirac–Schwinger–Zwanziger (DSZ) Line-Operator Pairing -/

/-- Center electric and magnetic charges `(e₃, m₃) ∈ ℤ₃²`, `(e₂, m₂) ∈ ℤ₂²` of a
dyonic line operator in `SU(3)_c × SU(2)_L` (Aharony–Seiberg–Tachikawa / Tong lattice). -/
structure LineOperatorCharge where
  e3 : ℤ
  m3 : ℤ
  e2 : ℤ
  m2 : ℤ
  deriving DecidableEq, Repr

/-- Integer DSZ symplectic pairing `6 · ⟨L, L'⟩ = 2(e₃ m₃' - m₃ e₃') + 3(e₂ m₂' - m₂ e₂')`. -/
def dszPairing (L L' : LineOperatorCharge) : ℤ :=
  2 * (L.e3 * L'.m3 - L.m3 * L'.e3) + 3 * (L.e2 * L'.m2 - L.m2 * L'.e2)

/-- Mutual locality of two line operators: `⟨L, L'⟩ ∈ ℤ`, i.e. `dszPairing L L' ≡ 0 [ZMOD 6]`. -/
def dszMutualLocality (L L' : LineOperatorCharge) : Prop :=
  dszPairing L L' ≡ 0 [ZMOD 6]

instance (L L' : LineOperatorCharge) : Decidable (dszMutualLocality L L') := by
  unfold dszMutualLocality
  infer_instance

theorem dszPairing_antisymm (L L' : LineOperatorCharge) :
    dszPairing L' L = -dszPairing L L' := by
  unfold dszPairing
  ring

theorem dszMutualLocality_refl (L : LineOperatorCharge) :
    dszMutualLocality L L := by
  unfold dszMutualLocality dszPairing
  have h : 2 * (L.e3 * L.m3 - L.m3 * L.e3) + 3 * (L.e2 * L.m2 - L.m2 * L.e2) = 0 := by ring
  rw [h]

theorem dszMutualLocality_symm {L L' : LineOperatorCharge}
    (h : dszMutualLocality L L') : dszMutualLocality L' L := by
  unfold dszMutualLocality at h ⊢
  rw [dszPairing_antisymm]
  unfold Int.ModEq at h ⊢
  omega

/-- Purely electric Wilson line `(e₃, 0, e₂, 0)` carrying color triality `e₃` and weak
`ℤ₂`-ality `e₂`. -/
def pureElectricWilsonLine (e3 e2 : ℤ) : LineOperatorCharge :=
  ⟨e3, 0, e2, 0⟩

/-- Generating fractional magnetic 't Hooft line introduced by each global quotient `Γ ≤ ℤ₆`. -/
def thooftGenerator : SMGlobalQuotient → LineOperatorCharge
  | .trivial => ⟨0, 0, 0, 0⟩
  | .z2 => ⟨0, 0, 0, 1⟩
  | .z3 => ⟨0, 1, 0, 0⟩
  | .z6 => ⟨0, 1, 0, 1⟩

/-- **Exact Classification of Purely Electric Wilson Lines Surviving Each Quotient:**
A purely electric Wilson line `W = (e₃, 0, e₂, 0)` is mutually local with the magnetic
't Hooft generator of `Γ` iff:
- `Γ = 1`: unrestricted (`True`);
- `Γ = ℤ₂`: `e₂ ≡ 0 [ZMOD 2]` (no fundamental `SU(2)` doublet Wilson line);
- `Γ = ℤ₃`: `e₃ ≡ 0 [ZMOD 3]` (no fundamental `SU(3)` triplet Wilson line);
- `Γ = ℤ₆`: `e₃ ≡ 0 [ZMOD 3] ∧ e₂ ≡ 0 [ZMOD 2]` (both color triality and weak parity vanish). -/
theorem pure_electric_wilson_line_classification (e3 e2 : ℤ) :
    (dszMutualLocality (pureElectricWilsonLine e3 e2) (thooftGenerator .trivial) ↔ True) ∧
    (dszMutualLocality (pureElectricWilsonLine e3 e2) (thooftGenerator .z2) ↔
      e2 ≡ 0 [ZMOD 2]) ∧
    (dszMutualLocality (pureElectricWilsonLine e3 e2) (thooftGenerator .z3) ↔
      e3 ≡ 0 [ZMOD 3]) ∧
    (dszMutualLocality (pureElectricWilsonLine e3 e2) (thooftGenerator .z6) ↔
      e3 ≡ 0 [ZMOD 3] ∧ e2 ≡ 0 [ZMOD 2]) := by
  unfold dszMutualLocality dszPairing pureElectricWilsonLine thooftGenerator Int.ModEq
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

/-- Exact equivalence between DSZ mutual locality of a neutral-hypercharge (`y6 = 0`)
purely electric Wilson line `(e₃, 0, e₂, 0)` and the matter-survival predicate
`survivesSMQuotient q e3 (e2 + 1) 0` across all four global forms. -/
theorem pure_electric_wilson_line_iff_survivesSMQuotient (q : SMGlobalQuotient) (e3 e2 : ℤ) :
    dszMutualLocality (pureElectricWilsonLine e3 e2) (thooftGenerator q) ↔
      survivesSMQuotient q e3 (e2 + 1) 0 := by
  cases q <;>
    unfold dszMutualLocality dszPairing pureElectricWilsonLine thooftGenerator
      survivesSMQuotient Int.ModEq <;>
    dsimp only
  · simp
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

end EverythingIsALie.CompactLie