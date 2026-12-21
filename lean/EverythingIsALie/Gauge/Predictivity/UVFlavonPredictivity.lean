/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import EverythingIsALie.Gauge.Predictivity.DataCompatibleA1Witness

/-!
# UV-Complete Abelian / Flavon Pricing of All 7 FGM Two-Zero Textures

Two-Zero Texture `A₁` (`M_{ee} = M_{eμ} = 0`) clears PDG 2024 / NuFIT 5.3 / DESI bounds with
`5` derived EFT parameters vs. `9` derived observables (`+4` EFT predictions). This module prices
the **Abelian flavor-symmetry UV scalar sector** needed to enforce texture zeros
(Grimus–Lavoura 2004, `hep-ph/0405012`), deriving scalar-count floors and potential parameter
counts directly from Abelian charge constraints and invariant monomials:

1. **Exact Single-Higgs (`k = 1`) Classification:** Over ANY additive Abelian group `G`, a
   single-Higgs Weinberg realization of `c` exists **iff** `c ∈ {E1, E2, E3}` (`ZMod 2`),
   forbidding all 7 FGM textures and forcing `DecouplesGeneration M`.
2. **Exact `k = 2` Abelian Dichotomy Across All 7 FGM Classes:**
   - `A1, A2, B3, B4, C` admit NO `≤ 2`-scalar Abelian realization over ANY `AddCommGroup G`
     (`3 ≤ k` strictly forced, even with torsion).
   - `B1, B2` admit a `2`-scalar realization **iff** `G` has nonzero `3`-torsion (`ZMod 3`);
     over `ℤ` (`U(1)`) or any `3`-torsion-free `G`, `3 ≤ k` holds for all 7 FGM classes.
   - Sharpness: `k = 3` realizes `A1` over `ZMod 5` and `ℤ`, and all 7 FGM classes over `ℤ`;
     we also record the non-renormalizable dim-5 2HDM `ZMod 5` witness (`L_i L_j H_a H_b / Λ`).
3. **Monomial-Derived Scalar-Potential Pricing & UV Prediction-Margin Inversion:**
   Universal Abelian-invariant (`charge = 0`) renormalizable monomials `|Φ_a|²`, `|Φ_a|⁴`,
   `|Φ_a|²|Φ_b|²` (`a < b`) have exact `Fintype.card = 2k + C(k,2)` (`k + C(k,2)` pure quartics,
   orthogonal to VEV scales). For `A1` (`3 ≤ k`), this inverts the `+4` EFT prediction margin of
   `twoZeroA1DataWitness` into `≤ -3` (`≤ -1` VEV-subtracted) shared-Higgs and `≤ -8` (`≤ -5`
   VEV-subtracted) beyond-SM; all 7 FGM classes beyond-SM (`2 ≤ k`) give `≤ -3` (`≤ -1` quartics).

**Scope:** Covers *linear Abelian charge selection* on `L_i L_j` (single-Higgs
Weinberg, Type-II `L_i L_j Δ_a`, linear flavon Weinberg `L_i L_j H H S_a / Λ²`). Indirect Type-I
seesaw zeros (`-M_D M_R⁻¹ M_Dᵀ`), non-Abelian symmetries (`A₄, S₄, Δ(27)`), and multi-sector
completions where scalar couplings generate extra collider observables are analyzed separately.
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
/-! ### 1. Abelian Charge Selection on Symmetric `3 × 3` Majorana Operators -/

/-- Total lepton-doublet Abelian charge `qL i + qL j` of upper-triangular Majorana entry `e`. -/
def entryCharge {G : Type*} [AddCommGroup G] (qL : Fin 3 → G) (e : SymEntry) : G :=
  qL (symEntryCoords e).1 + qL (symEntryCoords e).2

/-- Single-Higgs Weinberg realization (`L_i L_j H H`): allowed entries satisfy
`qL i + qL j + 2 • qH = 0`; both zero entries violate it. -/
def SingleHiggsAbelianRealizes {G : Type*} [AddCommGroup G]
    (c : TwoZeroClass) (qL : Fin 3 → G) (qH : G) : Prop :=
  (∀ e : SymEntry, e ≠ c.zeroPair.1 → e ≠ c.zeroPair.2 → entryCharge qL e + (2 : ℤ) • qH = 0) ∧
  entryCharge qL c.zeroPair.1 + (2 : ℤ) • qH ≠ 0 ∧
  entryCharge qL c.zeroPair.2 + (2 : ℤ) • qH ≠ 0

/-- `k`-scalar linear Abelian realization (`L_i L_j Δ_a` or `L_i L_j H H S_a / Λ²`). -/
def MultiScalarAbelianRealizes {G : Type*} [AddCommGroup G] {k : ℕ}
    (c : TwoZeroClass) (qL : Fin 3 → G) (qS : Fin k → G) : Prop :=
  (∀ e : SymEntry, e ≠ c.zeroPair.1 → e ≠ c.zeroPair.2 → ∃ a : Fin k, entryCharge qL e = qS a) ∧
  (∀ a : Fin k, entryCharge qL c.zeroPair.1 ≠ qS a) ∧
  (∀ a : Fin k, entryCharge qL c.zeroPair.2 ≠ qS a)

/-- Non-renormalizable dim-5 2HDM Weinberg realization (`L_i L_j H_a H_b / Λ`). -/
def TwoHiggsWeinbergRealizes {G : Type*} [AddCommGroup G]
    (c : TwoZeroClass) (qL : Fin 3 → G) (qH₁ qH₂ : G) : Prop :=
  MultiScalarAbelianRealizes c qL ![ -((2 : ℤ) • qH₁), -(qH₁ + qH₂), -((2 : ℤ) • qH₂) ]

private def OneChargeRealizes {G : Type*} [AddCommGroup G]
    (c : TwoZeroClass) (qL : Fin 3 → G) (t : G) : Prop :=
  (∀ e : SymEntry, e ≠ c.zeroPair.1 → e ≠ c.zeroPair.2 → entryCharge qL e = t) ∧
  entryCharge qL c.zeroPair.1 ≠ t ∧ entryCharge qL c.zeroPair.2 ≠ t

private def TwoChargeRealizes {G : Type*} [AddCommGroup G]
    (c : TwoZeroClass) (qL : Fin 3 → G) (c₁ c₂ : G) : Prop :=
  (∀ e : SymEntry, e ≠ c.zeroPair.1 → e ≠ c.zeroPair.2 →
    entryCharge qL e = c₁ ∨ entryCharge qL e = c₂) ∧
  (entryCharge qL c.zeroPair.1 ≠ c₁ ∧ entryCharge qL c.zeroPair.1 ≠ c₂) ∧
  (entryCharge qL c.zeroPair.2 ≠ c₁ ∧ entryCharge qL c.zeroPair.2 ≠ c₂)

private lemma singleHiggs_to_oneCharge {G : Type*} [AddCommGroup G]
    {c : TwoZeroClass} {qL : Fin 3 → G} {qH : G} (h : SingleHiggsAbelianRealizes c qL qH) :
    OneChargeRealizes c qL (-((2 : ℤ) • qH)) :=
  ⟨fun e h1 h2 => eq_neg_of_add_eq_zero_left (h.1 e h1 h2),
   fun heq => h.2.1 (by rw [heq, neg_add_cancel]),
   fun heq => h.2.2 (by rw [heq, neg_add_cancel])⟩

private lemma oneCharge_to_twoCharge {G : Type*} [AddCommGroup G]
    {c : TwoZeroClass} {qL : Fin 3 → G} {t : G} (h : OneChargeRealizes c qL t) :
    TwoChargeRealizes c qL t t :=
  ⟨fun e h1 h2 => Or.inl (h.1 e h1 h2), ⟨h.2.1, h.2.1⟩, ⟨h.2.2, h.2.2⟩⟩

/-! ### 2. Core Group-Theoretic Obstructions & Exact `k = 1, 2` Classification -/

private lemma two_scalar_forbids_diag_adj_pattern {G : Type*} [AddCommGroup G]
    (x y z c₁ c₂ : G)
    (hxz : x + z = c₁ ∨ x + z = c₂) (hyy : y + y = c₁ ∨ y + y = c₂)
    (hyz : y + z = c₁ ∨ y + z = c₂) (hzz : z + z = c₁ ∨ z + z = c₂)
    (hxx : x + x ≠ c₁ ∧ x + x ≠ c₂) (hxy : x + y ≠ c₁ ∧ x + y ≠ c₂) : False := by
  have hne : y + z ≠ z + z := fun h => by rw [add_right_cancel h] at hxy; exact hxz.elim hxy.1 hxy.2
  rcases hyz with hyz | hyz <;> rcases hzz with hzz | hzz
  · exact hne (hyz.trans hzz.symm)
  · exact hxz.elim (fun h => by rw [add_right_cancel (h.trans hyz.symm)] at hxx; exact hyy.elim hxx.1 hxx.2)
      (fun h => hxx.2 (by rw [add_right_cancel (h.trans hzz.symm), hzz]))
  · exact hxz.elim (fun h => hxx.1 (by rw [add_right_cancel (h.trans hzz.symm), hzz]))
      (fun h => by rw [add_right_cancel (h.trans hyz.symm)] at hxx; exact hyy.elim hxx.1 hxx.2)
  · exact hne (hyz.trans hzz.symm)

private lemma two_scalar_forbids_two_diag_pattern {G : Type*} [AddCommGroup G]
    (x y z c₁ c₂ : G)
    (hxx : x + x = c₁ ∨ x + x = c₂) (hxy : x + y = c₁ ∨ x + y = c₂)
    (hxz : x + z = c₁ ∨ x + z = c₂) (hyz : y + z = c₁ ∨ y + z = c₂)
    (hyy : y + y ≠ c₁ ∧ y + y ≠ c₂) (hzz : z + z ≠ c₁ ∧ z + z ≠ c₂) : False := by
  have h1 : x + x ≠ x + y := fun h => by rw [← add_left_cancel h] at hyy; exact hxx.elim hyy.1 hyy.2
  have h2 : x + x ≠ x + z := fun h => by rw [← add_left_cancel h] at hzz; exact hxx.elim hzz.1 hzz.2
  have h3 : x + y ≠ x + z := fun h => by rw [← add_left_cancel h] at hyz; exact hyz.elim hyy.1 hyy.2
  rcases hxx with hxx | hxx <;> rcases hxy with hxy | hxy <;> rcases hxz with hxz | hxz
  all_goals first | exact h1 (hxx.trans hxy.symm) | exact h2 (hxx.trans hxz.symm) | exact h3 (hxy.trans hxz.symm)

private lemma two_scalar_B_pattern_forces_three_torsion {G : Type*} [AddCommGroup G]
    (x y z c₁ c₂ : G)
    (hxx : x + x = c₁ ∨ x + x = c₂) (hxy : x + y = c₁ ∨ x + y = c₂)
    (hyz : y + z = c₁ ∨ y + z = c₂) (hzz : z + z = c₁ ∨ z + z = c₂)
    (hxz : x + z ≠ c₁ ∧ x + z ≠ c₂) (hyy : y + y ≠ c₁ ∧ y + y ≠ c₂) :
    x - z ≠ 0 ∧ (3 : ℤ) • (x - z) = 0 := by
  have hne1 : x + x ≠ x + y := fun h => by rw [← add_left_cancel h] at hyy; exact hxx.elim hyy.1 hyy.2
  have hne2 : y + z ≠ z + z := fun h => by rw [add_right_cancel h] at hyy; exact hzz.elim hyy.1 hyy.2
  have hne_xz : x ≠ z := fun h => by rw [h] at hxz; exact hzz.elim hxz.1 hxz.2
  have hne3 : x + y ≠ y + z := fun h => hne_xz (add_right_cancel (by simpa [add_comm] using h : x + y = z + y))
  have hmatch : x + x = y + z ∧ x + y = z + z := by
    rcases hxx with hxx | hxx <;> rcases hxy with hxy | hxy <;>
    rcases hyz with hyz | hyz <;> rcases hzz with hzz | hzz
    all_goals first
      | exact ⟨hxx.trans hyz.symm, hxy.trans hzz.symm⟩ | exact absurd (hxx.trans hxy.symm) hne1
      | exact absurd (hyz.trans hzz.symm) hne2 | exact absurd (hxy.trans hyz.symm) hne3
  have h3add : x + x + x = z + z + z := add_right_cancel (by
    calc (x + x + x) + y = (x + x) + (x + y) := by abel
    _ = (y + z) + (z + z) := by rw [hmatch.1, hmatch.2]
    _ = (z + z + z) + y := by abel)
  have h3s : ∀ g : G, (3 : ℤ) • g = g + g + g := fun g => by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, one_zsmul]
  exact ⟨sub_ne_zero.mpr hne_xz, by rw [smul_sub, h3s x, h3s z, h3add, sub_self]⟩

/-- The 5 FGM classes (`A1, A2, B3, B4, C`) requiring `≥ 3` scalar charges over EVERY Abelian `G`. -/
def TwoZeroClass.requiresThreeScalarsAnyAbelian : TwoZeroClass → Bool
  | .A1 | .A2 | .B3 | .B4 | .C => true
  | _ => false

private lemma twoCharge_forbids_five_fgm {G : Type*} [AddCommGroup G]
    (c : TwoZeroClass) (h5 : c.requiresThreeScalarsAnyAbelian = true)
    (qL : Fin 3 → G) (c₁ c₂ : G) : ¬ TwoChargeRealizes c qL c₁ c₂ := by
  intro ⟨hA, hZ1, hZ2⟩
  cases c with
  | A1 =>
    exact two_scalar_forbids_diag_adj_pattern (qL 0) (qL 1) (qL 2) c₁ c₂
      (hA 2 (by decide) (by decide)) (hA 3 (by decide) (by decide))
      (hA 4 (by decide) (by decide)) (hA 5 (by decide) (by decide)) hZ1 hZ2
  | A2 =>
    exact two_scalar_forbids_diag_adj_pattern (qL 0) (qL 2) (qL 1) c₁ c₂
      (hA 1 (by decide) (by decide)) (hA 5 (by decide) (by decide))
      (by simpa [entryCharge, symEntryCoords, add_comm] using hA 4 (by decide) (by decide))
      (hA 3 (by decide) (by decide)) hZ1 hZ2
  | B3 =>
    exact two_scalar_forbids_diag_adj_pattern (qL 1) (qL 0) (qL 2) c₁ c₂
      (hA 4 (by decide) (by decide)) (hA 0 (by decide) (by decide))
      (hA 2 (by decide) (by decide)) (hA 5 (by decide) (by decide))
      hZ2 (by simpa [TwoZeroClass.zeroPair, entryCharge, symEntryCoords, add_comm] using hZ1)
  | B4 =>
    exact two_scalar_forbids_diag_adj_pattern (qL 2) (qL 0) (qL 1) c₁ c₂
      (by simpa [entryCharge, symEntryCoords, add_comm] using hA 4 (by decide) (by decide))
      (hA 0 (by decide) (by decide)) (hA 1 (by decide) (by decide)) (hA 3 (by decide) (by decide))
      hZ2 (by simpa [TwoZeroClass.zeroPair, entryCharge, symEntryCoords, add_comm] using hZ1)
  | C =>
    exact two_scalar_forbids_two_diag_pattern (qL 0) (qL 1) (qL 2) c₁ c₂
      (hA 0 (by decide) (by decide)) (hA 1 (by decide) (by decide))
      (hA 2 (by decide) (by decide)) (hA 4 (by decide) (by decide)) hZ1 hZ2
  | _ => simp [TwoZeroClass.requiresThreeScalarsAnyAbelian] at h5

private lemma oneCharge_forbids_non_eClass {G : Type*} [AddCommGroup G]
    (c : TwoZeroClass) (hNotE : c.isEClass = false) (qL : Fin 3 → G) (t : G) :
    ¬ OneChargeRealizes c qL t := by
  intro h; cases c with
  | E1 | E2 | E3 => simp [TwoZeroClass.isEClass] at hNotE
  | A1 | A2 | B3 | B4 | C => exact twoCharge_forbids_five_fgm _ rfl qL t t (oneCharge_to_twoCharge h)
  | B1 | D1 =>
    have h00 : qL 0 + qL 0 = t := h.1 0 (by decide) (by decide)
    have h01 : qL 0 + qL 1 = t := h.1 1 (by decide) (by decide)
    have hEq := add_left_cancel (h00.trans h01.symm)
    first | exact h.2.1 (by simpa [TwoZeroClass.zeroPair, entryCharge, symEntryCoords, ← hEq] using h00)
          | exact h.2.2 (by simpa [TwoZeroClass.zeroPair, entryCharge, symEntryCoords, ← hEq] using h00)
  | B2 | D2 =>
    have h00 : qL 0 + qL 0 = t := h.1 0 (by decide) (by decide)
    have h02 : qL 0 + qL 2 = t := h.1 2 (by decide) (by decide)
    exact h.2.2 (by simpa [TwoZeroClass.zeroPair, entryCharge, symEntryCoords, ← add_left_cancel (h00.trans h02.symm)] using h00)
  | F1 =>
    have h02 : qL 0 + qL 2 = t := h.1 2 (by decide) (by decide)
    have h22 : qL 2 + qL 2 = t := h.1 5 (by decide) (by decide)
    exact h.2.1 (by simpa [TwoZeroClass.zeroPair, entryCharge, symEntryCoords, add_right_cancel (h02.trans h22.symm)] using h22)
  | F2 | F3 =>
    have h01 : qL 0 + qL 1 = t := h.1 1 (by decide) (by decide)
    have h11 : qL 1 + qL 1 = t := h.1 3 (by decide) (by decide)
    exact h.2.1 (by simpa [TwoZeroClass.zeroPair, entryCharge, symEntryCoords, add_right_cancel (h01.trans h11.symm)] using h11)

/-- **Universal Single-Higgs No-Go Theorem:** Over ANY additive Abelian group `G`, NO
single-Higgs Abelian charge assignment can realize ANY of the 7 FGM two-zero textures. -/
theorem single_higgs_abelian_forbids_all_seven_fgm_textures
    {G : Type*} [AddCommGroup G] (c : TwoZeroClass) (hFGM : c.isFGMViable = true)
    (qL : Fin 3 → G) (qH : G) : ¬ SingleHiggsAbelianRealizes c qL qH := by
  have hNotE : c.isEClass = false := by cases c <;> simp_all [TwoZeroClass.isFGMViable, TwoZeroClass.isEClass]
  exact fun h => oneCharge_forbids_non_eClass c hNotE qL (-((2 : ℤ) • qH)) (singleHiggs_to_oneCharge h)

/-- **Sharpness / Non-Vacuity (`ZMod 2` Witnesses):** `E1, E2, E3` ARE realized over `ZMod 2`. -/
theorem single_higgs_z2_realizes_eClass_witness :
    SingleHiggsAbelianRealizes (G := ZMod 2) .E1 ![1, 0, 0] 0 ∧
    SingleHiggsAbelianRealizes (G := ZMod 2) .E2 ![0, 1, 0] 0 ∧
    SingleHiggsAbelianRealizes (G := ZMod 2) .E3 ![0, 0, 1] 0 :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- **Exact Single-Higgs Classification Across All 15 Classes:** realizable **iff** `c ∈ {E1,E2,E3}`. -/
theorem single_higgs_abelian_iff_eClass (c : TwoZeroClass) :
    (∃ (G : Type) (_ : AddCommGroup G) (qL : Fin 3 → G) (qH : G),
      SingleHiggsAbelianRealizes c qL qH) ↔ c.isEClass = true := by
  constructor
  · rintro ⟨G, _, qL, qH, hReal⟩; by_contra hNotE
    exact oneCharge_forbids_non_eClass c (Bool.eq_false_iff.mpr hNotE) qL (-((2 : ℤ) • qH))
      (singleHiggs_to_oneCharge hReal)
  · intro hE; cases c with
    | E1 => exact ⟨ZMod 2, inferInstance, ![1, 0, 0], 0, single_higgs_z2_realizes_eClass_witness.1⟩
    | E2 => exact ⟨ZMod 2, inferInstance, ![0, 1, 0], 0, single_higgs_z2_realizes_eClass_witness.2.1⟩
    | E3 => exact ⟨ZMod 2, inferInstance, ![0, 0, 1], 0, single_higgs_z2_realizes_eClass_witness.2.2⟩
    | _ => simp [TwoZeroClass.isEClass] at hE

/-- **Physical Corollary (`Single-Higgs Abelian ⇒ Generation Decoupling`):**
Any Majorana matrix in a class realized by a single-Higgs Abelian symmetry decouples a generation. -/
theorem single_higgs_abelian_forces_generation_decoupling
    {G : Type*} [AddCommGroup G] (c : TwoZeroClass) (qL : Fin 3 → G) (qH : G)
    (hReal : SingleHiggsAbelianRealizes c qL qH)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hSat : SatisfiesTwoZero c M) : DecouplesGeneration M := by
  have hE : c.isEClass = true := by
    by_contra hNotE
    exact oneCharge_forbids_non_eClass c (Bool.eq_false_iff.mpr hNotE) qL (-((2 : ℤ) • qH))
      (singleHiggs_to_oneCharge hReal)
  exact (eClass_textures_decouple_generation c hE M hSat).1

/-! ### 3. Exact `k = 2` Dichotomy, Cardinality Lower Bounds & Sharp Witnesses -/

private lemma multiScalar_fin2_to_twoCharge {G : Type*} [AddCommGroup G]
    {c : TwoZeroClass} {qL : Fin 3 → G} {qS : Fin 2 → G}
    (h : MultiScalarAbelianRealizes c qL qS) : TwoChargeRealizes c qL (qS 0) (qS 1) := by
  refine ⟨fun e h1 h2 => ?_, ⟨h.2.1 0, h.2.1 1⟩, ⟨h.2.2 0, h.2.2 1⟩⟩
  rcases h.1 e h1 h2 with ⟨a, ha⟩; fin_cases a
  · exact Or.inl ha
  · exact Or.inr ha

private lemma multiScalar_fin1_to_oneCharge {G : Type*} [AddCommGroup G]
    {c : TwoZeroClass} {qL : Fin 3 → G} {qS : Fin 1 → G}
    (h : MultiScalarAbelianRealizes c qL qS) : OneChargeRealizes c qL (qS 0) :=
  ⟨fun e h1 h2 => by rcases h.1 e h1 h2 with ⟨a, ha⟩; fin_cases a; exact ha, h.2.1 0, h.2.2 0⟩

/-- **Theorem (`two_scalar_abelian_forbids_A1_A2_B3_B4_C`):** Over ANY additive Abelian group
`G`, NO `2`-scalar-charge Abelian symmetry can realize `A1`, `A2`, `B3`, `B4`, or `C`. -/
theorem two_scalar_abelian_forbids_A1_A2_B3_B4_C
    {G : Type*} [AddCommGroup G] (c : TwoZeroClass)
    (h5 : c.requiresThreeScalarsAnyAbelian = true) (qL : Fin 3 → G) (qS : Fin 2 → G) :
    ¬ MultiScalarAbelianRealizes c qL qS :=
  fun h => twoCharge_forbids_five_fgm c h5 qL (qS 0) (qS 1) (multiScalar_fin2_to_twoCharge h)

/-- **Theorem (`two_scalar_abelian_forbids_A1`):** Named specialization for `A₁`. -/
theorem two_scalar_abelian_forbids_A1
    {G : Type*} [AddCommGroup G] (qL : Fin 3 → G) (qS : Fin 2 → G) :
    ¬ MultiScalarAbelianRealizes .A1 qL qS :=
  two_scalar_abelian_forbids_A1_A2_B3_B4_C .A1 rfl qL qS

/-- **Theorem (`two_scalar_B1_B2_requires_three_torsion`):** A `2`-scalar Abelian realization of
`B1` or `B2` over `G` strictly forces a nonzero `3`-torsion element `x ∈ G`. -/
theorem two_scalar_B1_B2_requires_three_torsion
    {G : Type*} [AddCommGroup G] (c : TwoZeroClass) (hB : c = .B1 ∨ c = .B2)
    (qL : Fin 3 → G) (qS : Fin 2 → G) (hReal : MultiScalarAbelianRealizes c qL qS) :
    ∃ x : G, x ≠ 0 ∧ (3 : ℤ) • x = 0 := by
  have ⟨hA, hZ1, hZ2⟩ := multiScalar_fin2_to_twoCharge hReal
  rcases hB with rfl | rfl
  · exact ⟨qL 0 - qL 2, two_scalar_B_pattern_forces_three_torsion (qL 0) (qL 1) (qL 2) (qS 0) (qS 1)
      (hA 0 (by decide) (by decide)) (hA 1 (by decide) (by decide))
      (hA 4 (by decide) (by decide)) (hA 5 (by decide) (by decide)) hZ1 hZ2⟩
  · exact ⟨qL 0 - qL 1, two_scalar_B_pattern_forces_three_torsion (qL 0) (qL 2) (qL 1) (qS 0) (qS 1)
      (hA 0 (by decide) (by decide)) (hA 2 (by decide) (by decide))
      (by simpa [entryCharge, symEntryCoords, add_comm] using hA 4 (by decide) (by decide))
      (hA 3 (by decide) (by decide)) hZ1 hZ2⟩

/-- **Universal `U(1)` / `3`-Torsion-Free No-Go at `k = 2`:** Over ANY `3`-torsion-free `G`
(including `G = ℤ` for continuous `U(1)`), NO `2`-scalar symmetry realizes any FGM class. -/
theorem two_scalar_three_torsion_free_forbids_all_seven_fgm
    {G : Type*} [AddCommGroup G] (hTF : ∀ x : G, (3 : ℤ) • x = 0 → x = 0)
    (c : TwoZeroClass) (hFGM : c.isFGMViable = true) (qL : Fin 3 → G) (qS : Fin 2 → G) :
    ¬ MultiScalarAbelianRealizes c qL qS := by
  intro hReal; cases c with
  | A1 | A2 | B3 | B4 | C => exact two_scalar_abelian_forbids_A1_A2_B3_B4_C _ rfl qL qS hReal
  | B1 => rcases two_scalar_B1_B2_requires_three_torsion .B1 (Or.inl rfl) qL qS hReal with ⟨x, hne, h3⟩; exact hne (hTF x h3)
  | B2 => rcases two_scalar_B1_B2_requires_three_torsion .B2 (Or.inr rfl) qL qS hReal with ⟨x, hne, h3⟩; exact hne (hTF x h3)
  | _ => simp [TwoZeroClass.isFGMViable] at hFGM

/-- **Exact Scalar-Charge Lower Bounds:** `2 ≤ k` for non-`E` classes, `3 ≤ k` for
`A1, A2, B3, B4, C` over ANY Abelian `G`, and `3 ≤ k` for all 7 FGM classes over `3`-torsion-free `G`. -/
theorem multi_scalar_cardinality_lower_bounds
    {G : Type*} [AddCommGroup G] {k : ℕ} (c : TwoZeroClass)
    (qL : Fin 3 → G) (qS : Fin k → G) (hReal : MultiScalarAbelianRealizes c qL qS) :
    (c.isEClass = false → 2 ≤ k) ∧
    (c.requiresThreeScalarsAnyAbelian = true → 3 ≤ k) ∧
    ((∀ x : G, (3 : ℤ) • x = 0 → x = 0) → c.isFGMViable = true → 3 ≤ k) := by
  have hk0 : k ≠ 0 := by
    intro h0; subst h0
    have hE : ∃ e : SymEntry, e ≠ c.zeroPair.1 ∧ e ≠ c.zeroPair.2 := by cases c <;> decide
    rcases hE with ⟨e, h1, h2⟩; rcases hReal.1 e h1 h2 with ⟨a, _⟩; exact Fin.elim0 a
  have hGe2 : c.isEClass = false → 2 ≤ k := fun hNotE => by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    exact oneCharge_forbids_non_eClass c hNotE qL (qS 0) (multiScalar_fin1_to_oneCharge hReal)
  refine ⟨hGe2, fun h5 => ?_, fun hTF hFGM => ?_⟩
  · have h2 : 2 ≤ k := hGe2 (by cases c <;> simp_all [TwoZeroClass.requiresThreeScalarsAnyAbelian, TwoZeroClass.isEClass])
    by_contra hlt
    have hk2 : k = 2 := by omega
    subst hk2
    exact two_scalar_abelian_forbids_A1_A2_B3_B4_C c h5 qL qS hReal
  · have h2 : 2 ≤ k := hGe2 (by cases c <;> simp_all [TwoZeroClass.isFGMViable, TwoZeroClass.isEClass])
    by_contra hlt
    have hk2 : k = 2 := by omega
    subst hk2
    exact two_scalar_three_torsion_free_forbids_all_seven_fgm hTF c hFGM qL qS hReal

/-- **Sharpness at `k = 2` (`ZMod 3`):** `3`-torsion realizes `B1, B2` with `2` scalar charges. -/
theorem two_scalar_z3_realizes_B1_B2_witness :
    MultiScalarAbelianRealizes (G := ZMod 3) .B1 ![0, 2, 1] ![0, 2] ∧
    MultiScalarAbelianRealizes (G := ZMod 3) .B2 ![0, 1, 2] ![0, 2] :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- **Sharpness at `k = 3` for `A₁` (`ZMod 5` and `ℤ`):** `min k = 3` is exact for `A₁`. -/
theorem three_scalar_z5_realizes_A1_witness :
    MultiScalarAbelianRealizes (G := ZMod 5) .A1 ![0, 1, 2] ![2, 3, 4] ∧
    MultiScalarAbelianRealizes (G := ℤ) .A1 ![0, 1, 2] ![2, 3, 4] :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- **Sharpness at `k = 3` Across All 7 FGM Classes (`ℤ` / `U(1)`):** `min k = 3` is exact. -/
theorem three_scalar_int_realizes_all_seven_fgm_textures :
    MultiScalarAbelianRealizes (G := ℤ) .A1 ![0, 1, 2] ![2, 3, 4] ∧
    MultiScalarAbelianRealizes (G := ℤ) .A2 ![0, 2, 1] ![2, 3, 4] ∧
    MultiScalarAbelianRealizes (G := ℤ) .B1 ![1, 2, 0] ![0, 2, 3] ∧
    MultiScalarAbelianRealizes (G := ℤ) .B2 ![1, 0, 2] ![0, 2, 3] ∧
    MultiScalarAbelianRealizes (G := ℤ) .B3 ![1, 0, 2] ![2, 3, 4] ∧
    MultiScalarAbelianRealizes (G := ℤ) .B4 ![1, 2, 0] ![2, 3, 4] ∧
    MultiScalarAbelianRealizes (G := ℤ) .C  ![0, 1, -1] ![0, 1, -1] :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide⟩⟩

/-- **Dim-5 2HDM Witness for `A₁`:** `{2,3,4} ⊂ ZMod 5` is `{-(2·4), -(4+3), -(2·3)}`. -/
theorem two_higgs_z5_realizes_A1_dim5_witness :
    TwoHiggsWeinbergRealizes (G := ZMod 5) .A1 ![0, 1, 2] 4 3 :=
  ⟨by decide, by decide, by decide⟩

/-! ### 4. Monomial-Derived Renormalizable Scalar-Potential Parameter Counting -/

/-- Universal Abelian-invariant quartic (`d = 4`) monomials (`|Φ_a|⁴`, `|Φ_a|²|Φ_b|²`, `a < b`). -/
inductive UniversalQuarticMonomial (k : ℕ) where
  | selfQuartic (a : Fin k)
  | crossQuartic (a b : Fin k) (hab : a < b)
  deriving DecidableEq

/-- Universal Abelian-invariant renormalizable (`d ≤ 4`) monomials: `|Φ_a|²` plus quartics. -/
inductive UniversalScalarMonomial (k : ℕ) where
  | massSq (a : Fin k)
  | quartic (q : UniversalQuarticMonomial k)
  deriving DecidableEq

def UniversalScalarMonomial.charge {G : Type*} [AddCommGroup G] {k : ℕ}
    (q : Fin k → G) : UniversalScalarMonomial k → G
  | .massSq a => q a - q a
  | .quartic (.selfQuartic a) => (q a - q a) + (q a - q a)
  | .quartic (.crossQuartic a b _) => (q a - q a) + (q b - q b)

/-- Every universal monomial is invariant (`charge = 0`) under ANY Abelian symmetry `(G, q)`. -/
theorem UniversalScalarMonomial.charge_eq_zero {G : Type*} [AddCommGroup G] {k : ℕ}
    (q : Fin k → G) (m : UniversalScalarMonomial k) : m.charge q = 0 := by
  cases m with
  | massSq a => simp [UniversalScalarMonomial.charge]
  | quartic r => cases r <;> simp [UniversalScalarMonomial.charge]

private def pairTrichotomyEquiv (k : ℕ) :
    Fin k × Fin k ≃
      { p : Fin k × Fin k // p.1 < p.2 } ⊕ Fin k ⊕ { p : Fin k × Fin k // p.1 < p.2 } where
  toFun p := if h1 : p.1 < p.2 then Sum.inl ⟨p, h1⟩
    else if h2 : p.2 < p.1 then Sum.inr (Sum.inr ⟨(p.2, p.1), h2⟩) else Sum.inr (Sum.inl p.1)
  invFun | Sum.inl ⟨p, _⟩ => p | Sum.inr (Sum.inl a) => (a, a) | Sum.inr (Sum.inr ⟨p, _⟩) => (p.2, p.1)
  left_inv p := by
    rcases p with ⟨a, b⟩; dsimp only; split_ifs with h1 h2
    · rfl
    · rfl
    · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst hab; rfl
  right_inv x := by
    rcases x with ⟨⟨a, b⟩, h⟩ | a | ⟨⟨a, b⟩, h⟩
    · simp [h]
    · simp
    · simp [h, not_lt_of_gt h]

private lemma two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ n ih => cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel] at ih ⊢
      change 2 * (m + 1 + Nat.choose (m + 1) 2) = (m + 1 + 1) * (m + 1)
      have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      omega

theorem card_ordered_pairs_fin (k : ℕ) :
    Fintype.card { p : Fin k × Fin k // p.1 < p.2 } = Nat.choose k 2 := by
  have h1 := Fintype.card_congr (pairTrichotomyEquiv k)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at h1
  have h2 := two_mul_choose_two k
  have h3 : k * (k - 1) + k = k * k := by
    cases k with | zero => simp | succ n => simp [Nat.mul_succ, Nat.succ_mul]
  omega

def universalQuarticMonomialEquiv (k : ℕ) :
    UniversalQuarticMonomial k ≃ Fin k ⊕ { p : Fin k × Fin k // p.1 < p.2 } where
  toFun | .selfQuartic a => Sum.inl a | .crossQuartic a b hab => Sum.inr ⟨(a, b), hab⟩
  invFun | Sum.inl a => .selfQuartic a | Sum.inr ⟨⟨a, b⟩, hab⟩ => .crossQuartic a b hab
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | ⟨⟨a, b⟩, hab⟩ <;> rfl

def universalScalarMonomialEquiv (k : ℕ) :
    UniversalScalarMonomial k ≃ Fin k ⊕ UniversalQuarticMonomial k where
  toFun | .massSq a => Sum.inl a | .quartic q => Sum.inr q
  invFun | Sum.inl a => .massSq a | Sum.inr q => .quartic q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | q <;> rfl

instance (k : ℕ) : Fintype (UniversalQuarticMonomial k) :=
  Fintype.ofEquiv _ (universalQuarticMonomialEquiv k).symm

instance (k : ℕ) : Fintype (UniversalScalarMonomial k) :=
  Fintype.ofEquiv _ (universalScalarMonomialEquiv k).symm

theorem card_universalQuarticMonomial (k : ℕ) :
    Fintype.card (UniversalQuarticMonomial k) = k + Nat.choose k 2 := by
  rw [Fintype.card_congr (universalQuarticMonomialEquiv k)]; simp [card_ordered_pairs_fin]

theorem card_universalScalarMonomial (k : ℕ) :
    Fintype.card (UniversalScalarMonomial k) = 2 * k + Nat.choose k 2 := by
  rw [Fintype.card_congr (universalScalarMonomialEquiv k)]; simp [card_universalQuarticMonomial]; omega

def extraPotentialParamsSharedHiggs (k : ℕ) : ℕ :=
  Fintype.card (UniversalScalarMonomial k) - Fintype.card (UniversalScalarMonomial 1)
def extraQuarticParamsSharedHiggs (k : ℕ) : ℕ :=
  Fintype.card (UniversalQuarticMonomial k) - Fintype.card (UniversalQuarticMonomial 1)
def extraPotentialParamsBeyondSM (k : ℕ) : ℕ :=
  Fintype.card (UniversalScalarMonomial (k + 1)) - Fintype.card (UniversalScalarMonomial 1)
def extraQuarticParamsBeyondSM (k : ℕ) : ℕ :=
  Fintype.card (UniversalQuarticMonomial (k + 1)) - Fintype.card (UniversalQuarticMonomial 1)

private lemma choose_two_mono {a b : ℕ} (hab : a ≤ b) : Nat.choose a 2 ≤ Nat.choose b 2 := by
  have ha := two_mul_choose_two a; have hb := two_mul_choose_two b
  have := Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1); omega

/-- Exact derived scalar-potential counts at `k = 1, 2, 3` and general monotonicity. -/
theorem extraScalarPotential_exact_and_bounds :
    (Fintype.card (UniversalScalarMonomial 1) = 2 ∧ Fintype.card (UniversalQuarticMonomial 1) = 1) ∧
    (extraPotentialParamsSharedHiggs 3 = 7 ∧ extraQuarticParamsSharedHiggs 3 = 5) ∧
    (extraPotentialParamsBeyondSM 2 = 7 ∧ extraQuarticParamsBeyondSM 2 = 5) ∧
    (extraPotentialParamsBeyondSM 3 = 12 ∧ extraQuarticParamsBeyondSM 3 = 9) ∧
    (∀ k, 3 ≤ k → 7 ≤ extraPotentialParamsSharedHiggs k ∧ 5 ≤ extraQuarticParamsSharedHiggs k) ∧
    (∀ k, 2 ≤ k → 7 ≤ extraPotentialParamsBeyondSM k ∧ 5 ≤ extraQuarticParamsBeyondSM k) ∧
    (∀ k, 3 ≤ k → 12 ≤ extraPotentialParamsBeyondSM k ∧ 9 ≤ extraQuarticParamsBeyondSM k) := by
  have h1S : Fintype.card (UniversalScalarMonomial 1) = 2 := by rw [card_universalScalarMonomial]; decide
  have h1Q : Fintype.card (UniversalQuarticMonomial 1) = 1 := by rw [card_universalQuarticMonomial]; decide
  refine ⟨⟨h1S, h1Q⟩,
    ⟨by unfold extraPotentialParamsSharedHiggs; rw [card_universalScalarMonomial, h1S]; decide,
     by unfold extraQuarticParamsSharedHiggs; rw [card_universalQuarticMonomial, h1Q]; decide⟩,
    ⟨by unfold extraPotentialParamsBeyondSM; rw [card_universalScalarMonomial, h1S]; decide,
     by unfold extraQuarticParamsBeyondSM; rw [card_universalQuarticMonomial, h1Q]; decide⟩,
    ⟨by unfold extraPotentialParamsBeyondSM; rw [card_universalScalarMonomial, h1S]; decide,
     by unfold extraQuarticParamsBeyondSM; rw [card_universalQuarticMonomial, h1Q]; decide⟩,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have hc : 3 ≤ Nat.choose k 2 := le_trans (by decide) (choose_two_mono hk)
    unfold extraPotentialParamsSharedHiggs extraQuarticParamsSharedHiggs
    rw [card_universalScalarMonomial, card_universalQuarticMonomial, h1S, h1Q]; omega
  · have hc : 3 ≤ Nat.choose (k + 1) 2 := le_trans (by decide) (choose_two_mono (show 3 ≤ k + 1 by omega))
    unfold extraPotentialParamsBeyondSM extraQuarticParamsBeyondSM
    rw [card_universalScalarMonomial, card_universalQuarticMonomial, h1S, h1Q]; omega
  · have hc : 6 ≤ Nat.choose (k + 1) 2 := le_trans (by decide) (choose_two_mono (show 4 ≤ k + 1 by omega))
    unfold extraPotentialParamsBeyondSM extraQuarticParamsBeyondSM
    rw [card_universalScalarMonomial, card_universalQuarticMonomial, h1S, h1Q]; omega

/-! ### 5. UV-Complete Abelian Pricing of `A₁` and All 7 FGM Two-Zero Textures -/

/-- **Main Theorem 1 (`uv_three_scalar_potential_consumes_A1_margin`):**
Connects the PDG 2024 / NuFIT 5.3 / DESI-compatible `twoZeroA1DataWitness` (`5` EFT params vs.
`9` orbit–stabilizer observables, `+4` EFT prediction margin) to any linear Abelian UV completion over ANY
additive Abelian group `G`. Since `3 ≤ k` is forced, universal scalar-potential couplings invert
the `+4` EFT prediction margin into strictly negative UV neutrino prediction margin (`≤ -3` / `≤ -1`
shared-Higgs; `≤ -8` / `≤ -5` beyond-SM Type-II/flavons). -/
theorem uv_three_scalar_potential_consumes_A1_margin
    {G : Type*} [AddCommGroup G] {k : ℕ} (qL : Fin 3 → G) (qS : Fin k → G)
    (hReal : MultiScalarAbelianRealizes .A1 qL qS) :
    let m := ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness
    let obs : ℤ := derivedMajoranaObsDim 3 m.massMatrix.rank
    let pEFT : ℤ := m.derivedNewParams
    3 ≤ k ∧ obs - pEFT = 4 ∧
    obs - (pEFT + (extraPotentialParamsSharedHiggs k : ℤ)) ≤ -3 ∧
    obs - (pEFT + (extraQuarticParamsSharedHiggs k : ℤ)) ≤ -1 ∧
    obs - (pEFT + (extraPotentialParamsBeyondSM k : ℤ)) ≤ -8 ∧
    obs - (pEFT + (extraQuarticParamsBeyondSM k : ℤ)) ≤ -5 := by
  have hk3 : 3 ≤ k := (multi_scalar_cardinality_lower_bounds .A1 qL qS hReal).2.1 rfl
  have hRef := data_compatible_A1_positive_predictivity_witness.1
  have hObs : derivedMajoranaObsDim 3
      (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness).massMatrix.rank = 9 := hRef.2.2.2.1
  have hPar : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness).derivedNewParams = 5 := hRef.2.2.2.2.1
  have hSh := extraScalarPotential_exact_and_bounds.2.2.2.2.1 k hk3
  have hBy := extraScalarPotential_exact_and_bounds.2.2.2.2.2.2 k hk3
  dsimp only; rw [hObs, hPar]; omega

/-- **Main Theorem 2 (`uv_abelian_all_seven_fgm_beyond_sm_negative_margin`):**
For ALL 7 FGM two-zero classes (`5` EFT params vs. `9` observables) and ANY linear Abelian
completion with `k` new scalars beyond the SM Higgs over ANY Abelian `G`: `2 ≤ k`, giving UV
prediction margin `≤ -3` (`≤ -1` pure quartics), strengthening to `3 ≤ k` and `≤ -8` (`≤ -5` pure quartics)
whenever `G` is `3`-torsion-free (including `U(1)`) or `c ∈ {A1, A2, B3, B4, C}`. -/
theorem uv_abelian_all_seven_fgm_beyond_sm_negative_margin
    {G : Type*} [AddCommGroup G] {k : ℕ} (c : TwoZeroClass) (hFGM : c.isFGMViable = true)
    (qL : Fin 3 → G) (qS : Fin k → G) (hReal : MultiScalarAbelianRealizes c qL qS) :
    let obs : ℤ := derivedMajoranaObsDim 3 3
    let pEFT : ℤ := 5
    2 ≤ k ∧
    obs - (pEFT + (extraPotentialParamsBeyondSM k : ℤ)) ≤ -3 ∧
    obs - (pEFT + (extraQuarticParamsBeyondSM k : ℤ)) ≤ -1 ∧
    (((∀ x : G, (3 : ℤ) • x = 0 → x = 0) ∨ c.requiresThreeScalarsAnyAbelian = true) →
      3 ≤ k ∧ obs - (pEFT + (extraPotentialParamsBeyondSM k : ℤ)) ≤ -8 ∧
      obs - (pEFT + (extraQuarticParamsBeyondSM k : ℤ)) ≤ -5) := by
  have hNotE : c.isEClass = false := by cases c <;> simp_all [TwoZeroClass.isFGMViable, TwoZeroClass.isEClass]
  have hBounds := multi_scalar_cardinality_lower_bounds c qL qS hReal
  have hk2 : 2 ≤ k := hBounds.1 hNotE
  have hObs : derivedMajoranaObsDim 3 3 = 9 := derivedMajoranaObsDim_three_exact.2.2.2.2.1
  have hBy2 := extraScalarPotential_exact_and_bounds.2.2.2.2.2.1 k hk2
  dsimp only; rw [hObs]
  refine ⟨hk2, by omega, by omega, fun hCond => ?_⟩
  have hk3 : 3 ≤ k := hCond.elim (fun hTF => hBounds.2.2 hTF hFGM) hBounds.2.1
  have hBy3 := extraScalarPotential_exact_and_bounds.2.2.2.2.2.2 k hk3
  exact ⟨hk3, by omega, by omega⟩

end EverythingIsALie.Gauge.Predictivity