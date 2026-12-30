/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.BulkWilsonLimit

/-!
# Infinite-Volume String Tensions, Loop-Charge Screening & Finite-`κ` Phase Separation (`q ≥ 2`)

Establishes the infinite-volume string tensions, loop-charge screening dichotomy, and genuine
finite-`κ` phase separation for the unified 4D `U(1)` charge-`q` gauge–Higgs model:

1. **String-Tension Sandwich & Monotonicity (`u1ChargeQStringTension_sandwich`,
   `u1ChargeQUpperStringTension_antitone_beta`):**
   `0 ≤ σ_W^{ℤ_q, free} ≤ σ_W^{Higgs} ≤ σ_W^{U(1)}` and antitone monotonicity in `β > 0`.
2. **All-`β > 0`, All-`κ > 0` Charge-`q` Loop Screening (`u1ChargeQ_charge_q_perimeter_law`):**
   For EVERY `q ≥ 1`, `β > 0`, and `κ > 0`, the charge-`q` Wilson loop obeys a perimeter law and
   has exact vanishing string tension (`σ_W(q, β, κ, r = q) = 0`).
   - At `q = 1`, this gives the fundamental (`r = 1`) perimeter law for all `κ > 0` (strictly
     requiring `κ > 0`, since `κ = 0` reduces to pure `U(1)` Villain which has an area law for
     `0 < β ≤ 1 / 210`).
   - At `q ≥ 2`, charge-`q` loops obey a perimeter law for all `κ > 0`, whereas loops with
     `(r : ZMod q) ≠ 0` obey an area law at small `β ≤ 1 / 210` for EVERY `κ ≥ 0`!
3. **Genuine Finite-`κ` Phase Separation (`∀ q ≥ 2, ∀ κ ≥ 0, (r : ZMod q) ≠ 0`):**
   - Small `β` (`0 < β ≤ 1 / 210`): `1 / (4β) ≤ σ_W^{lower}(q, β, κ, r)` uniformly for ALL `κ ≥ 0`.
   - Large `β` (`170 ≤ β`): `σ_W^{upper}(q, β, κ, r) = 0` and uniform perimeter law for ALL `κ ≥ 0`.
   - Single sharp critical coupling `u1ChargeQCriticalCoupling q κ r ∈ [1 / 210, 170]` for EVERY
     `q ≥ 2` and EVERY `κ ≥ 0`.

## Scope
- The large-`β` perimeter law (`β ≥ 170`) for `W_1` holds for all `κ ≥ 0` and does NOT distinguish
  the small-`κ` Coulomb phase from the large-`κ` `ℤ_q`-Higgs phase (that distinction is not covered
  here).
- Neither the order of the `q ≥ 2` deconfinement transition nor uniqueness of the transition point
  along a general curve is claimed here.
-/

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

noncomputable section

/-! ### 1. Infinite-Volume String Tensions & Monotonicity -/

/-- Normalized `-log (u1ChargeQBulkWilson q β κ 0 r (n + 1) (n + 1)) / (n + 1)²` sequence on `ℤ⁴`. -/
def u1ChargeQSquareLoopLogArea (q : ℕ) (β κ : ℝ) (r : ℤ) (n : ℕ) : ℝ :=
  -Real.log (u1ChargeQBulkWilson q β κ (fun _ => 0) r (n + 1) (n + 1)) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

def u1ChargeQLowerStringTension (q : ℕ) (β κ : ℝ) (r : ℤ) : ℝ :=
  liminf (u1ChargeQSquareLoopLogArea q β κ r) atTop

def u1ChargeQUpperStringTension (q : ℕ) (β κ : ℝ) (r : ℤ) : ℝ :=
  limsup (u1ChargeQSquareLoopLogArea q β κ r) atTop

lemma u1ChargeQSquareLoopLogArea_ordering (q : ℕ) [NeZero q] {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (r : ℤ) (n : ℕ) :
    0 ≤ u1ChargeQSquareLoopLogArea q β κ r n ∧
    znFreeSquareLoopLogArea q β r n ≤ u1ChargeQSquareLoopLogArea q β κ r n ∧
    u1ChargeQSquareLoopLogArea q β κ r n ≤ u1SquareLoopLogArea β r n ∧
    u1SquareLoopLogArea β r n ≤ (r : ℝ) ^ 2 / (2 * β) := by
  have hS := u1ChargeQBulkWilson_sandwich_u1_zn q (fun _ => 0) r (n + 1) (n + 1) (by omega) (by omega) hβ hκ
  have hU1B := u1VillainBulkWilson_bounds (fun _ => 0) r (n + 1) (n + 1) (by omega) (by omega) hβ
  have hZN1 := znFreeBulkWilson_le_znColdBulkWilson q (fun _ => 0) r (n + 1) (n + 1) (by omega) (by omega) hβ
  have hU1Pos : 0 < u1VillainBulkWilson β (fun _ => 0) r (n + 1) (n + 1) := lt_of_lt_of_le (Real.exp_pos _) hU1B.1
  have hQPos : 0 < u1ChargeQBulkWilson q β κ (fun _ => 0) r (n + 1) (n + 1) := lt_of_lt_of_le hU1Pos hS.1
  have hQLe1 : u1ChargeQBulkWilson q β κ (fun _ => 0) r (n + 1) (n + 1) ≤ 1 := hS.2.trans (hZN1.1.trans hZN1.2)
  have hDenPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (by linarith [Real.log_nonpos hQPos.le hQLe1]) hDenPos.le,
    div_le_div_of_nonneg_right (by linarith [Real.log_le_log hQPos hS.2]) hDenPos.le,
    div_le_div_of_nonneg_right (by linarith [Real.log_le_log hU1Pos hS.1]) hDenPos.le,
    (u1SquareLoopLogArea_bounds hβ r n).2⟩

private lemma u1ChargeQ_bdd (q : ℕ) [NeZero q] {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (r : ℤ) :
    IsCoboundedUnder (· ≤ ·) atTop (u1ChargeQSquareLoopLogArea q β κ r) ∧
    IsBoundedUnder (· ≤ ·) atTop (u1ChargeQSquareLoopLogArea q β κ r) ∧
    IsBoundedUnder (· ≥ ·) atTop (u1ChargeQSquareLoopLogArea q β κ r) ∧
    IsCoboundedUnder (· ≥ ·) atTop (u1ChargeQSquareLoopLogArea q β κ r) := by
  have hB : ∀ n, 0 ≤ u1ChargeQSquareLoopLogArea q β κ r n ∧
      u1ChargeQSquareLoopLogArea q β κ r n ≤ (r : ℝ) ^ 2 / (2 * β) := fun n =>
    let h := u1ChargeQSquareLoopLogArea_ordering q hβ hκ r n; ⟨h.1, h.2.2.1.trans h.2.2.2⟩
  exact ⟨isCoboundedUnder_le_of_le atTop fun n => (hB n).1,
    isBoundedUnder_of ⟨(r : ℝ) ^ 2 / (2 * β), fun n => (hB n).2⟩,
    isBoundedUnder_of ⟨0, fun n => (hB n).1⟩,
    isCoboundedUnder_ge_of_le atTop fun n => (hB n).2⟩

/-- Universal string-tension sandwich `znFree ≤ Charge-q Higgs ≤ U(1)` (`∀ q ≥ 1, β > 0, κ ≥ 0`). -/
theorem u1ChargeQStringTension_sandwich (q : ℕ) [NeZero q] {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (r : ℤ) :
    0 ≤ u1ChargeQLowerStringTension q β κ r ∧
    znFreeWilsonLowerStringTension q β r ≤ u1ChargeQLowerStringTension q β κ r ∧
    u1ChargeQLowerStringTension q β κ r ≤ u1ChargeQUpperStringTension q β κ r ∧
    u1ChargeQUpperStringTension q β κ r ≤ u1UpperStringTension β r := by
  have hB := u1ChargeQ_bdd q hβ hκ r
  have hZNGe : IsBoundedUnder (· ≥ ·) atTop (znFreeSquareLoopLogArea q β r) :=
    isBoundedUnder_of ⟨0, fun n => let h := znSquareLoopLogArea_ordering q hβ r n; h.1.trans h.2.1⟩
  refine ⟨le_liminf_of_le hB.2.2.2 (Eventually.of_forall fun n => (u1ChargeQSquareLoopLogArea_ordering q hβ hκ r n).1),
    liminf_le_liminf (Eventually.of_forall fun n => (u1ChargeQSquareLoopLogArea_ordering q hβ hκ r n).2.1) hZNGe hB.2.2.2,
    liminf_le_limsup hB.2.1 hB.2.2.1,
    limsup_le_limsup (Eventually.of_forall fun n => (u1ChargeQSquareLoopLogArea_ordering q hβ hκ r n).2.2.1) hB.1
      (u1SquareLoopLogArea_isBoundedUnder_le hβ r)⟩

/-- Coupling `β`-monotonicity of `u1ChargeQUpperStringTension` (antitone in `β > 0`). -/
theorem u1ChargeQUpperStringTension_antitone_beta (q : ℕ) [NeZero q] {β₁ β₂ κ : ℝ}
    (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (hκ : 0 ≤ κ) (r : ℤ) :
    u1ChargeQUpperStringTension q β₂ κ r ≤ u1ChargeQUpperStringTension q β₁ κ r := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hLe
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_) (u1ChargeQ_bdd q hβ₂ hκ r).1 (u1ChargeQ_bdd q hβ₁ hκ r).2.1
  have hPos : 0 < u1ChargeQBulkWilson q β₁ κ (fun _ => 0) r (n + 1) (n + 1) :=
    lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _)
      (u1VillainBulkWilson_bounds (fun _ => 0) r (n + 1) (n + 1) (by omega) (by omega) hβ₁).1)
      (u1ChargeQBulkWilson_sandwich_u1_zn q (fun _ => 0) r (n + 1) (n + 1) (by omega) (by omega) hβ₁ hκ).1
  have hM := u1ChargeQBulkWilson_mono_beta q (fun _ => 0) r (n + 1) (n + 1) (by omega) (by omega) hβ₁ hLe hκ
  exact div_le_div_of_nonneg_right (by linarith [Real.log_le_log hPos hM]) (by positivity)

lemma tendsto_u1ChargeQSquareLoopLogArea_zero_iff (q : ℕ) [NeZero q] {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (r : ℤ) :
    u1ChargeQUpperStringTension q β κ r = 0 ↔ Tendsto (u1ChargeQSquareLoopLogArea q β κ r) atTop (nhds 0) := by
  constructor
  · intro h0
    have hO := u1ChargeQStringTension_sandwich q hβ hκ r
    have hB := u1ChargeQ_bdd q hβ hκ r
    have hLinf : u1ChargeQLowerStringTension q β κ r = 0 := le_antisymm (hO.2.2.1.trans_eq h0) hO.1
    exact tendsto_of_le_liminf_of_limsup_le (by rw [← u1ChargeQLowerStringTension, hLinf])
      (by rw [← u1ChargeQUpperStringTension, h0]) hB.2.1 hB.2.2.1
  · intro hT; exact hT.limsup_eq

/-! ### 2. All-`β > 0`, All-`κ > 0` Charge-`q` Loop Screening (`∀ q ≥ 1`) -/

private lemma card_supp_rect_le (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ)
    (hV : InteriorRectValid L x₀ R T) :
    ((Finset.univ : Finset (BoxCell L 1)).filter (fun e => boxInteriorRectLoopCurrent L x₀ R T e ≠ 0)).card ≤
      2 * R + 2 * T := by
  classical
  rcases hV with ⟨hR, hRL, h1L, h2L, hT, hTL⟩
  have hV' : InteriorRectValid L x₀ R T := ⟨hR, hRL, h1L, h2L, hT, hTL⟩
  let F0b : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin R =>
    ⟨(dir1 0, fun μ =>
        if h0 : μ = 0 then ⟨x₀ 0 + k.val, by subst h0; have := k.isLt; omega⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩
        else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; omega⟩),
      fun μ hμ => by have h0 : μ = 0 := Finset.mem_singleton.mp hμ; subst h0; simp only [↓reduceDIte]; have := k.isLt; omega⟩
  let F0t : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin R =>
    ⟨(dir1 0, fun μ =>
        if h0 : μ = 0 then ⟨x₀ 0 + k.val, by subst h0; have := k.isLt; omega⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩
        else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3 + T, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; exact hTL⟩),
      fun μ hμ => by have h0 : μ = 0 := Finset.mem_singleton.mp hμ; subst h0; simp only [↓reduceDIte]; have := k.isLt; omega⟩
  let F3r : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin T =>
    ⟨(dir1 3, fun μ =>
        if h0 : μ = 0 then ⟨x₀ 0 + R, by subst h0; exact hRL⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩
        else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3 + k.val, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; have := k.isLt; omega⟩),
      fun μ hμ => by have h3 : μ = 3 := Finset.mem_singleton.mp hμ; subst h3; simp only [↓reduceDIte, (by decide : (3 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]; have := k.isLt; omega⟩
  let F3l : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin T =>
    ⟨(dir1 3, fun μ =>
        if h0 : μ = 0 then ⟨x₀ 0, by subst h0; omega⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩
        else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3 + k.val, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; have := k.isLt; omega⟩),
      fun μ hμ => by have h3 : μ = 3 := Finset.mem_singleton.mp hμ; subst h3; simp only [↓reduceDIte, (by decide : (3 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]; have := k.isLt; omega⟩
  have hSub : (Finset.univ : Finset (BoxCell L 1)).filter (fun e => boxInteriorRectLoopCurrent L x₀ R T e ≠ 0) ⊆
      (F0b ∪ F0t) ∪ (F3r ∪ F3l) := fun e he => by
    have hne : boxInteriorRectLoopCurrent L x₀ R T e ≠ 0 := (Finset.mem_filter.mp he).2
    rw [boxInteriorRectLoopCurrent_apply L x₀ R T hV' e] at hne
    simp only [Finset.mem_union]
    by_cases h0 : e.1.1 = dir1 0
    · rw [if_pos h0] at hne; left
      by_cases hb : x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ (e.1.2 3).val = x₀ 3
      · left; exact Finset.mem_image.mpr ⟨⟨(e.1.2 0).val - x₀ 0, by omega⟩, Finset.mem_univ _,
          boxCell_ext (congrArg Subtype.val h0.symm) fun ρ => by fin_cases ρ <;> simp [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]; omega⟩
      · rw [if_neg hb] at hne
        by_cases ht : x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ (e.1.2 3).val = x₀ 3 + T
        · right; exact Finset.mem_image.mpr ⟨⟨(e.1.2 0).val - x₀ 0, by omega⟩, Finset.mem_univ _,
            boxCell_ext (congrArg Subtype.val h0.symm) fun ρ => by fin_cases ρ <;> simp [ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]; omega⟩
        · rw [if_neg ht] at hne; exact absurd rfl hne
    · rw [if_neg h0] at hne
      by_cases h3 : e.1.1 = dir1 3
      · rw [if_pos h3] at hne; right
        by_cases hr : (e.1.2 0).val = x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T
        · left; exact Finset.mem_image.mpr ⟨⟨(e.1.2 3).val - x₀ 3, by omega⟩, Finset.mem_univ _,
            boxCell_ext (congrArg Subtype.val h3.symm) fun ρ => by fin_cases ρ <;> simp [hr.1, hr.2.1, hr.2.2.1]; omega⟩
        · rw [if_neg hr] at hne
          by_cases hl : (e.1.2 0).val = x₀ 0 ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T
          · right; exact Finset.mem_image.mpr ⟨⟨(e.1.2 3).val - x₀ 3, by omega⟩, Finset.mem_univ _,
              boxCell_ext (congrArg Subtype.val h3.symm) fun ρ => by fin_cases ρ <;> simp [hl.1, hl.2.1, hl.2.2.1]; omega⟩
          · rw [if_neg hl] at hne; exact absurd rfl hne
      · rw [if_neg h3] at hne; exact absurd rfl hne
  have h1 : F0b.card ≤ R := Finset.card_image_le.trans (by simp)
  have h2 : F0t.card ≤ R := Finset.card_image_le.trans (by simp)
  have h3 : F3r.card ≤ T := Finset.card_image_le.trans (by simp)
  have h4 : F3l.card ≤ T := Finset.card_image_le.trans (by simp)
  calc ((Finset.univ : Finset (BoxCell L 1)).filter (fun e => boxInteriorRectLoopCurrent L x₀ R T e ≠ 0)).card
      ≤ ((F0b ∪ F0t) ∪ (F3r ∪ F3l)).card := Finset.card_le_card hSub
    _ ≤ (F0b ∪ F0t).card + (F3r ∪ F3l).card := Finset.card_union_le _ _
    _ ≤ (F0b.card + F0t.card) + (F3r.card + F3l.card) := add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ 2 * R + 2 * T := by omega

/-- **All-`β > 0`, All-`κ > 0` Charge-`q` Perimeter Law & Zero String Tension (`∀ q ≥ 1`):**
For EVERY `q ≥ 1`, `β > 0`, and `κ > 0`, the charge-`q` Wilson loop obeys a perimeter law
`exp(-(-log(I₁(κ)/Z₁(κ))) * (2R + 2T)) ≤ u1ChargeQBulkWilson q β κ v₀ q R T ≤ 1` and has exact
vanishing string tension (`u1ChargeQUpperStringTension q β κ q = 0`). -/
theorem u1ChargeQ_charge_q_perimeter_law (q : ℕ) [NeZero q] {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    let cκ : ℝ := -Real.log (i1HiggsR κ / z1HiggsR κ)
    0 < cκ ∧
    (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      Real.exp (-cκ * (2 * (R : ℝ) + 2 * (T : ℝ))) ≤ u1ChargeQBulkWilson q β κ v₀ (q : ℤ) R T ∧
      u1ChargeQBulkWilson q β κ v₀ (q : ℤ) R T ≤ 1) ∧
    u1ChargeQLowerStringTension q β κ (q : ℤ) = 0 ∧
    u1ChargeQUpperStringTension q β κ (q : ℤ) = 0 ∧
    Tendsto (u1ChargeQSquareLoopLogArea q β κ (q : ℤ)) atTop (nhds 0) := by
  intro cκ
  have hRatPos : 0 < i1HiggsR κ / z1HiggsR κ := div_pos (i1HiggsR_pos hκ) (z1HiggsR_pos κ)
  have hRatLt1 : i1HiggsR κ / z1HiggsR κ < 1 := (div_lt_one (z1HiggsR_pos κ)).mpr (i1HiggsR_lt_z1HiggsR κ)
  have hcκPos : 0 < cκ := by dsimp only [cκ]; linarith [Real.log_neg hRatPos hRatLt1]
  have hPerim : ∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      Real.exp (-cκ * (2 * (R : ℝ) + 2 * (T : ℝ))) ≤ u1ChargeQBulkWilson q β κ v₀ (q : ℤ) R T ∧
      u1ChargeQBulkWilson q β κ v₀ (q : ℤ) R T ≤ 1 := fun v₀ R T hR hT => by
    have hCen := tendsto_u1ChargeQRectBulk_centeredBox q v₀ (q : ℤ) R T hR hT hβ hκ.le
    refine ⟨ge_of_tendsto hCen ?_, le_of_tendsto hCen (Eventually.of_forall fun n =>
        u1ChargeQRectBulkExpect_le_one q _ _ _ _ _ _ hβ hκ.le)⟩
    filter_upwards [isExhaustionU1_centeredBox v₀ (minBoxL R T)] with n hn
    have hIn : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hn⟩
    have hV := rectInBoxU1_to_interiorValid hIn
    unfold u1ChargeQRectBulkExpect; rw [if_pos hIn]
    set x₀ : Fin 4 → ℕ := fun μ => (v₀ μ - centeredBoxLo n μ).toNat
    have hVal : ∀ e : BoxCell (centeredBoxL n) 1,
        boxInteriorRectLoopCurrent (centeredBoxL n) x₀ R T e = 0 ∨
        boxInteriorRectLoopCurrent (centeredBoxL n) x₀ R T e = 1 ∨
        boxInteriorRectLoopCurrent (centeredBoxL n) x₀ R T e = -1 := fun e => by
      rw [boxInteriorRectLoopCurrent_apply (centeredBoxL n) x₀ R T hV e]; split_ifs <;> simp
    have hPL := (u1ChargeQUnitaryWilsonExpectRe_charge_q_perimeter_law (centeredBoxL n) q hβ hκ hVal).1
    have hPowLe : (i1HiggsR κ / z1HiggsR κ) ^ (2 * R + 2 * T) ≤
        (i1HiggsR κ / z1HiggsR κ) ^ ((Finset.univ : Finset (BoxCell (centeredBoxL n) 1)).filter
          (fun e => boxInteriorRectLoopCurrent (centeredBoxL n) x₀ R T e ≠ 0)).card :=
      pow_le_pow_of_le_one hRatPos.le hRatLt1.le (card_supp_rect_le _ x₀ R T hV)
    have hExpEq : Real.exp (-cκ * (2 * (R : ℝ) + 2 * (T : ℝ))) = (i1HiggsR κ / z1HiggsR κ) ^ (2 * R + 2 * T) := by
      dsimp only [cκ]; rw [neg_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hRatPos]; congr 1; push_cast; ring
    exact (hExpEq ▸ hPowLe).trans hPL
  have hT : Tendsto (u1ChargeQSquareLoopLogArea q β κ (q : ℤ)) atTop (nhds 0) := by
    have hUpper : Tendsto (fun n : ℕ => (4 * cκ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n => (u1ChargeQSquareLoopLogArea_ordering q hβ hκ.le (q : ℤ) n).1)
      (Eventually.of_forall fun n => ?_)
    have hP := (hPerim (fun _ => 0) (n + 1) (n + 1) (by omega) (by omega)).1
    have hLog := Real.log_le_log (Real.exp_pos _) hP
    rw [Real.log_exp] at hLog
    have hnPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc u1ChargeQSquareLoopLogArea q β κ (q : ℤ) n
        ≤ (4 * cκ * ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (4 * cκ) / ((n + 1 : ℕ) : ℝ) := by field_simp [hnPos.ne']
  exact ⟨hcκPos, hPerim, hT.liminf_eq, hT.limsup_eq, hT⟩

/-! ### 3. Genuine Finite-`κ` Phase Separation for Every `q ≥ 2` and Every `κ ≥ 0` -/

/-- **Small-`β` Area Law for Every `q ≥ 2`, Every `κ ≥ 0`, and Every `(r : ZMod q) ≠ 0`:**
Uniform in `κ ≥ 0` (including arbitrarily large `κ`), finite-box and infinite-volume expectations
satisfy `0 < W ≤ exp(-(1 / (4β)) R T)` and `1 / (4β) ≤ σ_W^{lower}(q, β, κ, r)`. -/
theorem u1ChargeQ_small_beta_area_law (q : ℕ) [NeZero q] {β κ : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / 210)
    (hκ : 0 ≤ κ) {r : ℤ} (hr : (r : ZMod q) ≠ 0) :
    1 / (4 * β) ≤ u1ChargeQLowerStringTension q β κ r ∧
    (∀ (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ), InteriorRectValid L x₀ R T →
      0 < u1ChargeQUnitaryWilsonExpectRe L q β κ r (boxInteriorRectLoopCurrent L x₀ R T) ∧
      u1ChargeQUnitaryWilsonExpectRe L q β κ r (boxInteriorRectLoopCurrent L x₀ R T) ≤
        Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ))) ∧
    (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      0 < u1ChargeQBulkWilson q β κ v₀ r R T ∧
      u1ChargeQBulkWilson q β κ v₀ r R T ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ))) := by
  have hrNe0 : r ≠ 0 := fun h0 => hr (by rw [h0, Int.cast_zero])
  have hSig := zn_small_beta_wilson_stringTension_ge q hβ hSmall hr
  have hO := u1ChargeQStringTension_sandwich q hβ hκ r
  refine ⟨(hSig.1.trans hSig.2).trans hO.2.1, fun L x₀ R T hV => ?_, fun v₀ R T hR hT => ?_⟩
  · have hS := u1ChargeQ_sandwich_u1_zn L q hβ hκ r (boxInteriorRectLoopCurrent L x₀ R T)
    have hU1 := boxVillain_interiorRect_area_law hβ hSmall hrNe0 L x₀ R T hV
    have hZN := znFree_interiorRect_area_law L q hβ hSmall x₀ hr R T hV
    have hEqJ : (fun e : BoxCell L 1 => ((r * boxInteriorRectLoopCurrent L x₀ R T e : ℤ) : ZMod q)) =
        znRectLoopCurrent L q x₀ r R T := funext fun e => by unfold znRectLoopCurrent; simp only [Int.cast_mul]
    exact ⟨lt_of_lt_of_le hU1.1 hS.1, (hEqJ ▸ hS.2).trans hZN.2⟩
  · have hS := u1ChargeQBulkWilson_sandwich_u1_zn q v₀ r R T hR hT hβ hκ
    have hU1 := u1VillainBulkWilson_area_law hβ hSmall v₀ hrNe0 R T hR hT
    have hZN := znFreeBulkWilson_area_law q hβ hSmall v₀ hr R T hR hT
    exact ⟨lt_of_lt_of_le hU1.1 hS.1, hS.2.trans hZN.2⟩

/-- **Large-`β` Perimeter Law for Every `q ≥ 1`, Every `κ ≥ 0`, and Every `r : ℤ` (`170 ≤ β`):**
Uniform in `κ ≥ 0`, `σ_W(q, β, κ, r) = 0` and finite-box + bulk expectations obey the perimeter
lower bound inherited from pure 4D `U(1)` Villain at `κ = 0`.
(Scope note: this perimeter law does NOT distinguish the small-`κ` Coulomb phase from the large-`κ`
`ℤ_q`-Higgs phase.) -/
theorem u1ChargeQ_large_beta_perimeter_law (q : ℕ) [NeZero q] {β κ : ℝ} (hβ : 170 ≤ β) (hκ : 0 ≤ κ)
    (r : ℤ) :
    u1ChargeQLowerStringTension q β κ r = 0 ∧
    u1ChargeQUpperStringTension q β κ r = 0 ∧
    Tendsto (u1ChargeQSquareLoopLogArea q β κ r) atTop (nhds 0) ∧
    (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      Real.exp (-((1 / (2 * β) + 1) * (r : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
        u1ChargeQBulkWilson q β κ v₀ r R T ∧
      u1ChargeQBulkWilson q β κ v₀ r R T ≤ 1) := by
  have hβPos : 0 < β := by linarith
  have hO := u1ChargeQStringTension_sandwich q hβPos hκ r
  have hU1Zero := (u1_large_beta_stringTension_eq_zero hβ r).2.1
  have hUp0 : u1ChargeQUpperStringTension q β κ r = 0 :=
    le_antisymm (hO.2.2.2.trans_eq hU1Zero) (hO.1.trans hO.2.2.1)
  have hLow0 : u1ChargeQLowerStringTension q β κ r = 0 := le_antisymm (hO.2.2.1.trans_eq hUp0) hO.1
  refine ⟨hLow0, hUp0, (tendsto_u1ChargeQSquareLoopLogArea_zero_iff q hβPos hκ r).mp hUp0,
    fun v₀ R T hR hT => ?_⟩
  have hP := u1VillainBulkWilson_perimeter_law hβ v₀ r R T hR hT
  have hS := u1ChargeQBulkWilson_sandwich_u1_zn q v₀ r R T hR hT hβPos hκ
  have hZN1 := znFreeBulkWilson_le_znColdBulkWilson q v₀ r R T hR hT hβPos
  exact ⟨hP.1.trans hS.1, hS.2.trans (hZN1.1.trans hZN1.2)⟩

/-- Sharp electric critical coupling `β_c(q, κ, r) = sup { β > 0 | σ_W^{upper}(q, β, κ, r) > 0 }`. -/
def u1ChargeQCriticalCoupling (q : ℕ) (κ : ℝ) (r : ℤ) : ℝ :=
  sSup { β : ℝ | 0 < β ∧ 0 < u1ChargeQUpperStringTension q β κ r }

/-- **Finite-`κ` Phase Separation & Sharp Critical Coupling (`∀ q ≥ 2, ∀ κ ≥ 0, (r : ZMod q) ≠ 0`):**
For EVERY `q ≥ 2`, EVERY `κ ≥ 0` (including arbitrarily large `κ`), and every loop charge `r` not
divisible by `q`, `u1ChargeQCriticalCoupling q κ r ∈ [1 / 210, 170]` separates strictly positive
upper string tension (`∀ β ∈ (0, β_c)`) from exact vanishing string tension (`∀ β > β_c`). -/
theorem u1ChargeQCriticalCoupling_sharp_threshold (q : ℕ) [NeZero q] {κ : ℝ} (hκ : 0 ≤ κ)
    {r : ℤ} (hr : (r : ZMod q) ≠ 0) :
    (1 : ℝ) / 210 ≤ u1ChargeQCriticalCoupling q κ r ∧ u1ChargeQCriticalCoupling q κ r ≤ 170 ∧
    (∀ β : ℝ, 0 < β → β < u1ChargeQCriticalCoupling q κ r → 0 < u1ChargeQUpperStringTension q β κ r) ∧
    (∀ β : ℝ, u1ChargeQCriticalCoupling q κ r < β →
      u1ChargeQLowerStringTension q β κ r = 0 ∧ u1ChargeQUpperStringTension q β κ r = 0 ∧
      Tendsto (u1ChargeQSquareLoopLogArea q β κ r) atTop (nhds 0)) := by
  set S : Set ℝ := { β : ℝ | 0 < β ∧ 0 < u1ChargeQUpperStringTension q β κ r }
  have h1210 : (0 : ℝ) < 1 / 210 := by norm_num
  have hSmallIn : (1 : ℝ) / 210 ∈ S := by
    have hLow := (u1ChargeQ_small_beta_area_law q h1210 le_rfl hκ hr).1
    have hO := u1ChargeQStringTension_sandwich q h1210 hκ r
    exact ⟨h1210, lt_of_lt_of_le (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * (1 / 210))) hLow) hO.2.2.1⟩
  have hUb : ∀ β ∈ S, β ≤ 170 := fun β hβS => by
    by_contra hGt; push Not at hGt
    have hAnti := u1ChargeQUpperStringTension_antitone_beta q (by norm_num : (0 : ℝ) < 170) hGt.le hκ r
    have hZero := (u1ChargeQ_large_beta_perimeter_law q le_rfl hκ r).2.1
    linarith [hβS.2]
  have hBdd : BddAbove S := ⟨170, hUb⟩
  have hNe : S.Nonempty := ⟨(1 : ℝ) / 210, hSmallIn⟩
  have hLo : (1 : ℝ) / 210 ≤ u1ChargeQCriticalCoupling q κ r := le_csSup hBdd hSmallIn
  have hHi : u1ChargeQCriticalCoupling q κ r ≤ 170 := csSup_le hNe hUb
  refine ⟨hLo, hHi, ?_, ?_⟩
  · intro β hβPos hβLt
    obtain ⟨β', hβ'S, hLt'⟩ := exists_lt_of_lt_csSup hNe hβLt
    exact lt_of_lt_of_le hβ'S.2 (u1ChargeQUpperStringTension_antitone_beta q hβPos hLt'.le hκ r)
  · intro β hβGt
    have hβPos : 0 < β := lt_trans (lt_of_lt_of_le h1210 hLo) hβGt
    have hNotS : β ∉ S := fun hMem => not_lt_of_ge (le_csSup hBdd hMem) hβGt
    have hO := u1ChargeQStringTension_sandwich q hβPos hκ r
    have hUp0 : u1ChargeQUpperStringTension q β κ r = 0 := le_antisymm (by
      by_contra hPos; push Not at hPos; exact hNotS ⟨hβPos, hPos⟩) (hO.1.trans hO.2.2.1)
    have hLow0 : u1ChargeQLowerStringTension q β κ r = 0 := le_antisymm (hO.2.2.1.trans_eq hUp0) hO.1
    exact ⟨hLow0, hUp0, (tendsto_u1ChargeQSquareLoopLogArea_zero_iff q hβPos hκ r).mp hUp0⟩

/-- **Curve Phase-Transition Obstruction (`∀ q ≥ 2, (r : ZMod q) ≠ 0`):**
Along ANY curve `γ : ℝ → ℝ × ℝ` in `(0, ∞) × [0, ∞)` connecting a point with `β ≤ 1 / 210` to a
point with `β ≥ 170`, the Wilson-loop upper string tension is strictly positive at `t = 0`
(`≥ 1 / (4 (γ 0).1)`) and vanishes identically at `t = 1`. -/
theorem u1ChargeQ_curve_phase_separation (q : ℕ) [NeZero q] {r : ℤ} (hr : (r : ZMod q) ≠ 0)
    (γ : ℝ → ℝ × ℝ) (h0β : 0 < (γ 0).1) (h0Small : (γ 0).1 ≤ 1 / 210) (h0κ : 0 ≤ (γ 0).2)
    (h1Large : 170 ≤ (γ 1).1) (h1κ : 0 ≤ (γ 1).2) :
    1 / (4 * (γ 0).1) ≤ u1ChargeQLowerStringTension q (γ 0).1 (γ 0).2 r ∧
    0 < u1ChargeQUpperStringTension q (γ 0).1 (γ 0).2 r ∧
    u1ChargeQUpperStringTension q (γ 1).1 (γ 1).2 r = 0 := by
  have hS := (u1ChargeQ_small_beta_area_law q h0β h0Small h0κ hr).1
  have hO := u1ChargeQStringTension_sandwich q h0β h0κ r
  have hL := (u1ChargeQ_large_beta_perimeter_law q h1Large h1κ r).2.1
  exact ⟨hS, lt_of_lt_of_le (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * (γ 0).1)) hS) hO.2.2.1, hL⟩

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
