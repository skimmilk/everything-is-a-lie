/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Kotecký–Preiss Polymer Cluster Expansion Engine

Abstract polymer systems with complex activities `z : P → ℂ`, symmetric reflexive incompatibility
`incompat : P → P → Prop`, and the Kotecký–Preiss (1986) / Dobrushin convergence engine:
- Deletion recurrence (`polymerZ_eq_erase_add_mul_sdiff_closedNbhd`).
- Strong induction for non-vanishing and ratio bounds (`polymerZ_ne_zero_and_ratio_bound`).
- Multi-polymer ratio and pinned correlation bounds (`polymerZ_sdiff_ratio_le`,
  `polymerZ_sdiff_ratio_le_exp_sum_a`, `pinnedActivity_bound`).
- Finite-volume boundary-sensitivity decay and thermodynamic limit existence
  (`polymerRatio_diff_le`, `polymerRatio_diff_le_of_decay`, `polymerRatio_diff_le_of_decay_le_one`,
  `cauchySeq_polymerRatio`, `tendsto_polymerRatio`, `tendsto_polymerRatio_of_decay`).
- 1D hard-core lattice gas sanity checks on `Fin N` and sharpness counterexample on `Fin 2`.
-/

namespace EverythingIsALie.LatticeGauge.PolymerCluster
open scoped BigOperators
open Filter Topology
section Core
variable {P : Type*}

/-- A finite set `Γ` of polymers is compatible if distinct elements are never incompatible. -/
def IsCompatible (incompat : P → P → Prop) (Γ : Finset P) : Prop :=
  ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂
instance instDecidableIsCompatible [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (Γ : Finset P) : Decidable (IsCompatible incompat Γ) := by
  unfold IsCompatible; infer_instance
/-- The closed incompatibility neighborhood of `γ` inside a finite polymer box `Λ`. -/
def closedNbhd (incompat : P → P → Prop) [DecidableRel incompat] (Λ : Finset P) (γ : P) : Finset P :=
  Λ.filter (incompat γ)
/-- The polymer partition function over a finite box `Λ` with complex activities `z`. -/
def polymerZ [DecidableEq P] (incompat : P → P → Prop) [DecidableRel incompat]
    (z : P → ℂ) (Λ : Finset P) : ℂ :=
  ∑ Γ ∈ Λ.powerset.filter (IsCompatible incompat), ∏ γ ∈ Γ, z γ
/-- The pinned polymer correlation ratio `z γ₀ * Z(Λ \ N(γ₀)) / Z(Λ)`. -/
noncomputable def pinnedCorr [DecidableEq P] (incompat : P → P → Prop) [DecidableRel incompat]
    (z : P → ℂ) (Λ : Finset P) (γ₀ : P) : ℂ :=
  z γ₀ * polymerZ incompat z (Λ \ closedNbhd incompat Λ γ₀) / polymerZ incompat z Λ

lemma isCompatible_empty (incompat : P → P → Prop) : IsCompatible incompat (∅ : Finset P) :=
  fun γ₁ h₁ => absurd h₁ (Finset.notMem_empty γ₁)
lemma isCompatible_subset {incompat : P → P → Prop} {Γ₁ Γ₂ : Finset P}
    (hsub : Γ₁ ⊆ Γ₂) (h : IsCompatible incompat Γ₂) : IsCompatible incompat Γ₁ :=
  fun γ₁ h₁ γ₂ h₂ hne => h γ₁ (hsub h₁) γ₂ (hsub h₂) hne
lemma mem_closedNbhd_self {incompat : P → P → Prop} [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ) {Λ : Finset P} {γ : P} (hγ : γ ∈ Λ) :
    γ ∈ closedNbhd incompat Λ γ := Finset.mem_filter.mpr ⟨hγ, hRefl γ⟩
lemma closedNbhd_subset {incompat : P → P → Prop} [DecidableRel incompat]
    (Λ : Finset P) (γ : P) : closedNbhd incompat Λ γ ⊆ Λ := Finset.filter_subset _ _
lemma closedNbhd_mono {incompat : P → P → Prop} [DecidableRel incompat]
    {A B : Finset P} (hAB : A ⊆ B) (γ : P) : closedNbhd incompat A γ ⊆ closedNbhd incompat B γ :=
  fun _ hx => Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
private lemma sdiff_insert_eq_erase_sdiff [DecidableEq P] (A S : Finset P) (x : P) :
    A \ insert x S = A.erase x \ S := by
  ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
private lemma sdiff_insert_eq_sdiff_erase [DecidableEq P] (A S : Finset P) (x : P) :
    A \ insert x S = (A \ S).erase x := by
  ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto

lemma polymerZ_empty [DecidableEq P] (incompat : P → P → Prop) [DecidableRel incompat]
    (z : P → ℂ) : polymerZ incompat z ∅ = 1 := by
  unfold polymerZ
  rw [show (∅ : Finset P).powerset.filter (IsCompatible incompat) = {∅} by
    ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ isCompatible_empty incompat⟩⟩,
    Finset.sum_singleton, Finset.prod_empty]

/-- Fundamental deletion recurrence for the polymer partition function at any `γ₀ ∈ Λ`. -/
theorem polymerZ_eq_erase_add_mul_sdiff_closedNbhd [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : P → ℂ) {Λ : Finset P} {γ₀ : P} (hγ₀ : γ₀ ∈ Λ) :
    polymerZ incompat z Λ =
      polymerZ incompat z (Λ.erase γ₀) + z γ₀ * polymerZ incompat z (Λ \ closedNbhd incompat Λ γ₀) := by
  unfold polymerZ
  rw [← Finset.sum_filter_add_sum_filter_not (Λ.powerset.filter (IsCompatible incompat)) (fun Γ => γ₀ ∉ Γ)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]; tauto
  · rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun Γ => Γ.erase γ₀) (fun Γ => insert γ₀ Γ) ?_ ?_ ?_ ?_ ?_
    · intro Γ hΓ; simp only [Finset.mem_filter, Finset.mem_powerset, not_not] at hΓ ⊢
      refine ⟨fun γ hγ => ?_, isCompatible_subset (Finset.erase_subset _ _) hΓ.1.2⟩
      rw [Finset.mem_erase] at hγ; rw [Finset.mem_sdiff, closedNbhd, Finset.mem_filter]
      exact ⟨hΓ.1.1 hγ.2, fun hb => hΓ.1.2 γ₀ hΓ.2 γ hγ.2 hγ.1.symm hb.2⟩
    · intro Γ hΓ; simp only [Finset.mem_filter, Finset.mem_powerset, not_not] at hΓ ⊢
      refine ⟨⟨fun γ hγ => (Finset.mem_insert.mp hγ).elim (fun h => h ▸ hγ₀)
          (fun h => (Finset.mem_sdiff.mp (hΓ.1 h)).1), fun γ₁ h₁ γ₂ h₂ hne => ?_⟩, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact absurd rfl hne
      · have hm := Finset.mem_sdiff.mp (hΓ.1 h₂'); exact fun h => hm.2 (Finset.mem_filter.mpr ⟨hm.1, h⟩)
      · have hm := Finset.mem_sdiff.mp (hΓ.1 h₁'); exact fun h => hm.2 (Finset.mem_filter.mpr ⟨hm.1, hSymm _ _ h⟩)
      · exact hΓ.2 γ₁ h₁' γ₂ h₂' hne
    · intro Γ hΓ; simp only [Finset.mem_filter, not_not] at hΓ; exact Finset.insert_erase hΓ.2
    · intro Γ hΓ; simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ
      exact Finset.erase_insert fun hm => (Finset.mem_sdiff.mp (hΓ.1 hm)).2 (mem_closedNbhd_self hRefl hγ₀)
    · intro Γ hΓ; simp only [Finset.mem_filter, not_not] at hΓ; rw [← Finset.mul_prod_erase Γ z hΓ.2]

end Core
section KoteckyPreiss
variable {P : Type*}

/-- The Kotecký–Preiss (1986) convergence criterion on a finite box `Λ` with weights `a ≥ 0`. -/
def KoteckyPreissCond (incompat : P → P → Prop) [DecidableRel incompat]
    (z : P → ℂ) (a : P → ℝ) (Λ : Finset P) : Prop :=
  (∀ γ ∈ Λ, 0 ≤ a γ) ∧ ∀ γ ∈ Λ, ∑ γ' ∈ closedNbhd incompat Λ γ, ‖z γ'‖ * Real.exp (a γ') ≤ a γ
lemma KoteckyPreissCond.mono {incompat : P → P → Prop} [DecidableRel incompat]
    {z : P → ℂ} {a : P → ℝ} {A B : Finset P} (hAB : A ⊆ B)
    (hKP : KoteckyPreissCond incompat z a B) : KoteckyPreissCond incompat z a A :=
  ⟨fun γ hγ => hKP.1 γ (hAB hγ), fun γ hγ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (closedNbhd_mono hAB γ)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).trans (hKP.2 γ (hAB hγ))⟩
private lemma exp_neg_le_one_sub_mul_exp_neg (x : ℝ) : Real.exp (-x) ≤ 1 - x * Real.exp (-x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h; linarith
private lemma exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

variable [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]

private lemma sdiff_ratio_of_erase_bound {z : P → ℂ} {a : P → ℝ} {B' : Finset P}
    (hne : ∀ C ⊆ B', polymerZ incompat z C ≠ 0)
    (herase : ∀ C ⊆ B', ∀ γ ∈ C,
      ‖polymerZ incompat z (C.erase γ) / polymerZ incompat z C‖ ≤ Real.exp (‖z γ‖ * Real.exp (a γ)))
    {C S : Finset P} (hCB' : C ⊆ B') (hSC : S ⊆ C) :
    ‖polymerZ incompat z (C \ S) / polymerZ incompat z C‖ ≤
      Real.exp (∑ γ ∈ S, ‖z γ‖ * Real.exp (a γ)) := by
  induction S using Finset.induction_on generalizing C with
  | empty => rw [Finset.sdiff_empty, div_self (hne C hCB'), norm_one, Finset.sum_empty, Real.exp_zero]
  | insert γ S hγS ih =>
    have hSC' : S ⊆ C.erase γ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hγS (h ▸ hx), hSC (Finset.mem_insert_of_mem hx)⟩
    have hC'B' := (Finset.erase_subset γ C).trans hCB'
    rw [show polymerZ incompat z (C \ insert γ S) / polymerZ incompat z C =
        (polymerZ incompat z (C.erase γ \ S) / polymerZ incompat z (C.erase γ)) *
          (polymerZ incompat z (C.erase γ) / polymerZ incompat z C) by
      rw [sdiff_insert_eq_erase_sdiff]; have h0 := hne _ hC'B'; field_simp [h0],
      norm_mul, Finset.sum_insert hγS, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul (ih hC'B' hSC') (herase C hCB' γ (hSC (Finset.mem_insert_self γ S)))
      (norm_nonneg _) (Real.exp_nonneg _)

section KPTheorems
variable (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
include hRefl hSymm

/-- Main Kotecký–Preiss theorem: for every `B ⊆ Λ` under `KoteckyPreissCond`, `Z(B) ≠ 0` and both
single-polymer and neighborhood deletion ratio bounds hold. -/
theorem polymerZ_ne_zero_and_ratio_bound {z : P → ℂ} {a : P → ℝ} {Λ : Finset P}
    (hKP : KoteckyPreissCond incompat z a Λ) :
    ∀ B ⊆ Λ, polymerZ incompat z B ≠ 0 ∧
      (∀ γ₀ ∈ B, ‖polymerZ incompat z (B.erase γ₀) / polymerZ incompat z B‖ ≤
          Real.exp (‖z γ₀‖ * Real.exp (a γ₀))) ∧
      (∀ γ₀ ∈ B, ‖polymerZ incompat z (B \ closedNbhd incompat B γ₀) / polymerZ incompat z B‖ ≤
          Real.exp (a γ₀)) := by
  suffices h : ∀ n : ℕ, ∀ B : Finset P, B.card = n → KoteckyPreissCond incompat z a B →
      polymerZ incompat z B ≠ 0 ∧
      (∀ γ₀ ∈ B, ‖polymerZ incompat z (B.erase γ₀) / polymerZ incompat z B‖ ≤
          Real.exp (‖z γ₀‖ * Real.exp (a γ₀))) ∧
      (∀ γ₀ ∈ B, ‖polymerZ incompat z (B \ closedNbhd incompat B γ₀) / polymerZ incompat z B‖ ≤
          Real.exp (a γ₀)) from fun B hBΛ => h B.card B rfl (hKP.mono hBΛ)
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard hKPB
    by_cases hEmpty : B = ∅
    · subst hEmpty; exact ⟨by rw [polymerZ_empty]; exact one_ne_zero,
        fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hStep : ∀ γ₀ ∈ B, polymerZ incompat z B ≠ 0 ∧
          ‖polymerZ incompat z (B.erase γ₀) / polymerZ incompat z B‖ ≤ Real.exp (‖z γ₀‖ * Real.exp (a γ₀)) ∧
          ‖polymerZ incompat z (B \ closedNbhd incompat B γ₀) / polymerZ incompat z B‖ ≤ Real.exp (a γ₀) :=
        fun γ₀ hγ₀ => by
          set B' := B.erase γ₀; set N := closedNbhd incompat B γ₀
          have hB'card : B'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hγ₀
          have hIH : ∀ C ⊆ B', polymerZ incompat z C ≠ 0 ∧ ∀ γ ∈ C,
              ‖polymerZ incompat z (C.erase γ) / polymerZ incompat z C‖ ≤ Real.exp (‖z γ‖ * Real.exp (a γ)) :=
            fun C hCB' =>
              have h := ih C.card (lt_of_le_of_lt (Finset.card_le_card hCB') hB'card) C rfl
                (hKPB.mono (hCB'.trans (Finset.erase_subset γ₀ B)))
              ⟨h.1, h.2.1⟩
          have hB'ne := (hIH B' Finset.Subset.rfl).1
          set x : ℝ := ‖z γ₀‖ * Real.exp (a γ₀); set y : ℝ := ∑ γ ∈ N.erase γ₀, ‖z γ‖ * Real.exp (a γ)
          have hRatioY : ‖polymerZ incompat z (B \ N) / polymerZ incompat z B'‖ ≤ Real.exp y := by
            rw [show B \ N = B' \ (N.erase γ₀) by
              ext u; simp only [B', N, Finset.mem_sdiff, Finset.mem_erase]
              exact ⟨fun ⟨huB, huN⟩ => ⟨⟨fun h => huN (h.symm ▸ mem_closedNbhd_self hRefl hγ₀), huB⟩,
                fun h => huN h.2⟩, fun ⟨⟨hne, huB⟩, hnot⟩ => ⟨huB, fun huN => hnot ⟨hne, huN⟩⟩⟩]
            exact sdiff_ratio_of_erase_bound (fun C h => (hIH C h).1) (fun C h => (hIH C h).2)
              Finset.Subset.rfl fun u hu => Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hu).1, closedNbhd_subset B γ₀ (Finset.mem_erase.mp hu).2⟩
          have hxy : x + y ≤ a γ₀ := by
            rw [Finset.add_sum_erase N (fun γ => ‖z γ‖ * Real.exp (a γ)) (mem_closedNbhd_self hRefl hγ₀)]
            exact hKPB.2 γ₀ hγ₀
          set w : ℂ := z γ₀ * (polymerZ incompat z (B \ N) / polymerZ incompat z B')
          have hw_le : ‖w‖ ≤ x * Real.exp (-x) :=
            calc ‖w‖ = ‖z γ₀‖ * ‖polymerZ incompat z (B \ N) / polymerZ incompat z B'‖ := norm_mul _ _
              _ ≤ ‖z γ₀‖ * Real.exp y := mul_le_mul_of_nonneg_left hRatioY (norm_nonneg _)
              _ = x * Real.exp (y - a γ₀) := by simp only [x]; rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
              _ ≤ x * Real.exp (-x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
                  (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
          have hLower : Real.exp (-x) ≤ ‖polymerZ incompat z B / polymerZ incompat z B'‖ := by
            have h := norm_sub_le ((1 : ℂ) + w) w; simp only [add_sub_cancel_right, norm_one] at h
            rw [show polymerZ incompat z B / polymerZ incompat z B' = 1 + w by
              rw [polymerZ_eq_erase_add_mul_sdiff_closedNbhd hRefl hSymm z hγ₀,
                add_div, div_self hB'ne, mul_div_assoc]]
            linarith [exp_neg_le_one_sub_mul_exp_neg x]
          have hBne : polymerZ incompat z B ≠ 0 := fun hz => by
            have hpos := lt_of_lt_of_le (Real.exp_pos (-x)) hLower
            rw [hz, zero_div, norm_zero] at hpos; exact lt_irrefl 0 hpos
          have hErase : ‖polymerZ incompat z B' / polymerZ incompat z B‖ ≤ Real.exp x := by
            rw [norm_div, ← inv_div, ← norm_div, show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]
            exact inv_anti₀ (Real.exp_pos (-x)) hLower
          refine ⟨hBne, hErase, ?_⟩
          rw [show polymerZ incompat z (B \ N) / polymerZ incompat z B =
              (polymerZ incompat z (B \ N) / polymerZ incompat z B') *
                (polymerZ incompat z B' / polymerZ incompat z B) by field_simp [hB'ne, hBne], norm_mul]
          exact ((mul_le_mul hRatioY hErase (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
            (by rw [← Real.exp_add, add_comm])).trans (Real.exp_le_exp.mpr hxy)
      obtain ⟨γ₁, hγ₁⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      exact ⟨(hStep γ₁ hγ₁).1, fun γ₀ h => (hStep γ₀ h).2.1, fun γ₀ h => (hStep γ₀ h).2.2⟩
lemma polymerZ_ne_zero {z : P → ℂ} {a : P → ℝ} {Λ : Finset P}
    (hKP : KoteckyPreissCond incompat z a Λ) : polymerZ incompat z Λ ≠ 0 :=
  (polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKP Λ Finset.Subset.rfl).1
/-- Volume-uniform multi-polymer deletion ratio bound in terms of `∑ ‖z γ‖ * exp (a γ)`. -/
theorem polymerZ_sdiff_ratio_le {z : P → ℂ} {a : P → ℝ} {Λ S : Finset P}
    (hKP : KoteckyPreissCond incompat z a Λ) (hSΛ : S ⊆ Λ) :
    ‖polymerZ incompat z (Λ \ S) / polymerZ incompat z Λ‖ ≤
      Real.exp (∑ γ ∈ S, ‖z γ‖ * Real.exp (a γ)) :=
  have hc := polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKP
  sdiff_ratio_of_erase_bound (fun C hC => (hc C hC).1) (fun C hC => (hc C hC).2.1) Finset.Subset.rfl hSΛ
/-- Volume-uniform multi-polymer deletion ratio bound in terms of `∑ a γ`. -/
theorem polymerZ_sdiff_ratio_le_exp_sum_a {z : P → ℂ} {a : P → ℝ} {Λ S : Finset P}
    (hKP : KoteckyPreissCond incompat z a Λ) (hSΛ : S ⊆ Λ) :
    ‖polymerZ incompat z (Λ \ S) / polymerZ incompat z Λ‖ ≤ Real.exp (∑ γ ∈ S, a γ) :=
  (polymerZ_sdiff_ratio_le hRefl hSymm hKP hSΛ).trans (Real.exp_le_exp.mpr
    (Finset.sum_le_sum fun γ hγ =>
      (Finset.single_le_sum (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
        (mem_closedNbhd_self hRefl (hSΛ hγ))).trans (hKP.2 γ (hSΛ hγ))))
/-- Volume-uniform bound on the pinned polymer correlation `pinnedCorr`. -/
theorem pinnedActivity_bound {z : P → ℂ} {a : P → ℝ} {Λ : Finset P} {γ₀ : P}
    (hKP : KoteckyPreissCond incompat z a Λ) (hγ₀ : γ₀ ∈ Λ) :
    ‖pinnedCorr incompat z Λ γ₀‖ ≤ ‖z γ₀‖ * Real.exp (a γ₀) := by
  unfold pinnedCorr; rw [mul_div_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKP Λ Finset.Subset.rfl).2.2 γ₀ hγ₀) (norm_nonneg _)
/-- Exact identity relating single-polymer deletion ratio to `1 - pinnedCorr`. -/
lemma polymerZ_erase_ratio_eq_one_sub_pinnedCorr {z : P → ℂ} {a : P → ℝ} {Λ : Finset P} {γ₀ : P}
    (hKP : KoteckyPreissCond incompat z a Λ) (hγ₀ : γ₀ ∈ Λ) :
    polymerZ incompat z (Λ.erase γ₀) / polymerZ incompat z Λ = 1 - pinnedCorr incompat z Λ γ₀ := by
  have hne := polymerZ_ne_zero hRefl hSymm hKP
  have hrec := polymerZ_eq_erase_add_mul_sdiff_closedNbhd hRefl hSymm z hγ₀
  unfold pinnedCorr; field_simp [hne]; linear_combination -hrec

/-- Bound on the deviation of a multi-polymer deletion ratio from `1`. -/
lemma polymerZ_sdiff_ratio_sub_one_le {z : P → ℂ} {a : P → ℝ} {Λ S : Finset P}
    (hKP : KoteckyPreissCond incompat z a Λ) (hSΛ : S ⊆ Λ) :
    ‖polymerZ incompat z (Λ \ S) / polymerZ incompat z Λ - 1‖ ≤
      Real.exp (∑ γ ∈ S, ‖z γ‖ * Real.exp (a γ)) - 1 := by
  induction S using Finset.induction_on generalizing Λ with
  | empty =>
    rw [Finset.sdiff_empty, div_self (polymerZ_ne_zero hRefl hSymm hKP), sub_self, norm_zero,
      Finset.sum_empty, Real.exp_zero, sub_self]
  | insert γ S hγS ih =>
    have hγΛ := hSΛ (Finset.mem_insert_self γ S)
    have hSΛ' : S ⊆ Λ.erase γ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hγS (h ▸ hx), hSΛ (Finset.mem_insert_of_mem hx)⟩
    have hKP' := hKP.mono (Finset.erase_subset γ Λ); have hne' := polymerZ_ne_zero hRefl hSymm hKP'
    set p : ℂ := polymerZ incompat z (Λ.erase γ \ S) / polymerZ incompat z (Λ.erase γ)
    set q : ℂ := polymerZ incompat z (Λ.erase γ) / polymerZ incompat z Λ
    have hq_sub : ‖q - 1‖ ≤ ‖z γ‖ * Real.exp (a γ) := by
      rw [show q - 1 = -pinnedCorr incompat z Λ γ by
        simp only [q, polymerZ_erase_ratio_eq_one_sub_pinnedCorr hRefl hSymm hKP hγΛ]; ring, norm_neg]
      exact pinnedActivity_bound hRefl hSymm hKP hγΛ
    have h1 : 0 ≤ Real.exp (∑ γ' ∈ S, ‖z γ'‖ * Real.exp (a γ')) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ ∑ γ' ∈ S, ‖z γ'‖ * Real.exp (a γ') from
        Finset.sum_nonneg fun γ' _ => mul_nonneg (norm_nonneg (z γ')) (Real.exp_nonneg (a γ')))]
    rw [show polymerZ incompat z (Λ \ insert γ S) / polymerZ incompat z Λ - 1 = (p - 1) * q + (q - 1) by
        rw [sdiff_insert_eq_erase_sdiff]; simp only [p, q]; field_simp [hne']; ring,
      Finset.sum_insert hγS, Real.exp_add]
    calc _ ≤ ‖p - 1‖ * ‖q‖ + ‖q - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (Real.exp (∑ γ' ∈ S, ‖z γ'‖ * Real.exp (a γ')) - 1) * Real.exp (‖z γ‖ * Real.exp (a γ)) +
            ‖z γ‖ * Real.exp (a γ) := add_le_add (mul_le_mul (ih hKP' hSΛ')
            ((polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKP Λ Finset.Subset.rfl).2.1 γ hγΛ)
            (norm_nonneg _) h1) hq_sub
      _ ≤ _ := by nlinarith [Real.add_one_le_exp (‖z γ‖ * Real.exp (a γ))]

end KPTheorems
end KoteckyPreiss
section ThermodynamicLimit
variable {P : Type*}

/-- `IncompatDistGe incompat k γ E` holds when no chain of `≤ k` incompatibility steps leads from
`γ` into `E` (graph distance `> k` from `γ` to `E`). -/
def IncompatDistGe (incompat : P → P → Prop) : ℕ → P → Finset P → Prop
  | 0, _, _ => True
  | k + 1, γ, E => ∀ γ', incompat γ γ' → γ' ∉ E ∧ IncompatDistGe incompat k γ' E
/-- Any 1-Lipschitz distance function `d : P → ℕ` certifies `IncompatDistGe`. -/
lemma incompatDistGe_of_lipschitz_dist {incompat : P → P → Prop}
    (d : P → ℕ) (hLip : ∀ γ γ', incompat γ γ' → d γ' ≤ d γ + 1)
    {k : ℕ} {γ : P} {E : Finset P} (hsep : ∀ e ∈ E, d γ + k < d e) : IncompatDistGe incompat k γ E := by
  induction k generalizing γ with
  | zero => trivial
  | succ k ih =>
    intro γ' hinc; have := hLip γ γ' hinc
    exact ⟨fun hm => by have := hsep γ' hm; omega, ih fun e he => by have := hsep e he; omega⟩
/-- Two-weight Kotecký–Preiss decay condition with nonnegative weights `a` and `b`. -/
def KoteckyPreissDecayCond (incompat : P → P → Prop) [DecidableRel incompat]
    (z : P → ℂ) (a b : P → ℝ) (Λ : Finset P) : Prop :=
  (∀ γ ∈ Λ, 0 ≤ a γ) ∧ (∀ γ ∈ Λ, 0 ≤ b γ) ∧
    ∀ γ ∈ Λ, ∑ γ' ∈ closedNbhd incompat Λ γ, ‖z γ'‖ * Real.exp (a γ' + b γ') ≤ a γ
lemma KoteckyPreissDecayCond.toKoteckyPreissCond {incompat : P → P → Prop} [DecidableRel incompat]
    {z : P → ℂ} {a b : P → ℝ} {Λ : Finset P} (h : KoteckyPreissDecayCond incompat z a b Λ) :
    KoteckyPreissCond incompat z a Λ :=
  ⟨h.1, fun γ hγ => (Finset.sum_le_sum fun γ' hγ' => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [h.2.1 γ' (closedNbhd_subset Λ γ hγ')]))
    (norm_nonneg _)).trans (h.2.2 γ hγ)⟩
lemma KoteckyPreissDecayCond.mono {incompat : P → P → Prop} [DecidableRel incompat]
    {z : P → ℂ} {a b : P → ℝ} {A B : Finset P} (hAB : A ⊆ B)
    (h : KoteckyPreissDecayCond incompat z a b B) : KoteckyPreissDecayCond incompat z a b A :=
  ⟨fun γ hγ => h.1 γ (hAB hγ), fun γ hγ => h.2.1 γ (hAB hγ), fun γ hγ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (closedNbhd_mono hAB γ)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).trans (h.2.2 γ (hAB hγ))⟩

private lemma decay_weight_step {incompat : P → P → Prop} [DecidableRel incompat]
    {z : P → ℂ} {a b w : P → ℝ} {δ : ℝ} {B : Finset P}
    (hDecay : KoteckyPreissDecayCond incompat z a b B)
    (hw_exp : ∀ γ ∈ B, w γ ≤ Real.exp (b γ - δ)) (haw : ∀ γ ∈ B, a γ ≤ w γ) :
    ∀ γ ∈ B, ∑ γ' ∈ closedNbhd incompat B γ, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤
      Real.exp (-δ) * w γ := fun γ hγ => by
  have hsum : ∑ γ' ∈ closedNbhd incompat B γ, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤
      Real.exp (-δ) * ∑ γ' ∈ closedNbhd incompat B γ, ‖z γ'‖ * Real.exp (a γ' + b γ') := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ' hγ' => ?_
    exact (mul_le_mul_of_nonneg_left (hw_exp γ' (closedNbhd_subset B γ hγ'))
      (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).trans_eq (by
        rw [mul_assoc, ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp (-δ)), mul_assoc, ← Real.exp_add]
        congr 2; ring)
  exact (hsum.trans (mul_le_mul_of_nonneg_left (hDecay.2.2 γ hγ) (Real.exp_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (haw γ hγ) (Real.exp_nonneg _))

section LimitTheorems
variable [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]
variable (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
include hRefl hSymm

/-- Exact finite-volume boundary-sensitivity bound: when every polymer in `T ⊆ A ⊆ B` is separated
by `k` incompatibility steps from `B \ A`, the difference between local deletion ratios decays
geometrically as `r ^ k`, uniformly in `A` and `B`. -/
theorem polymerRatio_diff_le {z : P → ℂ} {a w : P → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ∀ k : ℕ, ∀ {A B T : Finset P},
      A ⊆ B → T ⊆ A → KoteckyPreissCond incompat z a B → (∀ γ ∈ B, 1 ≤ w γ) →
      (∀ γ ∈ B, ∑ γ' ∈ closedNbhd incompat B γ, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤ r * w γ) →
      (∀ γ ∈ T, IncompatDistGe incompat k γ (B \ A)) →
      ‖polymerZ incompat z (B \ T) / polymerZ incompat z B -
        polymerZ incompat z (A \ T) / polymerZ incompat z A‖ ≤
        2 * r ^ k * (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * w γ) *
          Real.exp (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) := by
  intro k; induction k with
  | zero =>
    intro A B T hAB hTA hKP hw1 _ _
    have hTB := hTA.trans hAB; set S : ℝ := ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)
    have hB1 := polymerZ_sdiff_ratio_sub_one_le hRefl hSymm hKP hTB
    have hA1 := polymerZ_sdiff_ratio_sub_one_le hRefl hSymm (hKP.mono hAB) hTA
    have hSw : S ≤ ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * w γ := Finset.sum_le_sum fun γ hγ => by
      have := mul_nonneg (norm_nonneg (z γ)) (Real.exp_nonneg (a γ)); nlinarith [hw1 γ (hTB hγ)]
    have htri := norm_sub_le (polymerZ incompat z (B \ T) / polymerZ incompat z B - 1)
      (polymerZ incompat z (A \ T) / polymerZ incompat z A - 1)
    rw [sub_sub_sub_cancel_right] at htri; rw [pow_zero, mul_one]
    have hexp := exp_sub_one_le_mul_exp S; nlinarith [Real.exp_pos S]
  | succ k ih =>
    intro A B T hAB hTA hKP hw1 hwStep hSep
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sdiff_empty, Finset.sdiff_empty, div_self (polymerZ_ne_zero hRefl hSymm hKP),
        div_self (polymerZ_ne_zero hRefl hSymm (hKP.mono hAB)), sub_self, norm_zero,
        Finset.sum_empty, mul_zero, zero_mul]
    | insert γ₀ T hγ₀T ihT =>
      have hTsubA : T ⊆ A := fun x hx => hTA (Finset.mem_insert_of_mem hx)
      set CB := B \ T; set CA := A \ T; set N := closedNbhd incompat CB γ₀
      have hCACB : CA ⊆ CB := Finset.sdiff_subset_sdiff hAB Finset.Subset.rfl
      have hγ₀CA : γ₀ ∈ CA := Finset.mem_sdiff.mpr ⟨hTA (Finset.mem_insert_self γ₀ T), hγ₀T⟩
      have hγ₀CB := hCACB hγ₀CA
      have hKPCB := hKP.mono (A := CB) Finset.sdiff_subset; have hKPCA := hKPCB.mono hCACB
      have hneCB := polymerZ_ne_zero hRefl hSymm hKPCB; have hneCA := polymerZ_ne_zero hRefl hSymm hKPCA
      set pB : ℂ := polymerZ incompat z CB / polymerZ incompat z B
      set pA : ℂ := polymerZ incompat z CA / polymerZ incompat z A
      set qB : ℂ := polymerZ incompat z (CB.erase γ₀) / polymerZ incompat z CB
      set qA : ℂ := polymerZ incompat z (CA.erase γ₀) / polymerZ incompat z CA
      have hSep0 := hSep γ₀ (Finset.mem_insert_self γ₀ T)
      have hNbhdEq : N = closedNbhd incompat CA γ₀ := by
        ext x; simp only [N, closedNbhd, CB, CA, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hxB, hxT⟩, hinc⟩ => ⟨⟨by
          by_contra hxA; exact (hSep0 x hinc).1 (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩), hxT⟩, hinc⟩,
          fun ⟨⟨hxA, hxT⟩, hinc⟩ => ⟨⟨hAB hxA, hxT⟩, hinc⟩⟩
      have hDiffSdiff : CB \ CA = B \ A := by
        ext x; simp only [CB, CA, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hxB, hxT⟩, hnot⟩ => ⟨hxB, fun hxA => hnot ⟨hxA, hxT⟩⟩,
          fun ⟨hxB, hxA⟩ => ⟨⟨hxB, fun hxT => hxA (hTsubA hxT)⟩, fun h => hxA h.1⟩⟩
      have hwStepCB : ∀ γ ∈ CB, ∑ γ' ∈ closedNbhd incompat CB γ, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤ r * w γ :=
        fun γ hγ => (Finset.sum_le_sum_of_subset_of_nonneg (closedNbhd_mono Finset.sdiff_subset γ)
          (fun γ' hγ' _ => mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
            (by linarith [hw1 γ' (closedNbhd_subset B γ hγ')]))).trans (hwStep γ (Finset.sdiff_subset hγ))
      have hNDiff := ih (T := N) hCACB (by rw [hNbhdEq]; exact closedNbhd_subset CA γ₀) hKPCB
        (fun γ hγ => hw1 γ (Finset.sdiff_subset hγ)) hwStepCB fun γ hγ => by
          rw [hDiffSdiff]; exact (hSep0 γ (Finset.mem_filter.mp hγ).2).2
      have hqDiff : ‖qB - qA‖ ≤ 2 * r ^ (k + 1) * (‖z γ₀‖ * Real.exp (a γ₀) * w γ₀) := by
        rw [show qB - qA = -z γ₀ * (polymerZ incompat z (CB \ N) / polymerZ incompat z CB -
            polymerZ incompat z (CA \ N) / polymerZ incompat z CA) by
          simp only [qB, qA, polymerZ_erase_ratio_eq_one_sub_pinnedCorr hRefl hSymm hKPCB hγ₀CB,
            polymerZ_erase_ratio_eq_one_sub_pinnedCorr hRefl hSymm hKPCA hγ₀CA]
          unfold pinnedCorr; rw [← hNbhdEq]; ring, norm_mul, norm_neg]
        have h1 := mul_le_mul_of_nonneg_left hNDiff (norm_nonneg (z γ₀))
        have h2 := mul_le_mul (hwStepCB γ₀ hγ₀CB) (Real.exp_le_exp.mpr (hKPCB.2 γ₀ hγ₀CB))
          (Real.exp_nonneg _) (mul_nonneg hr (by linarith [hw1 γ₀ (Finset.sdiff_subset hγ₀CB)]))
        calc _ ≤ ‖z γ₀‖ * (2 * r ^ k) * ((∑ γ' ∈ N, ‖z γ'‖ * Real.exp (a γ') * w γ') *
              Real.exp (∑ γ' ∈ N, ‖z γ'‖ * Real.exp (a γ'))) := by linarith [h1]
          _ ≤ ‖z γ₀‖ * (2 * r ^ k) * ((r * w γ₀) * Real.exp (a γ₀)) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg _) (by positivity))
          _ = 2 * r ^ (k + 1) * (‖z γ₀‖ * Real.exp (a γ₀) * w γ₀) := by rw [pow_succ]; ring
      set x₀ : ℝ := ‖z γ₀‖ * Real.exp (a γ₀); set S : ℝ := ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)
      set W : ℝ := ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * w γ
      have hx₀_nn : 0 ≤ x₀ := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun γ hγ =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (by linarith [hw1 γ (hTsubA.trans hAB hγ)])
      have ht1 : ‖(pB - pA) * qB‖ ≤ 2 * r ^ (k + 1) * W * Real.exp (x₀ + S) := by
        rw [norm_mul, Real.exp_add, mul_comm (Real.exp x₀)]
        exact (mul_le_mul (ihT hTsubA fun γ hγ => hSep γ (Finset.mem_insert_of_mem hγ))
          ((polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKPCB CB Finset.Subset.rfl).2.1 γ₀ hγ₀CB)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : ‖pA * (qB - qA)‖ ≤ 2 * r ^ (k + 1) * (x₀ * w γ₀) * Real.exp (x₀ + S) := by
        rw [norm_mul]
        exact (mul_le_mul ((polymerZ_sdiff_ratio_le hRefl hSymm (hKP.mono hAB) hTsubA).trans
          (Real.exp_le_exp.mpr (le_add_of_nonneg_left hx₀_nn))) hqDiff (norm_nonneg _)
          (Real.exp_nonneg _)).trans_eq (by ring)
      rw [show polymerZ incompat z (B \ insert γ₀ T) / polymerZ incompat z B -
          polymerZ incompat z (A \ insert γ₀ T) / polymerZ incompat z A = (pB - pA) * qB + pA * (qB - qA) by
            rw [sdiff_insert_eq_sdiff_erase, sdiff_insert_eq_sdiff_erase]
            change polymerZ incompat z (CB.erase γ₀) / polymerZ incompat z B -
              polymerZ incompat z (CA.erase γ₀) / polymerZ incompat z A = _
            simp only [pB, pA, qB, qA]; field_simp [hneCB, hneCA]; ring,
        Finset.sum_insert hγ₀T, Finset.sum_insert hγ₀T]
      exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
/-- Boundary-sensitivity decay for general (possibly unbounded) `a` under `KoteckyPreissDecayCond`
with `a γ + δ ≤ b γ`. -/
theorem polymerRatio_diff_le_of_decay {z : P → ℂ} {a b : P → ℝ} {δ : ℝ} {k : ℕ} {A B T : Finset P}
    (hAB : A ⊆ B) (hTA : T ⊆ A) (hDecay : KoteckyPreissDecayCond incompat z a b B)
    (hmargin : ∀ γ ∈ B, a γ + δ ≤ b γ) (hSep : ∀ γ ∈ T, IncompatDistGe incompat k γ (B \ A)) :
    ‖polymerZ incompat z (B \ T) / polymerZ incompat z B -
      polymerZ incompat z (A \ T) / polymerZ incompat z A‖ ≤
      2 * Real.exp (-δ * k) * (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * (1 + a γ)) *
        Real.exp (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) := by
  have hwStep := decay_weight_step hDecay (w := fun γ => 1 + a γ) (δ := δ)
    (fun γ hγ => (by linarith [Real.add_one_le_exp (a γ)] : 1 + a γ ≤ Real.exp (a γ)).trans
      (Real.exp_le_exp.mpr (by linarith [hmargin γ hγ]))) (fun _ _ => by linarith)
  simpa only [← Real.exp_nat_mul, mul_comm (k : ℝ)] using
    polymerRatio_diff_le hRefl hSymm (w := fun γ => 1 + a γ) (r := Real.exp (-δ))
      (Real.exp_nonneg _) k hAB hTA hDecay.toKoteckyPreissCond
      (fun γ hγ => by linarith [hDecay.1 γ hγ]) hwStep hSep
/-- Boundary-sensitivity decay for bounded `a γ ≤ 1` under `KoteckyPreissDecayCond` with `δ ≤ b γ`. -/
theorem polymerRatio_diff_le_of_decay_le_one {z : P → ℂ} {a b : P → ℝ} {δ : ℝ} {k : ℕ} {A B T : Finset P}
    (hAB : A ⊆ B) (hTA : T ⊆ A) (hDecay : KoteckyPreissDecayCond incompat z a b B)
    (ha1 : ∀ γ ∈ B, a γ ≤ 1) (hmargin : ∀ γ ∈ B, δ ≤ b γ)
    (hSep : ∀ γ ∈ T, IncompatDistGe incompat k γ (B \ A)) :
    ‖polymerZ incompat z (B \ T) / polymerZ incompat z B -
      polymerZ incompat z (A \ T) / polymerZ incompat z A‖ ≤
      2 * Real.exp (-δ * k) * (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) *
        Real.exp (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) := by
  have hwStep := decay_weight_step hDecay (w := fun _ => (1 : ℝ)) (δ := δ)
    (fun γ hγ => Real.one_le_exp (by linarith [hmargin γ hγ])) ha1
  simpa only [mul_one, ← Real.exp_nat_mul, mul_comm (k : ℝ)] using
    polymerRatio_diff_le hRefl hSymm (w := fun _ => (1 : ℝ)) (r := Real.exp (-δ))
      (Real.exp_nonneg _) k hAB hTA hDecay.toKoteckyPreissCond (fun _ _ => le_rfl) hwStep hSep
section BoxSequence
variable {z : P → ℂ} {a w : P → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
variable {Λ : ℕ → Finset P} (hMono : Monotone Λ) {S : Finset P} (hS : ∃ N₀, S ⊆ Λ N₀)
variable (hKP : ∀ n, KoteckyPreissCond incompat z a (Λ n)) (hw1 : ∀ n, ∀ γ ∈ Λ n, 1 ≤ w γ)
variable (hwStep : ∀ n, ∀ γ ∈ Λ n,
  ∑ γ' ∈ closedNbhd incompat (Λ n) γ, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤ r * w γ)
variable (hExhaust : ∀ k : ℕ, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m →
  ∀ γ ∈ S, IncompatDistGe incompat k γ (Λ m \ Λ n))
include hr0 hr1 hMono hS hKP hw1 hwStep hExhaust
/-- Cauchy property for local polymer ratios along growing boxes with contraction `r < 1`. -/
theorem cauchySeq_polymerRatio :
    CauchySeq (fun n => polymerZ incompat z (Λ n \ S) / polymerZ incompat z (Λ n)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N₀, hSN₀⟩ := hS
  set C : ℝ := 2 * (∑ γ ∈ S, ‖z γ‖ * Real.exp (a γ) * w γ) * Real.exp (∑ γ ∈ S, ‖z γ‖ * Real.exp (a γ))
  have hLim : Tendsto (fun k : ℕ => C * r ^ k) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hLim).2 ε hε).exists; obtain ⟨N₁, hN₁⟩ := hExhaust k
  refine ⟨max N₀ N₁, fun m hm n hn => ?_⟩
  have hbound : ∀ {u v : ℕ}, max N₀ N₁ ≤ u → u ≤ v →
      dist (polymerZ incompat z (Λ v \ S) / polymerZ incompat z (Λ v))
        (polymerZ incompat z (Λ u \ S) / polymerZ incompat z (Λ u)) < ε := by
    intro u v hu huv
    have hDiff := polymerRatio_diff_le hRefl hSymm hr0 k (hMono huv)
      (hSN₀.trans (hMono (le_trans (le_max_left _ _) hu))) (hKP v) (hw1 v) (hwStep v)
      (hN₁ v u (le_trans (le_max_right _ _) hu) huv)
    rw [Complex.dist_eq]
    exact lt_of_le_of_lt (by simpa only [C, mul_assoc, mul_comm, mul_left_comm] using hDiff) hk
  rcases le_total n m with hnm | hmn
  · exact hbound hn hnm
  · rw [dist_comm]; exact hbound hm hmn
/-- Existence of the thermodynamic limit of local polymer deletion ratios. -/
theorem tendsto_polymerRatio :
    ∃ L : ℂ, Tendsto (fun n => polymerZ incompat z (Λ n \ S) / polymerZ incompat z (Λ n))
      atTop (nhds L) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_polymerRatio hRefl hSymm hr0 hr1 hMono hS hKP hw1 hwStep hExhaust)
end BoxSequence
/-- Existence of the thermodynamic limit from uniform `KoteckyPreissDecayCond` with `a γ + δ ≤ b γ`. -/
theorem tendsto_polymerRatio_of_decay {z : P → ℂ} {a b : P → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {Λ : ℕ → Finset P} (hMono : Monotone Λ) {S : Finset P} (hS : ∃ N₀, S ⊆ Λ N₀)
    (hDecay : ∀ n, KoteckyPreissDecayCond incompat z a b (Λ n))
    (hmargin : ∀ n, ∀ γ ∈ Λ n, a γ + δ ≤ b γ)
    (hExhaust : ∀ k : ℕ, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m →
      ∀ γ ∈ S, IncompatDistGe incompat k γ (Λ m \ Λ n)) :
    ∃ L : ℂ, Tendsto (fun n => polymerZ incompat z (Λ n \ S) / polymerZ incompat z (Λ n))
      atTop (nhds L) :=
  tendsto_polymerRatio hRefl hSymm (w := fun γ => 1 + a γ) (r := Real.exp (-δ))
    (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith)) hMono hS
    (fun n => (hDecay n).toKoteckyPreissCond) (fun n γ hγ => by linarith [(hDecay n).1 γ hγ])
    (fun n => decay_weight_step (hDecay n)
      (fun γ hγ => (by linarith [Real.add_one_le_exp (a γ)] : 1 + a γ ≤ Real.exp (a γ)).trans
        (Real.exp_le_exp.mpr (by linarith [hmargin n γ hγ]))) (fun _ _ => by linarith)) hExhaust

end LimitTheorems
end ThermodynamicLimit
section HardCore1DSanity

/-- Nearest-neighbor hard-core incompatibility on the 1D chain `Fin N`. -/
def incompat1D {N : ℕ} (i j : Fin N) : Prop := i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1
instance instDecidableRelIncompat1D {N : ℕ} : DecidableRel (@incompat1D N) := by
  intro i j; unfold incompat1D; infer_instance
lemma incompat1D_refl {N : ℕ} (i : Fin N) : incompat1D i i := ⟨by omega, by omega⟩
lemma incompat1D_symm {N : ℕ} (i j : Fin N) (h : incompat1D i j) : incompat1D j i := ⟨h.2, h.1⟩
lemma card_closedNbhd_incompat1D_le_three {N : ℕ} (i : Fin N) :
    (closedNbhd (@incompat1D N) Finset.univ i).card ≤ 3 := by
  have hsub : (closedNbhd (@incompat1D N) Finset.univ i).image Fin.val ⊆ ({i.1 - 1, i.1, i.1 + 1} : Finset ℕ) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hinc := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton]; unfold incompat1D at hinc; omega
  calc (closedNbhd (@incompat1D N) Finset.univ i).card
      = ((closedNbhd (@incompat1D N) Finset.univ i).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ({i.1 - 1, i.1, i.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ ({i.1, i.1 + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({i.1 + 1} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ = 3 := by simp
/-- Complex activities with `‖z i‖ ≤ 1 / (4 * exp 1)` satisfy `KoteckyPreissCond` with `a _ = 1` on `Fin N`. -/
theorem koteckyPreissCond_incompat1D {N : ℕ} (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1 / (4 * Real.exp 1)) :
    KoteckyPreissCond (@incompat1D N) z (fun _ => (1 : ℝ)) Finset.univ := by
  refine ⟨fun _ _ => by norm_num, fun i _ => ?_⟩
  have hcard : ((closedNbhd (@incompat1D N) Finset.univ i).card : ℝ) ≤ 3 := by exact_mod_cast card_closedNbhd_incompat1D_le_three i
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  calc ∑ j ∈ closedNbhd (@incompat1D N) Finset.univ i, ‖z j‖ * Real.exp 1
      ≤ ∑ _j ∈ closedNbhd (@incompat1D N) Finset.univ i, (1 / (4 * Real.exp 1)) * Real.exp 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hz j) (Real.exp_nonneg 1)
    _ = ((closedNbhd (@incompat1D N) Finset.univ i).card : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hexp]
    _ ≤ 1 := by linarith
/-- Non-vanishing and uniform ratio bound `≤ exp 1` on the 1D hard-core chain. -/
theorem polymerZ_incompat1D_ne_zero_and_ratio_bound {N : ℕ} (z : Fin N → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1 / (4 * Real.exp 1)) :
    polymerZ (@incompat1D N) z Finset.univ ≠ 0 ∧
      ∀ i : Fin N, ‖polymerZ (@incompat1D N) z (Finset.univ \ closedNbhd (@incompat1D N) Finset.univ i) /
          polymerZ (@incompat1D N) z Finset.univ‖ ≤ Real.exp 1 :=
  have h := polymerZ_ne_zero_and_ratio_bound incompat1D_refl incompat1D_symm
    (koteckyPreissCond_incompat1D z hz) Finset.univ Finset.Subset.rfl
  ⟨h.1, fun i => h.2.2 i (Finset.mem_univ i)⟩
/-- Exact evaluation on `Fin 2`: adjacent sites are incompatible, so `Z = 1 + z 0 + z 1`. -/
theorem polymerZ_incompat1D_fin2_eq (z : Fin 2 → ℂ) :
    polymerZ (@incompat1D 2) z Finset.univ = 1 + z 0 + z 1 := by
  have hrec := polymerZ_eq_erase_add_mul_sdiff_closedNbhd
    (@incompat1D_refl 2) (@incompat1D_symm 2) z (Λ := Finset.univ) (γ₀ := 0) (Finset.mem_univ 0)
  have hsingle : polymerZ (@incompat1D 2) z ({1} : Finset (Fin 2)) = 1 + z 1 := by
    have h1 := polymerZ_eq_erase_add_mul_sdiff_closedNbhd (@incompat1D_refl 2) (@incompat1D_symm 2)
      z (Λ := ({1} : Finset (Fin 2))) (γ₀ := 1) (Finset.mem_singleton_self 1)
    rw [show ({1} : Finset (Fin 2)).erase 1 = ∅ by decide,
      show ({1} : Finset (Fin 2)) \ closedNbhd (@incompat1D 2) {1} 1 = ∅ by decide,
      polymerZ_empty, mul_one] at h1; exact h1
  rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)) \ closedNbhd (@incompat1D 2) Finset.univ 0 = ∅ by decide,
    hsingle, polymerZ_empty, mul_one] at hrec; rw [hrec]; ring
/-- Non-vacuous complex/signed activity sanity check inside the Kotecký–Preiss disk on `Fin 2`. -/
theorem polymerZ_incompat1D_fin2_complex_ne_zero :
    let z : Fin 2 → ℂ := fun i => if i = 0 then Complex.I / (4 * Real.exp 1) else -1 / (4 * Real.exp 1)
    KoteckyPreissCond (@incompat1D 2) z (fun _ => (1 : ℝ)) Finset.univ ∧ polymerZ (@incompat1D 2) z Finset.univ ≠ 0 := by
  intro z
  have hz : ∀ i : Fin 2, ‖z i‖ ≤ 1 / (4 * Real.exp 1) := fun i => by
    by_cases h : i = 0 <;> simp [z, h, Complex.norm_I, Complex.norm_exp]
  exact ⟨koteckyPreissCond_incompat1D z hz, (polymerZ_incompat1D_ne_zero_and_ratio_bound z hz).1⟩
/-- Sharpness counterexample: outside the Kotecký–Preiss disk (`z 0 = -1, z 1 = 0`), `Z = 0`. -/
theorem polymerZ_incompat1D_fin2_vanishes_outside :
    polymerZ (@incompat1D 2) (fun i => if i = 0 then (-1 : ℂ) else 0) Finset.univ = 0 := by
  rw [polymerZ_incompat1D_fin2_eq]; simp
end HardCore1DSanity
end EverythingIsALie.LatticeGauge.PolymerCluster
