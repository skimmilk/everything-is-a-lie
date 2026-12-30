/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNPolymers
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.Z2D4ThermodynamicAreaLaw

/-!
# Kotecký–Preiss Bounds, Area-Decay Engine, and Metric Boundary-Sensitivity for Small-`β` `SU(N)`

Combines the polymorphic `SU(N)` polymer bijection (`SmallBetaSUNPolymers.lean`) with the
Kotecký–Preiss cluster expansion (`PolymerClusterExpansion.lean`) to prove:
1. **Single-Plaquette Pinned Sum & Kotecký–Preiss Decay (`sunKoteckyPreissDecay`):**
   uniform in `N ≥ 2`, `N_τ ≥ 1`, and finite plaquette set `P` whenever `0 ≤ β ≤ sunBetaConf`.
2. **Excluded-Polymer Ratio Bound (`sunPolymerZ_excl_ratio_le`):**
   `‖Z(Λ \ excl(PF, C₀)) / Z(Λ)‖ ≤ 2^{|PF|} · 2^{|C₀|}`.
3. **Master Small-`β` Expectation Expansion & Area-Bound Decay (`sunExpect_eq_polymer_ratio_sum`,
   `sunExpect_norm_le_of_area_bound`):**
   for any observable `F` with `‖F‖ ≤ 1` whose boundary clusters with nonzero integral satisfy
   `A_min ≤ C₀.card`, `‖⟨F⟩‖ ≤ 2^{2 |PF| + 1} · (sunQConf β)^{A_min}`.
4. **Boundary-Sensitivity Comparison (`sunPolymerRatio_diff_le_of_margin`):**
   exponentially small difference between polymer-ratio expectations on nested/embedded plaquette
   domains, used to establish the common `ℤ³`-translation-invariant infinite-volume limit of free
   and periodic spatial BCs.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (polymerRatio_diff_le_metric)
open MeasureTheory
open scoped BigOperators Real Classical

noncomputable section

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ b ∈ t a ∪ s.biUnion t, f b
        ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
          rw [← Finset.sum_union_inter]
          linarith [Finset.sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) => hf b]
      _ ≤ (∑ b ∈ t a, f b) + ∑ a' ∈ s, ∑ b ∈ t a', f b := add_le_add le_rfl ih

section KoteckyPreissBounds
variable {Plaq : Type*} [DecidableEq Plaq]

private lemma geom_tail_le_two_mul' {q : ℝ} (hq0 : 0 ≤ q) (hqHalf : q ≤ 1 / 2) (A B : ℕ) :
    ∑ m ∈ Finset.Icc A B, q ^ m ≤ 2 * q ^ A := by
  by_cases hAB : A ≤ B
  · have hEq : ∑ m ∈ Finset.Icc A B, q ^ m = q ^ A * ∑ k ∈ Finset.range (B - A + 1), q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - A)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun k hk => ⟨A + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hm).1])
    rw [hEq, geom_sum_eq (by linarith : q ≠ 1)]
    have hLe : (q ^ (B - A + 1) - 1) / (q - 1) ≤ 2 := by
      rw [show (q ^ (B - A + 1) - 1) / (q - 1) = (1 - q ^ (B - A + 1)) / (1 - q) by
        rw [← neg_div_neg_eq]; ring_nf, div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hq0 (B - A + 1)]
    calc q ^ A * ((q ^ (B - A + 1) - 1) / (q - 1)) ≤ q ^ A * 2 :=
          mul_le_mul_of_nonneg_left hLe (pow_nonneg hq0 A)
      _ = 2 * q ^ A := by ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

lemma sum_sunPolymers_touching_plaq_le {nbrs : Plaq → Finset Plaq}
    (hDeg : ∀ p, (nbrs p).card ≤ 24) (P : Finset Plaq) (z : Finset Plaq → ℂ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hz : ∀ γ ∈ sunPolymers nbrs P, ‖z γ‖ ≤ (Real.exp (2 * β) - 1) ^ γ.card)
    (p₀ : Plaq) :
    ∑ γ ∈ (sunPolymers nbrs P).filter (fun γ => p₀ ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p₀),
      ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) ≤ 1 / 2 := by
  classical
  set F : Finset Plaq := insert p₀ (nbrs p₀)
  set S := (sunPolymers nbrs P).filter (fun γ => p₀ ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p₀)
  have hSub : S ⊆ (Finset.Icc 1 P.card).biUnion fun m =>
      F.biUnion fun r => frontierClusters nbrs P {r} m := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγP, hHit⟩
    rcases Finset.mem_filter.mp hγP with ⟨hSubP, hNe, hConn⟩
    have hSubP' := Finset.mem_powerset.mp hSubP
    have hr : ∃ r ∈ F, r ∈ γ := by
      rcases hHit with hp | ⟨q, hqγ, hqN⟩
      · exact ⟨p₀, Finset.mem_insert_self _ _, hp⟩
      · exact ⟨q, Finset.mem_insert_of_mem hqN, hqγ⟩
    rcases hr with ⟨r, hrF, hrγ⟩
    refine Finset.mem_biUnion.mpr ⟨γ.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_card hSubP'⟩,
      Finset.mem_biUnion.mpr ⟨r, hrF, mem_frontierClusters_iff.mpr ⟨hSubP', rfl, fun q hq =>
        ⟨r, hrγ, Finset.mem_singleton_self r, hConn r hrγ q hq⟩⟩⟩⟩
  set ε : ℝ := Real.exp (2 * β) - 1
  have hε0 : 0 ≤ ε := by
    have : (1 : ℝ) ≤ Real.exp (2 * β) := by simpa using Real.exp_le_exp.mpr (by linarith : (0 : ℝ) ≤ 2 * β)
    linarith
  have hε1 : ε ≤ 1 / (2 ^ 36 : ℝ) := exp_two_mul_sub_one_le_of_le_sunBetaConf hβ1
  have hexp : Real.exp (3 / 2 : ℝ) ≤ 8 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
      have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / 2 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at h2; linarith
    have h3 : Real.exp (3 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h3]
    calc Real.exp (1 / 2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 3
      _ = 8 := by norm_num
  have hTerm : ∀ m ∈ Finset.Icc 1 P.card,
      ∑ γ ∈ S.filter (fun γ => γ.card = m), ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) ≤
        50 * ((2 ^ 27 : ℝ) * ε) ^ m := fun m _ => by
    have hCardF : F.card ≤ 25 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hDeg p₀))
    have hCardS : (S.filter (fun γ => γ.card = m)).card ≤ 50 * (2 ^ 24) ^ m := by
      have hSubM : S.filter (fun γ => γ.card = m) ⊆ F.biUnion fun r => frontierClusters nbrs P {r} m := by
        intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγS, rfl⟩
        rcases Finset.mem_biUnion.mp (hSub hγS) with ⟨m', _, hM'⟩
        rcases Finset.mem_biUnion.mp hM' with ⟨r, hrF, hrFC⟩
        have hEq : γ.card = m' := (mem_frontierClusters_iff.mp hrFC).2.1
        subst hEq; exact Finset.mem_biUnion.mpr ⟨r, hrF, hrFC⟩
      calc (S.filter (fun γ => γ.card = m)).card
          ≤ (F.biUnion fun r => frontierClusters nbrs P {r} m).card := Finset.card_le_card hSubM
        _ ≤ ∑ r ∈ F, (frontierClusters nbrs P {r} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ F, 2 * (2 ^ 24) ^ m := Finset.sum_le_sum fun r _ => by
            simpa using card_frontierClusters_le hDeg P m {r}
        _ = F.card * (2 * (2 ^ 24) ^ m) := by simp
        _ ≤ 25 * (2 * (2 ^ 24) ^ m) := Nat.mul_le_mul_right _ hCardF
        _ = 50 * (2 ^ 24) ^ m := by ring
    calc ∑ γ ∈ S.filter (fun γ => γ.card = m), ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))
        ≤ ∑ _γ ∈ S.filter (fun γ => γ.card = m), (ε * 8) ^ m := Finset.sum_le_sum fun γ hγ => by
          rcases Finset.mem_filter.mp hγ with ⟨hγS, hgm⟩
          have hzγ := hz γ (Finset.mem_filter.mp hγS).1; rw [hgm] at hzγ ⊢
          have he : Real.exp ((m : ℝ) / 2 + (m : ℝ)) = Real.exp (3 / 2 : ℝ) ^ m := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [he, mul_pow]
          exact mul_le_mul hzγ (pow_le_pow_left₀ (Real.exp_pos _).le hexp m)
            (pow_nonneg (Real.exp_pos _).le m) (pow_nonneg hε0 m)
      _ = ((S.filter (fun γ => γ.card = m)).card : ℝ) * (ε * 8) ^ m := by simp
      _ ≤ ((50 * (2 ^ 24) ^ m : ℕ) : ℝ) * (ε * 8) ^ m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCardS) (pow_nonneg (by positivity) m)
      _ = 50 * ((2 ^ 27 : ℝ) * ε) ^ m := by
          push_cast; rw [mul_assoc, ← mul_pow]; congr 1; congr 1; norm_num; ring
  have hPart : ∑ γ ∈ S, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) =
      ∑ m ∈ Finset.Icc 1 P.card, ∑ γ ∈ S.filter (fun γ => γ.card = m),
        ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 P.card)]
    intro γ hγ
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1 with ⟨hSubP, hNe, _⟩
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_card (Finset.mem_powerset.mp hSubP)⟩
  rw [hPart]
  calc ∑ m ∈ Finset.Icc 1 P.card, ∑ γ ∈ S.filter (fun γ => γ.card = m),
          ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 P.card, 50 * ((2 ^ 27 : ℝ) * ε) ^ m := Finset.sum_le_sum hTerm
    _ = 50 * ∑ m ∈ Finset.Icc 1 P.card, ((2 ^ 27 : ℝ) * ε) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 50 * (2 * ((2 ^ 27 : ℝ) * ε) ^ 1) :=
        mul_le_mul_of_nonneg_left (geom_tail_le_two_mul' (by positivity) (by nlinarith) 1 P.card) (by norm_num)
    _ ≤ 1 / 2 := by rw [pow_one]; nlinarith

/-- Universal Kotecký–Preiss decay condition for `SU(N)` polymers (`0 ≤ β ≤ sunBetaConf`). -/
theorem sunKoteckyPreissDecay {nbrs : Plaq → Finset Plaq}
    (hDeg : ∀ p, (nbrs p).card ≤ 24) (P : Finset Plaq) (z : Finset Plaq → ℂ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hz : ∀ γ ∈ sunPolymers nbrs P, ‖z γ‖ ≤ (Real.exp (2 * β) - 1) ^ γ.card) :
    KoteckyPreissDecayCond (sunIncompat nbrs) z (fun γ => (γ.card : ℝ) / 2)
      (fun γ => (γ.card : ℝ)) (sunPolymers nbrs P) := by
  classical
  refine ⟨fun _ _ => by positivity, fun _ _ => Nat.cast_nonneg _, fun γ₀ hγ₀ => ?_⟩
  have hSub : (sunPolymers nbrs P).filter (sunIncompat nbrs γ₀) ⊆
      γ₀.biUnion fun p => (sunPolymers nbrs P).filter (fun γ => p ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p) := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγP, hInc⟩
    rcases hInc with rfl | ⟨p, hpγ₀, q, hqγ, hpq⟩
    · rcases (Finset.mem_filter.mp hγ₀).2.1 with ⟨p, hp⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hγP, Or.inl hp⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨p, hpγ₀, Finset.mem_filter.mpr ⟨hγP, ?_⟩⟩
      rcases hpq with rfl | hAdj
      · exact Or.inl hqγ
      · exact Or.inr ⟨q, hqγ, hAdj⟩
  calc ∑ γ ∈ (sunPolymers nbrs P).filter (sunIncompat nbrs γ₀),
          ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))
      ≤ ∑ γ ∈ γ₀.biUnion (fun p => (sunPolymers nbrs P).filter (fun γ => p ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p)),
          ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ₀, ∑ γ ∈ (sunPolymers nbrs P).filter (fun γ => p ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p),
          ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ₀, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun p _ => sum_sunPolymers_touching_plaq_le hDeg P z hβ0 hβ1 hz p
    _ = (γ₀.card : ℝ) / 2 := by simp [div_eq_mul_inv]

lemma sum_sunExclPolys_le {nbrs : Plaq → Finset Plaq}
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (P PF C₀ : Finset Plaq) (z : Finset Plaq → ℂ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hz : ∀ γ ∈ sunPolymers nbrs P, ‖z γ‖ ≤ (Real.exp (2 * β) - 1) ^ γ.card) :
    ∑ γ ∈ sunExclPolys nbrs P PF C₀, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) ≤
      ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 := by
  classical
  have hSub : sunExclPolys nbrs P PF C₀ ⊆
      (PF ∪ C₀).biUnion fun p => (sunPolymers nbrs P).filter (fun γ => p ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p) := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγP, ⟨p, hpγ, hpPF⟩ | ⟨q, hqγ, p, hpC, hqp⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_union_left _ hpPF, Finset.mem_filter.mpr ⟨hγP, Or.inl hpγ⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_union_right _ hpC, Finset.mem_filter.mpr ⟨hγP, ?_⟩⟩
      rcases hqp with rfl | hAdj
      · exact Or.inl hqγ
      · exact Or.inr ⟨q, hqγ, (hSymm q p).mp hAdj⟩
  calc ∑ γ ∈ sunExclPolys nbrs P PF C₀, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))
      ≤ ∑ γ ∈ (PF ∪ C₀).biUnion (fun p => (sunPolymers nbrs P).filter (fun γ => p ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p)),
          ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ PF ∪ C₀, ∑ γ ∈ (sunPolymers nbrs P).filter (fun γ => p ∈ γ ∨ ∃ q ∈ γ, q ∈ nbrs p),
          ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ PF ∪ C₀, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun p _ => sum_sunPolymers_touching_plaq_le hDeg P z hβ0 hβ1 hz p
    _ = ((PF ∪ C₀).card : ℝ) / 2 := by simp [div_eq_mul_inv]
    _ ≤ ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 := by
        have hc : ((PF ∪ C₀).card : ℝ) ≤ (PF.card : ℝ) + (C₀.card : ℝ) := by
          exact_mod_cast Finset.card_union_le PF C₀
        linarith

/-- Excluded-polymer partition-function ratio bound `‖Z(Λ \ excl) / Z(Λ)‖ ≤ 2^{|PF|} · 2^{|C₀|}`. -/
theorem sunPolymerZ_excl_ratio_le {nbrs : Plaq → Finset Plaq}
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (P PF C₀ : Finset Plaq) (z : Finset Plaq → ℂ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hz : ∀ γ ∈ sunPolymers nbrs P, ‖z γ‖ ≤ (Real.exp (2 * β) - 1) ^ γ.card) :
    ‖polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
        polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P)‖ ≤
      (2 : ℝ) ^ PF.card * (2 : ℝ) ^ C₀.card := by
  classical
  have hKP := (sunKoteckyPreissDecay hDeg P z hβ0 hβ1 hz).toKoteckyPreissCond
  have hSub : sunExclPolys nbrs P PF C₀ ⊆ sunPolymers nbrs P := Finset.filter_subset _ _
  have hRat := polymerZ_sdiff_ratio_le (sunIncompat_refl nbrs) (fun _ _ => sunIncompat_symm hSymm) hKP hSub
  have hSumLe : ∑ γ ∈ sunExclPolys nbrs P PF C₀, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤
      ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 :=
    calc ∑ γ ∈ sunExclPolys nbrs P PF C₀, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2)
        ≤ ∑ γ ∈ sunExclPolys nbrs P PF C₀, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ)) :=
          Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)
      _ ≤ ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 := sum_sunExclPolys_le hSymm hDeg P PF C₀ z hβ0 hβ1 hz
  have heHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / 2 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at h2; linarith
  calc _ ≤ Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) := hRat.trans (Real.exp_le_exp.mpr hSumLe)
    _ = Real.exp (1 / 2 : ℝ) ^ PF.card * Real.exp (1 / 2 : ℝ) ^ C₀.card := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ PF.card * (2 : ℝ) ^ C₀.card :=
        mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le heHalf _)
          (pow_le_pow_left₀ (Real.exp_pos _).le heHalf _) (pow_nonneg (Real.exp_pos _).le _) (by positivity)

/-! ### 2. Master Small-`β` Polymer Expansion & Area-Bound Exponential Decay Engine -/

section MasterExpansion
variable {Link : Type*} [DecidableEq Link] {N : ℕ}

/-- Exact polymer-ratio expectation expansion and area-bound exponential decay on any finite
plaquette set `P` and active link set `E` with `0 ≤ betaOf p ≤ β ≤ sunBetaConf`. -/
theorem sunExpect_polymer_expansion_and_decay
    (E : Finset Link) (P PF : Finset Plaq)
    (plaqLinks : Plaq → Finset Link) (nbrs : Plaq → Finset Plaq)
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (hAdj : ∀ p q, q ≠ p → (∃ e, e ∈ plaqLinks p ∧ e ∈ plaqLinks q) → q ∈ nbrs p)
    (plaqHol : (Link → CompactSU N) → Plaq → CompactSU N)
    (hPlaqDep : ∀ p U V, (∀ e ∈ plaqLinks p, U e = V e) → plaqHol U p = plaqHol V p)
    (ext : ({ e : Link // e ∈ E } → CompactSU N) → (Link → CompactSU N))
    (hExtDep : ∀ U V e, (he : e ∈ E) → U ⟨e, he⟩ = V ⟨e, he⟩ → ext U e = ext V e)
    (hExtConst : ∀ U V e, e ∉ E → ext U e = ext V e)
    (_hExtCont : ∀ e, Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => ext U e))
    (hHolCont : ∀ p, Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => plaqHol (ext U) p))
    (betaOf : Plaq → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hBeta : ∀ p ∈ P, 0 ≤ betaOf p ∧ betaOf p ≤ β)
    (F : (Link → CompactSU N) → ℂ) (LF : Finset Link)
    (hFCont : Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => F (ext U)))
    (hFDep : ∀ U V, (∀ e ∈ LF, U e = V e) → F U = F V)
    (hPFcov : ∀ p ∈ P, ∀ e ∈ plaqLinks p, e ∈ LF → p ∈ PF) :
    let pert : Plaq → ({ e : Link // e ∈ E } → CompactSU N) → ℝ :=
      fun p U => plaqPerturb N (betaOf p) (plaqHol (ext U) p)
    let z : Finset Plaq → ℂ := fun γ =>
      ((∫ U, (∏ p ∈ γ, pert p U) ∂(μActiveLinks N E) : ℝ) : ℂ)
    let num := ∫ U, ((∏ p ∈ P, linkWeight N (betaOf p) (plaqHol (ext U) p) : ℝ) : ℂ) * F (ext U)
      ∂(μActiveLinks N E)
    let den := ∫ U, (∏ p ∈ P, linkWeight N (betaOf p) (plaqHol (ext U) p)) ∂(μActiveLinks N E)
    (∀ γ ∈ sunPolymers nbrs P, ‖z γ‖ ≤ (Real.exp (2 * β) - 1) ^ γ.card) ∧
    num / (den : ℂ) =
      ∑ C₀ ∈ sunBdryClusters nbrs P PF,
        (∫ U, F (ext U) * (∏ p ∈ C₀, (pert p U : ℂ)) ∂(μActiveLinks N E)) *
          (polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
            polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P)) := by
  classical
  intro pert z num den
  have hPertCont : ∀ p, Continuous (pert p) := fun p => (continuous_plaqPerturb N _).comp (hHolCont p)
  have hPertBound : ∀ p ∈ P, ∀ U, |pert p U| ≤ Real.exp (2 * β) - 1 := fun p hp U => by
    have hb := hBeta p hp
    refine (abs_plaqPerturb_le N hb.1 _).trans ?_
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * betaOf p ≤ 2 * β)]
  have hPertDep : ∀ p U V, (∀ e : { l : Link // l ∈ E }, e.1 ∈ plaqLinks p → U e = V e) → pert p U = pert p V :=
    fun p U V hUV => congrArg (plaqPerturb N (betaOf p)) <| hPlaqDep p _ _ fun e he => by
      by_cases hE : e ∈ E
      · exact hExtDep U V e hE (hUV ⟨e, hE⟩ he)
      · exact hExtConst U V e hE
  have hzBound : ∀ γ ∈ sunPolymers nbrs P, ‖z γ‖ ≤ (Real.exp (2 * β) - 1) ^ γ.card := fun γ hγ => by
    have hγP : γ ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ).1
    have hint := integrable_pi_suN (continuous_finsetProd γ fun p _ => hPertCont p)
    simp only [z, Complex.norm_real, Real.norm_eq_abs]
    calc |∫ U, (∏ p ∈ γ, pert p U) ∂(μActiveLinks N E)|
        ≤ ∫ U, |∏ p ∈ γ, pert p U| ∂(μActiveLinks N E) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μActiveLinks N E) (fun U => ∏ p ∈ γ, pert p U)
      _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ γ.card ∂(μActiveLinks N E) :=
          integral_mono (hint.abs) (integrable_const _) fun U => by
            rw [Finset.abs_prod, ← Finset.prod_const]
            exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => hPertBound p (hγP hp) U
      _ = (Real.exp (2 * β) - 1) ^ γ.card := by simp
  have hExpand : ∀ U, ∏ p ∈ P, linkWeight N (betaOf p) (plaqHol (ext U) p) =
      (∏ p ∈ P, linkPartition N (betaOf p)) * ∑ S ∈ P.powerset, ∏ p ∈ S, pert p U := fun U => by
    have h1 : ∀ p, linkWeight N (betaOf p) (plaqHol (ext U) p) =
        linkPartition N (betaOf p) * (pert p U + 1) := fun p => by
      have hpos := (linkPartition_pos N (betaOf p)).ne'
      simp only [pert, plaqPerturb]; field_simp [hpos]; ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_add]
    congr 1; exact Finset.sum_congr rfl fun S _ => by simp
  have hProdZPos : (∏ p ∈ P, linkPartition N (betaOf p)) ≠ 0 :=
    (Finset.prod_pos fun p _ => linkPartition_pos N (betaOf p)).ne'
  have hCompatFac : ∀ Γ ∈ (sunPolymers nbrs P).powerset.filter (IsCompatible (sunIncompat nbrs)),
      ((∫ U, (∏ p ∈ Γ.biUnion id, pert p U) ∂(μActiveLinks N E) : ℝ) : ℂ) = ∏ γ ∈ Γ, z γ := fun Γ hΓ => by
    have hComp := (Finset.mem_filter.mp hΓ).2
    have hDisjPlaq : Set.PairwiseDisjoint (Γ : Set (Finset Plaq)) id := fun γ₁ h₁ γ₂ h₂ hne =>
      Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp1, p, hp2, Or.inl rfl⟩)
    have hDisjLink : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
        Disjoint (γ₁.biUnion plaqLinks) (γ₂.biUnion plaqLinks) := fun γ₁ h₁ γ₂ h₂ hne =>
      Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩
        rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
        by_cases hpq : q = p
        · exact hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp, q, hq, Or.inl hpq.symm⟩)
        · exact hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp, q, hq, Or.inr (hAdj p q hpq ⟨e, hep, heq⟩)⟩)
    simp_rw [Finset.prod_biUnion hDisjPlaq, id_eq]
    rw [integral_prod_disjoint_E E Γ (fun γ => γ.biUnion plaqLinks) (fun γ U => ∏ p ∈ γ, pert p U)
      (fun γ _ U V hUV => Finset.prod_congr rfl fun p hp =>
        hPertDep p U V fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)) hDisjLink]
    simp [z]
  have hDenEq : (den : ℂ) = ((∏ p ∈ P, linkPartition N (betaOf p) : ℝ) : ℂ) *
      polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P) := by
    have hR : den = (∏ p ∈ P, linkPartition N (betaOf p)) *
        ∑ S ∈ P.powerset, ∫ U, (∏ p ∈ S, pert p U) ∂(μActiveLinks N E) := by
      dsimp only [den]; simp_rw [hExpand]
      rw [integral_const_mul, integral_finsetSum P.powerset fun S _ =>
        show Integrable (fun U => ∏ p ∈ S, pert p U) (μActiveLinks N E) from
          integrable_pi_suN (continuous_finsetProd S fun p _ => hPertCont p)]
    rw [hR, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    exact sum_powerset_eq_polymerZ hSymm P (fun S => ((∫ U, (∏ p ∈ S, pert p U) ∂(μActiveLinks N E) : ℝ) : ℂ))
      z (by simp) hCompatFac
  have hNumEq : num = ((∏ p ∈ P, linkPartition N (betaOf p) : ℝ) : ℂ) *
      ∑ C₀ ∈ sunBdryClusters nbrs P PF,
        (∫ U, F (ext U) * (∏ p ∈ C₀, (pert p U : ℂ)) ∂(μActiveLinks N E)) *
          polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) := by
    have hN1 : num = ((∏ p ∈ P, linkPartition N (betaOf p) : ℝ) : ℂ) *
        ∑ S ∈ P.powerset, ∫ U, F (ext U) * (∏ p ∈ S, (pert p U : ℂ)) ∂(μActiveLinks N E) := by
      dsimp only [num]; simp_rw [hExpand, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
      rw [integral_const_mul, integral_finsetSum P.powerset fun S _ =>
        show Integrable (fun U => ((∏ p ∈ S, pert p U : ℝ) : ℂ) * F (ext U)) (μActiveLinks N E) from
          integrable_pi_suN ((Complex.continuous_ofReal.comp (continuous_finsetProd S fun p _ => hPertCont p)).mul hFCont)]
      congr 1; refine Finset.sum_congr rfl fun S _ => integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp [Complex.ofReal_prod, mul_comm]
    rw [hN1]; congr 1
    refine sum_powerset_eq_bdry_polymerZ hSymm P PF
      (fun S => ∫ U, F (ext U) * (∏ p ∈ S, (pert p U : ℂ)) ∂(μActiveLinks N E)) z fun C₀ hC₀ Γ hΓ => ?_
    have hΓP : Γ ⊆ sunPolymers nbrs P := (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1).trans Finset.sdiff_subset
    have hDisjC : Disjoint C₀ (Γ.biUnion id) := Finset.disjoint_left.mpr fun p hpC hpΓ => by
      rcases Finset.mem_biUnion.mp hpΓ with ⟨γ, hγ, hpγ⟩
      exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1) hγ)).2
        (Finset.mem_filter.mpr ⟨hΓP hγ, Or.inr ⟨p, hpγ, p, hpC, Or.inl rfl⟩⟩)
    have hDisjLinks : Disjoint (LF ∪ C₀.biUnion plaqLinks) ((Γ.biUnion id).biUnion plaqLinks) :=
      Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he2 with ⟨q, hqU, heq⟩
        rcases Finset.mem_biUnion.mp hqU with ⟨γ, hγ, hqγ⟩
        have hNotEx := (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1) hγ)).2
        have hqP : q ∈ P := (Finset.mem_powerset.mp (Finset.mem_filter.mp (hΓP hγ)).1) hqγ
        rcases Finset.mem_union.mp he1 with heLF | heC
        · exact hNotEx (Finset.mem_filter.mpr ⟨hΓP hγ, Or.inl ⟨q, hqγ, hPFcov q hqP e heq heLF⟩⟩)
        · rcases Finset.mem_biUnion.mp heC with ⟨p, hpC, hep⟩
          by_cases hqp : q = p
          · exact hNotEx (Finset.mem_filter.mpr ⟨hΓP hγ, Or.inr ⟨q, hqγ, p, hpC, Or.inl hqp⟩⟩)
          · exact hNotEx (Finset.mem_filter.mpr ⟨hΓP hγ, Or.inr ⟨q, hqγ, p, hpC, Or.inr ((hSymm p q).mp (hAdj p q hqp ⟨e, hep, heq⟩))⟩⟩)
    have hSplit : ∀ U, F (ext U) * (∏ p ∈ C₀ ∪ Γ.biUnion id, (pert p U : ℂ)) =
        (F (ext U) * ∏ p ∈ C₀, (pert p U : ℂ)) * (∏ p ∈ Γ.biUnion id, (pert p U : ℂ)) := fun U => by
      rw [Finset.prod_union hDisjC, mul_assoc]
    simp_rw [hSplit]
    rw [integral_mul_of_disjoint_E E (LF ∪ C₀.biUnion plaqLinks)
      (fun U V hUV => by
        have hF : F (ext U) = F (ext V) := hFDep _ _ fun e he => by
          by_cases hE : e ∈ E
          · exact hExtDep U V e hE (hUV ⟨e, hE⟩ (Finset.mem_union_left _ he))
          · exact hExtConst U V e hE
        rw [hF]; congr 1; exact Finset.prod_congr rfl fun p hp => congrArg _ <|
          hPertDep p U V fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))
      (fun U V hUV => Finset.prod_congr rfl fun p hp => congrArg _ <|
        hPertDep p U V fun e he => hUV e (Finset.disjoint_right.mp hDisjLinks (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))]
    congr 1
    have hRealC : ∫ U, (∏ p ∈ Γ.biUnion id, (pert p U : ℂ)) ∂(μActiveLinks N E) =
        ((∫ U, (∏ p ∈ Γ.biUnion id, pert p U) ∂(μActiveLinks N E) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_prod]; exact integral_ofReal
    rw [hRealC]
    exact hCompatFac Γ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΓP, (Finset.mem_filter.mp hΓ).2⟩)
  refine ⟨hzBound, ?_⟩
  have hZne : polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P) ≠ 0 :=
    polymerZ_ne_zero (sunIncompat_refl nbrs) (fun _ _ => sunIncompat_symm hSymm)
      (sunKoteckyPreissDecay hDeg P z hβ0 hβ1 hzBound).toKoteckyPreissCond
  have hPZne : ((∏ p ∈ P, linkPartition N (betaOf p) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hProdZPos
  rw [hNumEq, hDenEq, mul_div_mul_left _ _ hPZne, Finset.sum_div]
  refine Finset.sum_congr rfl fun C₀ _ => by ring

/-- **Master Small-`β` Exponential Decay Theorem:** if `‖F‖ ≤ 1` and every boundary cluster `C₀`
with nonzero integral satisfies `A_min ≤ C₀.card`, then `‖⟨F⟩‖ ≤ 2^{2 |PF| + 1} · (sunQConf β)^{A_min}`. -/
theorem sunExpect_norm_le_of_area_bound
    (E : Finset Link) (P PF : Finset Plaq)
    (plaqLinks : Plaq → Finset Link) (nbrs : Plaq → Finset Plaq)
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (hAdj : ∀ p q, q ≠ p → (∃ e, e ∈ plaqLinks p ∧ e ∈ plaqLinks q) → q ∈ nbrs p)
    (plaqHol : (Link → CompactSU N) → Plaq → CompactSU N)
    (hPlaqDep : ∀ p U V, (∀ e ∈ plaqLinks p, U e = V e) → plaqHol U p = plaqHol V p)
    (ext : ({ e : Link // e ∈ E } → CompactSU N) → (Link → CompactSU N))
    (hExtDep : ∀ U V e, (he : e ∈ E) → U ⟨e, he⟩ = V ⟨e, he⟩ → ext U e = ext V e)
    (hExtConst : ∀ U V e, e ∉ E → ext U e = ext V e)
    (_hExtCont : ∀ e, Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => ext U e))
    (hHolCont : ∀ p, Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => plaqHol (ext U) p))
    (betaOf : Plaq → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hBeta : ∀ p ∈ P, 0 ≤ betaOf p ∧ betaOf p ≤ β)
    (F : (Link → CompactSU N) → ℂ) (LF : Finset Link)
    (hFCont : Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => F (ext U)))
    (hFNorm : ∀ U, ‖F (ext U)‖ ≤ 1)
    (hFDep : ∀ U V, (∀ e ∈ LF, U e = V e) → F U = F V)
    (hPFcov : ∀ p ∈ P, ∀ e ∈ plaqLinks p, e ∈ LF → p ∈ PF)
    (A_min : ℕ)
    (hMin : ∀ C₀ ∈ sunBdryClusters nbrs P PF,
      (∫ U, F (ext U) * (∏ p ∈ C₀, (plaqPerturb N (betaOf p) (plaqHol (ext U) p) : ℂ))
        ∂(μActiveLinks N E)) ≠ 0 → A_min ≤ C₀.card) :
    ‖(∫ U, ((∏ p ∈ P, linkWeight N (betaOf p) (plaqHol (ext U) p) : ℝ) : ℂ) * F (ext U)
        ∂(μActiveLinks N E)) /
      ((∫ U, (∏ p ∈ P, linkWeight N (betaOf p) (plaqHol (ext U) p)) ∂(μActiveLinks N E) : ℝ) : ℂ)‖ ≤
      (2 : ℝ) ^ (2 * PF.card + 1) * (sunQConf β) ^ A_min := by
  classical
  obtain ⟨hzBound, hExp⟩ := sunExpect_polymer_expansion_and_decay E P PF plaqLinks nbrs hSymm hDeg hAdj
    plaqHol hPlaqDep ext hExtDep hExtConst _hExtCont hHolCont betaOf hβ0 hβ1 hBeta F LF hFCont hFDep hPFcov
  rw [hExp]
  set pert : Plaq → ({ e : Link // e ∈ E } → CompactSU N) → ℝ :=
    fun p U => plaqPerturb N (betaOf p) (plaqHol (ext U) p)
  set z : Finset Plaq → ℂ := fun γ => ((∫ U, (∏ p ∈ γ, pert p U) ∂(μActiveLinks N E) : ℝ) : ℂ)
  set I : Finset Plaq → ℂ := fun C₀ => ∫ U, F (ext U) * (∏ p ∈ C₀, (pert p U : ℂ)) ∂(μActiveLinks N E)
  set ε : ℝ := Real.exp (2 * β) - 1
  have hε0 : 0 ≤ ε := by
    have : (1 : ℝ) ≤ Real.exp (2 * β) := by simpa using Real.exp_le_exp.mpr (by linarith : (0 : ℝ) ≤ 2 * β)
    linarith
  have hIBound : ∀ C₀ ∈ sunBdryClusters nbrs P PF, ‖I C₀‖ ≤ ε ^ C₀.card := fun C₀ hC₀ => by
    have hSubP : C₀ ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₀).1
    have hint : Integrable (fun U => F (ext U) * ∏ p ∈ C₀, (pert p U : ℂ)) (μActiveLinks N E) :=
      integrable_pi_suN (hFCont.mul (continuous_finsetProd C₀ fun p _ =>
        Complex.continuous_ofReal.comp ((continuous_plaqPerturb N (betaOf p)).comp (hHolCont p))))
    calc ‖I C₀‖ ≤ ∫ U, ‖F (ext U) * (∏ p ∈ C₀, (pert p U : ℂ))‖ ∂(μActiveLinks N E) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _U, ε ^ C₀.card ∂(μActiveLinks N E) :=
          integral_mono hint.norm (integrable_const _) fun U => by
            rw [norm_mul, norm_prod]
            refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hFNorm U)).trans ?_
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => by
              rw [Complex.norm_real, Real.norm_eq_abs]
              have hb := hBeta p (hSubP hp)
              have hex := Real.exp_le_exp.mpr (by linarith : 2 * betaOf p ≤ 2 * β)
              exact (abs_plaqPerturb_le N hb.1 _).trans (by dsimp only [ε]; linarith)
      _ = ε ^ C₀.card := by simp
  set B := (sunBdryClusters nbrs P PF).filter fun C₀ => A_min ≤ C₀.card
  have hSumZero : ∑ C₀ ∈ sunBdryClusters nbrs P PF,
        I C₀ * (polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
          polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P)) =
      ∑ C₀ ∈ B, I C₀ * (polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
        polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P)) := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    intro C₀ hC₀ hNotB
    have hI0 : I C₀ = 0 := by
      by_contra hne; exact hNotB (Finset.mem_filter.mpr ⟨hC₀, hMin C₀ hC₀ hne⟩)
    simp [hI0]
  rw [hSumZero]
  have hPart : ∑ C₀ ∈ B, ‖I C₀ * (polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
        polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P))‖ =
      ∑ m ∈ Finset.Icc A_min P.card, ∑ C₀ ∈ B.filter (fun C₀ => C₀.card = m),
        ‖I C₀ * (polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
          polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P))‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc A_min P.card)]
    intro C₀ hC₀; rcases Finset.mem_filter.mp hC₀ with ⟨hB, hGe⟩
    exact Finset.mem_Icc.mpr ⟨hGe, Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)⟩
  refine (norm_sum_le _ _).trans ?_; rw [hPart]
  have hTerm : ∀ m ∈ Finset.Icc A_min P.card,
      ∑ C₀ ∈ B.filter (fun C₀ => C₀.card = m),
        ‖I C₀ * (polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
          polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P))‖ ≤
        (2 : ℝ) ^ (2 * PF.card) * (sunQConf β) ^ m := fun m _ => by
    have hSubFC : B.filter (fun C₀ => C₀.card = m) ⊆ frontierClusters nbrs P PF m := fun C₀ hC₀ => by
      rcases Finset.mem_filter.mp hC₀ with ⟨hB, hm⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hB).1 with ⟨hSubP, hReach⟩
      exact mem_frontierClusters_iff.mpr ⟨Finset.mem_powerset.mp hSubP, hm, hReach⟩
    have hCard := (Finset.card_le_card hSubFC).trans (card_frontierClusters_le hDeg P m PF)
    calc ∑ C₀ ∈ B.filter (fun C₀ => C₀.card = m),
            ‖I C₀ * (polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) /
              polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P))‖
        ≤ ∑ _C₀ ∈ B.filter (fun C₀ => C₀.card = m), ε ^ m * ((2 : ℝ) ^ PF.card * (2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun C₀ hC₀ => by
            rcases Finset.mem_filter.mp hC₀ with ⟨hB, hm⟩
            have hC₀B := (Finset.mem_filter.mp hB).1
            rw [norm_mul, ← hm]
            exact mul_le_mul (hIBound C₀ hC₀B)
              (sunPolymerZ_excl_ratio_le hSymm hDeg P PF C₀ z hβ0 hβ1 hzBound) (norm_nonneg _) (pow_nonneg hε0 _)
      _ = ((B.filter (fun C₀ => C₀.card = m)).card : ℝ) * (ε ^ m * ((2 : ℝ) ^ PF.card * (2 : ℝ) ^ m)) := by simp
      _ ≤ ((2 ^ PF.card * (2 ^ 24) ^ m : ℕ) : ℝ) * (ε ^ m * ((2 : ℝ) ^ PF.card * (2 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
      _ = (2 : ℝ) ^ (2 * PF.card) * (sunQConf β) ^ m := by
          unfold sunQConf; push_cast
          rw [show (2 : ℝ) ^ (2 * PF.card) = (2 : ℝ) ^ PF.card * (2 : ℝ) ^ PF.card by rw [two_mul, pow_add],
            mul_pow, show (2 ^ 25 : ℝ) ^ m = (2 ^ 24 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]
          ring
  calc ∑ m ∈ Finset.Icc A_min P.card, ∑ C₀ ∈ B.filter (fun C₀ => C₀.card = m), _
      ≤ ∑ m ∈ Finset.Icc A_min P.card, (2 : ℝ) ^ (2 * PF.card) * (sunQConf β) ^ m := Finset.sum_le_sum hTerm
    _ = (2 : ℝ) ^ (2 * PF.card) * ∑ m ∈ Finset.Icc A_min P.card, (sunQConf β) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (2 * PF.card) * (2 * (sunQConf β) ^ A_min) :=
        mul_le_mul_of_nonneg_left
          (geom_tail_le_two_mul' (sunQConf_nonneg hβ0)
            ((sunQConf_le_of_le_sunBetaConf hβ1).trans (by norm_num)) A_min P.card) (by positivity)
    _ = (2 : ℝ) ^ (2 * PF.card + 1) * (sunQConf β) ^ A_min := by rw [pow_succ]; ring

end MasterExpansion

end KoteckyPreissBounds

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
