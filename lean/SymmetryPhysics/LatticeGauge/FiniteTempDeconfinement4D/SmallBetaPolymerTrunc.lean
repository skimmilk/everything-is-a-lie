/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaPolymerBound

/-!
# Polymer-Gas Truncation, Boundary-Sensitivity Decay, and Functoriality

Provides the abstract polymer-gas estimates used to prove that periodic and free spatial boundary
conditions converge to the same infinite-volume Polyakov-loop two-point correlator at small `β`:
1. `dist_le_of_reflTransGen_adj`: diameter bound `distP q ≤ distP p + (S.card - 1)` for any
   1-Lipschitz plaquette distance `distP` on a connected finset `S`.
2. `openClusters_tail_sum_le`: uniform tail bound over open clusters of size `≥ Mcut`.
3. `polymerRatio_trunc_diff_le`: error from truncating closed polymers to size `≤ K`.
4. `polymerRatio_box_diff_le`: exponential boundary-sensitivity decay from `KoteckyPreissDecayCond`
   comparing a full `≤ K`-truncated polymer box to an inner ball `distP ≤ radMid`.
5. `polymerZ_map_eq`: invariance of `polymerZ` under an incompatibility-preserving injection.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Filter
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

section AbstractTrunc

variable {Plaq Link : Type*} [DecidableEq Plaq]

/-- For any 1-Lipschitz distance `distP` along `nbrs`, every vertex reachable from `p` inside a
finite set `S` satisfies `distP q ≤ distP p + (S.card - 1)`. -/
lemma dist_le_of_reflTransGen_adj {nbrs : Plaq → Finset Plaq} {distP : Plaq → ℕ}
    (hLip : ∀ p q, q ∈ nbrs p → distP q ≤ distP p + 1)
    {S : Finset Plaq} {p q : Plaq} (hp : p ∈ S)
    (hReach : Relation.ReflTransGen (adjIn nbrs S) p q) :
    distP q ≤ distP p + (S.card - 1) := by
  let R (m : ℕ) : Finset Plaq := S.filter fun r => distP r ≤ distP p + m
  have hRsub : ∀ m, R m ⊆ S := fun _ => Finset.filter_subset _ _
  have hRmono : ∀ m, R m ⊆ R (m + 1) := fun m r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hrS, hLe⟩
    exact Finset.mem_filter.mpr ⟨hrS, by omega⟩
  have hp0 : p ∈ R 0 := Finset.mem_filter.mpr ⟨hp, by omega⟩
  have hCard0 : 1 ≤ (R 0).card := Finset.card_pos.mpr ⟨p, hp0⟩
  have hClosed : ∀ m, R m = R (m + 1) → q ∈ R m := fun m hEq => by
    have hStep : ∀ a b, adjIn nbrs S a b → a ∈ R m → b ∈ R m := fun a b hab ha => by
      rcases Finset.mem_filter.mp ha with ⟨_, haD⟩
      have hb1 : b ∈ R (m + 1) := Finset.mem_filter.mpr ⟨hab.2.1,
        (hLip a b hab.2.2).trans (by omega)⟩
      exact hEq ▸ hb1
    have hAll : ∀ a b, Relation.ReflTransGen (adjIn nbrs S) a b → a ∈ R m → b ∈ R m := by
      intro a b hAB
      induction hAB with
      | refl => exact id
      | tail _ hbc ih => exact fun ha => hStep _ _ hbc (ih ha)
    have hpRm : p ∈ R m := Finset.mem_filter.mpr ⟨hp, by omega⟩
    exact hAll p q hReach hpRm
  by_cases hExists : ∃ m < S.card, R m = R (m + 1)
  · rcases hExists with ⟨m, hmLt, hEq⟩
    have hqRm := hClosed m hEq
    have hqD := (Finset.mem_filter.mp hqRm).2
    omega
  · push Not at hExists
    have hGrow : ∀ m ≤ S.card - 1, m + 1 ≤ (R m).card := by
      intro m hm
      induction m with
      | zero => simpa using hCard0
      | succ m ih =>
        have hStrict : R m ⊂ R (m + 1) :=
          lt_of_le_of_ne (hRmono m) (hExists m (by omega))
        have hLt := Finset.card_lt_card hStrict
        have := ih (by omega)
        omega
    have hFull : R (S.card - 1) = S := by
      apply Finset.eq_of_subset_of_card_le (hRsub (S.card - 1))
      have hPos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
      have := hGrow (S.card - 1) le_rfl
      omega
    have hqS : q ∈ S := by
      cases hReach with
      | refl => exact hp
      | tail _ hbc => exact hbc.2.1
    have hqR : q ∈ R (S.card - 1) := hFull.symm ▸ hqS
    exact (Finset.mem_filter.mp hqR).2

/-- Uniform tail bound over open clusters of cardinality `≥ Mcut`. -/
lemma openClusters_tail_sum_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (Lfree : Finset Link) (Pset : Finset Plaq) (inc : Plaq → Link → ℤ)
    (P_J : Finset Plaq) (J : Link → ZMod N) (Mcut : ℕ) :
    let Λ := closedPolys nbrs Pset Lfree inc N
    let O := openClusters nbrs Pset Lfree inc P_J N J
    ‖∑ κ₀ ∈ O.filter (fun κ₀ => Mcut ≤ κ₀.card),
      surfActivity N β κ₀ *
        (polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) /
          polymerZ (surfIncompat nbrs) (surfActivity N β) Λ)‖ ≤
    (2 : ℝ) ^ (2 * P_J.card + 1) * (qConf N β) ^ Mcut := by
  classical
  intro Λ O
  let U := (Pset ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset
  let Otail := O.filter (fun κ₀ => Mcut ≤ κ₀.card)
  have hTri : ‖∑ κ₀ ∈ Otail, surfActivity N β κ₀ *
        (polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) /
          polymerZ (surfIncompat nbrs) (surfActivity N β) Λ)‖ ≤
      ∑ κ₀ ∈ Otail, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ₀ hκ₀ => ?_)
    have hO : κ₀ ∈ O := (Finset.mem_filter.mp hκ₀).1
    have hV0 := (Finset.mem_filter.mp hO).2.1
    rw [norm_mul]
    calc ‖surfActivity N β κ₀‖ *
          ‖polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) /
            polymerZ (surfIncompat nbrs) (surfActivity N β) Λ‖
        ≤ (Real.exp β - 1) ^ κ₀.card * ((2 : ℝ) ^ P_J.card * Real.exp (κ₀.card : ℝ)) :=
          mul_le_mul (norm_surfActivity_le hN hβ0 hV0)
            (polymerZ_excl_ratio_le hN hβ0 hβ1 nbrs hSymm hDeg Pset Lfree inc P_J hV0)
            (norm_nonneg _) (pow_nonneg (by linarith [Real.one_le_exp hβ0]) _)
      _ = (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring
  let bySize (m : ℕ) := Otail.filter (fun κ₀ => κ₀.card = m)
  have hPart : Otail = (Finset.Icc Mcut Pset.card).biUnion bySize := by
    ext κ₀; simp only [bySize, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hκ₀
      have hO : κ₀ ∈ O := (Finset.mem_filter.mp hκ₀).1
      have hM : Mcut ≤ κ₀.card := (Finset.mem_filter.mp hκ₀).2
      have hV0 := (Finset.mem_filter.mp hO).2.1
      have hSub : surfSupp κ₀ ⊆ Pset := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV0.1 x hx).1
      exact ⟨κ₀.card, ⟨hM, (card_surfSupp_eq hV0) ▸ Finset.card_le_card hSub⟩, hκ₀, rfl⟩
    · rintro ⟨_, _, h1, _⟩; exact h1
  have hDisj : (Finset.Icc Mcut Pset.card : Set ℕ).PairwiseDisjoint bySize := fun m₁ _ m₂ _ hne =>
    Finset.disjoint_left.mpr fun κ₀ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hEachM : ∀ m ∈ Finset.Icc Mcut Pset.card,
      (∑ κ₀ ∈ bySize m, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card) ≤
      (2 : ℝ) ^ (2 * P_J.card) * (qConf N β) ^ m := by
    intro m _
    let FC := frontierClusters nbrs Pset P_J m
    have hSubFC : bySize m ⊆ FC.biUnion fun S => U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S) := by
      intro κ₀ hκ₀
      rcases Finset.mem_filter.mp hκ₀ with ⟨hT, hCard⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hT).1 with ⟨hU, hV0, hReach, _⟩
      have hSubP : surfSupp κ₀ ⊆ Pset := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV0.1 x hx).1
      have hMemFC : surfSupp κ₀ ∈ FC := mem_frontierClusters_iff.mpr
        ⟨hSubP, (card_surfSupp_eq hV0).trans hCard, hReach⟩
      exact Finset.mem_biUnion.mpr ⟨surfSupp κ₀, hMemFC, Finset.mem_filter.mpr ⟨hU, hV0, rfl⟩⟩
    have hCardBySize : (bySize m).card ≤ 2 ^ P_J.card * (2 ^ 24) ^ m * (N - 1) ^ m := by
      calc (bySize m).card
          ≤ (FC.biUnion fun S => U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)).card :=
              Finset.card_le_card hSubFC
        _ ≤ ∑ S ∈ FC, (U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ FC, (N - 1) ^ m := Finset.sum_le_sum fun S hS => by
              rw [← (mem_frontierClusters_iff.mp hS).2.1]
              exact card_validSurfs_with_supp_le Pset S
        _ = FC.card * (N - 1) ^ m := by simp
        _ ≤ (2 ^ P_J.card * (2 ^ 24) ^ m) * (N - 1) ^ m :=
              Nat.mul_le_mul_right _ (card_frontierClusters_le hDeg Pset m P_J)
    have hEqSum : ∑ κ₀ ∈ bySize m, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card =
        ((bySize m).card : ℝ) * ((2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ m) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun κ₀ hκ₀ => by rw [(Finset.mem_filter.mp hκ₀).2]
    rw [hEqSum]
    calc ((bySize m).card : ℝ) * ((2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ m)
        ≤ ((2 ^ P_J.card * (2 ^ 24) ^ m * (N - 1) ^ m : ℕ) : ℝ) *
            ((2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ m) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hCardBySize) ?_
          have : 0 ≤ Real.exp β - 1 := by linarith [Real.one_le_exp hβ0]
          positivity
      _ = (2 : ℝ) ^ (2 * P_J.card) * (qConf N β) ^ m := by
          unfold qConf; push_cast
          rw [two_mul, pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
  calc _ ≤ ∑ κ₀ ∈ Otail, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := hTri
    _ = ∑ m ∈ Finset.Icc Mcut Pset.card,
          ∑ κ₀ ∈ bySize m, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := by
        rw [hPart, Finset.sum_biUnion hDisj]
    _ ≤ ∑ m ∈ Finset.Icc Mcut Pset.card, (2 : ℝ) ^ (2 * P_J.card) * (qConf N β) ^ m :=
        Finset.sum_le_sum hEachM
    _ = (2 : ℝ) ^ (2 * P_J.card) * ∑ m ∈ Finset.Icc Mcut Pset.card, (qConf N β) ^ m := by
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (2 * P_J.card) * (2 * (qConf N β) ^ Mcut) :=
        mul_le_mul_of_nonneg_left (geom_tail_le_two_mul (qConf_nonneg N hβ0) (qConf_le_half hN hβ1) _ _) (by positivity)
    _ = (2 : ℝ) ^ (2 * P_J.card + 1) * (qConf N β) ^ Mcut := by rw [pow_succ]; ring

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] {f : β → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s : Finset α) (g : α → Finset β) :
    ∑ y ∈ s.biUnion g, f y ≤ ∑ x ∈ s, ∑ y ∈ g x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have hNon : 0 ≤ ∑ x ∈ g a ∩ s.biUnion g, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- Error from truncating closed polymers to size `≤ K`:
whenever `Σ_K := 4 * Pset.card * (9 / 1024)^(K + 1) ≤ 1 / 4`, the ratio `Z(Λ \ T) / Z(Λ)`
changes by at most `4 * 2^{|P_J|} * exp(|κ₀|) * (exp Σ_K - 1)`. -/
lemma polymerRatio_trunc_diff_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (Pset : Finset Plaq) (Lfree : Finset Link) (inc : Plaq → Link → ℤ)
    (P_J : Finset Plaq) {κ₀ : SurfPoly Plaq N} (hV0 : IsValidSurf Pset κ₀) (K : ℕ)
    (hSmall : Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1 ≤ 1 / 2) :
    let Λ := closedPolys nbrs Pset Lfree inc N
    let T := exclPolys nbrs Λ P_J κ₀
    let ΛK := Λ.filter (fun γ => γ.card ≤ K)
    let TK := exclPolys nbrs ΛK P_J κ₀
    ‖polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ T) /
        polymerZ (surfIncompat nbrs) (surfActivity N β) Λ -
      polymerZ (surfIncompat nbrs) (surfActivity N β) (ΛK \ TK) /
        polymerZ (surfIncompat nbrs) (surfActivity N β) ΛK‖ ≤
    4 * (2 : ℝ) ^ P_J.card * Real.exp (κ₀.card : ℝ) *
      (Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1) := by
  classical
  intro Λ T ΛK TK
  set S : Finset (SurfPoly Plaq N) := Λ.filter (fun γ => K + 1 ≤ γ.card)
  have hΛK_eq : ΛK = Λ \ S := by
    ext γ; simp only [ΛK, S, Finset.mem_filter, Finset.mem_sdiff]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by by_contra hc; exact h2 ⟨h1, by omega⟩⟩
  have hΛKTK_eq : ΛK \ TK = (Λ \ T) \ (S \ T) := by
    ext γ; simp only [ΛK, TK, T, S, exclPolys, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hΛ, hLe⟩, hNot⟩
      refine ⟨⟨hΛ, fun hT => hNot ⟨⟨hΛ, hLe⟩, hT.2⟩⟩, fun hST => by omega⟩
    · rintro ⟨⟨hΛ, hNotT⟩, hNotST⟩
      have hLe : γ.card ≤ K := by
        by_contra hc; exact hNotST ⟨⟨hΛ, by omega⟩, hNotT⟩
      exact ⟨⟨hΛ, hLe⟩, fun h => hNotT ⟨hΛ, h.2⟩⟩
  have hKP := (closedPolys_koteckyPreissDecay hN hβ0 hβ1 nbrs hDeg Pset Lfree inc).toKoteckyPreissCond
  have hSsub : S ⊆ Λ := Finset.filter_subset _ Λ
  have hSTsub : S \ T ⊆ Λ \ T := Finset.sdiff_subset_sdiff hSsub Finset.Subset.rfl
  have hSumS : ∑ γ ∈ S, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤
      4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) := by
    have hCov : S ⊆ Pset.biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ ∧ K + 1 ≤ γ.card) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγΛ, hKγ⟩
      rcases Finset.mem_filter.mp hγΛ with ⟨_, hNe, hV, _, _⟩
      rcases hNe with ⟨x, hx⟩
      exact Finset.mem_biUnion.mpr ⟨x.1, (hV.1 x hx).1,
        Finset.mem_filter.mpr ⟨hγΛ, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hKγ⟩⟩
    have hNonneg : ∀ γ : SurfPoly Plaq N, 0 ≤ ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
      fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    calc ∑ γ ∈ S, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2)
        ≤ ∑ γ ∈ S, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)
      _ ≤ ∑ γ ∈ Pset.biUnion (fun q => Λ.filter (fun γ => q ∈ surfSupp γ ∧ K + 1 ≤ γ.card)),
            ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hCov fun _ _ _ => hNonneg _
      _ ≤ ∑ q ∈ Pset, ∑ γ ∈ Λ.filter (fun γ => q ∈ surfSupp γ ∧ K + 1 ≤ γ.card),
            ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          sum_biUnion_le_nonneg hNonneg _ _
      _ ≤ ∑ _q ∈ Pset, 2 * (9 / 1024 : ℝ) ^ (K + 1) / (1 - 9 / 1024) :=
          Finset.sum_le_sum fun q _ =>
            sum_closedPolys_touching_plaq_card_ge_le hN hβ0 hβ1 nbrs hDeg Pset Lfree inc q (K + 1)
      _ = (Pset.card : ℝ) * (2 * (9 / 1024 : ℝ) ^ (K + 1) / (1 - 9 / 1024)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) := by
          have h1 : (2 : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) / (1 - 9 / 1024) ≤ 4 * (9 / 1024 : ℝ) ^ (K + 1) := by
            have hp : 0 ≤ (9 / 1024 : ℝ) ^ (K + 1) := by positivity
            linarith [show (2 : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) / (1 - 9 / 1024) =
              (2048 / 1015 : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) by ring]
          have hP : (0 : ℝ) ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
          nlinarith
  set u : ℂ := polymerZ (surfIncompat nbrs) (surfActivity N β) (ΛK \ TK) /
    polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ T)
  set v : ℂ := polymerZ (surfIncompat nbrs) (surfActivity N β) ΛK /
    polymerZ (surfIncompat nbrs) (surfActivity N β) Λ
  set r0 : ℂ := polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ T) /
    polymerZ (surfIncompat nbrs) (surfActivity N β) Λ
  have hu : ‖u - 1‖ ≤ Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1 := by
    have h1 := polymerZ_sdiff_ratio_sub_one_le (surfIncompat_refl nbrs) (surfIncompat_symm hSymm)
      (hKP.mono Finset.sdiff_subset) hSTsub
    rw [← hΛKTK_eq] at h1
    refine h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
      mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSumS
  have hv : ‖v - 1‖ ≤ Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1 := by
    have h1 := polymerZ_sdiff_ratio_sub_one_le (surfIncompat_refl nbrs) (surfIncompat_symm hSymm)
      hKP hSsub
    rw [← hΛK_eq] at h1
    exact h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr hSumS) 1)
  have hvNorm : (1 / 2 : ℝ) ≤ ‖v‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖v‖ ≤ ‖(1 : ℂ) - v‖ := norm_sub_norm_le 1 v
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hvNe : v ≠ 0 := by intro hv0; rw [hv0, norm_zero] at hvNorm; linarith
  have hZneΛ : polymerZ (surfIncompat nbrs) (surfActivity N β) Λ ≠ 0 :=
    polymerZ_ne_zero (surfIncompat_refl nbrs) (surfIncompat_symm hSymm) hKP
  have hZneΛT : polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ T) ≠ 0 :=
    polymerZ_ne_zero (surfIncompat_refl nbrs) (surfIncompat_symm hSymm) (hKP.mono Finset.sdiff_subset)
  have hZneΛK : polymerZ (surfIncompat nbrs) (surfActivity N β) ΛK ≠ 0 :=
    polymerZ_ne_zero (surfIncompat_refl nbrs) (surfIncompat_symm hSymm) (hKP.mono (Finset.filter_subset _ _))
  have hAlg : r0 - polymerZ (surfIncompat nbrs) (surfActivity N β) (ΛK \ TK) /
      polymerZ (surfIncompat nbrs) (surfActivity N β) ΛK = r0 * ((v - u) / v) := by
    simp only [r0, u, v]; field_simp [hZneΛ, hZneΛT, hZneΛK]
  rw [show polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ T) /
      polymerZ (surfIncompat nbrs) (surfActivity N β) Λ -
      polymerZ (surfIncompat nbrs) (surfActivity N β) (ΛK \ TK) /
      polymerZ (surfIncompat nbrs) (surfActivity N β) ΛK = r0 * ((v - u) / v) from hAlg,
    norm_mul, norm_div (v - u) v]
  have hvu : ‖v - u‖ ≤ 2 * (Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1) := by
    calc ‖v - u‖ = ‖(v - 1) - (u - 1)‖ := by ring_nf
      _ ≤ ‖v - 1‖ + ‖u - 1‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hDiv : ‖v - u‖ / ‖v‖ ≤ 4 * (Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖v‖)]
    have hE0 : 0 ≤ Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1 := by
      linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1))]
    nlinarith
  have hr0 := polymerZ_excl_ratio_le hN hβ0 hβ1 nbrs hSymm hDeg Pset Lfree inc P_J hV0
  calc ‖r0‖ * (‖v - u‖ / ‖v‖)
      ≤ ((2 : ℝ) ^ P_J.card * Real.exp (κ₀.card : ℝ)) *
          (4 * (Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1)) :=
        mul_le_mul hr0 hDiv (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = 4 * (2 : ℝ) ^ P_J.card * Real.exp (κ₀.card : ℝ) *
          (Real.exp (4 * (Pset.card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1) := by ring

/-- Boundary-sensitivity exponential decay for `≤ K`-truncated closed polymers comparing `ΛK`
against the inner ball `ΛmidK := ΛK.filter (fun γ => (surfSupp γ).sup distP ≤ radMid)`. -/
lemma polymerRatio_box_diff_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (distP : Plaq → ℕ) (hLip : ∀ p q, q ∈ nbrs p → distP q ≤ distP p + 1)
    (Pset : Finset Plaq) (Lfree : Finset Link) (inc : Plaq → Link → ℤ)
    (P_J : Finset Plaq) {κ₀ : SurfPoly Plaq N} (hV0 : IsValidSurf Pset κ₀)
    (radOpen radMid K k : ℕ) (hK : 1 ≤ K)
    (hPJrad : ∀ p ∈ P_J, distP p ≤ radOpen)
    (hK0rad : ∀ p ∈ surfSupp κ₀, distP p ≤ radOpen)
    (hMidGe : radOpen + K ≤ radMid)
    (hSepK : (radOpen + K) / K + k < radMid / K) :
    let Λ := closedPolys nbrs Pset Lfree inc N
    let ΛK := Λ.filter (fun γ => γ.card ≤ K)
    let ΛmidK := ΛK.filter (fun γ => (surfSupp γ).sup distP ≤ radMid)
    let TK := exclPolys nbrs ΛK P_J κ₀
    ‖polymerZ (surfIncompat nbrs) (surfActivity N β) (ΛK \ TK) /
        polymerZ (surfIncompat nbrs) (surfActivity N β) ΛK -
      polymerZ (surfIncompat nbrs) (surfActivity N β) (ΛmidK \ TK) /
        polymerZ (surfIncompat nbrs) (surfActivity N β) ΛmidK‖ ≤
    2 * Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) *
      ((P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ)) *
      Real.exp ((P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ)) := by
  classical
  intro Λ ΛK ΛmidK TK
  let incB : SurfPoly Plaq N → SurfPoly Plaq N → Prop :=
    fun γ₁ γ₂ => γ₁ = γ₂ ∨ (γ₁ ∈ ΛK ∧ γ₂ ∈ ΛK ∧ surfIncompat nbrs γ₁ γ₂)
  have hIncRefl : ∀ γ, incB γ γ := fun _ => Or.inl rfl
  have hIncSymm : ∀ γ₁ γ₂, incB γ₁ γ₂ → incB γ₂ γ₁ := fun γ₁ γ₂ h => by
    rcases h with rfl | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h2, h1, surfIncompat_symm hSymm _ _ h3⟩
  have hIncAgree : ∀ γ₁ ∈ ΛK, ∀ γ₂ ∈ ΛK, incB γ₁ γ₂ ↔ surfIncompat nbrs γ₁ γ₂ := fun γ₁ h1 γ₂ h2 =>
    ⟨fun h => by rcases h with rfl | ⟨_, _, h3⟩; exact surfIncompat_refl nbrs _; exact h3,
     fun h => Or.inr ⟨h1, h2, h⟩⟩
  have hZeq : ∀ S : Finset (SurfPoly Plaq N), S ⊆ ΛK →
      polymerZ incB (surfActivity N β) S = polymerZ (surfIncompat nbrs) (surfActivity N β) S := fun S hS => by
    unfold polymerZ
    refine Finset.sum_congr (by
      ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset, IsCompatible]
      refine and_congr_right fun hΓ => ?_
      refine forall₂_congr fun γ₁ h1 => forall₂_congr fun γ₂ h2 => forall_congr' fun _ => ?_
      exact not_congr (hIncAgree γ₁ (hS (hΓ h1)) γ₂ (hS (hΓ h2)))) fun _ _ => rfl
  have hAB : ΛmidK ⊆ ΛK := Finset.filter_subset _ ΛK
  have hDiam : ∀ γ ∈ ΛK, ∀ p ∈ surfSupp γ, ∀ q ∈ surfSupp γ, distP q ≤ distP p + (K - 1) := by
    intro γ hγ p hp q hq
    rcases Finset.mem_filter.mp hγ with ⟨hγΛ, hLeK⟩
    rcases Finset.mem_filter.mp hγΛ with ⟨_, _, hV, hConn, _⟩
    have hD := dist_le_of_reflTransGen_adj hLip hp (hConn p hp q hq)
    rw [card_surfSupp_eq hV] at hD; omega
  have hTK_rad : ∀ γ ∈ TK, (surfSupp γ).sup distP ≤ radOpen + K := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγK, hEx⟩
    refine Finset.sup_le fun q hq => ?_
    rcases hEx with ⟨p, hp, hpPJ⟩ | ⟨p₀, hp₀, p, hp, hEq | hAdj⟩
    · have h1 := hDiam γ hγK p hp q hq; have h2 := hPJrad p hpPJ; omega
    · subst hEq; have h1 := hDiam γ hγK p₀ hp q hq; have h2 := hK0rad p₀ hp₀; omega
    · have h1 := hDiam γ hγK p hp q hq; have h2 := hLip p₀ p hAdj; have h3 := hK0rad p₀ hp₀; omega
  have hTA : TK ⊆ ΛmidK := fun γ hγ =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, (hTK_rad γ hγ).trans hMidGe⟩
  have hDecay0 := (closedPolys_koteckyPreissDecay hN hβ0 hβ1 nbrs hDeg Pset Lfree inc).mono
    (Finset.filter_subset (fun γ : SurfPoly Plaq N => γ.card ≤ K) Λ)
  have hDecay : KoteckyPreissDecayCond incB (surfActivity N β)
      (fun γ => (γ.card : ℝ) / 2) (fun γ => (γ.card : ℝ)) ΛK := by
    refine ⟨hDecay0.1, hDecay0.2.1, fun γ hγ => ?_⟩
    have hNbEq : closedNbhd incB ΛK γ = closedNbhd (surfIncompat nbrs) ΛK γ := by
      ext γ'; simp only [closedNbhd, Finset.mem_filter]
      exact and_congr_right fun hγ' => hIncAgree γ hγ γ' hγ'
    rw [hNbEq]; exact hDecay0.2.2 γ hγ
  have hMargin : ∀ γ ∈ ΛK, (γ.card : ℝ) / 2 + (1 / 2 : ℝ) ≤ (γ.card : ℝ) := fun γ hγ => by
    have hPos : 1 ≤ γ.card := Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2.1
    have hR : (1 : ℝ) ≤ (γ.card : ℝ) := by exact_mod_cast hPos
    linarith
  let d : SurfPoly Plaq N → ℕ := fun γ => (surfSupp γ).sup distP / K
  have hDLip : ∀ γ₁ γ₂, incB γ₁ γ₂ → d γ₂ ≤ d γ₁ + 1 := by
    intro γ₁ γ₂ hInc
    rcases hInc with rfl | ⟨h1, h2, hSI⟩
    · omega
    · rcases hSI with rfl | ⟨p₁, hp₁, p₂, hp₂, hEq | hAdj⟩
      · omega
      · subst hEq
        have hSup : (surfSupp γ₂).sup distP ≤ (surfSupp γ₁).sup distP + K := by
          refine Finset.sup_le fun q hq => ?_
          have hA := hDiam γ₂ h2 p₁ hp₂ q hq
          have hB : distP p₁ ≤ (surfSupp γ₁).sup distP := Finset.le_sup (f := distP) hp₁
          omega
        change (surfSupp γ₂).sup distP / K ≤ (surfSupp γ₁).sup distP / K + 1
        have hDiv : ((surfSupp γ₁).sup distP + K) / K = (surfSupp γ₁).sup distP / K + 1 :=
          Nat.add_div_right _ (by omega)
        exact (Nat.div_le_div_right hSup).trans_eq hDiv
      · have hSup : (surfSupp γ₂).sup distP ≤ (surfSupp γ₁).sup distP + K := by
          refine Finset.sup_le fun q hq => ?_
          have hA := hDiam γ₂ h2 p₂ hp₂ q hq
          have hB := hLip p₁ p₂ hAdj
          have hC : distP p₁ ≤ (surfSupp γ₁).sup distP := Finset.le_sup (f := distP) hp₁
          omega
        change (surfSupp γ₂).sup distP / K ≤ (surfSupp γ₁).sup distP / K + 1
        have hDiv : ((surfSupp γ₁).sup distP + K) / K = (surfSupp γ₁).sup distP / K + 1 :=
          Nat.add_div_right _ (by omega)
        exact (Nat.div_le_div_right hSup).trans_eq hDiv
  have hSep : ∀ γ ∈ TK, IncompatDistGe incB k γ (ΛK \ ΛmidK) := fun γ hγ =>
    incompatDistGe_of_lipschitz_dist d hDLip fun e he => by
      have heK : e ∈ ΛK := (Finset.mem_sdiff.mp he).1
      have heNot : e ∉ ΛmidK := (Finset.mem_sdiff.mp he).2
      have hGt : radMid < (surfSupp e).sup distP := by
        by_contra hLe; exact heNot (Finset.mem_filter.mpr ⟨heK, by omega⟩)
      have hDγ : d γ ≤ (radOpen + K) / K := Nat.div_le_div_right (hTK_rad γ hγ)
      have hDe : radMid / K ≤ d e := Nat.div_le_div_right (by omega)
      omega
  have hDiff := polymerRatio_diff_le_of_decay hIncRefl hIncSymm hAB hTA hDecay hMargin hSep
  rw [hZeq (ΛK \ TK) Finset.sdiff_subset, hZeq ΛK Finset.Subset.rfl,
      hZeq (ΛmidK \ TK) (Finset.sdiff_subset.trans hAB), hZeq ΛmidK hAB] at hDiff
  -- Bound the `TK` sums by `|P_J| / 2 + |κ₀|` using `sum_closedPolys_touching_plaq_le`
  have hTKsubExcl : TK ⊆ exclPolys nbrs Λ P_J κ₀ := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hγK, hEx⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγK).1, hEx⟩
  have hNonneg2 : ∀ γ : SurfPoly Plaq N, 0 ≤ ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
    fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hSum2 : ∑ γ ∈ TK, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) ≤
      (P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ) := by
    have hSub : exclPolys nbrs Λ P_J κ₀ ⊆
        (P_J.biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)) ∪
        ((surfSupp κ₀).biUnion fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγΛ, ⟨q, hq, hqPJ⟩ | ⟨p, hp, q, hq, hEq | hAdj⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hqPJ, Finset.mem_filter.mpr ⟨hγΛ, hq⟩⟩)
      · subst hEq
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
          Finset.mem_biUnion.mpr ⟨p, Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨hγΛ, hq⟩⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
          Finset.mem_biUnion.mpr ⟨q, Finset.mem_insert_of_mem hAdj, Finset.mem_filter.mpr ⟨hγΛ, hq⟩⟩⟩)
    calc ∑ γ ∈ TK, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ))
        ≤ ∑ γ ∈ exclPolys nbrs Λ P_J κ₀, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hTKsubExcl fun _ _ _ => hNonneg2 _
      _ ≤ ∑ γ ∈ (P_J.biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)) ∪
            ((surfSupp κ₀).biUnion fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)),
            ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => hNonneg2 _
      _ ≤ (∑ q ∈ P_J, ∑ γ ∈ Λ.filter (fun γ => q ∈ surfSupp γ), ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ))) +
          (∑ p ∈ surfSupp κ₀, ∑ q ∈ insert p (nbrs p),
            ∑ γ ∈ Λ.filter (fun γ => q ∈ surfSupp γ), ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ))) := by
          set U1 := P_J.biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)
          set U2 := (surfSupp κ₀).biUnion fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)
          have hU := Finset.sum_union_inter (s₁ := U1) (s₂ := U2)
            (f := fun γ => ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)))
          have hInt : 0 ≤ ∑ γ ∈ U1 ∩ U2, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
            Finset.sum_nonneg fun _ _ => hNonneg2 _
          have h1 := sum_biUnion_le_nonneg hNonneg2 P_J (fun q => Λ.filter (fun γ => q ∈ surfSupp γ))
          have h2 := (sum_biUnion_le_nonneg hNonneg2 (surfSupp κ₀)
            (fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ))).trans
            (Finset.sum_le_sum fun p _ => sum_biUnion_le_nonneg hNonneg2 (insert p (nbrs p))
              (fun q => Λ.filter (fun γ => q ∈ surfSupp γ)))
          linarith
      _ ≤ (∑ _q ∈ P_J, (1 / 50 : ℝ)) + (∑ p ∈ surfSupp κ₀, ∑ _q ∈ insert p (nbrs p), (1 / 50 : ℝ)) :=
          add_le_add
            (Finset.sum_le_sum fun q _ => sum_closedPolys_touching_plaq_le hN hβ0 hβ1 nbrs hDeg Pset Lfree inc q)
            (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
              sum_closedPolys_touching_plaq_le hN hβ0 hβ1 nbrs hDeg Pset Lfree inc q)
      _ ≤ (P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ) := by
          have h1 : (∑ _q ∈ P_J, (1 / 50 : ℝ)) ≤ (P_J.card : ℝ) * (1 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; linarith [Nat.cast_nonneg (α := ℝ) P_J.card]
          have h2 : (∑ p ∈ surfSupp κ₀, ∑ _q ∈ insert p (nbrs p), (1 / 50 : ℝ)) ≤ (κ₀.card : ℝ) := by
            calc _ ≤ ∑ _p ∈ surfSupp κ₀, (25 : ℝ) * (1 / 50) := Finset.sum_le_sum fun p _ => by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                    have : (insert p (nbrs p)).card ≤ 25 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hDeg p))
                    exact_mod_cast this
              _ = ((surfSupp κ₀).card : ℝ) * (25 * (1 / 50)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (κ₀.card : ℝ) := by rw [card_surfSupp_eq hV0]; linarith [Nat.cast_nonneg (α := ℝ) κ₀.card]
          linarith
  have hS1 : ∑ γ ∈ TK, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤
      (P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ) :=
    (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans hSum2
  have hS2 : ∑ γ ∈ TK, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2) ≤
      (P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ) := by
    refine (Finset.sum_le_sum fun γ _ => ?_).trans hSum2
    have h1a : 1 + (γ.card : ℝ) / 2 ≤ Real.exp ((γ.card : ℝ) / 2) := by
      linarith [Real.add_one_le_exp ((γ.card : ℝ) / 2)]
    calc ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2)
        ≤ ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) * Real.exp ((γ.card : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h1a (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      _ = ‖surfActivity N β γ‖ * Real.exp (γ.card : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)
  refine hDiff.trans ?_
  have hNon1 : 0 ≤ ∑ γ ∈ TK, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2) :=
    Finset.sum_nonneg fun γ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (by positivity)
  have hA : 2 * Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) *
      (∑ γ ∈ TK, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2)) ≤
      2 * Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) * ((P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  exact mul_le_mul hA (Real.exp_le_exp.mpr hS1) (Real.exp_nonneg _) (by positivity)

/-- Functoriality of `polymerZ` under an injective map `F` preserving incompatibility and activity. -/
lemma polymerZ_image_eq {P₁ P₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {inc₁ : P₁ → P₁ → Prop} [DecidableRel inc₁] {inc₂ : P₂ → P₂ → Prop} [DecidableRel inc₂]
    {z₁ : P₁ → ℂ} {z₂ : P₂ → ℂ} {Λ : Finset P₁} (F : P₁ → P₂)
    (hInj : Set.InjOn F (Λ : Set P₁))
    (hInc : ∀ γ₁ ∈ Λ, ∀ γ₂ ∈ Λ, inc₂ (F γ₁) (F γ₂) ↔ inc₁ γ₁ γ₂)
    (hZ : ∀ γ ∈ Λ, z₂ (F γ) = z₁ γ) :
    polymerZ inc₂ z₂ (Λ.image F) = polymerZ inc₁ z₁ Λ := by
  classical
  unfold polymerZ
  symm
  refine Finset.sum_bij (fun Γ _ => Γ.image F) ?_ ?_ ?_ ?_
  · intro Γ hΓ
    rcases Finset.mem_filter.mp hΓ with ⟨hΓsub, hComp⟩
    have hΓΛ : Γ ⊆ Λ := Finset.mem_powerset.mp hΓsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hΓΛ), ?_⟩
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hne (by rw [h])
    rw [hInc a (hΓΛ ha) b (hΓΛ hb)]
    exact hComp a ha b hb hab
  · intro Γ₁ hΓ₁ Γ₂ hΓ₂ hEq
    have h1 : Γ₁ ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ₁).1
    have h2 : Γ₂ ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ₂).1
    ext a; constructor <;> intro ha
    · have hFa : F a ∈ Γ₂.image F := hEq ▸ Finset.mem_image_of_mem F ha
      rcases Finset.mem_image.mp hFa with ⟨b, hb, hFab⟩
      exact (hInj (h2 hb) (h1 ha) hFab) ▸ hb
    · have hFa : F a ∈ Γ₁.image F := hEq.symm ▸ Finset.mem_image_of_mem F ha
      rcases Finset.mem_image.mp hFa with ⟨b, hb, hFab⟩
      exact (hInj (h1 hb) (h2 ha) hFab) ▸ hb
  · intro Δ hΔ
    rcases Finset.mem_filter.mp hΔ with ⟨hΔsub, hComp⟩
    have hΔim : Δ ⊆ Λ.image F := Finset.mem_powerset.mp hΔsub
    let Γ := Λ.filter fun a => F a ∈ Δ
    have hΓim : Γ.image F = Δ := by
      ext y; simp only [Γ, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, hFa⟩, rfl⟩; exact hFa
      · intro hy
        rcases Finset.mem_image.mp (hΔim hy) with ⟨a, haΛ, rfl⟩
        exact ⟨a, ⟨haΛ, hy⟩, rfl⟩
    refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, hΓim⟩
    intro a ha b hb hab
    have haΛ := (Finset.mem_filter.mp ha).1; have haΔ := (Finset.mem_filter.mp ha).2
    have hbΛ := (Finset.mem_filter.mp hb).1; have hbΔ := (Finset.mem_filter.mp hb).2
    have hFne : F a ≠ F b := fun h => hab (hInj haΛ hbΛ h)
    exact (hInc a haΛ b hbΛ).not.mp (hComp (F a) haΔ (F b) hbΔ hFne)
  · intro Γ hΓ
    have hΓΛ : Γ ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    rw [Finset.prod_image fun a ha b hb h => hInj (hΓΛ ha) (hΓΛ hb) h]
    exact Finset.prod_congr rfl fun a ha => (hZ a (hΓΛ ha)).symm

end AbstractTrunc

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
