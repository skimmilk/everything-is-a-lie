/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNBounds

/-!
# Metric Boundary-Sensitivity and Local-Isomorphism Engine for Small-`β` `SU(N)`

Polymorphic polymer-ratio boundary sensitivity (`sunPolymerRatio_inner_diff_le`) and local-embedding
invariance (`sunPolymers_ratio_map_eq`, `sunActiveLinks_integral_eq_of_inj`) for `SmallBetaSUNLimit`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (polymerRatio_diff_le_metric)
open MeasureTheory
open scoped BigOperators Real Classical

noncomputable section

/-! ### 1. Polymer-Ratio Perturbation & Connected Diameter Bounds -/

/-- Removing any subset `Y ⊆ Λ` shifts `Z(Λ \ Y) / Z(Λ)` from `1` by at most
`exp(∑_{γ ∈ Y} ‖z γ‖ exp(a γ)) - 1` under `KoteckyPreissCond`. -/
lemma polymerZ_sdiff_ratio_sub_one_le {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {z : P → ℂ} {a : P → ℝ} {Λ Y : Finset P}
    (hKP : KoteckyPreissCond incompat z a Λ) (hY : Y ⊆ Λ) :
    ‖polymerZ incompat z (Λ \ Y) / polymerZ incompat z Λ - 1‖ ≤
      Real.exp (∑ γ ∈ Y, ‖z γ‖ * Real.exp (a γ)) - 1 := by
  induction Y using Finset.induction_on with
  | empty =>
    have hne := (polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKP Λ Finset.Subset.rfl).1
    simp [div_self hne]
  | @insert γ₀ T hγ₀T ih =>
    have hTsub : T ⊆ Λ := Finset.Subset.trans (Finset.subset_insert γ₀ T) hY
    have hγ₀Λ : γ₀ ∈ Λ := hY (Finset.mem_insert_self γ₀ T)
    have hγ₀LT : γ₀ ∈ Λ \ T := Finset.mem_sdiff.mpr ⟨hγ₀Λ, hγ₀T⟩
    have hKPT : KoteckyPreissCond incompat z a (Λ \ T) := hKP.mono Finset.sdiff_subset
    have hneT := (polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKPT (Λ \ T) Finset.Subset.rfl).1
    have hneΛ := (polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKP Λ Finset.Subset.rfl).1
    have hEraseEq : Λ \ insert γ₀ T = (Λ \ T).erase γ₀ := by
      ext γ; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    have hStep : ‖polymerZ incompat z ((Λ \ T).erase γ₀) / polymerZ incompat z (Λ \ T) - 1‖ ≤
        ‖z γ₀‖ * Real.exp (a γ₀) := by
      rw [polymerZ_erase_ratio_eq_one_sub_pinnedCorr hRefl hSymm hKPT hγ₀LT]
      have h1 : 1 - pinnedCorr incompat z (Λ \ T) γ₀ - 1 = -pinnedCorr incompat z (Λ \ T) γ₀ := by ring
      rw [h1, norm_neg]
      have hpin := (polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKPT (Λ \ T) Finset.Subset.rfl).2.2 γ₀ hγ₀LT
      unfold pinnedCorr
      rw [mul_div_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left hpin (norm_nonneg _)
    have hSplit : polymerZ incompat z (Λ \ insert γ₀ T) / polymerZ incompat z Λ - 1 =
        (polymerZ incompat z (Λ \ T) / polymerZ incompat z Λ) *
          (polymerZ incompat z ((Λ \ T).erase γ₀) / polymerZ incompat z (Λ \ T) - 1) +
        (polymerZ incompat z (Λ \ T) / polymerZ incompat z Λ - 1) := by
      rw [hEraseEq]; field_simp [hneT, hneΛ]; ring
    rw [hSplit, Finset.sum_insert hγ₀T]
    set S : ℝ := ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)
    set x₀ : ℝ := ‖z γ₀‖ * Real.exp (a γ₀)
    have hRatT : ‖polymerZ incompat z (Λ \ T) / polymerZ incompat z Λ‖ ≤ Real.exp S :=
      polymerZ_sdiff_ratio_le hRefl hSymm hKP hTsub
    have hAdd1 : x₀ ≤ Real.exp x₀ - 1 := by linarith [Real.add_one_le_exp x₀]
    calc ‖(polymerZ incompat z (Λ \ T) / polymerZ incompat z Λ) *
            (polymerZ incompat z ((Λ \ T).erase γ₀) / polymerZ incompat z (Λ \ T) - 1) +
          (polymerZ incompat z (Λ \ T) / polymerZ incompat z Λ - 1)‖
        ≤ ‖polymerZ incompat z (Λ \ T) / polymerZ incompat z Λ‖ *
            ‖polymerZ incompat z ((Λ \ T).erase γ₀) / polymerZ incompat z (Λ \ T) - 1‖ +
          ‖polymerZ incompat z (Λ \ T) / polymerZ incompat z Λ - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ Real.exp S * x₀ + (Real.exp S - 1) :=
          add_le_add (mul_le_mul hRatT hStep (norm_nonneg _) (Real.exp_pos S).le) (ih hTsub)
      _ ≤ Real.exp S * (Real.exp x₀ - 1) + (Real.exp S - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hAdd1 (Real.exp_pos S).le) le_rfl
      _ = Real.exp (x₀ + S) - 1 := by rw [Real.exp_add]; ring

section DiameterAndMetric
variable {Plaq : Type*} [DecidableEq Plaq]

/-- Connected diameter bound under 1-Lipschitz adjacency. -/
lemma plaqDist_le_of_reach {nbrs : Plaq → Finset Plaq} {baseDist : Plaq → ℕ}
    (hAdj : ∀ p q, q ∈ nbrs p → baseDist q ≤ baseDist p + 1) :
    ∀ (n : ℕ) (S : Finset Plaq) {p q : Plaq},
      S.card = n → p ∈ S → Relation.ReflTransGen (adjIn nbrs S) p q →
      baseDist q ≤ baseDist p + (n - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath
    by_cases hqp : q = p
    · subst hqp; omega
    have hLift : ∀ {b}, Relation.ReflTransGen (adjIn nbrs S) p b → b ≠ p →
        ∃ r ∈ S.erase p, r ∈ nbrs p ∧ Relation.ReflTransGen (adjIn nbrs (S.erase p)) r b := by
      intro b hP
      induction hP with
      | refl => intro hne; exact (hne rfl).elim
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩
          exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hErCard : (S.erase p).card = n - 1 := by rw [Finset.card_erase_of_mem hp, hCard]
    have hn2 : 2 ≤ n := by
      have : 1 ≤ (S.erase p).card := Finset.card_pos.mpr ⟨r, hr⟩
      have := Finset.card_erase_lt_of_mem hp; omega
    have h1 := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq
    have h2 := hAdj p r hpr; omega

/-- Every plaquette of a boundary cluster `C₀ ∈ sunBdryClusters nbrs P PF` lies within distance
`R₀ + C₀.card` whenever `PF` lies within distance `R₀`. -/
lemma sunBdryCluster_dist_le {nbrs : Plaq → Finset Plaq} {baseDist : Plaq → ℕ}
    (hAdj : ∀ p q, q ∈ nbrs p → baseDist q ≤ baseDist p + 1)
    {P PF C₀ : Finset Plaq} (hC₀ : C₀ ∈ sunBdryClusters nbrs P PF)
    {R₀ : ℕ} (hPF : ∀ p ∈ PF, baseDist p ≤ R₀) :
    ∀ p ∈ C₀, baseDist p ≤ R₀ + C₀.card := fun p hp => by
  rcases (Finset.mem_filter.mp hC₀).2 p hp with ⟨q, hqC₀, hqPF, hReach⟩
  have h1 := plaqDist_le_of_reach hAdj C₀.card C₀ rfl hqC₀ hReach
  have h2 := hPF q hqPF
  have hpos : 1 ≤ C₀.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

/-- Every plaquette of an excluded polymer `γ ∈ sunExclPolys nbrs P PF C₀` lies within distance
`R₁ + γ.card` whenever `PF ∪ C₀` lies within distance `R₁`. -/
lemma sunExclPoly_dist_le {nbrs : Plaq → Finset Plaq} {baseDist : Plaq → ℕ}
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (hAdj : ∀ p q, q ∈ nbrs p → baseDist q ≤ baseDist p + 1)
    {P PF C₀ γ : Finset Plaq} (hγ : γ ∈ sunExclPolys nbrs P PF C₀)
    {R₁ : ℕ} (hPF : ∀ p ∈ PF, baseDist p ≤ R₁) (hC₀ : ∀ p ∈ C₀, baseDist p ≤ R₁) :
    ∀ q ∈ γ, baseDist q ≤ R₁ + γ.card := fun q hq => by
  rcases Finset.mem_filter.mp hγ with ⟨hγP, hTouch⟩
  have hConn := (Finset.mem_filter.mp hγP).2.2
  have hpos : 1 ≤ γ.card := Finset.card_pos.mpr ⟨q, hq⟩
  rcases hTouch with ⟨p, hpγ, hpPF⟩ | ⟨p, hpγ, r, hrC₀, hpr⟩
  · have h1 := plaqDist_le_of_reach hAdj γ.card γ rfl hpγ (hConn p hpγ q hq)
    have h2 := hPF p hpPF; omega
  · have h1 := plaqDist_le_of_reach hAdj γ.card γ rfl hpγ (hConn p hpγ q hq)
    have h2 := hC₀ r hrC₀
    rcases hpr with rfl | hadj
    · omega
    · have h3 := hAdj r p ((hSymm p r).mp hadj); omega

/-- **Inner-Ball Polymer-Ratio Sensitivity Bound:**
for any plaquette set `P` and inner ball `P_in = { p ∈ P | baseDist p ≤ R_mid }` with `R₁ + 1 ≤ R_mid`,
the excluded-polymer ratio on `P` differs from that on `P_in` by an exponentially small error in
`R_mid - R₁`. -/
theorem sunPolymerRatio_inner_diff_le {nbrs : Plaq → Finset Plaq} {baseDist : Plaq → ℕ}
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (hAdj : ∀ p q, q ∈ nbrs p → baseDist q ≤ baseDist p + 1)
    (P PF C₀ : Finset Plaq) (z : Finset Plaq → ℂ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hz : ∀ γ ∈ sunPolymers nbrs P, ‖z γ‖ ≤ (Real.exp (2 * β) - 1) ^ γ.card)
    {R₁ R_mid : ℕ} (hPF : ∀ p ∈ PF, baseDist p ≤ R₁) (hC₀ : ∀ p ∈ C₀, baseDist p ≤ R₁)
    (hRad : R₁ + 1 ≤ R_mid) :
    let P_in := P.filter fun p => baseDist p ≤ R_mid
    let Λ := sunPolymers nbrs P
    let Λ_in := sunPolymers nbrs P_in
    let T := sunExclPolys nbrs P PF C₀
    let T_in := sunExclPolys nbrs P_in PF C₀
    ‖polymerZ (sunIncompat nbrs) z (Λ \ T) / polymerZ (sunIncompat nbrs) z Λ -
      polymerZ (sunIncompat nbrs) z (Λ_in \ T_in) / polymerZ (sunIncompat nbrs) z Λ_in‖ ≤
      (2 : ℝ) ^ (PF.card + C₀.card) *
        (Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2 * Real.exp (-((R_mid - R₁ : ℕ) : ℝ))) - 1) +
      ((PF.card : ℝ) + (C₀.card : ℝ)) * Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) := by
  intro P_in Λ Λ_in T T_in
  have hSubP : P_in ⊆ P := Finset.filter_subset _ _
  have hSubΛ : Λ_in ⊆ Λ := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hS, hNe, hConn⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS).trans hSubP), hNe, hConn⟩
  have hT_in_sub_T : T_in ⊆ T := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hγIn, hTouch⟩
    exact Finset.mem_filter.mpr ⟨hSubΛ hγIn, hTouch⟩
  have hT_in_sub_Λin : T_in ⊆ Λ_in := Finset.filter_subset _ _
  let T_far : Finset (Finset Plaq) := T \ T_in
  have hT_eq : T = T_in ∪ T_far := (Finset.union_sdiff_of_subset hT_in_sub_T).symm
  have hDisjT : Disjoint T_in T_far := Finset.disjoint_sdiff
  have hT_far_sub : T_far ⊆ Λ \ T_in := fun γ hγ => by
    rcases Finset.mem_sdiff.mp hγ with ⟨hγT, hNotIn⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hγT).1, hNotIn⟩
  have hSdiffEq : Λ \ T = (Λ \ T_in) \ T_far := by
    ext γ; simp only [T_far, Finset.mem_sdiff]; tauto
  have hDec := sunKoteckyPreissDecay hDeg P z hβ0 hβ1 hz
  have hKP := hDec.toKoteckyPreissCond
  have hKP_Tin := hKP.mono (Finset.sdiff_subset : Λ \ T_in ⊆ Λ)
  have hneΛ := (polymerZ_ne_zero_and_ratio_bound (sunIncompat_refl nbrs)
    (fun _ _ => sunIncompat_symm hSymm) hKP Λ Finset.Subset.rfl).1
  have hneTin := (polymerZ_ne_zero_and_ratio_bound (sunIncompat_refl nbrs)
    (fun _ _ => sunIncompat_symm hSymm) hKP_Tin (Λ \ T_in) Finset.Subset.rfl).1
  -- Piece 1: removing `T_far` from `Λ \ T_in`
  have hFarCard : ∀ γ ∈ T_far, R_mid - R₁ ≤ γ.card := fun γ hγ => by
    rcases Finset.mem_sdiff.mp hγ with ⟨hγT, hNotIn⟩
    rcases Finset.mem_filter.mp hγT with ⟨hγΛ, hTouch⟩
    have hNotSub : ¬ (γ ⊆ P_in) := fun hSub => hNotIn <| Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, (Finset.mem_filter.mp hγΛ).2⟩, hTouch⟩
    rcases Finset.not_subset.mp hNotSub with ⟨q, hqγ, hqNotIn⟩
    have hqP : q ∈ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hγΛ).1 hqγ
    have hqGt : R_mid < baseDist q := by
      by_contra hle; push Not at hle
      exact hqNotIn (Finset.mem_filter.mpr ⟨hqP, hle⟩)
    have hqLe := sunExclPoly_dist_le hSymm hAdj hγT hPF hC₀ q hqγ
    omega
  have hSumFar : ∑ γ ∈ T_far, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤
      ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 * Real.exp (-((R_mid - R₁ : ℕ) : ℝ)) := by
    have hTerm : ∀ γ ∈ T_far, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤
        (‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) * Real.exp (-((R_mid - R₁ : ℕ) : ℝ)) := fun γ hγ => by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hge : ((R_mid - R₁ : ℕ) : ℝ) ≤ (γ.card : ℝ) := by exact_mod_cast hFarCard γ hγ
      linarith
    calc ∑ γ ∈ T_far, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2)
        ≤ ∑ γ ∈ T_far, (‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
            Real.exp (-((R_mid - R₁ : ℕ) : ℝ)) := Finset.sum_le_sum hTerm
      _ = (∑ γ ∈ T_far, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
            Real.exp (-((R_mid - R₁ : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ γ ∈ T, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
            Real.exp (-((R_mid - R₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_pos _).le
      _ ≤ ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 * Real.exp (-((R_mid - R₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_sunExclPolys_le hSymm hDeg P PF C₀ z hβ0 hβ1 hz) (Real.exp_pos _).le
  have hRatTin : ‖polymerZ (sunIncompat nbrs) z (Λ \ T_in) / polymerZ (sunIncompat nbrs) z Λ‖ ≤
      (2 : ℝ) ^ (PF.card + C₀.card) := by
    have h1 := polymerZ_sdiff_ratio_le (sunIncompat_refl nbrs) (fun _ _ => sunIncompat_symm hSymm)
      hKP (hT_in_sub_Λin.trans hSubΛ)
    have hSumIn : ∑ γ ∈ T_in, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤ ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hT_in_sub_T fun _ _ _ =>
        mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans <|
      (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans
        (sum_sunExclPolys_le hSymm hDeg P PF C₀ z hβ0 hβ1 hz)
    have heHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [Real.exp_neg] at this
        have hpos : (0 : ℝ) < 1 - 1 / 2 := by norm_num
        rw [le_inv_comm₀ (Real.exp_pos _) hpos]; linarith
      norm_num at h1; exact h1
    refine h1.trans ((Real.exp_le_exp.mpr hSumIn).trans ?_)
    have hEq : Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) =
        Real.exp (1 / 2 : ℝ) ^ (PF.card + C₀.card) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hEq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le heHalf _
  have hPiece1 : ‖polymerZ (sunIncompat nbrs) z (Λ \ T) / polymerZ (sunIncompat nbrs) z Λ -
      polymerZ (sunIncompat nbrs) z (Λ \ T_in) / polymerZ (sunIncompat nbrs) z Λ‖ ≤
      (2 : ℝ) ^ (PF.card + C₀.card) *
        (Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2 * Real.exp (-((R_mid - R₁ : ℕ) : ℝ))) - 1) := by
    have hId : polymerZ (sunIncompat nbrs) z (Λ \ T) / polymerZ (sunIncompat nbrs) z Λ -
        polymerZ (sunIncompat nbrs) z (Λ \ T_in) / polymerZ (sunIncompat nbrs) z Λ =
        (polymerZ (sunIncompat nbrs) z (Λ \ T_in) / polymerZ (sunIncompat nbrs) z Λ) *
          (polymerZ (sunIncompat nbrs) z ((Λ \ T_in) \ T_far) /
            polymerZ (sunIncompat nbrs) z (Λ \ T_in) - 1) := by
      rw [hSdiffEq]; field_simp [hneΛ, hneTin]
    rw [hId, norm_mul]
    have hSub1 := (polymerZ_sdiff_ratio_sub_one_le (sunIncompat_refl nbrs)
      (fun _ _ => sunIncompat_symm hSymm) hKP_Tin hT_far_sub).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr hSumFar) 1)
    exact mul_le_mul hRatTin hSub1 (norm_nonneg _) (by positivity)
  -- Piece 2: metric sensitivity from `Λ_in` to `Λ` for fixed `T_in`
  let dist : Finset Plaq → ℕ := fun γ => (R_mid + 1) - γ.sup baseDist
  have hZero : ∀ γ ∈ Λ \ Λ_in, dist γ = 0 := fun γ hγ => by
    rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotIn⟩
    have hNotSub : ¬ (γ ⊆ P_in) := fun hSub => hNotIn <|
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, (Finset.mem_filter.mp hγΛ).2⟩
    rcases Finset.not_subset.mp hNotSub with ⟨q, hqγ, hqNotIn⟩
    have hqP : q ∈ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hγΛ).1 hqγ
    have hqGt : R_mid < baseDist q := by
      by_contra hle; push Not at hle; exact hqNotIn (Finset.mem_filter.mpr ⟨hqP, hle⟩)
    have hsup : baseDist q ≤ γ.sup baseDist := Finset.le_sup hqγ
    dsimp only [dist]; omega
  have hTri : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, sunIncompat nbrs γ γ' → dist γ ≤ dist γ' + γ'.card := fun γ hγ γ' hγ' hInc => by
    have hsupLe : γ'.sup baseDist ≤ γ.sup baseDist + γ'.card := by
      refine Finset.sup_le fun q' hq' => ?_
      have hConn' := (Finset.mem_filter.mp hγ').2.2
      have hpos' : 1 ≤ γ'.card := Finset.card_pos.mpr ⟨q', hq'⟩
      rcases hInc with rfl | ⟨p, hpγ, p', hp'γ', hpp'⟩
      · have := Finset.le_sup (f := baseDist) hq'; omega
      · have h1 := plaqDist_le_of_reach hAdj γ'.card γ' rfl hp'γ' (hConn' p' hp'γ' q' hq')
        have h2 : baseDist p ≤ γ.sup baseDist := Finset.le_sup hpγ
        rcases hpp' with rfl | hadj
        · omega
        · have h3 := hAdj p p' hadj; omega
    dsimp only [dist]; omega
  have hMetric := polymerRatio_diff_le_metric (sunIncompat_refl nbrs) (fun _ _ => sunIncompat_symm hSymm)
    (δ := 1 / 2) (by norm_num) hSubΛ hT_in_sub_Λin hDec
    (fun γ hγ => Finset.card_pos.mpr (Finset.mem_filter.mp hγ).2.1)
    (fun γ _ => by linarith) hZero hTri
  have hSumTin1 : ∑ γ ∈ T_in, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤ ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hT_in_sub_T fun _ _ _ =>
      mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans <|
    (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans
      (sum_sunExclPolys_le hSymm hDeg P PF C₀ z hβ0 hβ1 hz)
  have hSumTin2 : ∑ γ ∈ T_in, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * (dist γ : ℝ)) ≤
      (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) * Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) := by
    have hTerm : ∀ γ ∈ T_in,
        ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * (dist γ : ℝ)) ≤
        (‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
          Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) := fun γ hγ => by
      have hsupLe : γ.sup baseDist ≤ R₁ + γ.card :=
        Finset.sup_le fun q hq => sunExclPoly_dist_le hSymm hAdj (hT_in_sub_T hγ) hPF hC₀ q hq
      have hDistSum : R_mid - R₁ ≤ dist γ + γ.card := by dsimp only [dist]; omega
      have hDistSumR : ((R_mid - R₁ : ℕ) : ℝ) ≤ (dist γ : ℝ) + (γ.card : ℝ) := by exact_mod_cast hDistSum
      have h1a : 1 + (γ.card : ℝ) / 2 ≤ Real.exp ((γ.card : ℝ) / 2) := by
        linarith [Real.add_one_le_exp ((γ.card : ℝ) / 2)]
      calc ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2) *
              Real.exp (-(1 / 2 : ℝ) * (dist γ : ℝ))
          ≤ ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) * Real.exp ((γ.card : ℝ) / 2) *
              Real.exp (-(1 / 2 : ℝ) * (dist γ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a
              (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) (Real.exp_pos _).le
        _ = ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ) / 2 + (-(1 / 2 : ℝ) * (dist γ : ℝ))) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ ‖z γ‖ * Real.exp (((γ.card : ℝ) / 2 + (γ.card : ℝ)) + (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _); linarith
        _ = (‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
              Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) := by
            rw [Real.exp_add, mul_assoc]
    calc ∑ γ ∈ T_in, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2) * (1 + (γ.card : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) * (dist γ : ℝ))
        ≤ ∑ γ ∈ T_in, (‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
            Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) := Finset.sum_le_sum hTerm
      _ = (∑ γ ∈ T_in, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
            Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ γ ∈ T, ‖z γ‖ * Real.exp ((γ.card : ℝ) / 2 + (γ.card : ℝ))) *
            Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hT_in_sub_T
            fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_pos _).le
      _ ≤ (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) * Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_sunExclPolys_le hSymm hDeg P PF C₀ z hβ0 hβ1 hz) (Real.exp_pos _).le
  have hPiece2 : ‖polymerZ (sunIncompat nbrs) z (Λ \ T_in) / polymerZ (sunIncompat nbrs) z Λ -
      polymerZ (sunIncompat nbrs) z (Λ_in \ T_in) / polymerZ (sunIncompat nbrs) z Λ_in‖ ≤
      ((PF.card : ℝ) + (C₀.card : ℝ)) * Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) := by
    refine hMetric.trans ?_
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hSumTin2 (by norm_num : (0 : ℝ) ≤ 2))
      (Real.exp_le_exp.mpr hSumTin1) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)) (Real.exp_pos _).le))
    linarith [show 2 * ((((PF.card : ℝ) + (C₀.card : ℝ)) / 2) * Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ))) *
      Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) =
      ((PF.card : ℝ) + (C₀.card : ℝ)) * Real.exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((R_mid - R₁ : ℕ) : ℝ)) by ring]
  have hTri2 := norm_sub_le_norm_sub_add_norm_sub
    (polymerZ (sunIncompat nbrs) z (Λ \ T) / polymerZ (sunIncompat nbrs) z Λ)
    (polymerZ (sunIncompat nbrs) z (Λ \ T_in) / polymerZ (sunIncompat nbrs) z Λ)
    (polymerZ (sunIncompat nbrs) z (Λ_in \ T_in) / polymerZ (sunIncompat nbrs) z Λ_in)
  linarith

end DiameterAndMetric

/-! ### 2. Local-Embedding Invariance of Polymer Ratios and Haar Integrals -/

/-- Marginalizing `μActiveLinks N E` onto a subset `E_sub ⊆ E` preserves the integral of any
integrable observable depending only on links in `E_sub`. -/
lemma integral_μActiveLinks_of_subset {Link : Type*} [DecidableEq Link] {N : ℕ}
    {E_sub E : Finset Link} (hSub : E_sub ⊆ E) {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [CompleteSpace α]
    {f : ({ e : Link // e ∈ E } → CompactSU N) → α} {g : ({ e : Link // e ∈ E_sub } → CompactSU N) → α}
    (hEq : ∀ U, f U = g (fun e => U ⟨e.1, hSub e.2⟩)) :
    ∫ U, f U ∂(μActiveLinks N E) = ∫ V, g V ∂(μActiveLinks N E_sub) := by
  let E_rest : Finset Link := E \ E_sub
  let splitEquiv : ({ e : Link // e ∈ E } → CompactSU N) ≃ᵐ
      ({ e : Link // e ∈ E_sub } → CompactSU N) × ({ e : Link // e ∈ E_rest } → CompactSU N) :=
    { toFun := fun U => (fun e => U ⟨e.1, hSub e.2⟩, fun e => U ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
      invFun := fun p e => if h : e.1 ∈ E_sub then p.1 ⟨e.1, h⟩ else p.2 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      left_inv := fun U => funext fun e => by
        change (if h : e.1 ∈ E_sub then U ⟨e.1, hSub h⟩ else U ⟨e.1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mpr ⟨e.2, h⟩)).1⟩) = U e
        split_ifs <;> rfl
      right_inv := fun p => Prod.ext
        (funext fun e => by
          change (if h : e.1 ∈ E_sub then p.1 ⟨e.1, h⟩ else p.2 ⟨e.1, Finset.mem_sdiff.mpr ⟨hSub e.2, h⟩⟩) = p.1 e
          simp [e.2])
        (funext fun e => by
          have hnot : e.1 ∉ E_sub := (Finset.mem_sdiff.mp e.2).2
          change (if h : e.1 ∈ E_sub then p.1 ⟨e.1, h⟩ else p.2 ⟨e.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp e.2).1, h⟩⟩) = p.2 e
          simp [hnot])
      measurable_toFun :=
        (measurable_pi_lambda _ fun e => measurable_pi_apply (⟨e.1, hSub e.2⟩ : { l : Link // l ∈ E })).prodMk
        (measurable_pi_lambda _ fun e => measurable_pi_apply (⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ : { l : Link // l ∈ E }))
      measurable_invFun := measurable_pi_lambda _ fun e => by
        change Measurable fun p : ({ l : Link // l ∈ E_sub } → CompactSU N) × ({ l : Link // l ∈ E_rest } → CompactSU N) =>
          if h : e.1 ∈ E_sub then p.1 ⟨e.1, h⟩ else p.2 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
        by_cases h : e.1 ∈ E_sub
        · simp only [dif_pos h]; exact (measurable_pi_apply (⟨e.1, h⟩ : { l : Link // l ∈ E_sub })).comp measurable_fst
        · simp only [dif_neg h]; exact (measurable_pi_apply (⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩ : { l : Link // l ∈ E_rest })).comp measurable_snd }
  have hsymm : ∀ p (e : { l : Link // l ∈ E }),
      splitEquiv.symm p e = if h : e.1 ∈ E_sub then p.1 ⟨e.1, h⟩ else p.2 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩ :=
    fun _ _ => rfl
  have hmpSymm : MeasurePreserving splitEquiv.symm
      ((μActiveLinks N E_sub).prod (μActiveLinks N E_rest)) (μActiveLinks N E) := by
    refine ⟨splitEquiv.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply splitEquiv.symm.measurable (MeasurableSet.univ_pi hs)]
    let s₁ : { e : Link // e ∈ E_sub } → Set (CompactSU N) := fun e => s ⟨e.1, hSub e.2⟩
    let s₂ : { e : Link // e ∈ E_rest } → Set (CompactSU N) := fun e => s ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩
    have hPre : splitEquiv.symm ⁻¹' (Set.univ.pi s) = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
      ext ⟨U₁, U₂⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, hsymm, s₁, s₂]
      constructor
      · intro h; refine ⟨fun e => by simpa [e.2] using h ⟨e.1, hSub e.2⟩, fun e => ?_⟩
        have hnot : e.1 ∉ E_sub := (Finset.mem_sdiff.mp e.2).2
        simpa [hnot] using h ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩
      · rintro ⟨h1, h2⟩ e; split_ifs with h
        · exact h1 ⟨e.1, h⟩
        · exact h2 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
    rw [hPre, Measure.prod_prod]; dsimp only [μActiveLinks]; rw [Measure.pi_pi, Measure.pi_pi]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset { e : Link // e ∈ E })
      (fun e => e.1 ∈ E_sub)]
    congr 1
    · refine Finset.prod_bij (fun e _ => (⟨e.1, hSub e.2⟩ : { l : Link // l ∈ E }))
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun a _ b _ h => Subtype.ext (congrArg (fun x : { l : Link // l ∈ E } => x.1) h))
        (fun e he => ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun e _ => (⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ : { l : Link // l ∈ E }))
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp e.2).2⟩)
        (fun a _ b _ h => Subtype.ext (congrArg (fun x : { l : Link // l ∈ E } => x.1) h))
        (fun e he => ⟨⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩,
          Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
  rw [← hmpSymm.integral_comp' (g := f)]
  have hFst : (fun p : ({ e : Link // e ∈ E_sub } → CompactSU N) × ({ e : Link // e ∈ E_rest } → CompactSU N) =>
      f (splitEquiv.symm p)) = fun p => g p.1 := funext fun ⟨U₁, U₂⟩ => by
    rw [hEq]; congr 1; funext e; simp [hsymm, e.2]
  rw [hFst]
  have hRestUniv : (μActiveLinks N E_rest) Set.univ = 1 :=
    (show IsProbabilityMeasure (μActiveLinks N E_rest) by unfold μActiveLinks; infer_instance).measure_univ
  have hConstInt : ∀ c : α, ∫ _y : { e : Link // e ∈ E_rest } → CompactSU N, c ∂(μActiveLinks N E_rest) = c := fun c => by
    rw [integral_const, Measure.real, hRestUniv, ENNReal.toReal_one, one_smul]
  by_cases hg : Integrable g (μActiveLinks N E_sub)
  · rw [integral_prod _ (hg.comp_fst (μActiveLinks N E_rest))]; simp_rw [hConstInt]
  · refine (integral_undef (fun hInt => ?_)).trans (integral_undef hg).symm
    have hL := hInt.integral_prod_left; simp_rw [hConstInt] at hL; exact hg hL

/-- Two integrals over `μActiveLinks N E₁` and `μActiveLinks N E₂` coincide when both integrands
depend only on `E_sub ⊆ E₁` and `E_sub.image φL ⊆ E₂` via an injective link map `φL`. -/
lemma sunActiveLinks_integral_eq_of_inj {Link₁ Link₂ : Type*} [DecidableEq Link₁] [DecidableEq Link₂]
    {N : ℕ} {E_sub E₁ : Finset Link₁} {E₂ : Finset Link₂} (hSub : E_sub ⊆ E₁)
    (φL : Link₁ → Link₂) (hInj : Set.InjOn φL (E_sub : Set Link₁))
    (hMap : ∀ e ∈ E_sub, φL e ∈ E₂)
    {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] [CompleteSpace α]
    {f₁ : ({ e : Link₁ // e ∈ E₁ } → CompactSU N) → α}
    {f₂ : ({ e : Link₂ // e ∈ E₂ } → CompactSU N) → α}
    (hDep₁ : ∀ U V, (∀ e (h : e ∈ E_sub), U ⟨e, hSub h⟩ = V ⟨e, hSub h⟩) → f₁ U = f₁ V)
    (hDep₂ : ∀ U V, (∀ e (h : e ∈ E_sub), U ⟨φL e, hMap e h⟩ = V ⟨φL e, hMap e h⟩) → f₂ U = f₂ V)
    (hMatch : ∀ (U : { e : Link₁ // e ∈ E₁ } → CompactSU N) (V : { e : Link₂ // e ∈ E₂ } → CompactSU N),
      (∀ e (h : e ∈ E_sub), U ⟨e, hSub h⟩ = V ⟨φL e, hMap e h⟩) → f₁ U = f₂ V) :
    ∫ U, f₁ U ∂(μActiveLinks N E₁) = ∫ V, f₂ V ∂(μActiveLinks N E₂) := by
  let g₁ : ({ e : Link₁ // e ∈ E_sub } → CompactSU N) → α :=
    fun W => f₁ (fun e => if h : e.1 ∈ E_sub then W ⟨e.1, h⟩ else 1)
  let eBij : { e : Link₁ // e ∈ E_sub } ≃ { e : Link₂ // e ∈ E_sub.image φL } :=
    Equiv.ofBijective (fun e => ⟨φL e.1, Finset.mem_image_of_mem φL e.2⟩)
      ⟨fun a b h => Subtype.ext (hInj a.2 b.2 (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let g₂ : ({ e : Link₂ // e ∈ E_sub.image φL } → CompactSU N) → α :=
    fun W => f₂ (fun e => if h : e.1 ∈ E_sub.image φL then W ⟨e.1, h⟩ else 1)
  have h1 := integral_μActiveLinks_of_subset hSub (f := f₁) (g := g₁) fun U =>
    hDep₁ U _ fun e he => by simp [he]
  have hSub₂ : E_sub.image φL ⊆ E₂ := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hMap x hx
  have h2 := integral_μActiveLinks_of_subset hSub₂ (f := f₂) (g := g₂) fun V =>
    hDep₂ V _ fun e he => by simp [Finset.mem_image_of_mem φL he]
  rw [h1, h2]
  let eqv : ({ e : Link₂ // e ∈ E_sub.image φL } → CompactSU N) ≃ᵐ
      ({ e : Link₁ // e ∈ E_sub } → CompactSU N) :=
    { toFun := fun W e => W (eBij e)
      invFun := fun W e => W (eBij.symm e)
      left_inv := fun W => funext fun e => by simp
      right_inv := fun W => funext fun e => by simp
      measurable_toFun := measurable_pi_lambda _ fun e => measurable_pi_apply (eBij e)
      measurable_invFun := measurable_pi_lambda _ fun e => measurable_pi_apply (eBij.symm e) }
  have hmp : MeasurePreserving eqv (μActiveLinks N (E_sub.image φL)) (μActiveLinks N E_sub) := by
    refine ⟨eqv.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply eqv.measurable (MeasurableSet.univ_pi hs),
      show eqv ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun e => s (eBij.symm e)) from by
        ext W; simp only [Set.mem_preimage, Set.mem_univ_pi, eqv]
        exact ⟨fun h e => by simpa using h (eBij.symm e), fun h e => by simpa using h (eBij e)⟩]
    dsimp only [μActiveLinks]; rw [Measure.pi_pi]
    exact Equiv.prod_comp eBij.symm (fun e => suNHaarMeasure N (s e))
  rw [← hmp.integral_comp' (g := g₁)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  dsimp only [g₁, g₂, eqv, eBij]
  exact hMatch _ _ fun e he => by
    simp only [he, ↓reduceDIte, Finset.mem_image_of_mem φL he]
    rfl

/-- Exact invariance of `polymerZ` under an injective incompatibility- and activity-preserving map. -/
lemma polymerZ_image_eq {P₁ P₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {inc₁ : P₁ → P₁ → Prop} {inc₂ : P₂ → P₂ → Prop}
    (z₁ : P₁ → ℂ) (z₂ : P₂ → ℂ) (φ : P₁ → P₂) (Λ₁ : Finset P₁)
    (hInj : Set.InjOn φ (Λ₁ : Set P₁))
    (hInc : ∀ a ∈ Λ₁, ∀ b ∈ Λ₁, inc₂ (φ a) (φ b) ↔ inc₁ a b)
    (hZ : ∀ a ∈ Λ₁, z₂ (φ a) = z₁ a) :
    polymerZ inc₂ z₂ (Λ₁.image φ) = polymerZ inc₁ z₁ Λ₁ := by
  unfold polymerZ
  refine (Finset.sum_bij (fun S _ => S.image φ) ?_ ?_ ?_ ?_).symm
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSub, hPair⟩
    have hSub' : S ⊆ Λ₁ := Finset.mem_powerset.mp hSub
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hSub'), ?_⟩
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hne (congrArg φ h)
    exact mt (hInc a (hSub' ha) b (hSub' hb)).mp (hPair a ha b hb hab)
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hSub₁ : S₁ ⊆ Λ₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have hSub₂ : S₂ ⊆ Λ₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    ext a; constructor <;> intro ha
    · have : φ a ∈ S₂.image φ := hEq ▸ Finset.mem_image_of_mem φ ha
      rcases Finset.mem_image.mp this with ⟨b, hb, hba⟩
      exact (hInj (hSub₂ hb) (hSub₁ ha) hba) ▸ hb
    · have : φ a ∈ S₁.image φ := hEq.symm ▸ Finset.mem_image_of_mem φ ha
      rcases Finset.mem_image.mp this with ⟨b, hb, hba⟩
      exact (hInj (hSub₁ hb) (hSub₂ ha) hba) ▸ hb
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hSub, hPair⟩
    have hSub' : T ⊆ Λ₁.image φ := Finset.mem_powerset.mp hSub
    let S : Finset P₁ := Λ₁.filter fun a => φ a ∈ T
    have hImg : S.image φ = T := by
      ext y; simp only [S, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact hfa
      · intro hy; rcases Finset.mem_image.mp (hSub' hy) with ⟨a, ha, rfl⟩; exact ⟨a, ⟨ha, hy⟩, rfl⟩
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, hImg⟩
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
    have hne : φ a ≠ φ b := fun h => hab (hInj ha'.1 hb'.1 h)
    exact mt (hInc a ha'.1 b hb'.1).mpr (hPair (φ a) ha'.2 (φ b) hb'.2 hne)
  · intro S hS
    have hSub : S ⊆ Λ₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    rw [Finset.prod_image (fun a ha b hb h => hInj (hSub ha) (hSub hb) h)]
    exact Finset.prod_congr rfl fun a ha => (hZ a (hSub ha)).symm

/-- Exact bijection of `sunPolymers` and `sunExclPolys` under a local adjacency-preserving injection. -/
lemma sunPolymers_image_eq {Plaq₁ Plaq₂ : Type*} [DecidableEq Plaq₁] [DecidableEq Plaq₂]
    {nbrs₁ : Plaq₁ → Finset Plaq₁} {nbrs₂ : Plaq₂ → Finset Plaq₂}
    (P₁ : Finset Plaq₁) (φ : Plaq₁ → Plaq₂)
    (hInj : Set.InjOn φ (P₁ : Set Plaq₁))
    (hNbr : ∀ p ∈ P₁, ∀ q ∈ P₁, φ q ∈ nbrs₂ (φ p) ↔ q ∈ nbrs₁ p) :
    sunPolymers nbrs₂ (P₁.image φ) = (sunPolymers nbrs₁ P₁).image (fun γ => γ.image φ) := by
  have hConnIff : ∀ (γ : Finset Plaq₁), γ ⊆ P₁ →
      ((∀ a ∈ γ.image φ, ∀ b ∈ γ.image φ, Relation.ReflTransGen (adjIn nbrs₂ (γ.image φ)) a b) ↔
       (∀ p ∈ γ, ∀ q ∈ γ, Relation.ReflTransGen (adjIn nbrs₁ γ) p q)) := fun γ hγ => by
    constructor
    · intro h p hp q hq
      have hLift : ∀ x y, Relation.ReflTransGen (adjIn nbrs₂ (γ.image φ)) x y →
          ∀ p₀ ∈ γ, φ p₀ = x → ∃ q₀ ∈ γ, φ q₀ = y ∧ Relation.ReflTransGen (adjIn nbrs₁ γ) p₀ q₀ := by
        intro x y hP; induction hP with
        | refl => intro p₀ hp₀ hEq; exact ⟨p₀, hp₀, hEq, .refl⟩
        | tail _ hbc ih =>
          intro p₀ hp₀ hEq
          rcases ih p₀ hp₀ hEq with ⟨r, hr, rfl, hpr⟩
          rcases Finset.mem_image.mp hbc.2.1 with ⟨r', hr', rfl⟩
          exact ⟨r', hr', rfl, hpr.tail ⟨hr, hr', (hNbr r (hγ hr) r' (hγ hr')).mp hbc.2.2⟩⟩
      rcases hLift _ _ (h (φ p) (Finset.mem_image_of_mem φ hp) (φ q) (Finset.mem_image_of_mem φ hq))
        p hp rfl with ⟨q₀, hq₀, hq₀Eq, hpq₀⟩
      exact (hInj (hγ hq₀) (hγ hq) hq₀Eq) ▸ hpq₀
    · intro h a ha b hb
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
      have hP := h p hp q hq
      induction hP with
      | refl => exact .refl
      | @tail c d _ hcd ih =>
        exact (ih hcd.1 (Finset.mem_image_of_mem φ hcd.1)).tail
          ⟨Finset.mem_image_of_mem φ hcd.1, Finset.mem_image_of_mem φ hcd.2.1,
            (hNbr c (hγ hcd.1) d (hγ hcd.2.1)).mpr hcd.2.2⟩
  ext δ; simp only [sunPolymers, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hSub, hNe, hConn⟩
    let γ : Finset Plaq₁ := P₁.filter fun p => φ p ∈ δ
    have hγSub : γ ⊆ P₁ := Finset.filter_subset _ _
    have hImg : γ.image φ = δ := by
      ext y; simp only [γ, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨p, ⟨_, hp⟩, hpy⟩ => hpy ▸ hp, fun hy => by
        rcases Finset.mem_image.mp (hSub hy) with ⟨p, hp, hpy⟩; exact ⟨p, ⟨hp, hpy.symm ▸ hy⟩, hpy⟩⟩
    refine ⟨γ, ⟨hγSub, ?_, (hConnIff γ hγSub).mp (hImg.symm ▸ hConn)⟩, hImg⟩
    rcases hNe with ⟨y, hy⟩; rcases Finset.mem_image.mp (hSub hy) with ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hy⟩⟩
  · rintro ⟨γ, ⟨hγSub, hNe, hConn⟩, rfl⟩
    exact ⟨Finset.image_subset_image hγSub, hNe.image φ, (hConnIff γ hγSub).mpr hConn⟩

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
