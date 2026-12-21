/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4BulkExpectation
import EverythingIsALie.LatticeGauge.SU2.D4BulkLimit

/-!
# Coupled 4D `SU(N)` Bulk Infinite-Volume Limit, Exhaustion Independence, Translation Invariance, and Area Law

Proves the bulk `ℤ⁴` infinite-volume thermodynamic limit for coupled 4D pure `SU(N)` Yang–Mills
lattice gauge theory (`N ≥ 2`, including pure `SU(3)` Yang–Mills, the QCD gauge group) at nonzero
isotropic coupling `β > 0` with free boundary conditions, throughout the `N`- and volume-independent
strong-coupling window `InBulkWindow β` (`0 < β` and `2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`):
1. `N`-uniform exponential boundary-sensitivity decay `forbidden_ratio_diff_le_margin_suN` via
   `Z2D4Thermo.polymerRatio_diff_le_metric` and the 8-hyperplane boundary metric `polyDistBox`.
2. General nested-box comparison `wilsonRectBulkSUN_diff_le_of_margin` and Cauchy convergence along
   centered cubes `[-n, n]⁴` (`cauchySeq_wilsonRectBulkSUN_centeredBox`,
   `tendsto_wilsonRectBulkSUN_centeredBox`) to the complex bulk limit `wilsonRectBulkLimitSUN`,
   obeying the strict infinite-volume area law
   `‖wilsonRectBulkLimitSUN N v₀ R T β‖ ≤ exp(-suNBulkStringTension β · (R * T))` for every `N ≥ 2`.
3. Arbitrary box-exhaustion independence (`tendsto_wilsonRectBulkSUN_arbitrary_exhaustion`) for
   every `IsExhaustionZ4` sequence `(lo_k, L_k)` with `lo_k μ → -∞` and `lo_k μ + L_k μ → +∞`, and
   exact bulk `ℤ⁴` translation invariance (`wilsonRectBulkLimitSUN_translation_invariant`).
-/

namespace EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 Filter Topology
open EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox BoxSubset centeredBox_subset shiftSiteZ4
   boxPlaqsZ4 boxPolymersSU2 boxPolymersSU2_mono
   PolymerSU2Z4 incompatSU2Z4 incompatSU2Z4_refl incompatSU2Z4_symm aSU2 bSU2
   LoopFitsInBox rectLoopEdgesZ4 bdryClustersZ4 forbiddenPolymersZ4
   mem_forbiddenPolymersZ4_iff forbiddenPolymersZ4_subset
   plaqMarginBox plaqMarginBox_le_add_one_of_sharesLink polyMarginBox polyDistBox
   polyDistBox_eq_zero_of_not_mem polyDistBox_tri
   LoopHasMargin loopFitsInBox_of_margin loopHasMargin_mono
   plaqMarginBox_of_mem_rectLoopEdges bdryCluster_margin_of_card_le
   refBox smallBdryClusters small_bdryClustersZ4_eq centeredBox_hasMargin IsBoxExhaustion)
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 DirPair4 PlaqZ4 sharesLinkZ4 sharesLinkZ4_symm
   adjInZ4 IsLinkConnectedZ4 polymerRatio_diff_le_metric)
noncomputable section

/-- An arbitrary sequence of finite 4D boxes `(lo_k, L_k)` exhausting `ℤ⁴` in all 8 directions. -/
abbrev IsExhaustionZ4 := IsBoxExhaustion

/-! ### 1. Connected Margin Propagation & Exponential Boundary-Sensitivity Decay -/

private lemma plaqMarginBox_le_of_reach_in' (lo : SiteZ4) (L : Fin 4 → ℕ) :
    ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4},
      S.card = n → p ∈ S → Relation.ReflTransGen (adjInZ4 S) p q →
      plaqMarginBox lo L p ≤ plaqMarginBox lo L q + ((n - 1 : ℕ) : ℤ) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 S) p b → b ≠ p →
        ∃ r ∈ S.erase p, sharesLinkZ4 p r ∧ Relation.ReflTransGen (adjInZ4 (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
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
    have := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq
    have := plaqMarginBox_le_add_one_of_sharesLink lo L hpr; omega

private lemma exp_sub_one_le_mul_exp' (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma forbidden_ratio_diff_piece1_suN (N : ℕ) {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    {v₀ : SiteZ4} {R T D : ℕ} (hSubBox : BoxSubset lo₁ L₁ lo₂ L₂) {C₀ : Finset PlaqZ4} {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1)
    (hPolyMargin : ∀ γ ∈ forbiddenPolymersZ4 (boxPolymersSU2 lo₂ L₂) (rectLoopEdgesZ4 v₀ R T) C₀,
      (D : ℤ) ≤ polyMarginBox lo₁ L₁ γ + (γ.plaqs.card : ℤ)) :
    let B_e := rectLoopEdgesZ4 v₀ R T
    let A := boxPolymersSU2 lo₁ L₁
    let B := boxPolymersSU2 lo₂ L₂
    let TA := forbiddenPolymersZ4 A B_e C₀
    let TB := forbiddenPolymersZ4 B B_e C₀
    ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TB) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B -
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B‖ ≤
      ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ)) := by
  classical
  intro B_e A B TA TB
  set E := TB \ A; set K : ℝ := (B_e.card : ℝ) + (C₀.card : ℝ)
  have hAB : A ⊆ B := boxPolymersSU2_mono hSubBox
  have hTAsubA : TA ⊆ A := forbiddenPolymersZ4_subset A B_e C₀
  have hUnionT : TA ∪ E = TB := by
    ext γ; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, mem_forbiddenPolymersZ4_iff]
    exact ⟨fun h => h.elim (fun ⟨hA, hT⟩ => ⟨hAB hA, hT⟩) (fun ⟨hB, _⟩ => hB),
      fun ⟨hB, hT⟩ => if hA : γ ∈ A then Or.inl ⟨hA, hT⟩ else Or.inr ⟨⟨hB, hT⟩, hA⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun γ hγ =>
    Finset.mem_sdiff.mpr ⟨(mem_forbiddenPolymersZ4_iff.mp (Finset.mem_sdiff.mp hγ).1).1,
      fun hTA => (Finset.mem_sdiff.mp hγ).2 (hTAsubA hTA)⟩
  have hKPB := (koteckyPreissDecayCond_suN_z4 N (boxPlaqsZ4 lo₂ L₂) hβ hSmall3).toKoteckyPreissCond
  have hSumTB : ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ K :=
    sum_forbiddenPolymersSUNZ4_le N (boxPlaqsZ4 lo₂ L₂) B_e C₀ hβ hSmall3
  have hEq : B \ TB = (B \ TA) \ E := by
    rw [← hUnionT]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
  have hneBTA := polymerZ_ne_zero incompatSU2Z4_refl incompatSU2Z4_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
  set zBTB := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TB)
  set zBTA := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA)
  set zB := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B
  rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
    show zBTB = polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) ((B \ TA) \ E) by simp only [zBTB, hEq]]
  have hR1 : ‖zBTA / zB‖ ≤ Real.exp (∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) :=
    polymerZ_sdiff_ratio_le incompatSU2Z4_refl incompatSU2Z4_symm hKPB (hTAsubA.trans hAB)
  have hR2 : ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) ((B \ TA) \ E) / zBTA - 1‖ ≤
      (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
        Real.exp (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) :=
    (polymerZ_sdiff_ratio_sub_one_le incompatSU2Z4_refl incompatSU2Z4_symm
      (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans
      (exp_sub_one_le_mul_exp' (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)))
  have hSumE : ∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) ≤ K * Real.exp (-(D : ℝ)) := by
    calc _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
          have hZero := polyDistBox_eq_zero_of_not_mem lo₁ L₁ (Finset.mem_sdiff.mp hγ).2
          have hPM := hPolyMargin γ (Finset.mem_sdiff.mp hγ).1
          have hCardGe : D ≤ γ.plaqs.card := by unfold polyDistBox at hZero; omega
          have hExpLe : Real.exp (aSU2 γ) ≤ Real.exp (-(D : ℝ)) * Real.exp (aSU2 γ + bSU2 γ) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold bSU2
            have : (D : ℝ) ≤ (γ.plaqs.card : ℝ) := by exact_mod_cast hCardGe
            linarith
          exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
      _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
            (Real.exp_nonneg _)
      _ ≤ K * Real.exp (-(D : ℝ)) := by nlinarith [Real.exp_pos (-(D : ℝ))]
  have hExpTB : Real.exp (∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
      Real.exp (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) ≤ Real.exp K := by
    rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]
    exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card]))
        (norm_nonneg _)).trans hSumTB)
  calc ‖zBTA / zB‖ * ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) ((B \ TA) \ E) / zBTA - 1‖
      ≤ Real.exp (∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
          ((∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
            Real.exp (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ))) :=
        mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    _ = (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
          (Real.exp (∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
            Real.exp (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ))) := by ring
    _ ≤ (K * Real.exp (-(D : ℝ))) * Real.exp K := mul_le_mul hSumE hExpTB (by positivity) (by positivity)
    _ = K * Real.exp K * Real.exp (-(D : ℝ)) := by ring

/-- **`N`-Uniform Exponential Boundary-Sensitivity Decay** for `SU(N)` forbidden-polymer ratios on
nested boxes when loop `(v₀, R, T)` and cluster `C₀` (`|C₀| ≤ M`) sit at margin `≥ M + D` inside `[lo₁, lo₁ + L₁]`. -/
theorem forbidden_ratio_diff_le_margin_suN (N : ℕ) {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    {v₀ : SiteZ4} {R T M D : ℕ} (hSubBox : BoxSubset lo₁ L₁ lo₂ L₂) (hM : LoopHasMargin lo₁ L₁ v₀ R T (M + D))
    {C₀ : Finset PlaqZ4} (hC₀ : C₀ ∈ smallBdryClusters v₀ R T M) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β)
        (boxPolymersSU2 lo₂ L₂ \ forbiddenPolymersZ4 (boxPolymersSU2 lo₂ L₂) (rectLoopEdgesZ4 v₀ R T) C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo₂ L₂) -
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β)
        (boxPolymersSU2 lo₁ L₁ \ forbiddenPolymersZ4 (boxPolymersSU2 lo₁ L₁) (rectLoopEdgesZ4 v₀ R T) C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo₁ L₁)‖ ≤
      3 * (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)) *
        Real.exp (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ)) := by
  classical
  set B_e := rectLoopEdgesZ4 v₀ R T; set A := boxPolymersSU2 lo₁ L₁; set B := boxPolymersSU2 lo₂ L₂
  set TA := forbiddenPolymersZ4 A B_e C₀; set TB := forbiddenPolymersZ4 B B_e C₀
  have hAB : A ⊆ B := boxPolymersSU2_mono hSubBox
  have hTATB : TA ⊆ TB := fun γ hγ =>
    mem_forbiddenPolymersZ4_iff.mpr ⟨hAB (mem_forbiddenPolymersZ4_iff.mp hγ).1, (mem_forbiddenPolymersZ4_iff.mp hγ).2⟩
  have hTAsubA : TA ⊆ A := forbiddenPolymersZ4_subset A B_e C₀
  have hDecB : KoteckyPreissDecayCond incompatSU2Z4 (polymerActivitySUNZ4C N β) aSU2 bSU2 B :=
    koteckyPreissDecayCond_suN_z4 N (boxPlaqsZ4 lo₂ L₂) hβ hSmall3
  set K : ℝ := (B_e.card : ℝ) + (C₀.card : ℝ)
  have hSumTB : ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ K :=
    sum_forbiddenPolymersSUNZ4_le N (boxPlaqsZ4 lo₂ L₂) B_e C₀ hβ hSmall3
  have hSumTAx : ∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
      ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
  have hC₀Mem : C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 (refBox v₀ R T M).lo (refBox v₀ R T M).L) B_e ∧ C₀.card ≤ M := by
    simpa [smallBdryClusters] using hC₀
  have hPolyMargin : ∀ γ ∈ TB, (D : ℤ) ≤ polyMarginBox lo₁ L₁ γ + (γ.plaqs.card : ℤ) := fun γ hγ => by
    rcases (mem_forbiddenPolymersZ4_iff.mp hγ).2 with ⟨p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · have hpM : (D : ℤ) - 1 ≤ plaqMarginBox lo₁ L₁ p := by
        have := plaqMarginBox_of_mem_rectLoopEdges hM heB hep; omega
      rw [← sub_le_iff_le_add]; change _ ≤ γ.plaqs.inf' γ.nonempty (plaqMarginBox lo₁ L₁)
      rw [Finset.le_inf'_iff]; intro r hr
      have := plaqMarginBox_le_of_reach_in' lo₁ L₁ γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
      have : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty; omega
    · have hqM : (D : ℤ) ≤ plaqMarginBox lo₁ L₁ q := by
        have := bdryCluster_margin_of_card_le hM hC₀Mem.1 hC₀Mem.2 q hqC; omega
      have hpM : (D : ℤ) - 1 ≤ plaqMarginBox lo₁ L₁ p := by
        have := plaqMarginBox_le_add_one_of_sharesLink lo₁ L₁ (sharesLinkZ4_symm hSh); omega
      rw [← sub_le_iff_le_add]; change _ ≤ γ.plaqs.inf' γ.nonempty (plaqMarginBox lo₁ L₁)
      rw [Finset.le_inf'_iff]; intro r hr
      have := plaqMarginBox_le_of_reach_in' lo₁ L₁ γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
      have : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty; omega
  have hPiece1 := forbidden_ratio_diff_piece1_suN N hSubBox hβ hSmall3 hPolyMargin
  have hPiece2 : ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B -
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (A \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) A‖ ≤
        2 * K * Real.exp K * Real.exp (-(D : ℝ)) := by
    have hMet := polymerRatio_diff_le_metric incompatSU2Z4_refl incompatSU2Z4_symm
      (size := fun γ => γ.plaqs.card) (dist := polyDistBox lo₁ L₁) (δ := 1) (by norm_num)
      hAB hTAsubA hDecB (fun γ _ => Finset.card_pos.mpr γ.nonempty) (fun γ _ => by unfold aSU2 bSU2; linarith)
      (fun γ hγ => polyDistBox_eq_zero_of_not_mem lo₁ L₁ (Finset.mem_sdiff.mp hγ).2)
      (fun γ _ γ' _ hInc => polyDistBox_tri lo₁ L₁ hInc)
    have hSumW : ∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) * (1 + aSU2 γ) *
        Real.exp (-(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ)) ≤ K * Real.exp (-(D : ℝ)) := by
      calc _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hPM := hPolyMargin γ (hTATB hγ)
            have hD : D ≤ polyDistBox lo₁ L₁ γ + γ.plaqs.card := by unfold polyDistBox; omega
            have h1 : (1 + aSU2 γ) * Real.exp (-(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ)) ≤
                Real.exp (-(D : ℝ)) * Real.exp (bSU2 γ) := by
              have hle : aSU2 γ + -(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ) ≤ -(D : ℝ) + bSU2 γ := by
                unfold aSU2 bSU2
                have : (D : ℝ) ≤ (polyDistBox lo₁ L₁ γ : ℝ) + (γ.plaqs.card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (aSU2 γ)] : 1 + aSU2 γ ≤ Real.exp (aSU2 γ))
                (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans
                (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) *
                    ((1 + aSU2 γ) * Real.exp (-(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ))) := by ring
              _ ≤ ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) * (Real.exp (-(D : ℝ)) * Real.exp (bSU2 γ)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(D : ℝ)) * (‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ =>
              mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ K * Real.exp (-(D : ℝ)) := by nlinarith [Real.exp_pos (-(D : ℝ))]
    have hK0 : 0 ≤ K := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ 2 * (K * Real.exp (-(D : ℝ))) * Real.exp K :=
          hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) (Real.exp_le_exp.mpr hSumTAx)
            (Real.exp_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hK0 (Real.exp_nonneg _))))
      _ = 2 * K * Real.exp K * Real.exp (-(D : ℝ)) := by ring
  set x := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TB) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B
  set y := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B
  set w := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (A \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) A
  have hTri : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by rw [show x - w = (x - y) + (y - w) by ring]; exact norm_add_le _ _
  linarith

/-! ### 2. Nested-Box Comparison, Bulk `ℤ⁴` Limit, Exhaustion Independence, and Translation Invariance -/

def headConstSUN (N : ℕ) (v₀ : SiteZ4) (R T M : ℕ) (β : ℝ) : ℝ :=
  ∑ C₀ ∈ smallBdryClusters v₀ R T M, ‖wilsonClusterIntSUNZ4 N v₀ R T β C₀‖ *
    (3 * (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)) *
      Real.exp (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)))

/-- General nested-box comparison bound for `wilsonRectBulkSUN` at margin `M + D`. -/
theorem wilsonRectBulkSUN_diff_le_of_margin (N : ℕ) {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    {v₀ : SiteZ4} {R T M D : ℕ} (hSubBox : BoxSubset lo₁ L₁ lo₂ L₂) (hM : LoopHasMargin lo₁ L₁ v₀ R T (M + D))
    {β : ℝ} (hW : InBulkWindow β) :
    ‖wilsonRectBulkSUN N lo₂ L₂ v₀ R T β - wilsonRectBulkSUN N lo₁ L₁ v₀ R T β‖ ≤
      headConstSUN N v₀ R T M β * Real.exp (-(D : ℝ)) +
        4 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) := by
  classical
  have hM1 : LoopHasMargin lo₁ L₁ v₀ R T M := loopHasMargin_mono (Nat.le_add_right M D) hM
  have hM2 : LoopHasMargin lo₂ L₂ v₀ R T M := by
    rcases hM1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have b0 := hSubBox 0; have b1 := hSubBox 1; have b2 := hSubBox 2; have b3 := hSubBox 3
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  set B_e := rectLoopEdgesZ4 v₀ R T
  let term (lo : SiteZ4) (L : Fin 4 → ℕ) (C₀ : Finset PlaqZ4) : ℂ :=
    wilsonClusterIntSUNZ4 N v₀ R T β C₀ *
      (polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) B_e C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo L))
  have hSplit : ∀ (lo : SiteZ4) (L : Fin 4 → ℕ), LoopHasMargin lo L v₀ R T M →
      wilsonRectBulkSUN N lo L v₀ R T β = (∑ C₀ ∈ smallBdryClusters v₀ R T M, term lo L C₀) +
        ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo L) B_e).filter (fun S => M + 1 ≤ S.card), term lo L C₀ := fun lo L hML => by
    rw [wilsonRectBulkSUN_eq_polymer_sum N (loopFitsInBox_of_margin hML) β,
      ← Finset.sum_filter_add_sum_filter_not (bdryClustersZ4 (boxPlaqsZ4 lo L) B_e) (fun S => S.card ≤ M),
      small_bdryClustersZ4_eq hML]
    congr 1; refine Finset.sum_congr (by ext S; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega) fun _ _ => rfl
  rw [hSplit lo₂ L₂ hM2, hSplit lo₁ L₁ hM1]
  set H₂ := ∑ C₀ ∈ smallBdryClusters v₀ R T M, term lo₂ L₂ C₀
  set H₁ := ∑ C₀ ∈ smallBdryClusters v₀ R T M, term lo₁ L₁ C₀
  set T₂ := ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo₂ L₂) B_e).filter (fun S => M + 1 ≤ S.card), term lo₂ L₂ C₀
  set T₁ := ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo₁ L₁) B_e).filter (fun S => M + 1 ≤ S.card), term lo₁ L₁ C₀
  have hT₂ : ‖T₂‖ ≤ 2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) :=
    (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_suN_le N lo₂ L₂ v₀ R T (M + 1) hW)
  have hT₁ : ‖T₁‖ ≤ 2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) :=
    (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_suN_le N lo₁ L₁ v₀ R T (M + 1) hW)
  have hH : ‖H₂ - H₁‖ ≤ headConstSUN N v₀ R T M β * Real.exp (-(D : ℝ)) := by
    rw [show H₂ - H₁ = ∑ C₀ ∈ smallBdryClusters v₀ R T M, (term lo₂ L₂ C₀ - term lo₁ L₁ C₀) by
      simp only [H₂, H₁, Finset.sum_sub_distrib]]
    calc _ ≤ ∑ C₀ ∈ smallBdryClusters v₀ R T M, ‖term lo₂ L₂ C₀ - term lo₁ L₁ C₀‖ := norm_sum_le _ _
      _ ≤ ∑ C₀ ∈ smallBdryClusters v₀ R T M, ‖wilsonClusterIntSUNZ4 N v₀ R T β C₀‖ *
            (3 * ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ))) :=
          Finset.sum_le_sum fun C₀ hC₀ => by
            simp only [term, ← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_left
              (forbidden_ratio_diff_le_margin_suN N hSubBox hM hC₀ hW.1.le (kp_small3_of_bulkWindow hW)) (norm_nonneg _)
      _ = headConstSUN N v₀ R T M β * Real.exp (-(D : ℝ)) := by
          unfold headConstSUN; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [show H₂ + T₂ - (H₁ + T₁) = (H₂ - H₁) + T₂ - T₁ by ring]
  have hTri : ‖(H₂ - H₁) + T₂ - T₁‖ ≤ ‖H₂ - H₁‖ + ‖T₂‖ + ‖T₁‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le (H₂ - H₁) T₂])
  linarith

private lemma exists_MD_of_eps_suN (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) {ε : ℝ} (hε : 0 < ε) :
    ∃ M D : ℕ, 4 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) < ε / 2 ∧
      headConstSUN N v₀ R T M β * Real.exp (-(D : ℝ)) < ε / 2 := by
  have hSmall3 := kp_small3_of_bulkWindow hW
  set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
  have hu₁0 : 0 ≤ u₁ := mul_nonneg (by positivity) (by linarith [Real.one_le_exp (by linarith [hW.1] : (0 : ℝ) ≤ 2 * β)])
  have hu₁1 : u₁ < 1 := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have : u₁ ≤ (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1) := by
      simp only [u₁]; rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  set Ctail : ℝ := 4 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T)
  have hTailLim : Tendsto (fun M : ℕ => Ctail * u₁ ^ (M + 1)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hu₁0 hu₁1).comp (tendsto_add_atTop_nat 1)).const_mul Ctail
  obtain ⟨M, hM⟩ := ((tendsto_order.mp hTailLim).2 (ε / 2) (by linarith)).exists
  have hExp0 : Tendsto (fun D : ℕ => Real.exp (-(D : ℝ))) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
      (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr fun d => by
        rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
  have hHeadLim : Tendsto (fun D : ℕ => headConstSUN N v₀ R T M β * Real.exp (-(D : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using hExp0.const_mul (headConstSUN N v₀ R T M β)
  obtain ⟨D, hD⟩ := ((tendsto_order.mp hHeadLim).2 (ε / 2) (by linarith)).exists
  exact ⟨M, D, hM, hD⟩

/-- **Cauchy Property** along centered cubes `[-n, n]⁴` for every rank `N` and loop `(v₀, R, T)` in `InBulkWindow β`. -/
theorem cauchySeq_wilsonRectBulkSUN_centeredBox (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    CauchySeq (fun n : ℕ => wilsonRectBulkSUN N (centeredBox n).lo (centeredBox n).L v₀ R T β) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨M, D, hTail, hHead⟩ := exists_MD_of_eps_suN N v₀ R T hW hε
  obtain ⟨K, hK⟩ := centeredBox_hasMargin v₀ R T (M + D)
  refine ⟨K, fun m hm n hn => ?_⟩
  have hStep : ∀ {u v : ℕ}, K ≤ u → u ≤ v →
      dist (wilsonRectBulkSUN N (centeredBox v).lo (centeredBox v).L v₀ R T β)
           (wilsonRectBulkSUN N (centeredBox u).lo (centeredBox u).L v₀ R T β) < ε := fun hu huv => by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (wilsonRectBulkSUN_diff_le_of_margin N (centeredBox_subset huv) (hK _ hu) hW)
      ((add_lt_add hHead hTail).trans_eq (add_halves ε))
  rcases le_total n m with hnm | hmn
  · exact hStep hn hnm
  · rw [dist_comm]; exact hStep hm hmn

/-- The coupled 4D pure `SU(N)` Yang–Mills bulk infinite-volume Wilson-loop expectation on `ℤ⁴`. -/
def wilsonRectBulkLimitSUN (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) : ℂ :=
  limUnder atTop (fun n : ℕ => wilsonRectBulkSUN N (centeredBox n).lo (centeredBox n).L v₀ R T β)

/-- **Existence of the Coupled 4D Pure `SU(N)` Bulk Infinite-Volume Limit** along centered cubes `[-n, n]⁴`. -/
theorem tendsto_wilsonRectBulkSUN_centeredBox (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    Tendsto (fun n : ℕ => wilsonRectBulkSUN N (centeredBox n).lo (centeredBox n).L v₀ R T β)
      atTop (nhds (wilsonRectBulkLimitSUN N v₀ R T β)) := by
  obtain ⟨W, hWlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_wilsonRectBulkSUN_centeredBox N v₀ R T hW)
  rwa [wilsonRectBulkLimitSUN, hWlim.limUnder_eq]

/-- **Strict Infinite-Volume Area Law** for coupled 4D pure `SU(N)` Yang–Mills (`N ≥ 2`) on `ℤ⁴`. -/
theorem wilsonRectBulkLimitSUN_area_law {N : ℕ} (hN : 2 ≤ N) (v₀ : SiteZ4) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    {β : ℝ} (hW : InBulkWindow β) :
    ‖wilsonRectBulkLimitSUN N v₀ R T β‖ ≤ Real.exp (-suNBulkStringTension β * ((R * T : ℕ) : ℝ)) :=
  le_of_tendsto (tendsto_wilsonRectBulkSUN_centeredBox N v₀ R T hW).norm
    (Eventually.of_forall fun _ => wilsonRectBulkSUN_area_law_uniform hN hW _ _ v₀ R T hR1 hT1)

/-- **Arbitrary Box-Exhaustion Independence:** Every `IsExhaustionZ4` sequence `(lo_k, L_k)` of `ℤ⁴`
converges to the exact same complex bulk limit `wilsonRectBulkLimitSUN N v₀ R T β`. -/
theorem tendsto_wilsonRectBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsExhaustionZ4 lo L) (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    Tendsto (fun k : ℕ => wilsonRectBulkSUN N (lo k) (L k) v₀ R T β)
      atTop (nhds (wilsonRectBulkLimitSUN N v₀ R T β)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, D, hTail, hHead⟩ := exists_MD_of_eps_suN N v₀ R T hW (show 0 < ε / 3 by linarith)
  obtain ⟨K₁, hK₁⟩ := centeredBox_hasMargin v₀ R T (M + D)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (tendsto_wilsonRectBulkSUN_centeredBox N v₀ R T hW) (ε / 3) (by linarith)
  set K := max K₁ K₂
  have hEvM : ∀ᶠ k in atTop, LoopHasMargin (lo k) (L k) v₀ R T (M + D) := by
    have hLo : ∀ μ : Fin 4, ∀ᶠ k in atTop, lo k μ ≤ v₀ μ - ((M + D : ℕ) : ℤ) := fun μ =>
      (tendsto_atBot.mp (hExh.1 μ)) (v₀ μ - ((M + D : ℕ) : ℤ))
    have hHi0 := (tendsto_atTop.mp (hExh.2 0)) (v₀ 0 + (R : ℤ) + ((M + D : ℕ) : ℤ))
    have hHi1 := (tendsto_atTop.mp (hExh.2 1)) (v₀ 1 + ((M + D : ℕ) : ℤ))
    have hHi2 := (tendsto_atTop.mp (hExh.2 2)) (v₀ 2 + ((M + D : ℕ) : ℤ))
    have hHi3 := (tendsto_atTop.mp (hExh.2 3)) (v₀ 3 + (T : ℤ) + ((M + D : ℕ) : ℤ))
    filter_upwards [hLo 0, hLo 1, hLo 2, hLo 3, hHi0, hHi1, hHi2, hHi3] with k l0 l1 l2 l3 u0 u1 u2 u3
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hEvM
  refine ⟨K₀, fun k hk => ?_⟩
  let Kbig : ℕ := max K (Finset.univ.sup fun ρ : Fin 4 => (lo k ρ).natAbs + L k ρ)
  have hSubK : BoxSubset (lo k) (L k) (centeredBox Kbig).lo (centeredBox Kbig).L := fun ρ => by
    have hρ : (lo k ρ).natAbs + L k ρ ≤ Kbig :=
      le_trans (Finset.le_sup (f := fun ρ : Fin 4 => (lo k ρ).natAbs + L k ρ) (Finset.mem_univ ρ)) (le_max_right _ _)
    simp only [centeredBox]; omega
  have hSubN : BoxSubset (centeredBox K).lo (centeredBox K).L (centeredBox Kbig).lo (centeredBox Kbig).L :=
    centeredBox_subset (le_max_left _ _)
  have h1 : dist (wilsonRectBulkSUN N (lo k) (L k) v₀ R T β)
      (wilsonRectBulkSUN N (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (wilsonRectBulkSUN_diff_le_of_margin N hSubK (hK₀ k hk) hW) (by linarith)
  have h2 : dist (wilsonRectBulkSUN N (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β)
      (wilsonRectBulkSUN N (centeredBox K).lo (centeredBox K).L v₀ R T β) < ε / 3 := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (wilsonRectBulkSUN_diff_le_of_margin N hSubN (hK₁ K (le_max_left _ _)) hW) (by linarith)
  have h3 : dist (wilsonRectBulkSUN N (centeredBox K).lo (centeredBox K).L v₀ R T β)
      (wilsonRectBulkLimitSUN N v₀ R T β) < ε / 3 := hK₂ K (le_max_right _ _)
  have hTri1 := dist_triangle (wilsonRectBulkSUN N (lo k) (L k) v₀ R T β)
    (wilsonRectBulkSUN N (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β) (wilsonRectBulkLimitSUN N v₀ R T β)
  have hTri2 := dist_triangle (wilsonRectBulkSUN N (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β)
    (wilsonRectBulkSUN N (centeredBox K).lo (centeredBox K).L v₀ R T β) (wilsonRectBulkLimitSUN N v₀ R T β)
  linarith

/-- **Exact Bulk `ℤ⁴` Translation Invariance:** `wilsonRectBulkLimitSUN N v₀ R T β` is independent of `v₀ : SiteZ4`. -/
theorem wilsonRectBulkLimitSUN_translation_invariant (N : ℕ) (v₀ v₁ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    wilsonRectBulkLimitSUN N v₀ R T β = wilsonRectBulkLimitSUN N v₁ R T β := by
  suffices hZero : ∀ v : SiteZ4, wilsonRectBulkLimitSUN N v R T β = wilsonRectBulkLimitSUN N 0 R T β from
    (hZero v₀).trans (hZero v₁).symm
  intro v
  let lo : ℕ → SiteZ4 := fun n => shiftSiteZ4 v (centeredBox n).lo
  let L : ℕ → Fin 4 → ℕ := fun n => (centeredBox n).L
  have hExh : IsExhaustionZ4 lo L := by
    refine ⟨fun μ => ?_, fun μ => ?_⟩
    · rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]; refine ⟨(v μ - b).toNat, fun n hn => ?_⟩
      simp only [lo, shiftSiteZ4, centeredBox]; omega
    · rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]; refine ⟨(b - v μ).toNat, fun n hn => ?_⟩
      simp only [lo, L, shiftSiteZ4, centeredBox]; omega
  have hEq : (fun n : ℕ => wilsonRectBulkSUN N (lo n) (L n) v R T β) =
      fun n : ℕ => wilsonRectBulkSUN N (centeredBox n).lo (centeredBox n).L 0 R T β := funext fun n => by
    have hv : shiftSiteZ4 v 0 = v := funext fun ρ => by simp [shiftSiteZ4]
    conv_lhs => rw [← hv]
    exact wilsonRectBulkSUN_translate N (centeredBox n).lo (centeredBox n).L 0 v R T β
  have hLim1 := tendsto_wilsonRectBulkSUN_arbitrary_exhaustion N hExh v R T hW
  rw [hEq] at hLim1
  exact tendsto_nhds_unique hLim1 (tendsto_wilsonRectBulkSUN_centeredBox N 0 R T hW)

end
end EverythingIsALie.LatticeGauge.SUND4Bulk
