/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.D4BulkExpectation

/-!
# Coupled 4D `SU(2)` Bulk Infinite-Volume Limit, Exhaustion Independence, Translation Invariance, and Area Law

Proves the bulk `ℤ⁴` infinite-volume thermodynamic limit for coupled 4D non-Abelian `SU(2)`
Yang–Mills Wilson-loop expectations at nonzero isotropic coupling `β > 0` with free boundary
conditions, in the explicit strong-coupling window `InBulkWindow β` (`0 < β` and
`2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`):
1. Two-sided 8-hyperplane boundary distance `polyDistBox` and exponential boundary-sensitivity
   decay `forbidden_ratio_diff_le_margin` via `Z2D4Thermo.polymerRatio_diff_le_metric`.
2. General nested-box comparison `wilsonRectBulkSU2_diff_le_of_margin` and Cauchy convergence along
   centered cubes `[-n, n]⁴` (`tendsto_wilsonRectBulkSU2_centeredBox`) to `wilsonRectBulkLimitSU2`
   obeying the strict infinite-volume area law
   `|wilsonRectBulkLimitSU2 v₀ R T β| ≤ exp(-su2BulkStringTension β · (R * T))`.
3. Arbitrary box-exhaustion independence (`tendsto_wilsonRectBulkSU2_arbitrary_exhaustion`) for
   every sequence `(lo_k, L_k)` with `lo_k μ → -∞` and `lo_k μ + L_k μ → +∞`, and exact bulk `ℤ⁴`
   translation invariance (`wilsonRectBulkLimitSU2_translation_invariant`).
-/

namespace EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 Filter Topology
open EverythingIsALie.LatticeGauge.SU2D4Coupled
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 unstepZ4 plaqEdgesZ4 card_plaqEdgesZ4
   incidentPlaqsZ4 sharesLinkZ4 sharesLinkZ4_refl sharesLinkZ4_symm
   adjInZ4 IsLinkConnectedZ4 exp_one_le_four polymerRatio_diff_le_metric)
noncomputable section

/-! ### 1. Two-Sided 8-Hyperplane Boundary Distance & Connected Diameter Bound -/

def plaqLowerCoord (p : PlaqZ4) (ρ : Fin 4) : ℤ := p.2 ρ
def plaqUpperCoord (p : PlaqZ4) (ρ : Fin 4) : ℤ := p.2 ρ + if ρ = p.1.1.1 ∨ ρ = p.1.1.2 then 1 else 0

/-- Signed minimum distance from plaquette `p` to all 8 boundary hyperplanes of `[lo, lo + L]`. -/
def plaqMarginBox (lo : SiteZ4) (L : Fin 4 → ℕ) (p : PlaqZ4) : ℤ :=
  (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty fun ρ =>
    min (plaqLowerCoord p ρ - lo ρ) (lo ρ + (L ρ : ℤ) - plaqUpperCoord p ρ)

lemma le_plaqMarginBox_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {p : PlaqZ4} {m : ℤ} :
    m ≤ plaqMarginBox lo L p ↔
      ∀ ρ : Fin 4, m ≤ plaqLowerCoord p ρ - lo ρ ∧ m ≤ lo ρ + (L ρ : ℤ) - plaqUpperCoord p ρ := by
  simp [plaqMarginBox, Finset.le_inf'_iff]

lemma mem_boxPlaqsZ4_iff_margin_nonneg {lo : SiteZ4} {L : Fin 4 → ℕ} {p : PlaqZ4} :
    p ∈ boxPlaqsZ4 lo L ↔ 0 ≤ plaqMarginBox lo L p := by
  rw [mem_boxPlaqsZ4_iff, le_plaqMarginBox_iff]; constructor
  · rintro ⟨hlo, hhi, h1, h2⟩ ρ; refine ⟨by unfold plaqLowerCoord; linarith [hlo ρ], ?_⟩
    unfold plaqUpperCoord; split_ifs with h
    · rcases h with rfl | rfl <;> omega
    · have := hhi ρ; omega
  · intro h
    refine ⟨fun ρ => by have := (h ρ).1; unfold plaqLowerCoord at this; omega,
      fun ρ => by have := (h ρ).2; unfold plaqUpperCoord at this; split_ifs at this <;> omega,
      by have := (h p.1.1.1).2; unfold plaqUpperCoord at this; simp at this; omega,
      by have := (h p.1.1.2).2; unfold plaqUpperCoord at this; simp at this; omega⟩

private lemma edge_lower_upper_bounds {p : PlaqZ4} {e : LinkZ4} (he : e ∈ plaqEdgesZ4 p) (ρ : Fin 4) :
    plaqLowerCoord p ρ ≤ e.2 ρ ∧ e.2 ρ ≤ plaqLowerCoord p ρ + 1 ∧
      plaqUpperCoord p ρ - 1 ≤ e.2 ρ + (if ρ = e.1 then 1 else 0) ∧
      e.2 ρ + (if ρ = e.1 then 1 else 0) ≤ plaqUpperCoord p ρ := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hne : μ ≠ ν := ne_of_lt hlt
  simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;>
    simp [plaqLowerCoord, plaqUpperCoord, stepZ4, h1, h2, hne, hne.symm]

lemma plaqMarginBox_le_add_one_of_sharesLink (lo : SiteZ4) (L : Fin 4 → ℕ) {p q : PlaqZ4}
    (h : sharesLinkZ4 p q) : plaqMarginBox lo L p ≤ plaqMarginBox lo L q + 1 := by
  rcases h with ⟨e, hep, heq⟩
  rw [← sub_le_iff_le_add, le_plaqMarginBox_iff]; intro ρ
  have hp := edge_lower_upper_bounds hep ρ; have hq := edge_lower_upper_bounds heq ρ
  have hL : plaqMarginBox lo L p ≤ min (plaqLowerCoord p ρ - lo ρ) (lo ρ + (L ρ : ℤ) - plaqUpperCoord p ρ) :=
    Finset.inf'_le _ (Finset.mem_univ ρ)
  have h1 := le_trans hL (min_le_left _ _); have h2 := le_trans hL (min_le_right _ _)
  exact ⟨by omega, by omega⟩

private lemma plaqMarginBox_le_of_reach_in (lo : SiteZ4) (L : Fin 4 → ℕ) :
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
    have hn2 : 2 ≤ n := by have : 1 ≤ (S.erase p).card := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hp; omega
    have := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq
    have := plaqMarginBox_le_add_one_of_sharesLink lo L hpr; omega

def polyMarginBox (lo : SiteZ4) (L : Fin 4 → ℕ) (γ : PolymerSU2Z4) : ℤ :=
  γ.plaqs.inf' γ.nonempty (plaqMarginBox lo L)

/-- Two-sided 8-hyperplane boundary distance of polymer `γ` inside `[lo, lo + L]`. -/
def polyDistBox (lo : SiteZ4) (L : Fin 4 → ℕ) (γ : PolymerSU2Z4) : ℕ :=
  (polyMarginBox lo L γ + 1).toNat

lemma polyMarginBox_le_of_incompat (lo : SiteZ4) (L : Fin 4 → ℕ) {γ γ' : PolymerSU2Z4}
    (h : incompatSU2Z4 γ γ') : polyMarginBox lo L γ ≤ polyMarginBox lo L γ' + (γ'.plaqs.card : ℤ) := by
  rcases h with ⟨p, hp, p', hp', hSh⟩
  rw [← sub_le_iff_le_add]; change _ ≤ γ'.plaqs.inf' γ'.nonempty (plaqMarginBox lo L)
  rw [Finset.le_inf'_iff]; intro q' hq'
  have h1 : polyMarginBox lo L γ ≤ plaqMarginBox lo L p := Finset.inf'_le _ hp
  have h2 := plaqMarginBox_le_add_one_of_sharesLink lo L hSh
  have h3 := plaqMarginBox_le_of_reach_in lo L γ'.plaqs.card γ'.plaqs rfl hp' (γ'.connected p' hp' q' hq')
  have h4 : 1 ≤ γ'.plaqs.card := Finset.card_pos.mpr γ'.nonempty; omega

lemma polyDistBox_eq_zero_of_not_mem (lo : SiteZ4) (L : Fin 4 → ℕ) {γ : PolymerSU2Z4}
    (hNot : γ ∉ boxPolymersSU2 lo L) : polyDistBox lo L γ = 0 := by
  rw [mem_boxPolymersSU2_iff, Finset.not_subset] at hNot
  rcases hNot with ⟨p, hpγ, hpNot⟩
  have hlt : plaqMarginBox lo L p < 0 := by
    by_contra hGe; push Not at hGe; exact hpNot (mem_boxPlaqsZ4_iff_margin_nonneg.mpr hGe)
  have hle : polyMarginBox lo L γ ≤ plaqMarginBox lo L p := Finset.inf'_le _ hpγ
  unfold polyDistBox; omega

lemma polyDistBox_tri (lo : SiteZ4) (L : Fin 4 → ℕ) {γ γ' : PolymerSU2Z4}
    (hInc : incompatSU2Z4 γ γ') : polyDistBox lo L γ ≤ polyDistBox lo L γ' + γ'.plaqs.card := by
  have := polyMarginBox_le_of_incompat lo L hInc; unfold polyDistBox; omega

/-! ### 2. Loop Margin, Cluster Stabilization, and Exponential Boundary-Sensitivity Decay -/

/-- Loop `[v₀ 0, v₀ 0 + R] × {v₀ 1} × {v₀ 2} × [v₀ 3, v₀ 3 + T]` sits at margin `≥ d` from all 8 faces of `[lo, lo + L]`. -/
def LoopHasMargin (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T d : ℕ) : Prop :=
  lo 0 + (d : ℤ) ≤ v₀ 0 ∧ v₀ 0 + (R : ℤ) + (d : ℤ) ≤ lo 0 + (L 0 : ℤ) ∧
  lo 1 + (d : ℤ) ≤ v₀ 1 ∧ v₀ 1 + (d : ℤ) ≤ lo 1 + (L 1 : ℤ) ∧
  lo 2 + (d : ℤ) ≤ v₀ 2 ∧ v₀ 2 + (d : ℤ) ≤ lo 2 + (L 2 : ℤ) ∧
  lo 3 + (d : ℤ) ≤ v₀ 3 ∧ v₀ 3 + (T : ℤ) + (d : ℤ) ≤ lo 3 + (L 3 : ℤ)

lemma loopFitsInBox_of_margin {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T d : ℕ}
    (h : LoopHasMargin lo L v₀ R T d) : LoopFitsInBox lo L v₀ R T := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma loopHasMargin_mono {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T d d' : ℕ}
    (hd : d' ≤ d) (h : LoopHasMargin lo L v₀ R T d) : LoopHasMargin lo L v₀ R T d' := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma plaqMarginBox_of_mem_rectLoopEdges {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T d : ℕ}
    (hM : LoopHasMargin lo L v₀ R T d) {e : LinkZ4} (he : e ∈ rectLoopEdgesZ4 v₀ R T)
    {p : PlaqZ4} (hep : e ∈ plaqEdgesZ4 p) : (d : ℤ) - 1 ≤ plaqMarginBox lo L p := by
  rw [le_plaqMarginBox_iff]; intro ρ
  have hb := edge_lower_upper_bounds hep ρ
  simp only [rectLoopEdgesZ4, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hE : lo ρ + (d : ℤ) ≤ e.2 ρ ∧ e.2 ρ + (if ρ = e.1 then 1 else 0) ≤ lo ρ + (L ρ : ℤ) - (d : ℤ) := by
    rcases he with (((⟨x, rfl⟩ | ⟨t, rfl⟩) | ⟨x, rfl⟩) | ⟨t, rfl⟩) <;>
      fin_cases ρ <;> simp [rectLink0Z4, rectLink3Z4, site03Z4] <;> omega
  exact ⟨by omega, by omega⟩

lemma bdryCluster_margin_of_card_le {lo lo₂ : SiteZ4} {L L₂ : Fin 4 → ℕ} {v₀ : SiteZ4} {R T d M : ℕ}
    (hM : LoopHasMargin lo L v₀ R T d) {C₀ : Finset PlaqZ4}
    (hC₀ : C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 lo₂ L₂) (rectLoopEdgesZ4 v₀ R T)) (hCard : C₀.card ≤ M) :
    ∀ q ∈ C₀, (d : ℤ) - (M : ℤ) ≤ plaqMarginBox lo L q := fun q hq => by
  rcases (mem_bdryClustersZ4_iff.mp hC₀).2 q hq with ⟨p, hp, ⟨e, heB, hep⟩, hPath⟩
  have h1 := plaqMarginBox_of_mem_rectLoopEdges hM heB hep
  have h2 := plaqMarginBox_le_of_reach_in lo L C₀.card C₀ rfl hp hPath
  have h3 : 1 ≤ C₀.card := Finset.card_pos.mpr ⟨q, hq⟩; omega

/-- Reference box of margin `M` around `(v₀, R, T)` containing all boundary clusters of size `≤ M`. -/
def refBox (v₀ : SiteZ4) (R T M : ℕ) : BoxZ4 :=
  ⟨fun ρ => v₀ ρ - (M : ℤ), fun | ⟨0, _⟩ => R + 2 * M | ⟨1, _⟩ => 2 * M | ⟨2, _⟩ => 2 * M | ⟨3, _⟩ => T + 2 * M⟩

lemma refBox_hasMargin (v₀ : SiteZ4) (R T M : ℕ) :
    LoopHasMargin (refBox v₀ R T M).lo (refBox v₀ R T M).L v₀ R T M := by
  unfold LoopHasMargin refBox; dsimp; omega

def smallBdryClusters (v₀ : SiteZ4) (R T M : ℕ) : Finset (Finset PlaqZ4) := by
  classical exact (bdryClustersZ4 (boxPlaqsZ4 (refBox v₀ R T M).lo (refBox v₀ R T M).L) (rectLoopEdgesZ4 v₀ R T)).filter (fun S => S.card ≤ M)

lemma small_bdryClustersZ4_eq {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T M : ℕ}
    (hM : LoopHasMargin lo L v₀ R T M) :
    (bdryClustersZ4 (boxPlaqsZ4 lo L) (rectLoopEdgesZ4 v₀ R T)).filter (fun S => S.card ≤ M) =
      smallBdryClusters v₀ R T M := by
  classical
  ext C₀; simp only [smallBdryClusters, Finset.mem_filter, mem_bdryClustersZ4_iff]; constructor
  · rintro ⟨⟨hSub, hReach⟩, hCard⟩
    refine ⟨⟨fun q hq => mem_boxPlaqsZ4_iff_margin_nonneg.mpr ?_, hReach⟩, hCard⟩
    have := bdryCluster_margin_of_card_le (refBox_hasMargin v₀ R T M)
      (mem_bdryClustersZ4_iff.mpr ⟨hSub, hReach⟩) hCard q hq; omega
  · rintro ⟨⟨hSub, hReach⟩, hCard⟩
    refine ⟨⟨fun q hq => mem_boxPlaqsZ4_iff_margin_nonneg.mpr ?_, hReach⟩, hCard⟩
    have := bdryCluster_margin_of_card_le hM (mem_bdryClustersZ4_iff.mpr ⟨hSub, hReach⟩) hCard q hq; omega

private lemma exp_sub_one_le_mul_exp'' (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma forbidden_ratio_diff_piece1 {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} {v₀ : SiteZ4} {R T D : ℕ}
    (hSubBox : BoxSubset lo₁ L₁ lo₂ L₂) {C₀ : Finset PlaqZ4} {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1)
    (hPolyMargin : ∀ γ ∈ forbiddenPolymersZ4 (boxPolymersSU2 lo₂ L₂) (rectLoopEdgesZ4 v₀ R T) C₀,
      (D : ℤ) ≤ polyMarginBox lo₁ L₁ γ + (γ.plaqs.card : ℤ)) :
    let B_e := rectLoopEdgesZ4 v₀ R T
    let A := boxPolymersSU2 lo₁ L₁
    let B := boxPolymersSU2 lo₂ L₂
    let TA := forbiddenPolymersZ4 A B_e C₀
    let TB := forbiddenPolymersZ4 B B_e C₀
    ‖polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (B \ TB) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) B -
      polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) B‖ ≤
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
  have hEsub : E ⊆ B \ TA := fun γ hγ => Finset.mem_sdiff.mpr ⟨(mem_forbiddenPolymersZ4_iff.mp (Finset.mem_sdiff.mp hγ).1).1, fun hTA => (Finset.mem_sdiff.mp hγ).2 (hTAsubA hTA)⟩
  have hKPB := (koteckyPreissDecayCond_su2_z4 (boxPlaqsZ4 lo₂ L₂) hβ hSmall3).toKoteckyPreissCond
  have hSumTB : ∑ γ ∈ TB, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ K :=
    sum_forbiddenPolymersZ4_le (boxPlaqsZ4 lo₂ L₂) B_e C₀ hβ hSmall3
  have hEq : B \ TB = (B \ TA) \ E := by
    rw [← hUnionT]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
  have hneBTA := polymerZ_ne_zero incompatSU2Z4_refl incompatSU2Z4_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
  set zBTB := polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (B \ TB)
  set zBTA := polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (B \ TA); set zB := polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) B
  rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
    show zBTB = polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) ((B \ TA) \ E) by simp only [zBTB, hEq]]
  have hR1 : ‖zBTA / zB‖ ≤ Real.exp (∑ γ ∈ TA, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) :=
    polymerZ_sdiff_ratio_le incompatSU2Z4_refl incompatSU2Z4_symm hKPB (hTAsubA.trans hAB)
  have hR2 : ‖polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) ((B \ TA) \ E) / zBTA - 1‖ ≤
      (∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) * Real.exp (∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) :=
    (polymerZ_sdiff_ratio_sub_one_le incompatSU2Z4_refl incompatSU2Z4_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans
      (exp_sub_one_le_mul_exp'' (∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)))
  have hSumE : ∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ) ≤ K * Real.exp (-(D : ℝ)) := by
    calc _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
          have hZero := polyDistBox_eq_zero_of_not_mem lo₁ L₁ (Finset.mem_sdiff.mp hγ).2
          have hPM := hPolyMargin γ (Finset.mem_sdiff.mp hγ).1
          have hCardGe : D ≤ γ.plaqs.card := by unfold polyDistBox at hZero; omega
          have hExpLe : Real.exp (aSU2 γ) ≤ Real.exp (-(D : ℝ)) * Real.exp (aSU2 γ + bSU2 γ) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold bSU2
            have : (D : ℝ) ≤ (γ.plaqs.card : ℝ) := by exact_mod_cast hCardGe
            linarith
          exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
      _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TB, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ ≤ K * Real.exp (-(D : ℝ)) := by nlinarith [Real.exp_pos (-(D : ℝ))]
  have hExpTB : Real.exp (∑ γ ∈ TA, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) *
      Real.exp (∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) ≤ Real.exp K := by
    rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]
    exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
  calc ‖zBTA / zB‖ * ‖polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) ((B \ TA) \ E) / zBTA - 1‖
      ≤ Real.exp (∑ γ ∈ TA, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) *
          ((∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) * Real.exp (∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ))) :=
        mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    _ = (∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) *
          (Real.exp (∑ γ ∈ TA, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) * Real.exp (∑ γ ∈ E, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ))) := by ring
    _ ≤ (K * Real.exp (-(D : ℝ))) * Real.exp K := mul_le_mul hSumE hExpTB (by positivity) (by positivity)
    _ = K * Real.exp K * Real.exp (-(D : ℝ)) := by ring

/-- **Exponential Boundary-Sensitivity Decay** for `SU(2)` forbidden-polymer ratios on nested boxes
when loop `(v₀, R, T)` and cluster `C₀` (`|C₀| ≤ M`) sit at margin `≥ M + D` inside `[lo₁, lo₁ + L₁]`. -/
theorem forbidden_ratio_diff_le_margin {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} {v₀ : SiteZ4} {R T M D : ℕ}
    (hSubBox : BoxSubset lo₁ L₁ lo₂ L₂) (hM : LoopHasMargin lo₁ L₁ v₀ R T (M + D))
    {C₀ : Finset PlaqZ4} (hC₀ : C₀ ∈ smallBdryClusters v₀ R T M) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ‖polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo₂ L₂ \ forbiddenPolymersZ4 (boxPolymersSU2 lo₂ L₂) (rectLoopEdgesZ4 v₀ R T) C₀) /
       polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo₂ L₂) -
     polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo₁ L₁ \ forbiddenPolymersZ4 (boxPolymersSU2 lo₁ L₁) (rectLoopEdgesZ4 v₀ R T) C₀) /
       polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo₁ L₁)‖ ≤
      3 * (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)) *
        Real.exp (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ)) := by
  classical
  set B_e := rectLoopEdgesZ4 v₀ R T; set A := boxPolymersSU2 lo₁ L₁; set B := boxPolymersSU2 lo₂ L₂
  set TA := forbiddenPolymersZ4 A B_e C₀; set TB := forbiddenPolymersZ4 B B_e C₀
  have hAB : A ⊆ B := boxPolymersSU2_mono hSubBox
  have hTATB : TA ⊆ TB := fun γ hγ => mem_forbiddenPolymersZ4_iff.mpr ⟨hAB (mem_forbiddenPolymersZ4_iff.mp hγ).1, (mem_forbiddenPolymersZ4_iff.mp hγ).2⟩
  have hTAsubA : TA ⊆ A := forbiddenPolymersZ4_subset A B_e C₀
  have hDecB : KoteckyPreissDecayCond incompatSU2Z4 (polymerActivitySU2Z4C β) aSU2 bSU2 B :=
    koteckyPreissDecayCond_su2_z4 (boxPlaqsZ4 lo₂ L₂) hβ hSmall3
  set K : ℝ := (B_e.card : ℝ) + (C₀.card : ℝ)
  have hSumTB : ∑ γ ∈ TB, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ K :=
    sum_forbiddenPolymersZ4_le (boxPlaqsZ4 lo₂ L₂) B_e C₀ hβ hSmall3
  have hSumTAx : ∑ γ ∈ TA, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ) ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
      ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
  have hC₀Mem : C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 (refBox v₀ R T M).lo (refBox v₀ R T M).L) B_e ∧ C₀.card ≤ M := by
    simpa [smallBdryClusters] using hC₀
  have hPolyMargin : ∀ γ ∈ TB, (D : ℤ) ≤ polyMarginBox lo₁ L₁ γ + (γ.plaqs.card : ℤ) := fun γ hγ => by
    rcases (mem_forbiddenPolymersZ4_iff.mp hγ).2 with ⟨p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · have hpM : (D : ℤ) - 1 ≤ plaqMarginBox lo₁ L₁ p := by
        have := plaqMarginBox_of_mem_rectLoopEdges hM heB hep; omega
      rw [← sub_le_iff_le_add]; change _ ≤ γ.plaqs.inf' γ.nonempty (plaqMarginBox lo₁ L₁)
      rw [Finset.le_inf'_iff]; intro r hr
      have := plaqMarginBox_le_of_reach_in lo₁ L₁ γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
      have : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty; omega
    · have hqM : (D : ℤ) ≤ plaqMarginBox lo₁ L₁ q := by
        have := bdryCluster_margin_of_card_le hM hC₀Mem.1 hC₀Mem.2 q hqC; omega
      have hpM : (D : ℤ) - 1 ≤ plaqMarginBox lo₁ L₁ p := by
        have := plaqMarginBox_le_add_one_of_sharesLink lo₁ L₁ (sharesLinkZ4_symm hSh); omega
      rw [← sub_le_iff_le_add]; change _ ≤ γ.plaqs.inf' γ.nonempty (plaqMarginBox lo₁ L₁)
      rw [Finset.le_inf'_iff]; intro r hr
      have := plaqMarginBox_le_of_reach_in lo₁ L₁ γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
      have : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty; omega
  have hPiece1 := forbidden_ratio_diff_piece1 hSubBox hβ hSmall3 hPolyMargin
  have hPiece2 : ‖polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) B -
      polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (A \ TA) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) A‖ ≤ 2 * K * Real.exp K * Real.exp (-(D : ℝ)) := by
    have hMet := polymerRatio_diff_le_metric incompatSU2Z4_refl incompatSU2Z4_symm (size := fun γ => γ.plaqs.card) (dist := polyDistBox lo₁ L₁) (δ := 1) (by norm_num)
      hAB hTAsubA hDecB (fun γ _ => Finset.card_pos.mpr γ.nonempty) (fun γ _ => by unfold aSU2 bSU2; linarith)
      (fun γ hγ => polyDistBox_eq_zero_of_not_mem lo₁ L₁ (Finset.mem_sdiff.mp hγ).2) (fun γ _ γ' _ hInc => polyDistBox_tri lo₁ L₁ hInc)
    have hSumW : ∑ γ ∈ TA, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ) * (1 + aSU2 γ) * Real.exp (-(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ)) ≤ K * Real.exp (-(D : ℝ)) := by
      calc _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TA, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hPM := hPolyMargin γ (hTATB hγ)
            have hD : D ≤ polyDistBox lo₁ L₁ γ + γ.plaqs.card := by unfold polyDistBox; omega
            have h1 : (1 + aSU2 γ) * Real.exp (-(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ)) ≤ Real.exp (-(D : ℝ)) * Real.exp (bSU2 γ) := by
              have hle : aSU2 γ + -(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ) ≤ -(D : ℝ) + bSU2 γ := by
                unfold aSU2 bSU2; have : (D : ℝ) ≤ (polyDistBox lo₁ L₁ γ : ℝ) + (γ.plaqs.card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (aSU2 γ)] : 1 + aSU2 γ ≤ Real.exp (aSU2 γ)) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans
                (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ) * ((1 + aSU2 γ) * Real.exp (-(1 : ℝ) * (polyDistBox lo₁ L₁ γ : ℝ))) := by ring
              _ ≤ ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ) * (Real.exp (-(D : ℝ)) * Real.exp (bSU2 γ)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(D : ℝ)) * (‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TB, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ K * Real.exp (-(D : ℝ)) := by nlinarith [Real.exp_pos (-(D : ℝ))]
    have hK0 : 0 ≤ K := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ 2 * (K * Real.exp (-(D : ℝ))) * Real.exp K :=
          hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) (Real.exp_le_exp.mpr hSumTAx)
            (Real.exp_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hK0 (Real.exp_nonneg _))))
      _ = 2 * K * Real.exp K * Real.exp (-(D : ℝ)) := by ring
  set x := polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (B \ TB) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) B
  set y := polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) B
  set w := polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (A \ TA) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) A
  have hTri : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by rw [show x - w = (x - y) + (y - w) by ring]; exact norm_add_le _ _
  linarith

def headConst (v₀ : SiteZ4) (R T M : ℕ) (β : ℝ) : ℝ :=
  ∑ C₀ ∈ smallBdryClusters v₀ R T M, |wilsonClusterIntZ4 v₀ R T β C₀| *
    (3 * (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)) * Real.exp (((rectLoopEdgesZ4 v₀ R T).card : ℝ) + (C₀.card : ℝ)))

/-- General nested-box comparison bound for `wilsonRectBulkSU2` at margin `M + D`. -/
theorem wilsonRectBulkSU2_diff_le_of_margin {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} {v₀ : SiteZ4} {R T M D : ℕ}
    (hSubBox : BoxSubset lo₁ L₁ lo₂ L₂) (hM : LoopHasMargin lo₁ L₁ v₀ R T (M + D)) {β : ℝ} (hW : InBulkWindow β) :
    |wilsonRectBulkSU2 lo₂ L₂ v₀ R T β - wilsonRectBulkSU2 lo₁ L₁ v₀ R T β| ≤
      headConst v₀ R T M β * Real.exp (-(D : ℝ)) +
        4 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) := by
  classical
  have hM1 : LoopHasMargin lo₁ L₁ v₀ R T M := loopHasMargin_mono (Nat.le_add_right M D) hM
  have hM2 : LoopHasMargin lo₂ L₂ v₀ R T M := by
    rcases hM1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have b0 := hSubBox 0; have b1 := hSubBox 1; have b2 := hSubBox 2; have b3 := hSubBox 3
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hFit1 := loopFitsInBox_of_margin hM1; have hFit2 := loopFitsInBox_of_margin hM2
  set B_e := rectLoopEdgesZ4 v₀ R T
  let term (lo : SiteZ4) (L : Fin 4 → ℕ) (C₀ : Finset PlaqZ4) : ℂ :=
    (wilsonClusterIntZ4 v₀ R T β C₀ : ℂ) * (polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) B_e C₀) /
      polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo L))
  have hSplit : ∀ (lo : SiteZ4) (L : Fin 4 → ℕ), LoopHasMargin lo L v₀ R T M →
      ((wilsonRectBulkSU2 lo L v₀ R T β : ℝ) : ℂ) = (∑ C₀ ∈ smallBdryClusters v₀ R T M, term lo L C₀) +
        ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo L) B_e).filter (fun S => M + 1 ≤ S.card), term lo L C₀ := fun lo L hML => by
    rw [wilsonRectBulkSU2_eq_polymer_sum (loopFitsInBox_of_margin hML) β,
      ← Finset.sum_filter_add_sum_filter_not (bdryClustersZ4 (boxPlaqsZ4 lo L) B_e) (fun S => S.card ≤ M),
      small_bdryClustersZ4_eq hML]
    congr 1; refine Finset.sum_congr (by ext S; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega) fun _ _ => rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hSplit lo₂ L₂ hM2, hSplit lo₁ L₁ hM1]
  set H₂ := ∑ C₀ ∈ smallBdryClusters v₀ R T M, term lo₂ L₂ C₀
  set H₁ := ∑ C₀ ∈ smallBdryClusters v₀ R T M, term lo₁ L₁ C₀
  set T₂ := ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo₂ L₂) B_e).filter (fun S => M + 1 ≤ S.card), term lo₂ L₂ C₀
  set T₁ := ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo₁ L₁) B_e).filter (fun S => M + 1 ≤ S.card), term lo₁ L₁ C₀
  have hT₂ : ‖T₂‖ ≤ 2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) :=
    (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_le lo₂ L₂ v₀ R T (M + 1) hW)
  have hT₁ : ‖T₁‖ ≤ 2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) :=
    (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_le lo₁ L₁ v₀ R T (M + 1) hW)
  have hH : ‖H₂ - H₁‖ ≤ headConst v₀ R T M β * Real.exp (-(D : ℝ)) := by
    rw [show H₂ - H₁ = ∑ C₀ ∈ smallBdryClusters v₀ R T M, (term lo₂ L₂ C₀ - term lo₁ L₁ C₀) by simp only [H₂, H₁, Finset.sum_sub_distrib]]
    calc _ ≤ ∑ C₀ ∈ smallBdryClusters v₀ R T M, ‖term lo₂ L₂ C₀ - term lo₁ L₁ C₀‖ := norm_sum_le _ _
      _ ≤ ∑ C₀ ∈ smallBdryClusters v₀ R T M, |wilsonClusterIntZ4 v₀ R T β C₀| *
            (3 * ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ))) :=
          Finset.sum_le_sum fun C₀ hC₀ => by
            simp only [term, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (forbidden_ratio_diff_le_margin hSubBox hM hC₀ hW.1.le (kp_small3_of_bulkWindow hW)) (abs_nonneg _)
      _ = headConst v₀ R T M β * Real.exp (-(D : ℝ)) := by unfold headConst; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [show H₂ + T₂ - (H₁ + T₁) = (H₂ - H₁) + T₂ - T₁ by ring]
  have hTri : ‖(H₂ - H₁) + T₂ - T₁‖ ≤ ‖H₂ - H₁‖ + ‖T₂‖ + ‖T₁‖ := (norm_sub_le _ _).trans (by linarith [norm_add_le (H₂ - H₁) T₂])
  linarith

/-! ### 3. Infinite-Volume Limit, Arbitrary Exhaustion Independence, and Translation Invariance -/

private lemma exists_MD_of_eps (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) {ε : ℝ} (hε : 0 < ε) :
    ∃ M D : ℕ, 4 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) < ε / 2 ∧
      headConst v₀ R T M β * Real.exp (-(D : ℝ)) < ε / 2 := by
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
  have hHeadLim : Tendsto (fun D : ℕ => headConst v₀ R T M β * Real.exp (-(D : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using hExp0.const_mul (headConst v₀ R T M β)
  obtain ⟨D, hD⟩ := ((tendsto_order.mp hHeadLim).2 (ε / 2) (by linarith)).exists
  exact ⟨M, D, hM, hD⟩

lemma centeredBox_hasMargin (v₀ : SiteZ4) (R T d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, LoopHasMargin (centeredBox n).lo (centeredBox n).L v₀ R T d := by
  let N : ℕ := (Finset.univ.sup fun ρ : Fin 4 => (v₀ ρ).natAbs) + R + T + d
  refine ⟨N, fun n hn => ?_⟩
  have hAbs : ∀ ρ : Fin 4, (v₀ ρ).natAbs ≤ N - R - T - d := fun ρ => by
    have := Finset.le_sup (f := fun ρ : Fin 4 => (v₀ ρ).natAbs) (Finset.mem_univ ρ); omega
  have h0 := hAbs 0; have h1 := hAbs 1; have h2 := hAbs 2; have h3 := hAbs 3
  unfold LoopHasMargin centeredBox; dsimp; omega

/-- **Cauchy Property** along centered cubes `[-n, n]⁴` for every loop `(v₀, R, T)` in `InBulkWindow β`. -/
theorem cauchySeq_wilsonRectBulkSU2_centeredBox (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    CauchySeq (fun n : ℕ => wilsonRectBulkSU2 (centeredBox n).lo (centeredBox n).L v₀ R T β) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨M, D, hTail, hHead⟩ := exists_MD_of_eps v₀ R T hW hε
  obtain ⟨N, hN⟩ := centeredBox_hasMargin v₀ R T (M + D)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hStep : ∀ {u v : ℕ}, N ≤ u → u ≤ v →
      dist (wilsonRectBulkSU2 (centeredBox v).lo (centeredBox v).L v₀ R T β)
           (wilsonRectBulkSU2 (centeredBox u).lo (centeredBox u).L v₀ R T β) < ε := fun hu huv => by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (wilsonRectBulkSU2_diff_le_of_margin (centeredBox_subset huv) (hN _ hu) hW)
      ((add_lt_add hHead hTail).trans_eq (add_halves ε))
  rcases le_total n m with hnm | hmn; exact hStep hn hnm; rw [dist_comm]; exact hStep hm hmn

/-- The coupled 4D non-Abelian `SU(2)` bulk infinite-volume Wilson-loop expectation on `ℤ⁴`. -/
def wilsonRectBulkLimitSU2 (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => wilsonRectBulkSU2 (centeredBox n).lo (centeredBox n).L v₀ R T β)

/-- **Existence of the Coupled 4D Non-Abelian `SU(2)` Bulk Infinite-Volume Limit** along centered cubes `[-n, n]⁴`. -/
theorem tendsto_wilsonRectBulkSU2_centeredBox (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    Tendsto (fun n : ℕ => wilsonRectBulkSU2 (centeredBox n).lo (centeredBox n).L v₀ R T β)
      atTop (nhds (wilsonRectBulkLimitSU2 v₀ R T β)) := by
  obtain ⟨W, hWlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_wilsonRectBulkSU2_centeredBox v₀ R T hW)
  rwa [wilsonRectBulkLimitSU2, hWlim.limUnder_eq]

/-- **Strict Infinite-Volume Area Law** for coupled 4D non-Abelian `SU(2)` Yang–Mills on `ℤ⁴`. -/
theorem wilsonRectBulkLimitSU2_area_law (v₀ : SiteZ4) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    {β : ℝ} (hW : InBulkWindow β) :
    |wilsonRectBulkLimitSU2 v₀ R T β| ≤ Real.exp (-su2BulkStringTension β * ((R * T : ℕ) : ℝ)) :=
  le_of_tendsto (tendsto_wilsonRectBulkSU2_centeredBox v₀ R T hW).abs
    (Eventually.of_forall fun _ => wilsonRectBulkSU2_area_law_uniform hW _ _ v₀ R T hR1 hT1)

/-- An arbitrary sequence of finite 4D boxes `(lo_k, L_k)` exhausting `ℤ⁴` in all 8 directions. -/
def IsBoxExhaustion (lo : ℕ → SiteZ4) (L : ℕ → Fin 4 → ℕ) : Prop :=
  (∀ μ : Fin 4, Tendsto (fun k => lo k μ) atTop atBot) ∧
    (∀ μ : Fin 4, Tendsto (fun k => lo k μ + (L k μ : ℤ)) atTop atTop)

/-- **Arbitrary Box-Exhaustion Independence:** Every exhaustion `(lo_k, L_k)` of `ℤ⁴` converges to
the exact same bulk limit `wilsonRectBulkLimitSU2 v₀ R T β`. -/
theorem tendsto_wilsonRectBulkSU2_arbitrary_exhaustion {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    Tendsto (fun k : ℕ => wilsonRectBulkSU2 (lo k) (L k) v₀ R T β)
      atTop (nhds (wilsonRectBulkLimitSU2 v₀ R T β)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, D, hTail, hHead⟩ := exists_MD_of_eps v₀ R T hW (show 0 < ε / 3 by linarith)
  obtain ⟨N₁, hN₁⟩ := centeredBox_hasMargin v₀ R T (M + D)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_wilsonRectBulkSU2_centeredBox v₀ R T hW) (ε / 3) (by linarith)
  set N := max N₁ N₂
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
  let Kbig : ℕ := max N (Finset.univ.sup fun ρ : Fin 4 => (lo k ρ).natAbs + L k ρ)
  have hSubK : BoxSubset (lo k) (L k) (centeredBox Kbig).lo (centeredBox Kbig).L := fun ρ => by
    have hρ : (lo k ρ).natAbs + L k ρ ≤ Kbig := le_trans (Finset.le_sup (f := fun ρ : Fin 4 => (lo k ρ).natAbs + L k ρ) (Finset.mem_univ ρ)) (le_max_right _ _)
    simp only [centeredBox]; omega
  have hSubN : BoxSubset (centeredBox N).lo (centeredBox N).L (centeredBox Kbig).lo (centeredBox Kbig).L :=
    centeredBox_subset (le_max_left _ _)
  have h1 : |wilsonRectBulkSU2 (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β - wilsonRectBulkSU2 (lo k) (L k) v₀ R T β| < ε / 3 :=
    lt_of_le_of_lt (wilsonRectBulkSU2_diff_le_of_margin hSubK (hK₀ k hk) hW) (by linarith)
  have h2 : |wilsonRectBulkSU2 (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β - wilsonRectBulkSU2 (centeredBox N).lo (centeredBox N).L v₀ R T β| < ε / 3 :=
    lt_of_le_of_lt (wilsonRectBulkSU2_diff_le_of_margin hSubN (hN₁ N (le_max_left _ _)) hW) (by linarith)
  have h3 : |wilsonRectBulkSU2 (centeredBox N).lo (centeredBox N).L v₀ R T β - wilsonRectBulkLimitSU2 v₀ R T β| < ε / 3 := by
    simpa [Real.dist_eq] using hN₂ N (le_max_right _ _)
  rw [Real.dist_eq]; linarith [abs_sub_le (wilsonRectBulkSU2 (lo k) (L k) v₀ R T β) (wilsonRectBulkSU2 (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β) (wilsonRectBulkLimitSU2 v₀ R T β),
    abs_sub_le (wilsonRectBulkSU2 (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β) (wilsonRectBulkSU2 (centeredBox N).lo (centeredBox N).L v₀ R T β) (wilsonRectBulkLimitSU2 v₀ R T β),
    abs_sub_comm (wilsonRectBulkSU2 (lo k) (L k) v₀ R T β) (wilsonRectBulkSU2 (centeredBox Kbig).lo (centeredBox Kbig).L v₀ R T β)]

/-- **Exact Bulk `ℤ⁴` Translation Invariance:** `wilsonRectBulkLimitSU2 v₀ R T β` is independent of `v₀ : SiteZ4`. -/
theorem wilsonRectBulkLimitSU2_translation_invariant (v₀ v₁ : SiteZ4) (R T : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    wilsonRectBulkLimitSU2 v₀ R T β = wilsonRectBulkLimitSU2 v₁ R T β := by
  suffices hZero : ∀ v : SiteZ4, wilsonRectBulkLimitSU2 v R T β = wilsonRectBulkLimitSU2 0 R T β from
    (hZero v₀).trans (hZero v₁).symm
  intro v
  let lo : ℕ → SiteZ4 := fun n => shiftSiteZ4 v (centeredBox n).lo
  let L : ℕ → Fin 4 → ℕ := fun n => (centeredBox n).L
  have hExh : IsBoxExhaustion lo L := by
    refine ⟨fun μ => ?_, fun μ => ?_⟩
    · rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]; refine ⟨(v μ - b).toNat, fun n hn => ?_⟩
      simp only [lo, shiftSiteZ4, centeredBox]; omega
    · rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]; refine ⟨(b - v μ).toNat, fun n hn => ?_⟩
      simp only [lo, L, shiftSiteZ4, centeredBox]; omega
  have hEq : (fun n : ℕ => wilsonRectBulkSU2 (lo n) (L n) v R T β) =
      fun n : ℕ => wilsonRectBulkSU2 (centeredBox n).lo (centeredBox n).L 0 R T β := funext fun n => by
    have hv : shiftSiteZ4 v 0 = v := funext fun ρ => by simp [shiftSiteZ4]
    conv_lhs => rw [← hv]
    exact wilsonRectBulkSU2_translate (centeredBox n).lo (centeredBox n).L 0 v R T β
  have hLim1 := tendsto_wilsonRectBulkSU2_arbitrary_exhaustion hExh v R T hW
  rw [hEq] at hLim1
  exact tendsto_nhds_unique hLim1 (tendsto_wilsonRectBulkSU2_centeredBox 0 R T hW)

end
end EverythingIsALie.LatticeGauge.SU2D4Bulk
