/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.D4CoupledGapExpansion
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4ThermodynamicAreaLaw

/-!
# Coupled 4D Non-Abelian `SU(2)` Lattice Gauge Theory: Volume-Uniform Mass-Gap Lower Bound

Proves **volume-uniform exponential decay of connected two-plaquette correlations** (a strong-coupling
mass-gap lower bound `m(β) > 0`) for coupled 4D Euclidean `SU(2)` Wilson lattice gauge theory at
nonzero isotropic spatial and temporal coupling `β > 0` across all finite open-boundary boxes
`L : Fin 4 → ℕ`:

1. Two-weight Kotecký–Preiss decay (`koteckyPreissDecayCond_su2_4d`) and size-weighted metric
   boundary-sensitivity decay (`separated_ratio_diff_bound` via `polymerRatio_diff_le_metric`).
2. Volume-uniform exponential decay `connPlaqCorr4D_uniform_exp_decay` in the 4D `ℓ∞` metric
   `plaqDist4D` and its Euclidean-time corollary `connPlaqCorr4D_time_exp_decay` for spatial
   plaquettes at time separation `timeDist4D`.
3. Non-vacuity checks: explicit witness `β₀ > 0` in `InGapWindow`, exact zero-coupling variance
   `connPlaqCorr4D L p p 0 = 1 / 4`, strict variance positivity `0 < connPlaqCorr4D L p p β` for
   all `L, p, β` (including `singlePlaqBox`), and master summary theorem.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4Gap
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 (Plaq4D Link4D plaq4DEdges plaqSharesEdge4D plaqNeighbors4D
  card_plaqNeighbors4D_le_twenty incidentPlaqs4D card_incidentPlaqs4D_le_six mem_incidentPlaqs4D_of_mem_edges)
open EverythingIsALie.LatticeGauge.SU2D4Coupled MeasureTheory
noncomputable section

/-! ### 1. Strong-Coupling Gap Window and Two-Weight Kotecký–Preiss Decay -/

section MassGap

/-- Strong-coupling decay base, coupling window, mass-gap lower bound, and volume-uniform prefactor. -/
def su2GapDecayBase (β : ℝ) : ℝ := (2 : ℝ) ^ 28 * Real.exp 2 * (Real.exp (2 * β) - 1)
def InGapWindow (β : ℝ) : Prop := 0 < β ∧ su2GapDecayBase β < 1
def su2MassGapLowerBound (β : ℝ) : ℝ := -Real.log (su2GapDecayBase β) / 2
def su2GapPrefactor (_β : ℝ) : ℝ := (2 : ℝ) ^ 52 * Real.exp 12

lemma su2GapDecayBase_pos {β : ℝ} (hβ : 0 < β) : 0 < su2GapDecayBase β :=
  mul_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 2 * β)])
theorem su2MassGapLowerBound_pos {β : ℝ} (hW : InGapWindow β) : 0 < su2MassGapLowerBound β := by
  unfold su2MassGapLowerBound; linarith [Real.log_neg (su2GapDecayBase_pos hW.1) hW.2]
theorem su2GapPrefactor_pos (β : ℝ) : 0 < su2GapPrefactor β := by unfold su2GapPrefactor; positivity
/-- Explicit witness `β₀ > 0` inside `InGapWindow` with strictly positive prefactor and mass gap. -/
theorem gapWindow_nonempty : ∃ β₀ : ℝ, InGapWindow β₀ ∧ 0 < su2GapPrefactor β₀ ∧ 0 < su2MassGapLowerBound β₀ := by
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 29 * Real.exp 2)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 29 * Real.exp 2)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : su2GapDecayBase β₀ = 1 / 2 := by
    have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 29 * Real.exp 2)⁻¹ := by
      rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 29 * Real.exp 2)⁻¹) by ring, Real.exp_log (by linarith)]; ring
    unfold su2GapDecayBase; rw [hexp]; have hne : (2 : ℝ) ^ 28 * Real.exp 2 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 29 * Real.exp 2 = 2 * ((2 : ℝ) ^ 28 * Real.exp 2) by ring]; field_simp [hne]
  exact ⟨β₀, ⟨hβ0, by rw [hq]; norm_num⟩, su2GapPrefactor_pos β₀, su2MassGapLowerBound_pos ⟨hβ0, by rw [hq]; norm_num⟩⟩

/-- Volume-uniform two-weight Kotecký–Preiss decay condition for coupled 4D `SU(2)` polymers. -/
theorem koteckyPreissDecayCond_su2_4d (L : Fin 4 → ℕ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp (2 + δ) * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β)
      (fun γ => (γ.card : ℝ)) (fun γ => (1 + δ) * (γ.card : ℝ)) (PolymerBox4D L) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp (2 + δ) * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg (by linarith) (Nat.cast_nonneg _), fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : Plaq4D L,
      ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
        ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ)) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set N := Fintype.card (Plaq4D L)
    have hSub : P₀ ⊆ (Finset.Icc 1 N).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
        mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) (fun m => frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 N,
        ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      calc ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ))
          ≤ ∑ _γ' ∈ frontierClusters4D {q₀} m, ((Real.exp (2 * β) - 1) * Real.exp (2 + δ)) ^ m := Finset.sum_le_sum fun γ' hγ' => by
              rw [← (mem_frontierClusters4D_iff.mp hγ').1, polymerActivity4DC, Complex.norm_real, Real.norm_eq_abs,
                mul_pow, ← Real.exp_nat_mul, show (γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ) = (γ'.card : ℝ) * (2 + δ) by ring]
              exact mul_le_mul_of_nonneg_right (abs_polymerActivity4D_le hβ γ') (Real.exp_nonneg _)
        _ = ((frontierClusters4D {q₀} m).card : ℝ) * ((Real.exp (2 * β) - 1) * Real.exp (2 + δ)) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * ((Real.exp (2 * β) - 1) * Real.exp (2 + δ)) ^ m := mul_le_mul_of_nonneg_right (by
              have hc := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D L)); simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc)
              (pow_nonneg (mul_nonneg he2β (Real.exp_nonneg _)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 N, u ^ m ≤ u / (1 - u) := by
      by_cases hN : 1 ≤ N
      · have hRe : ∑ m ∈ Finset.Icc 1 N, u ^ m = u * ∑ k ∈ Finset.range N, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
            (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le' hu0 hu1 N) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc ∑ γ' ∈ P₀, ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ))
        ≤ ∑ γ' ∈ (Finset.Icc 1 N).biUnion (fun m => frontierClusters4D {q₀} m),
            ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ γ' ∈ frontierClusters4D {q₀} m,
            ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ)) := Finset.sum_biUnion hDisjM
      _ ≤ ∑ m ∈ Finset.Icc 1 N, 2 * u ^ m := Finset.sum_le_sum hTerm
      _ = 2 * ∑ m ∈ Finset.Icc 1 N, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
  have hSubNbhd : closedNbhd (@incompat4D L) (PolymerBox4D L) γ ⊆
      γ.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', plaqSharesEdge4D p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp hγ).1; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p; · subst hEq; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc ∑ γ' ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) γ, ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ))
      ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ)) := sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
          ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ)) :=
        Finset.sum_le_sum fun p _ => sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
              ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + (1 + δ) * (γ'.card : ℝ))
            ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p))) (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

private lemma sum_forbidden_decay_le {L : Fin 4 → ℕ} (B : Finset (Link4D L)) (C : Finset (Plaq4D L))
    {β δ : ℝ} (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β)
      (fun γ => (γ.card : ℝ)) (fun γ => (1 + δ) * (γ.card : ℝ)) (PolymerBox4D L)) :
    ∑ γ ∈ forbiddenPolymers4D B C, ‖polymerActivity4DC β γ‖ * Real.exp ((γ.card : ℝ) + (1 + δ) * (γ.card : ℝ)) ≤
      (B.card : ℝ) + (C.card : ℝ) := by
  classical
  let w : Finset (Plaq4D L) → ℝ := fun γ => ‖polymerActivity4DC β γ‖ * Real.exp ((γ.card : ℝ) + (1 + δ) * (γ.card : ℝ))
  have hnn : ∀ γ, 0 ≤ w γ := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hSingle : ∀ q : Plaq4D L, ∑ γ ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) {q}, w γ ≤ 1 := fun q => by
    simpa [w] using hDecay.2.2 {q} (mem_PolymerBox4D.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
  let touchE : Link4D L → Finset (Finset (Plaq4D L)) := fun e => (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, e ∈ plaq4DEdges p)
  have hTouchE : ∀ e : Link4D L, ∑ γ ∈ touchE e, w γ ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      have hSub : touchE e ⊆ closedNbhd (@incompat4D L) (PolymerBox4D L) {p₀} := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩
        exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => hnn _).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymers4D B C ⊆ B.biUnion touchE ∪ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) := fun γ hγ => by
    rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, plaqSharesEdge4D_symm hSh⟩⟩⟩)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C.biUnion fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) (f := w)
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), w γ := Finset.sum_nonneg fun _ _ => hnn _
  have hB : ∑ γ ∈ B.biUnion touchE, w γ ≤ (B.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), w γ ≤ (C.card : ℝ) :=
    (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun _ _ _ => hnn _).trans (by linarith)

private lemma sdiff_union_eq_sdiff_sdiff {α : Type*} [DecidableEq α] (Λ T₁ T₂ : Finset α) :
    Λ \ (T₁ ∪ T₂) = (Λ \ T₂) \ (T₁ \ T₂) := by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
private lemma sdiff_eq_sdiff_sdiff_inter {α : Type*} [DecidableEq α] (Λ T₁ T₂ : Finset α) :
    Λ \ T₁ = (Λ \ (T₁ \ T₂)) \ (T₁ ∩ T₂) := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
private lemma sdiff_union_inter_eq {α : Type*} [DecidableEq α] (T₁ T₂ : Finset α) :
    (T₁ \ T₂) ∪ (T₁ ∩ T₂) = T₁ := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

private lemma separated_ratio_diff_bound {L : Fin 4 → ℕ} {p₁ p₂ : Plaq4D L} {C₁ C₂ : Finset (Plaq4D L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂))
    {β δ : ℝ} (hδ : 0 ≤ δ)
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β)
      (fun γ => (γ.card : ℝ)) (fun γ => (1 + δ) * (γ.card : ℝ)) (PolymerBox4D L)) :
    let Λ := PolymerBox4D L
    let Z := polymerZ (@incompat4D L) (polymerActivity4DC β)
    let T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁
    let T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
    ‖Z (Λ \ (T₁ ∪ T₂)) / Z Λ - (Z (Λ \ T₁) / Z Λ) * (Z (Λ \ T₂) / Z Λ)‖ ≤
      2 * Real.exp (-δ * (plaqDist4D p₁ p₂ : ℝ)) *
        Real.exp (δ * ((C₁.card : ℝ) + (C₂.card : ℝ) + 1)) *
        Real.exp (12 + 2 * (C₁.card : ℝ) + (C₂.card : ℝ)) := by
  set Λ := PolymerBox4D L; set Z := polymerZ (@incompat4D L) (polymerActivity4DC β)
  set T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁; set T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
  set A := Λ \ T₂; set T₁' := T₁ \ T₂; set T₁₂ := T₁ ∩ T₂
  have hAB : A ⊆ Λ := Finset.sdiff_subset
  have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁'A : T₁' ⊆ A := fun γ hγ => Finset.mem_sdiff.mpr ⟨hT₁Λ (Finset.mem_sdiff.mp hγ).1, (Finset.mem_sdiff.mp hγ).2⟩
  have hT₁₂Sub : T₁₂ ⊆ Λ \ T₁' := fun γ hγ => Finset.mem_sdiff.mpr ⟨hT₁Λ (Finset.mem_inter.mp hγ).1, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hγ).2⟩
  have hKP := hDecay.toKoteckyPreissCond
  have hneΛ := polymerZ_ne_zero incompat4D_refl incompat4D_symm hKP
  have hneA := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKP.mono hAB)
  have hneΛT1' := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset)
  have hId1 : Λ \ (T₁ ∪ T₂) = A \ T₁' := sdiff_union_eq_sdiff_sdiff Λ T₁ T₂
  have hId2 : Λ \ T₁ = (Λ \ T₁') \ T₁₂ := sdiff_eq_sdiff_sdiff_inter Λ T₁ T₂
  have hFact : Z (Λ \ (T₁ ∪ T₂)) / Z Λ - (Z (Λ \ T₁) / Z Λ) * (Z (Λ \ T₂) / Z Λ) =
      (Z A / Z Λ) * ((Z (A \ T₁') / Z A - Z (Λ \ T₁') / Z Λ) +
        (Z (Λ \ T₁') / Z Λ) * (1 - Z ((Λ \ T₁') \ T₁₂) / Z (Λ \ T₁'))) := by
    have h1 : Z Λ ≠ 0 := hneΛ; have h2 : Z A ≠ 0 := hneA; have h3 : Z (Λ \ T₁') ≠ 0 := hneΛT1'
    change Z (Λ \ (T₁ ∪ T₂)) / Z Λ - (Z (Λ \ T₁) / Z Λ) * (Z A / Z Λ) = _
    rw [hId1, hId2]; field_simp [h1, h2, h3]; ring
  let dist : Finset (Plaq4D L) → ℕ := fun γ => polyMinDist p₂ γ - (C₂.card + 1)
  have hMet := Z2D4Thermo.polymerRatio_diff_le_metric incompat4D_refl incompat4D_symm hδ
    (size := Finset.card) (dist := dist) hAB hT₁'A hDecay
    (fun γ hγ => Finset.card_pos.mpr (mem_PolymerBox4D.mp hγ).1)
    (fun γ _ => by ring_nf; rfl)
    (fun γ hγ => by
      have hγT2 : γ ∈ T₂ := by rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotA⟩; by_contra hNot; exact hNotA (Finset.mem_sdiff.mpr ⟨hγΛ, hNot⟩)
      have := polyMinDist_le_of_mem_forbidden hC₂ hγT2; dsimp only [dist]; omega)
    (fun γ hγ γ' hγ' hInc => by have := polyMinDist_le_of_incompat (p₂ := p₂) hγ hγ' hInc; dsimp only [dist]; omega)
  let x : Finset (Plaq4D L) → ℝ := fun γ => ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ)
  let w : Finset (Plaq4D L) → ℝ := fun γ => ‖polymerActivity4DC β γ‖ * Real.exp ((γ.card : ℝ) + (1 + δ) * (γ.card : ℝ))
  have hx_nn : ∀ γ, 0 ≤ x γ := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hw_nn : ∀ γ, 0 ≤ w γ := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  set E_fac : ℝ := Real.exp (-δ * (plaqDist4D p₁ p₂ : ℝ)) * Real.exp (δ * ((C₁.card : ℝ) + (C₂.card : ℝ) + 1))
  have hTermLe : ∀ γ ∈ T₁, x γ * (1 + (γ.card : ℝ)) * Real.exp (-δ * (dist γ : ℝ)) ≤ E_fac * w γ := fun γ hγ => by
    have hDistR : (plaqDist4D p₁ p₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) + (dist γ : ℝ) := by
      exact_mod_cast plaqDist4D_le_of_mem_forbidden_shift (p₂ := p₂) (C₂ := C₂) hC₁ hγ
    have hExpDist : Real.exp (-δ * (dist γ : ℝ)) ≤ E_fac * Real.exp (δ * (γ.card : ℝ)) := by
      simp only [E_fac]; rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h1a : 1 + (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have hProd : (1 + (γ.card : ℝ)) * Real.exp (-δ * (dist γ : ℝ)) ≤ E_fac * Real.exp ((1 + δ) * (γ.card : ℝ)) :=
      (mul_le_mul h1a hExpDist (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq
        (by rw [show (1 + δ) * (γ.card : ℝ) = (γ.card : ℝ) + δ * (γ.card : ℝ) by ring, Real.exp_add]; ring)
    calc x γ * (1 + (γ.card : ℝ)) * Real.exp (-δ * (dist γ : ℝ))
        = x γ * ((1 + (γ.card : ℝ)) * Real.exp (-δ * (dist γ : ℝ))) := by ring
      _ ≤ x γ * (E_fac * Real.exp ((1 + δ) * (γ.card : ℝ))) := mul_le_mul_of_nonneg_left hProd (hx_nn γ)
      _ = E_fac * w γ := by simp only [x, w]; rw [Real.exp_add]; ring
  have hSumT1_w_le : ∑ γ ∈ T₁, w γ ≤ 4 + (C₁.card : ℝ) := by
    have hdec := sum_forbidden_decay_le (plaq4DEdges p₁) C₁ hDecay; rw [card_plaq4DEdges] at hdec; push_cast at hdec; exact hdec
  have hSumT1_x_le : ∑ γ ∈ T₁, x γ ≤ 4 + (C₁.card : ℝ) :=
    (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans hSumT1_w_le
  have hDisjT : Disjoint T₁' T₁₂ := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hUnionT : T₁' ∪ T₁₂ = T₁ := sdiff_union_inter_eq T₁ T₂
  have hP1 : ‖Z (A \ T₁') / Z A - Z (Λ \ T₁') / Z Λ‖ ≤ 2 * E_fac * (∑ γ ∈ T₁', w γ) * Real.exp (∑ γ ∈ T₁, x γ) := by
    rw [norm_sub_rev]
    have hS1 : ∑ γ ∈ T₁', x γ * (1 + (γ.card : ℝ)) * Real.exp (-δ * (dist γ : ℝ)) ≤ E_fac * ∑ γ ∈ T₁', w γ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun γ hγ => hTermLe γ (Finset.sdiff_subset hγ)
    have hE1 : Real.exp (∑ γ ∈ T₁', x γ) ≤ Real.exp (∑ γ ∈ T₁, x γ) :=
      Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => hx_nn _)
    have hnn1 : 0 ≤ 2 * (E_fac * ∑ γ ∈ T₁', w γ) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Finset.sum_nonneg fun _ _ => hw_nn _))
    exact (hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hS1 (by norm_num)) hE1 (Real.exp_nonneg _) hnn1)).trans_eq (by ring)
  have hP2 : ‖(Z (Λ \ T₁') / Z Λ) * (1 - Z ((Λ \ T₁') \ T₁₂) / Z (Λ \ T₁'))‖ ≤
      2 * E_fac * (∑ γ ∈ T₁₂, w γ) * Real.exp (∑ γ ∈ T₁, x γ) := by
    rw [norm_mul, norm_sub_rev]
    have hR1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP (S := T₁') (Finset.sdiff_subset.trans hT₁Λ)
    have hR2 := polymerZ_sdiff_ratio_sub_one_le incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset) hT₁₂Sub
    have hexp_sub : ∀ u : ℝ, Real.exp u - 1 ≤ u * Real.exp u := fun u => by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
      rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
    have hS2 : ∑ γ ∈ T₁₂, x γ ≤ E_fac * ∑ γ ∈ T₁₂, w γ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
      have hDist0 : dist γ = 0 := by have := polyMinDist_le_of_mem_forbidden hC₂ (Finset.mem_inter.mp hγ).2; dsimp only [dist]; omega
      have h1 : x γ ≤ x γ * (1 + (γ.card : ℝ)) * Real.exp (-δ * (dist γ : ℝ)) := by
        rw [hDist0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; nlinarith [hx_nn γ, Nat.cast_nonneg (α := ℝ) γ.card]
      exact h1.trans (hTermLe γ (Finset.mem_inter.mp hγ).1)
    have hSumSplit : (∑ γ ∈ T₁', x γ) + (∑ γ ∈ T₁₂, x γ) = ∑ γ ∈ T₁, x γ := by rw [← Finset.sum_union hDisjT, hUnionT]
    have hnn12 : 0 ≤ E_fac * ∑ γ ∈ T₁₂, w γ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hw_nn _)
    calc ‖Z (Λ \ T₁') / Z Λ‖ * ‖Z ((Λ \ T₁') \ T₁₂) / Z (Λ \ T₁') - 1‖
        ≤ Real.exp (∑ γ ∈ T₁', x γ) * ((∑ γ ∈ T₁₂, x γ) * Real.exp (∑ γ ∈ T₁₂, x γ)) :=
          mul_le_mul hR1 (hR2.trans (hexp_sub _)) (norm_nonneg _) (Real.exp_nonneg _)
      _ = (∑ γ ∈ T₁₂, x γ) * Real.exp (∑ γ ∈ T₁, x γ) := by rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, hSumSplit]
      _ ≤ (E_fac * ∑ γ ∈ T₁₂, w γ) * Real.exp (∑ γ ∈ T₁, x γ) := mul_le_mul_of_nonneg_right hS2 (Real.exp_nonneg _)
      _ ≤ 2 * E_fac * (∑ γ ∈ T₁₂, w γ) * Real.exp (∑ γ ∈ T₁, x γ) := by nlinarith [Real.exp_pos (∑ γ ∈ T₁, x γ)]
  have hBrack : ‖(Z (A \ T₁') / Z A - Z (Λ \ T₁') / Z Λ) +
      (Z (Λ \ T₁') / Z Λ) * (1 - Z ((Λ \ T₁') \ T₁₂) / Z (Λ \ T₁'))‖ ≤ 2 * E_fac * Real.exp (8 + 2 * (C₁.card : ℝ)) := by
    have hWsum : (∑ γ ∈ T₁', w γ) + (∑ γ ∈ T₁₂, w γ) = ∑ γ ∈ T₁, w γ := by rw [← Finset.sum_union hDisjT, hUnionT]
    have h4le : 4 + (C₁.card : ℝ) ≤ Real.exp (4 + (C₁.card : ℝ)) := by linarith [Real.add_one_le_exp (4 + (C₁.card : ℝ))]
    calc _ ≤ 2 * E_fac * (∑ γ ∈ T₁', w γ) * Real.exp (∑ γ ∈ T₁, x γ) +
              2 * E_fac * (∑ γ ∈ T₁₂, w γ) * Real.exp (∑ γ ∈ T₁, x γ) := (norm_add_le _ _).trans (add_le_add hP1 hP2)
      _ = 2 * E_fac * (∑ γ ∈ T₁, w γ) * Real.exp (∑ γ ∈ T₁, x γ) := by rw [← add_mul, ← mul_add, hWsum]
      _ ≤ 2 * E_fac * Real.exp (4 + (C₁.card : ℝ)) * Real.exp (4 + (C₁.card : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hSumT1_w_le.trans h4le) (by positivity))
            (Real.exp_le_exp.mpr hSumT1_x_le) (Real.exp_nonneg _) (by positivity)
      _ = 2 * E_fac * Real.exp (8 + 2 * (C₁.card : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hOut : ‖Z A / Z Λ‖ ≤ Real.exp (4 + (C₂.card : ℝ)) := by
    have h := forbidden_ratio_le_exp L (plaq4DEdges p₂) C₂ hKP; rw [card_plaq4DEdges] at h; push_cast at h; exact h
  dsimp only; rw [hFact, norm_mul]
  exact (mul_le_mul hOut hBrack (norm_nonneg _) (Real.exp_nonneg _)).trans_eq <| by
    simp only [E_fac]; rw [show Real.exp (4 + (C₂.card : ℝ)) * (2 * (Real.exp (-δ * (plaqDist4D p₁ p₂ : ℝ)) *
      Real.exp (δ * ((C₁.card : ℝ) + (C₂.card : ℝ) + 1))) * Real.exp (8 + 2 * (C₁.card : ℝ))) =
      2 * Real.exp (-δ * (plaqDist4D p₁ p₂ : ℝ)) * Real.exp (δ * ((C₁.card : ℝ) + (C₂.card : ℝ) + 1)) *
        (Real.exp (4 + (C₂.card : ℝ)) * Real.exp (8 + 2 * (C₁.card : ℝ))) by ring, ← Real.exp_add]; congr 2; ring

private lemma bdryClusters_pow_sum_le {L : Fin 4 → ℕ} (B : Finset (Link4D L)) (m₀ : ℕ) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : (2 : ℝ) ^ 20 * w ≤ 1 / 2) :
    ∑ C ∈ (bdryClusters4D B).filter (fun C => m₀ ≤ C.card), w ^ C.card ≤
      2 * (2 : ℝ) ^ (6 * B.card) * ((2 : ℝ) ^ 20 * w) ^ m₀ := by
  classical
  set F := B.biUnion incidentPlaqs4D; set N := Fintype.card (Plaq4D L); set q := (2 : ℝ) ^ 20 * w
  have hFcard : F.card ≤ 6 * B.card :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp; omega)
  have hSub : (bdryClusters4D B).filter (fun C => m₀ ≤ C.card) ⊆ (Finset.Icc m₀ N).biUnion (fun m => frontierClusters4D F m) := fun C hC => by
    rcases Finset.mem_filter.mp hC with ⟨hBC, hm0⟩
    exact Finset.mem_biUnion.mpr ⟨C.card, Finset.mem_Icc.mpr ⟨hm0, Finset.card_le_univ C⟩,
      mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq =>
        let ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩ := mem_bdryClusters4D_iff.mp hBC q hq
        ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges hep⟩, hpq⟩⟩⟩
  have hDisj : Set.PairwiseDisjoint (Finset.Icc m₀ N : Set ℕ) (fun m => frontierClusters4D F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
  have hq0 : 0 ≤ q := by positivity
  have hGeom : ∑ m ∈ Finset.Icc m₀ N, q ^ m ≤ 2 * q ^ m₀ := by
    by_cases hLe : m₀ ≤ N
    · have hRe : ∑ m ∈ Finset.Icc m₀ N, q ^ m = q ^ m₀ * ∑ k ∈ Finset.range (N + 1 - m₀), q ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => m₀ + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - m₀, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      have h1 : (∑ k ∈ Finset.range (N + 1 - m₀), q ^ k) ≤ 2 :=
        (geom_sum_range_le' hq0 (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      rw [hRe]; nlinarith [pow_nonneg hq0 m₀]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  calc ∑ C ∈ (bdryClusters4D B).filter (fun C => m₀ ≤ C.card), w ^ C.card
      ≤ ∑ C ∈ (Finset.Icc m₀ N).biUnion (fun m => frontierClusters4D F m), w ^ C.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => pow_nonneg hw0 _
    _ = ∑ m ∈ Finset.Icc m₀ N, ∑ C ∈ frontierClusters4D F m, w ^ C.card := Finset.sum_biUnion hDisj
    _ ≤ ∑ m ∈ Finset.Icc m₀ N, (2 : ℝ) ^ (6 * B.card) * q ^ m := Finset.sum_le_sum fun m _ => by
        calc ∑ C ∈ frontierClusters4D F m, w ^ C.card
            = ((frontierClusters4D F m).card : ℝ) * w ^ m := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl fun C hC => by rw [(mem_frontierClusters4D_iff.mp hC).1]
          _ ≤ ((2 : ℝ) ^ (6 * B.card) * ((2 : ℝ) ^ 20) ^ m) * w ^ m := mul_le_mul_of_nonneg_right (by
              have hc := (card_frontierClusters4D_le m F).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFcard))
              exact_mod_cast hc) (pow_nonneg hw0 m)
          _ = (2 : ℝ) ^ (6 * B.card) * q ^ m := by simp only [q]; rw [mul_assoc, ← mul_pow]
    _ = (2 : ℝ) ^ (6 * B.card) * ∑ m ∈ Finset.Icc m₀ N, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (6 * B.card) * (2 * q ^ m₀) := mul_le_mul_of_nonneg_left hGeom (by positivity)
    _ = 2 * (2 : ℝ) ^ (6 * B.card) * q ^ m₀ := by ring

/-! ### 2. Volume-Uniform Exponential Decay of Connected Plaquette Correlations -/

/-- **Volume-Uniform Exponential Decay of Connected Plaquette Correlations (Mass-Gap Lower Bound):**
For every `β` in `InGapWindow`, every finite 4D box `L : Fin 4 → ℕ`, and every pair of plaquettes
`p₁ p₂ : Plaq4D L`, `|connPlaqCorr4D L p₁ p₂ β| ≤ su2GapPrefactor β * exp(-su2MassGapLowerBound β * plaqDist4D p₁ p₂)`. -/
theorem connPlaqCorr4D_uniform_exp_decay {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) :
    |connPlaqCorr4D L p₁ p₂ β| ≤ su2GapPrefactor β * Real.exp (-su2MassGapLowerBound β * (plaqDist4D p₁ p₂ : ℝ)) := by
  classical
  set d := plaqDist4D p₁ p₂; set δ := su2MassGapLowerBound β
  have hδpos : 0 < δ := su2MassGapLowerBound_pos hW
  by_cases hd0 : d = 0
  · rw [hd0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have hExp : (1 : ℝ) ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
    exact (abs_connPlaqCorr4D_le_two L p₁ p₂ β).trans (by unfold su2GapPrefactor; nlinarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 52 by norm_num])
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hpne : p₁ ≠ p₂ := fun hEq => by subst hEq; exact hd0 (plaqDist4D_self p₁)
  set K : ℝ := (2 : ℝ) ^ 28 * Real.exp 2; set ε : ℝ := Real.exp (2 * β) - 1; set r : ℝ := Real.exp (-δ)
  have hβ : 0 ≤ β := hW.1.le
  have hεpos : 0 < ε := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  have hKpos : 0 < K := by positivity
  have hrpos : 0 < r := Real.exp_pos (-δ); have hrlt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_sq : r ^ 2 = K * ε := by
    simp only [r, δ, su2MassGapLowerBound, su2GapDecayBase, K, ε]
    rw [sq, ← Real.exp_add, show -(-Real.log ((2 : ℝ) ^ 28 * Real.exp 2 * (Real.exp (2 * β) - 1)) / 2) +
      -(-Real.log ((2 : ℝ) ^ 28 * Real.exp 2 * (Real.exp (2 * β) - 1)) / 2) =
      Real.log ((2 : ℝ) ^ 28 * Real.exp 2 * (Real.exp (2 * β) - 1)) by ring]
    exact Real.exp_log (su2GapDecayBase_pos hW.1)
  have hε_eq : ε = r ^ 2 / K := by field_simp [hKpos.ne']; linarith [hr_sq]
  have hr_inv : Real.exp δ = r⁻¹ := by simp only [r, Real.exp_neg, inv_inv]
  have hSmallDecay : 84 * ((2 : ℝ) ^ 20 * Real.exp (2 + δ) * ε) ≤ 1 := by
    have hEq : (2 : ℝ) ^ 20 * Real.exp (2 + δ) * ε = (2 : ℝ) ^ 20 * Real.exp 2 * (Real.exp δ * ε) := by rw [Real.exp_add]; ring
    have hExpδ_ε : Real.exp δ * ε = r / K := by rw [hr_inv, hε_eq]; field_simp [hrpos.ne', hKpos.ne']
    rw [hEq, hExpδ_ε, show 84 * ((2 : ℝ) ^ 20 * Real.exp 2 * (r / K)) = (84 / 256) * r by simp only [K]; field_simp [Real.exp_ne_zero]; ring]
    nlinarith
  have hDecay := koteckyPreissDecayCond_su2_4d L hβ hδpos.le hSmallDecay
  have hKP := hDecay.toKoteckyPreissCond
  have hRd_eq : r ^ d = Real.exp (-δ * (d : ℝ)) := by simp only [r, ← Real.exp_nat_mul]; congr 1; ring
  have hObs12_zero : clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β ∅ = 0 := by
    simp only [clusterInt4D, Finset.prod_empty, mul_one]; exact integral_twoPlaqObs4D_eq_zero_of_ne hpne
  have hObs_zero : ∀ p : Plaq4D L, clusterInt4D (plaqObs4D p) β ∅ = 0 := fun p => by
    simp only [clusterInt4D, Finset.prod_empty, mul_one]; exact integral_plaqObs4D_eq_zero p
  have hPairZero : ∀ x : Finset (Plaq4D L) × Finset (Plaq4D L), ¬ (1 ≤ x.1.card ∧ 1 ≤ x.2.card) →
      clusterInt4D (plaqObs4D p₁) β x.1 = 0 ∨ clusterInt4D (plaqObs4D p₂) β x.2 = 0 := fun x h => by
    by_cases h1 : 1 ≤ x.1.card
    · right; rw [show x.2 = ∅ from Finset.card_eq_zero.mp (by omega)]; exact hObs_zero p₂
    · left; rw [show x.1 = ∅ from Finset.card_eq_zero.mp (by omega)]; exact hObs_zero p₁
  have hObs12_bd : ∀ U, |plaqObs4D p₁ U * plaqObs4D p₂ U| ≤ 1 := fun U => by
    rw [abs_mul]; exact mul_le_one₀ (abs_plaqObs4D_le_one p₁ U) (abs_nonneg _) (abs_plaqObs4D_le_one p₂ U)
  set E₁ := plaq4DEdges p₁; set E₂ := plaq4DEdges p₂; set Λ := PolymerBox4D L
  set Z := polymerZ (@incompat4D L) (polymerActivity4DC β)
  set S₁ : ℂ := ∑ C ∈ bridgingClusters4D p₁ p₂, (clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ) * (Z (Λ \ forbiddenPolymers4D (E₁ ∪ E₂) C) / Z Λ)
  set S₂ : ℂ := ∑ x ∈ overlappingPairs4D p₁ p₂, (clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
    ((Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))
  set S₃ : ℂ := ∑ x ∈ separatedPairs4D p₁ p₂, (clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
    (Z (Λ \ (forbiddenPolymers4D E₁ x.1 ∪ forbiddenPolymers4D E₂ x.2)) / Z Λ - (Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))
  have hSingleSum : ∀ p : Plaq4D L, ∑ C ∈ bdryClusters4D (plaq4DEdges p), (Real.exp 2 / K) ^ C.card ≤ (2 : ℝ) ^ 25 := fun p => by
    have hw : (2 : ℝ) ^ 20 * (Real.exp 2 / K) ≤ 1 / 2 := by simp only [K]; field_simp [Real.exp_ne_zero]; norm_num
    have h := bdryClusters_pow_sum_le (plaq4DEdges p) 0 (w := Real.exp 2 / K) (by positivity) hw
    rw [card_plaq4DEdges, pow_zero, mul_one, show (bdryClusters4D (plaq4DEdges p)).filter (fun C => 0 ≤ C.card) = bdryClusters4D (plaq4DEdges p) by ext; simp] at h
    linarith [show 2 * (2 : ℝ) ^ (6 * 4) = (2 : ℝ) ^ 25 by norm_num]
  have hTerm1 : ‖S₁‖ ≤ (2 : ℝ) ^ 49 * Real.exp 8 * r ^ d := by
    set m₀ := max 1 (d - 1); have h2m0 : d ≤ 2 * m₀ := by omega
    have hCardE12 : (E₁ ∪ E₂).card ≤ 8 := (Finset.card_union_le E₁ E₂).trans (by rw [card_plaq4DEdges, card_plaq4DEdges])
    have hSub1 : (bridgingClusters4D p₁ p₂).filter (fun C => 1 ≤ C.card) ⊆ (bdryClusters4D (E₁ ∪ E₂)).filter (fun C => m₀ ≤ C.card) := fun C hC => by
      rcases Finset.mem_filter.mp hC with ⟨hBr, h1⟩; have := plaqDist4D_le_card_add_one_of_bridging hBr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBr).1, by omega⟩
    have hFilt : (∑ C ∈ bridgingClusters4D p₁ p₂, ‖(clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ)‖ *
        ‖Z (Λ \ forbiddenPolymers4D (E₁ ∪ E₂) C) / Z Λ‖) =
        ∑ C ∈ (bridgingClusters4D p₁ p₂).filter (fun C => 1 ≤ C.card),
          ‖(clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ)‖ * ‖Z (Λ \ forbiddenPolymers4D (E₁ ∪ E₂) C) / Z Λ‖ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C _ => ?_
      by_cases h1 : 1 ≤ C.card
      · rw [if_pos h1]
      · rw [if_neg h1, show C = ∅ from Finset.card_eq_zero.mp (by omega), hObs12_zero]; simp
    have hbaseEq : (2 : ℝ) ^ 20 * (ε * Real.exp 1) = (Real.exp 1 / ((2 : ℝ) ^ 8 * Real.exp 2)) * r ^ 2 := by
      rw [hε_eq]; simp only [K]; field_simp [Real.exp_ne_zero]
    have hfrac : Real.exp 1 / ((2 : ℝ) ^ 8 * Real.exp 2) ≤ 1 / 2 := by
      have hE : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.exp_pos 2]
    have hw1 : (2 : ℝ) ^ 20 * (ε * Real.exp 1) ≤ 1 / 2 := by rw [hbaseEq]; nlinarith [sq_nonneg r]
    have hpow_le : ((2 : ℝ) ^ 20 * (ε * Real.exp 1)) ^ m₀ ≤ r ^ d := by
      have hbase : (2 : ℝ) ^ 20 * (ε * Real.exp 1) ≤ r ^ 2 := by rw [hbaseEq]; nlinarith [sq_nonneg r]
      calc ((2 : ℝ) ^ 20 * (ε * Real.exp 1)) ^ m₀ ≤ (r ^ 2) ^ m₀ := pow_le_pow_left₀ (by positivity) hbase m₀
        _ = r ^ (2 * m₀) := (pow_mul r 2 m₀).symm
        _ ≤ r ^ d := pow_le_pow_of_le_one hrpos.le hrlt1.le h2m0
    calc ‖S₁‖ ≤ ∑ C ∈ bridgingClusters4D p₁ p₂, ‖(clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ)‖ *
            ‖Z (Λ \ forbiddenPolymers4D (E₁ ∪ E₂) C) / Z Λ‖ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      _ = ∑ C ∈ (bridgingClusters4D p₁ p₂).filter (fun C => 1 ≤ C.card), _ := hFilt
      _ ≤ ∑ C ∈ (bridgingClusters4D p₁ p₂).filter (fun C => 1 ≤ C.card), Real.exp 8 * (ε * Real.exp 1) ^ C.card := Finset.sum_le_sum fun C _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            have hR : ‖Z (Λ \ forbiddenPolymers4D (E₁ ∪ E₂) C) / Z Λ‖ ≤ Real.exp (8 + (C.card : ℝ)) :=
              (forbidden_ratio_le_exp L (E₁ ∪ E₂) C hKP).trans (Real.exp_le_exp.mpr (by have hc : ((E₁ ∪ E₂).card : ℝ) ≤ 8 := (by exact_mod_cast hCardE12); linarith))
            exact (mul_le_mul (abs_clusterInt4D_le ((continuous_plaqObs4D p₁).mul (continuous_plaqObs4D p₂)) hObs12_bd hβ C) hR (norm_nonneg _) (pow_nonneg hεpos.le _)).trans_eq
              (by rw [Real.exp_add, mul_pow, ← Real.exp_nat_mul, mul_one]; ring)
      _ ≤ ∑ C ∈ (bdryClusters4D (E₁ ∪ E₂)).filter (fun C => m₀ ≤ C.card), Real.exp 8 * (ε * Real.exp 1) ^ C.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub1 fun _ _ _ => by positivity
      _ = Real.exp 8 * ∑ C ∈ (bdryClusters4D (E₁ ∪ E₂)).filter (fun C => m₀ ≤ C.card), (ε * Real.exp 1) ^ C.card := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp 8 * (2 * (2 : ℝ) ^ (6 * (E₁ ∪ E₂).card) * ((2 : ℝ) ^ 20 * (ε * Real.exp 1)) ^ m₀) :=
          mul_le_mul_of_nonneg_left (bdryClusters_pow_sum_le (E₁ ∪ E₂) m₀ (w := ε * Real.exp 1) (by positivity) hw1) (Real.exp_nonneg _)
      _ ≤ Real.exp 8 * (2 * (2 : ℝ) ^ 48 * r ^ d) := mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (by norm_num)) hpow_le (by positivity) (by positivity)) (Real.exp_nonneg _)
      _ = (2 : ℝ) ^ 49 * Real.exp 8 * r ^ d := by ring
  have hTerm2 : ‖S₂‖ ≤ (2 : ℝ) ^ 50 * Real.exp 8 * r ^ d := by
    have hPoint : ∀ x ∈ overlappingPairs4D p₁ p₂,
        ‖(clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
          ((Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))‖ ≤
        Real.exp 8 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) := fun x hx => by
      by_cases hNon0 : 1 ≤ x.1.card ∧ 1 ≤ x.2.card
      · have hDist := plaqDist4D_le_card_add_card_add_one_of_overlapping hx
        have hrpow : (r ^ 2) ^ (x.1.card + x.2.card) ≤ r ^ d := by rw [← pow_mul]; exact pow_le_pow_of_le_one hrpos.le hrlt1.le (by omega)
        have hR1 := forbidden_ratio_le_exp L E₁ x.1 hKP; rw [card_plaq4DEdges] at hR1; push_cast at hR1
        have hR2 := forbidden_ratio_le_exp L E₂ x.2 hKP; rw [card_plaq4DEdges] at hR2; push_cast at hR2
        have hE12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ (ε ^ x.1.card * ε ^ x.2.card) * (Real.exp (4 + (x.1.card : ℝ)) * Real.exp (4 + (x.2.card : ℝ))) :=
              mul_le_mul (mul_le_mul (abs_clusterInt4D_le (continuous_plaqObs4D p₁) (abs_plaqObs4D_le_one p₁) hβ x.1)
                (abs_clusterInt4D_le (continuous_plaqObs4D p₂) (abs_plaqObs4D_le_one p₂) hβ x.2) (abs_nonneg _) (pow_nonneg hεpos.le _))
                (mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)) (by positivity) (by positivity)
          _ = Real.exp 8 * (r ^ 2) ^ (x.1.card + x.2.card) * ((Real.exp 1 / K) ^ x.1.card * (Real.exp 1 / K) ^ x.2.card) := by
              have hEx : ∀ n : ℕ, Real.exp (n : ℝ) = (Real.exp 1) ^ n := fun n => by rw [← Real.exp_nat_mul, mul_one]
              rw [← pow_add, hε_eq, div_pow, Real.exp_add, Real.exp_add, hEx x.1.card, hEx x.2.card, pow_add K, div_pow, div_pow,
                show Real.exp 8 = Real.exp 4 * Real.exp 4 by rw [← Real.exp_add]; norm_num]; ring
          _ ≤ Real.exp 8 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrpow (Real.exp_nonneg _))
                (mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hE12 hKpos.le) _)
                  (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hE12 hKpos.le) _) (by positivity) (by positivity)) (by positivity) (by positivity)
      · rcases hPairZero x hNon0 with h0 | h0 <;> simp [h0] <;> positivity
    calc ‖S₂‖ ≤ ∑ x ∈ overlappingPairs4D p₁ p₂, Real.exp 8 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) := (norm_sum_le _ _).trans (Finset.sum_le_sum hPoint)
      _ ≤ ∑ x ∈ bdryClusters4D E₁ ×ˢ bdryClusters4D E₂, Real.exp 8 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = Real.exp 8 * r ^ d * ((∑ C₁ ∈ bdryClusters4D E₁, (Real.exp 2 / K) ^ C₁.card) * (∑ C₂ ∈ bdryClusters4D E₂, (Real.exp 2 / K) ^ C₂.card)) := by
          rw [← Finset.mul_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ Real.exp 8 * r ^ d * ((2 : ℝ) ^ 25 * (2 : ℝ) ^ 25) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hSingleSum p₁) (hSingleSum p₂) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ 50 * Real.exp 8 * r ^ d := by ring
  have hTerm3 : ‖S₃‖ ≤ (2 : ℝ) ^ 51 * Real.exp 12 * r ^ d := by
    have hPoint : ∀ x ∈ separatedPairs4D p₁ p₂,
        ‖(clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
          (Z (Λ \ (forbiddenPolymers4D E₁ x.1 ∪ forbiddenPolymers4D E₂ x.2)) / Z Λ - (Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))‖ ≤
        2 * Real.exp 12 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) := fun x hx => by
      by_cases hNon0 : 1 ≤ x.1.card ∧ 1 ≤ x.2.card
      · rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hC₁, hC₂⟩
        set m := x.1.card + x.2.card
        have hCancel : (r ^ 2) ^ m * Real.exp (δ * ((x.1.card : ℝ) + (x.2.card : ℝ) + 1)) ≤ 1 := by
          have hExp : Real.exp (δ * ((x.1.card : ℝ) + (x.2.card : ℝ) + 1)) = (r⁻¹) ^ (m + 1) := by
            rw [show ((x.1.card : ℝ) + (x.2.card : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast [m]; ring, mul_comm δ, Real.exp_nat_mul, hr_inv]
          rw [hExp, ← pow_mul, show 2 * m = (m + 1) + (m - 1) by omega, pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow, one_mul]
          exact pow_le_one₀ hrpos.le hrlt1.le
        have hExp12 : Real.exp (12 + 2 * (x.1.card : ℝ) + (x.2.card : ℝ)) ≤ Real.exp 12 * (Real.exp 2) ^ x.1.card * (Real.exp 2) ^ x.2.card := by
          have h1 : 12 + 2 * (x.1.card : ℝ) + (x.2.card : ℝ) ≤ 12 + (x.1.card : ℝ) * 2 + (x.2.card : ℝ) * 2 := by linarith [Nat.cast_nonneg (α := ℝ) x.2.card]
          exact (Real.exp_le_exp.mpr h1).trans_eq (by rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul])
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ (ε ^ x.1.card * ε ^ x.2.card) * (2 * Real.exp (-δ * (d : ℝ)) *
                Real.exp (δ * ((x.1.card : ℝ) + (x.2.card : ℝ) + 1)) * Real.exp (12 + 2 * (x.1.card : ℝ) + (x.2.card : ℝ))) :=
              mul_le_mul (mul_le_mul (abs_clusterInt4D_le (continuous_plaqObs4D p₁) (abs_plaqObs4D_le_one p₁) hβ x.1)
                (abs_clusterInt4D_le (continuous_plaqObs4D p₂) (abs_plaqObs4D_le_one p₂) hβ x.2) (abs_nonneg _) (pow_nonneg hεpos.le _))
                (separated_ratio_diff_bound hC₁ hC₂ hδpos.le hDecay) (norm_nonneg _) (by positivity)
          _ = 2 * r ^ d * ((r ^ 2) ^ m * Real.exp (δ * ((x.1.card : ℝ) + (x.2.card : ℝ) + 1))) *
                (Real.exp (12 + 2 * (x.1.card : ℝ) + (x.2.card : ℝ)) / (K ^ x.1.card * K ^ x.2.card)) := by rw [← pow_add, hε_eq, div_pow, pow_add K, hRd_eq]; ring
          _ ≤ 2 * r ^ d * 1 * ((Real.exp 12 * (Real.exp 2) ^ x.1.card * (Real.exp 2) ^ x.2.card) / (K ^ x.1.card * K ^ x.2.card)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hCancel (by positivity)) (div_le_div_of_nonneg_right hExp12 (by positivity)) (by positivity) (by positivity)
          _ = 2 * Real.exp 12 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) := by rw [div_pow, div_pow]; ring
      · rcases hPairZero x hNon0 with h0 | h0 <;> simp [h0] <;> positivity
    calc ‖S₃‖ ≤ ∑ x ∈ separatedPairs4D p₁ p₂, 2 * Real.exp 12 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) := (norm_sum_le _ _).trans (Finset.sum_le_sum hPoint)
      _ ≤ ∑ x ∈ bdryClusters4D E₁ ×ˢ bdryClusters4D E₂, 2 * Real.exp 12 * r ^ d * ((Real.exp 2 / K) ^ x.1.card * (Real.exp 2 / K) ^ x.2.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 * Real.exp 12 * r ^ d * ((∑ C₁ ∈ bdryClusters4D E₁, (Real.exp 2 / K) ^ C₁.card) * (∑ C₂ ∈ bdryClusters4D E₂, (Real.exp 2 / K) ^ C₂.card)) := by
          rw [← Finset.mul_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ 2 * Real.exp 12 * r ^ d * ((2 : ℝ) ^ 25 * (2 : ℝ) ^ 25) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hSingleSum p₁) (hSingleSum p₂) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ 51 * Real.exp 12 * r ^ d := by ring
  have hTri : |connPlaqCorr4D L p₁ p₂ β| ≤ ((2 : ℝ) ^ 49 * Real.exp 8 + (2 : ℝ) ^ 50 * Real.exp 8 + (2 : ℝ) ^ 51 * Real.exp 12) * r ^ d := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, connPlaqCorr4D_eq_three_sums L p₁ p₂ β]
    change ‖S₁ - S₂ + S₃‖ ≤ _; linarith [norm_add_le (S₁ - S₂) S₃, norm_sub_le S₁ S₂]
  have hE812 : Real.exp 8 ≤ Real.exp 12 := Real.exp_le_exp.mpr (by norm_num)
  have hConst : (2 : ℝ) ^ 49 * Real.exp 8 + (2 : ℝ) ^ 50 * Real.exp 8 + (2 : ℝ) ^ 51 * Real.exp 12 ≤ su2GapPrefactor β := by
    unfold su2GapPrefactor; linarith [hE812, Real.exp_pos 12]
  calc |connPlaqCorr4D L p₁ p₂ β|
      ≤ ((2 : ℝ) ^ 49 * Real.exp 8 + (2 : ℝ) ^ 50 * Real.exp 8 + (2 : ℝ) ^ 51 * Real.exp 12) * r ^ d := hTri
    _ ≤ su2GapPrefactor β * r ^ d := mul_le_mul_of_nonneg_right hConst (pow_nonneg hrpos.le d)
    _ = su2GapPrefactor β * Real.exp (-su2MassGapLowerBound β * (plaqDist4D p₁ p₂ : ℝ)) := by rw [hRd_eq]

/-- **Euclidean-Time Mass-Gap Corollary:** Volume-uniform exponential decay of connected spatial
plaquette correlations in Euclidean time separation `timeDist4D p₁ p₂`. -/
theorem connPlaqCorr4D_time_exp_decay {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ)
    (p₁ p₂ : Plaq4D L) (_h₁ : p₁.2.1 < 3) (_h₂ : p₂.2.1 < 3) :
    |connPlaqCorr4D L p₁ p₂ β| ≤ su2GapPrefactor β * Real.exp (-su2MassGapLowerBound β * (timeDist4D p₁ p₂ : ℝ)) := by
  have h1 := connPlaqCorr4D_uniform_exp_decay hW L p₁ p₂
  have h2 : (timeDist4D p₁ p₂ : ℝ) ≤ (plaqDist4D p₁ p₂ : ℝ) := by exact_mod_cast timeDist4D_le_plaqDist4D p₁ p₂
  have h3 := su2MassGapLowerBound_pos hW
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (su2GapPrefactor_pos β).le)
end MassGap

/-! ### 3. Non-Vacuity Sanity Checks and Master Summary Theorem -/

section SanityAndMaster
/-- Exact zero-coupling connected plaquette variance `⟨(χ₁/2)²⟩_{β=0} - ⟨χ₁/2⟩_{β=0}² = 1 / 4`. -/
theorem connPlaqCorr4D_same_plaq_at_zero (L : Fin 4 → ℕ) (p : Plaq4D L) : connPlaqCorr4D L p p 0 = 1 / 4 := by
  have hB0 : ∀ U : Config4D L, boltzmann4D 0 U = 1 := fun U => by simp [boltzmann4D, linkWeight]
  have hZ0 : partitionFn4D L 0 = 1 := by simp [partitionFn4D, hB0]
  have h1 : plaqExpect4D L p 0 = 0 := by simp [plaqExpect4D, hB0, hZ0, integral_plaqObs4D_eq_zero]
  have h2 : twoPlaqExpect4D L p p 0 = 1 / 4 := by simp [twoPlaqExpect4D, hB0, hZ0, integral_plaqObs4D_sq_eq_quarter]
  rw [connPlaqCorr4D, h1, h2]; norm_num
/-- Strict positivity of the connected same-plaquette variance for every finite box `L`, plaquette `p`, and coupling `β`. -/
theorem connPlaqCorr4D_same_plaq_pos (L : Fin 4 → ℕ) (p : Plaq4D L) (β : ℝ) : 0 < connPlaqCorr4D L p p β := by
  set m := plaqExpect4D L p β; have hZ := partitionFn4D_pos L β
  have hCont1 : Continuous (fun U : Config4D L => plaqObs4D p U * boltzmann4D β U) := (continuous_plaqObs4D p).mul (continuous_boltzmann4D β)
  have hCont2 : Continuous (fun U : Config4D L => plaqObs4D p U * plaqObs4D p U * boltzmann4D β U) := ((continuous_plaqObs4D p).mul (continuous_plaqObs4D p)).mul (continuous_boltzmann4D β)
  have hVar : connPlaqCorr4D L p p β = (∫ U, (plaqObs4D p U - m) ^ 2 * boltzmann4D β U ∂(μConfig4D L)) / partitionFn4D L β := by
    have hI1 := integrable_of_continuous_config4D hCont1; have hI2 := integrable_of_continuous_config4D hCont2
    have hIB := integrable_of_continuous_config4D (L := L) (continuous_boltzmann4D β)
    have hExp : (fun U : Config4D L => (plaqObs4D p U - m) ^ 2 * boltzmann4D β U) =
        fun U => (plaqObs4D p U * plaqObs4D p U * boltzmann4D β U - (2 * m) * (plaqObs4D p U * boltzmann4D β U)) + m ^ 2 * boltzmann4D β U := funext fun U => by ring
    rw [hExp, integral_add (f := fun U => plaqObs4D p U * plaqObs4D p U * boltzmann4D β U - (2 * m) * (plaqObs4D p U * boltzmann4D β U))
        (g := fun U => m ^ 2 * boltzmann4D β U) (hI2.sub (hI1.const_mul (2 * m))) (hIB.const_mul (m ^ 2)),
      integral_sub (f := fun U => plaqObs4D p U * plaqObs4D p U * boltzmann4D β U) (g := fun U => (2 * m) * (plaqObs4D p U * boltzmann4D β U)) hI2 (hI1.const_mul (2 * m)),
      integral_const_mul, integral_const_mul]
    change _ = ((∫ U, plaqObs4D p U * plaqObs4D p U * boltzmann4D β U ∂(μConfig4D L)) - 2 * m * (∫ U, plaqObs4D p U * boltzmann4D β U ∂(μConfig4D L)) + m ^ 2 * partitionFn4D L β) / partitionFn4D L β
    have hm : ∫ U, plaqObs4D p U * boltzmann4D β U ∂(μConfig4D L) = m * partitionFn4D L β := by simp only [m, plaqExpect4D]; exact (div_mul_cancel₀ _ hZ.ne').symm
    rw [hm, connPlaqCorr4D, twoPlaqExpect4D]; field_simp [hZ.ne']; ring
  have hHaarVar : ∫ U, (plaqObs4D p U - m) ^ 2 ∂(μConfig4D L) = 1 / 4 + m ^ 2 := by
    have hJ1 := integrable_of_continuous_config4D (L := L) (continuous_plaqObs4D p)
    have hJ2 := integrable_of_continuous_config4D (L := L) ((continuous_plaqObs4D p).mul (continuous_plaqObs4D p))
    have hExp : (fun U : Config4D L => (plaqObs4D p U - m) ^ 2) = fun U => (plaqObs4D p U * plaqObs4D p U - (2 * m) * plaqObs4D p U) + m ^ 2 := funext fun U => by ring
    rw [hExp, integral_add (f := fun U => plaqObs4D p U * plaqObs4D p U - (2 * m) * plaqObs4D p U) (g := fun _ => m ^ 2) (hJ2.sub (hJ1.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun U => plaqObs4D p U * plaqObs4D p U) (g := fun U => (2 * m) * plaqObs4D p U) hJ2 (hJ1.const_mul (2 * m)),
      integral_const_mul, integral_plaqObs4D_sq_eq_quarter, integral_plaqObs4D_eq_zero, integral_const]; simp
  set c := Real.exp (-|β|) ^ Fintype.card (Plaq4D L)
  have hLB : c * (1 / 4 + m ^ 2) ≤ ∫ U, (plaqObs4D p U - m) ^ 2 * boltzmann4D β U ∂(μConfig4D L) := by
    rw [← hHaarVar, ← integral_const_mul]
    exact integral_mono ((integrable_of_continuous_config4D (((continuous_plaqObs4D p).sub continuous_const).pow 2)).const_mul c)
      (integrable_of_continuous_config4D ((((continuous_plaqObs4D p).sub continuous_const).pow 2).mul (continuous_boltzmann4D β)))
      fun U => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (boltzmann4D_ge_exp_neg β U) (sq_nonneg _)
  rw [hVar]; exact div_pos (lt_of_lt_of_le (mul_pos (pow_pos (Real.exp_pos _) _) (by positivity)) hLB) hZ
/-- Single-plaquette box non-vacuity check: connected variance is strictly positive for every `β`. -/
theorem connPlaqCorr4D_singlePlaq_pos (β : ℝ) : 0 < connPlaqCorr4D singlePlaqBox singlePlaq0 singlePlaq0 β :=
  connPlaqCorr4D_same_plaq_pos singlePlaqBox singlePlaq0 β

/-- **Master Summary Theorem for the Coupled 4D Non-Abelian `SU(2)` Strong-Coupling Mass-Gap Bound.** -/
theorem lattice_su2_d4_coupled_mass_gap_master :
    (∀ (L : Fin 4 → ℕ) (g : GaugeTransform4D L) (U : Config4D L) (p : Plaq4D L),
      plaqObs4D p (gaugeAct4D g U) = plaqObs4D p U ∧ |plaqObs4D p U| ≤ 1) ∧
    (∃ β₀ : ℝ, InGapWindow β₀ ∧ 0 < su2GapPrefactor β₀ ∧ 0 < su2MassGapLowerBound β₀ ∧
      0 < connPlaqCorr4D singlePlaqBox singlePlaq0 singlePlaq0 β₀) ∧
    (∀ {β : ℝ}, InGapWindow β → 0 < su2GapPrefactor β ∧ 0 < su2MassGapLowerBound β ∧
      (∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L),
        |connPlaqCorr4D L p₁ p₂ β| ≤ su2GapPrefactor β * Real.exp (-su2MassGapLowerBound β * (plaqDist4D p₁ p₂ : ℝ))) ∧
      (∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L), p₁.2.1 < 3 → p₂.2.1 < 3 →
        |connPlaqCorr4D L p₁ p₂ β| ≤ su2GapPrefactor β * Real.exp (-su2MassGapLowerBound β * (timeDist4D p₁ p₂ : ℝ)))) ∧
    (∀ (L : Fin 4 → ℕ) (p : Plaq4D L), connPlaqCorr4D L p p 0 = 1 / 4 ∧ ∀ β : ℝ, 0 < connPlaqCorr4D L p p β) := by
  obtain ⟨β₀, hW₀, hC₀, hm₀⟩ := gapWindow_nonempty
  exact ⟨fun L g U p => ⟨plaqObs4D_gauge_invariant g U p, abs_plaqObs4D_le_one p U⟩,
    ⟨β₀, hW₀, hC₀, hm₀, connPlaqCorr4D_singlePlaq_pos β₀⟩,
    fun hW => ⟨su2GapPrefactor_pos _, su2MassGapLowerBound_pos hW,
      fun L p₁ p₂ => connPlaqCorr4D_uniform_exp_decay hW L p₁ p₂,
      fun L p₁ p₂ h₁ h₂ => connPlaqCorr4D_time_exp_decay hW L p₁ p₂ h₁ h₂⟩,
    fun L p => ⟨connPlaqCorr4D_same_plaq_at_zero L p, fun β => connPlaqCorr4D_same_plaq_pos L p β⟩⟩

end SanityAndMaster
end
end EverythingIsALie.LatticeGauge.SU2D4Gap
