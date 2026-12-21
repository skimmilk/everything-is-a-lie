/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4MultiPlaqExpansion

/-!
# Coupled 4D `SU(N)` Multi-Plaquette Finite-Box Connected Exponential Decay

Proves volume-uniform and `N`-uniform exponential decay of connected multi-plaquette correlations
for arbitrary bounded continuous observables supported on arbitrary finite plaquette sets
`P₁, P₂ : Finset (Plaq4D' L)` in coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory throughout
`SUND4Gap.InGapWindow β` (`0 < β` and `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`):

- `obsConnCorr4D_uniform_exp_decay`:
  `|obsConnCorr4D N L f₁ f₂ β| ≤ multiPlaqGapPrefactor P₁.card P₂.card * exp (-plaqSetDist4D P₁ P₂)`.
- `obsConnCorr4D_time_exp_decay`:
  `|obsConnCorr4D N L f₁ f₂ β| ≤ multiPlaqGapPrefactor P₁.card P₂.card * exp (-plaqSetTimeDist4D P₁ P₂)`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4Gap
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm bdryClusters4D
  forbiddenPolymers4D card_plaq4DEdges plaqSetEdges plaqSharesEdge4D_refl plaqSharesEdge4D_symm
  mem_PolymerBox4D mem_bdryClusters4D_iff mem_forbiddenPolymers4D_iff)
noncomputable section

section MultiPlaqDecay
variable {L : Fin 4 → ℕ}

private lemma abs_obsClusterInt4D_le_set (N : ℕ) {f : Config4D N L → ℝ} (hfCont : Continuous f)
    (hf1 : ∀ U, |f U| ≤ 1) {β : ℝ} (hβ : 0 ≤ β) (C : Finset (Plaq4D' L)) :
    |obsClusterInt4D N f β C| ≤ (Real.exp (2 * β) - 1) ^ C.card := by
  have hint := integrable_of_continuous_config4D (hfCont.mul (continuous_finsetProd C fun q _ =>
    (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N q)))
  calc |obsClusterInt4D N f β C|
      = ‖∫ U, f U * (∏ q ∈ C, plaqPerturb N β (plaqHol4D N U q)) ∂(μConfig4D N L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f U * (∏ q ∈ C, plaqPerturb N β (plaqHol4D N U q))‖ ∂(μConfig4D N L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ C.card ∂(μConfig4D N L) := integral_mono hint.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hf1 U)).trans ?_
        rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => abs_plaqPerturb_le N hβ _
    _ = (Real.exp (2 * β) - 1) ^ C.card := by simp

private lemma card_plaqSetEdges_le (P : Finset (Plaq4D' L)) : (plaqSetEdges P).card ≤ 4 * P.card :=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => (card_plaq4DEdges p).le)).trans (by simp; omega)

private lemma exists_plaq_dist_le_card_of_mem_bdryCluster {P C : Finset (Plaq4D' L)}
    (hC : C ∈ bdryClusters4D (plaqSetEdges P)) {q : Plaq4D' L} (hq : q ∈ C) :
    ∃ p ∈ P, plaqDist4D q p ≤ C.card := by
  rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, heP, her⟩, hrq⟩
  rcases Finset.mem_biUnion.mp heP with ⟨p, hpP, hep⟩
  have h1 := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hrC hrq
  have h2 := plaqDist4D_le_one_of_sharesEdge ⟨e, her, hep⟩
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨q, hq⟩
  have htri := plaqDist4D_triangle q r p; rw [plaqDist4D_symm q r] at htri; exact ⟨p, hpP, by omega⟩

private lemma bridging_setDist_le_card_add_one {P₁ P₂ C : Finset (Plaq4D' L)}
    (hNot : ¬ IsDecoupledSet4D (plaqSetEdges P₁) (plaqSetEdges P₂)
      (bdryComponent4D (plaqSetEdges P₁) C) (bdryComponent4D (plaqSetEdges P₂) C)) :
    plaqSetDist4D P₁ P₂ ≤ C.card + 1 := by
  rw [IsDecoupledSet4D, Finset.not_disjoint_iff] at hNot; rcases hNot with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with heB1 | heC1 <;> rcases Finset.mem_union.mp he2 with heB2 | heC2
  · rcases Finset.mem_biUnion.mp heB1 with ⟨p₁, hp₁, hep₁⟩; rcases Finset.mem_biUnion.mp heB2 with ⟨p₂, hp₂, hep₂⟩
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, hep₂⟩; omega
  · rcases Finset.mem_biUnion.mp heB1 with ⟨p₁, hp₁, hep₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    rcases mem_bdryComp'.mp hq₂ with ⟨_, r₂, hr₂C, ⟨e₂, he₂B, he₂r⟩, hr₂q⟩; rcases Finset.mem_biUnion.mp he₂B with ⟨p₂, hp₂, hep₂⟩
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, heq₂⟩
    have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₂C hr₂q; have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, he₂r, hep₂⟩
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₂, hr₂C⟩; have := plaqDist4D_triangle p₁ q₂ p₂
    have ht2 := plaqDist4D_triangle q₂ r₂ p₂; rw [plaqDist4D_symm q₂ r₂] at ht2; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heB2 with ⟨p₂, hp₂, hep₂⟩
    rcases mem_bdryComp'.mp hq₁ with ⟨_, r₁, hr₁C, ⟨e₁, he₁B, he₁r⟩, hr₁q⟩; rcases Finset.mem_biUnion.mp he₁B with ⟨p₁, hp₁, hep₁⟩
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, hep₁, he₁r⟩
    have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₁C hr₁q; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, hep₂⟩
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr₁C⟩; have := plaqDist4D_triangle p₁ r₁ p₂; have := plaqDist4D_triangle r₁ q₁ p₂; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    rcases mem_bdryComp'.mp hq₁ with ⟨hq₁C, r₁, hr₁C, ⟨e₁, he₁B, he₁r⟩, hr₁q⟩
    rcases mem_bdryComp'.mp hq₂ with ⟨hq₂C, r₂, hr₂C, ⟨e₂, he₂B, he₂r⟩, hr₂q⟩
    rcases Finset.mem_biUnion.mp he₁B with ⟨p₁, hp₁, hep₁⟩; rcases Finset.mem_biUnion.mp he₂B with ⟨p₂, hp₂, hep₂⟩
    have hPath : Relation.ReflTransGen (adjIn4D C) r₁ r₂ := (hr₁q.tail ⟨hq₁C, hq₂C, ⟨e, heq₁, heq₂⟩⟩).trans (reflTransGen_adjIn4D_symm' hr₂q)
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, hep₁, he₁r⟩
    have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₁C hPath; have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, he₂r, hep₂⟩
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr₁C⟩; have := plaqDist4D_triangle p₁ r₁ p₂; have := plaqDist4D_triangle r₁ r₂ p₂; omega

private lemma overlapping_setDist_le_cards_add_one {P₁ P₂ C₁ C₂ : Finset (Plaq4D' L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂))
    (hNot : ¬ IsDecoupledSet4D (plaqSetEdges P₁) (plaqSetEdges P₂) C₁ C₂) :
    plaqSetDist4D P₁ P₂ ≤ C₁.card + C₂.card + 1 := by
  rw [IsDecoupledSet4D, Finset.not_disjoint_iff] at hNot; rcases hNot with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with heB1 | heC1 <;> rcases Finset.mem_union.mp he2 with heB2 | heC2
  · rcases Finset.mem_biUnion.mp heB1 with ⟨p₁, hp₁, hep₁⟩; rcases Finset.mem_biUnion.mp heB2 with ⟨p₂, hp₂, hep₂⟩
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, hep₂⟩; omega
  · rcases Finset.mem_biUnion.mp heB1 with ⟨p₁, hp₁, hep₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    obtain ⟨p₂, hp₂, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster hC₂ hq₂
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, heq₂⟩; have := plaqDist4D_triangle p₁ q₂ p₂; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heB2 with ⟨p₂, hp₂, hep₂⟩
    obtain ⟨p₁, hp₁, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster hC₁ hq₁
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, hep₂⟩
    have ht := plaqDist4D_triangle p₁ q₁ p₂; rw [plaqDist4D_symm p₁ q₁] at ht; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    obtain ⟨p₁, hp₁, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster hC₁ hq₁
    obtain ⟨p₂, hp₂, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster hC₂ hq₂
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heq₂⟩
    have ht1 := plaqDist4D_triangle p₁ q₁ p₂; have := plaqDist4D_triangle q₁ q₂ p₂; rw [plaqDist4D_symm p₁ q₁] at ht1; omega

private def polyMinDistSet (P₂ γ : Finset (Plaq4D' L)) : ℕ :=
  if h : γ.Nonempty ∧ P₂.Nonempty then (γ ×ˢ P₂).inf' (h.1.product h.2) (fun x => plaqDist4D x.1 x.2) else 0
private def polyDistFromSet2 (P₂ C₂ γ : Finset (Plaq4D' L)) : ℕ := polyMinDistSet P₂ γ - (C₂.card + 1)

private lemma polyMinDistSet_le_of_mem {P₂ γ : Finset (Plaq4D' L)} {q p₂ : Plaq4D' L}
    (hq : q ∈ γ) (hp₂ : p₂ ∈ P₂) : polyMinDistSet P₂ γ ≤ plaqDist4D q p₂ := by
  unfold polyMinDistSet; rw [dif_pos ⟨⟨q, hq⟩, ⟨p₂, hp₂⟩⟩]
  have hMem : (q, p₂) ∈ γ ×ˢ P₂ := Finset.mem_product.mpr ⟨hq, hp₂⟩
  exact Finset.inf'_le (fun x : Plaq4D' L × Plaq4D' L => plaqDist4D x.1 x.2) hMem

private lemma exists_mem_eq_polyMinDistSet {P₂ γ : Finset (Plaq4D' L)} (hNe : γ.Nonempty) (hP₂ : P₂.Nonempty) :
    ∃ r ∈ γ, ∃ p₂ ∈ P₂, plaqDist4D r p₂ = polyMinDistSet P₂ γ := by
  obtain ⟨⟨r, p₂⟩, hrp, hmin⟩ := Finset.exists_min_image (γ ×ˢ P₂) (fun x => plaqDist4D x.1 x.2) (hNe.product hP₂)
  rcases Finset.mem_product.mp hrp with ⟨hr, hp₂⟩
  refine ⟨r, hr, p₂, hp₂, le_antisymm ?_ (polyMinDistSet_le_of_mem hr hp₂)⟩
  unfold polyMinDistSet; rw [dif_pos ⟨hNe, hP₂⟩]; exact Finset.le_inf' (hNe.product hP₂) _ fun x hx => hmin x hx

private lemma polyDistFromSet2_eq_zero_of_mem_forbidden {P₂ C₂ γ : Finset (Plaq4D' L)}
    (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) (hγ : γ ∈ forbiddenPolymers4D (plaqSetEdges P₂) C₂) :
    polyDistFromSet2 P₂ C₂ γ = 0 := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨_, q, hqγ, ⟨e, heB, heq⟩ | ⟨q₂, hq₂, hSh⟩⟩
  · rcases Finset.mem_biUnion.mp heB with ⟨p₂, hp₂, hep₂⟩
    have := polyMinDistSet_le_of_mem hqγ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq, hep₂⟩
    unfold polyDistFromSet2; omega
  · obtain ⟨p₂, hp₂, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster hC₂ hq₂
    have := polyMinDistSet_le_of_mem hqγ hp₂; have := plaqDist4D_le_one_of_sharesEdge hSh
    have := plaqDist4D_triangle q q₂ p₂; unfold polyDistFromSet2; omega

private lemma polyDistFromSet2_tri {P₂ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty) (C₂ : Finset (Plaq4D' L))
    {γ γ' : Finset (Plaq4D' L)} (hγ : γ ∈ PolymerBox4D L) (hγ' : γ' ∈ PolymerBox4D L) (hInc : incompat4D γ γ') :
    polyDistFromSet2 P₂ C₂ γ ≤ polyDistFromSet2 P₂ C₂ γ' + γ'.card := by
  rcases mem_PolymerBox4D.mp hγ with ⟨hNe, _⟩; rcases mem_PolymerBox4D.mp hγ' with ⟨hNe', hConn'⟩
  have hPair : ∃ p ∈ γ, ∃ q' ∈ γ', plaqSharesEdge4D p q' :=
    hInc.elim (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := hNe; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
  rcases hPair with ⟨p, hp, q', hq', hSh⟩; obtain ⟨r', hr', p₂, hp₂, hMin'⟩ := exists_mem_eq_polyMinDistSet hNe' hP₂
  have := polyMinDistSet_le_of_mem hp hp₂; have := plaqDist4D_le_one_of_sharesEdge hSh
  have := plaqDist4D_le_card_sub_one_of_reach γ'.card γ' rfl hq' (hConn' q' hq' r' hr')
  have : 1 ≤ γ'.card := Finset.card_pos.mpr hNe'
  have := plaqDist4D_triangle p q' p₂; have := plaqDist4D_triangle q' r' p₂; unfold polyDistFromSet2; omega

private lemma setDist_le_of_mem_forbidden1 {P₁ P₂ C₁ C₂ γ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty)
    (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hγ : γ ∈ forbiddenPolymers4D (plaqSetEdges P₁) C₁) :
    plaqSetDist4D P₁ P₂ ≤ C₁.card + C₂.card + 1 + γ.card + polyDistFromSet2 P₂ C₂ γ := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, q, hqγ, hTouch⟩
  rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩; obtain ⟨r, hr, p₂, hp₂, hMin⟩ := exists_mem_eq_polyMinDistSet hNe hP₂
  have hqp1 : ∃ p₁ ∈ P₁, plaqDist4D p₁ q ≤ C₁.card + 1 := by
    rcases hTouch with ⟨e, heB, heq⟩ | ⟨q₁, hq₁, hSh⟩
    · rcases Finset.mem_biUnion.mp heB with ⟨p₁, hp₁, hep₁⟩
      exact ⟨p₁, hp₁, by have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, heq⟩; omega⟩
    · obtain ⟨p₁, hp₁, h1⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster hC₁ hq₁
      have h2 := plaqDist4D_le_one_of_sharesEdge (plaqSharesEdge4D_symm hSh)
      have ht := plaqDist4D_triangle p₁ q₁ q; rw [plaqDist4D_symm p₁ q₁] at ht; exact ⟨p₁, hp₁, by omega⟩
  rcases hqp1 with ⟨p₁, hp₁, _⟩; have := plaqSetDist4D_le_of_mem hp₁ hp₂
  have := plaqDist4D_le_card_sub_one_of_reach γ.card γ rfl hqγ (hConn q hqγ r hr)
  have : 1 ≤ γ.card := Finset.card_pos.mpr hNe; have := plaqDist4D_triangle p₁ q p₂
  have := plaqDist4D_triangle q r p₂; unfold polyDistFromSet2; omega

private lemma exp_three_eq_mul_two_set (x : ℝ) : Real.exp (3 * x) = Real.exp x * Real.exp (2 * x) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma sum_forbidden_exp_bounds_set (N : ℕ) (L : Fin 4 → ℕ) (P C : Finset (Plaq4D' L)) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    (∑ γ ∈ forbiddenPolymers4D (plaqSetEdges P) C, ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 * (P.card : ℝ) + (C.card : ℝ)) ∧
    (∑ γ ∈ forbiddenPolymers4D (plaqSetEdges P) C, ‖polymerActivity4DC N β γ‖ * Real.exp (γ.card : ℝ) ≤ 4 * (P.card : ℝ) + (C.card : ℝ)) := by
  have hB : ((plaqSetEdges P).card : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le P
  have h3 : ∑ γ ∈ forbiddenPolymers4D (plaqSetEdges P) C, ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 * (P.card : ℝ) + (C.card : ℝ) :=
    (sum_forbidden_exp3_le N L (plaqSetEdges P) C hDecay).trans (by linarith)
  exact ⟨h3, (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans h3⟩

private lemma decoupled_set_term1_le (N : ℕ) (L : Fin 4 → ℕ) {P₁ P₂ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) :
    let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) N β
    let T₁ := forbiddenPolymers4D (plaqSetEdges P₁) C₁; let T₂ := forbiddenPolymers4D (plaqSetEdges P₂) C₂
    let A := Λ \ T₂; let T₁' := T₁ \ T₂
    ‖polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A -
      polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ‖ ≤
      2 * (Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) *
        (4 * (P₁.card : ℝ) + (C₁.card : ℝ))) * Real.exp (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ A T₁'
  have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁'A : T₁' ⊆ A := fun γ hγ => Finset.mem_sdiff.mpr ⟨hT₁Λ (Finset.mem_sdiff.mp hγ).1, (Finset.mem_sdiff.mp hγ).2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds_set N L P₁ C₁ hDecay
  rw [norm_sub_rev]
  have hMet := Z2D4Thermo.polymerRatio_diff_le_metric incompat4D_refl incompat4D_symm (z := z)
    (a := fun γ => (γ.card : ℝ)) (b := fun γ => 2 * (γ.card : ℝ)) (size := Finset.card)
    (dist := polyDistFromSet2 P₂ C₂) (δ := 1) (by norm_num) (Finset.sdiff_subset : A ⊆ Λ) hT₁'A hDecay
    (fun γ hγ => Finset.card_pos.mpr (mem_PolymerBox4D.mp hγ).1) (fun _ _ => by linarith)
    (fun γ hγ => polyDistFromSet2_eq_zero_of_mem_forbidden hC₂ (by
      rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotA⟩; by_contra hNot; exact hNotA (Finset.mem_sdiff.mpr ⟨hγΛ, hNot⟩)))
    (fun γ hγ γ' hγ' hInc => polyDistFromSet2_tri hP₂ C₂ hγ hγ' hInc)
  have hEach : ∀ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2 P₂ C₂ γ : ℝ)) ≤
      Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    have hDist : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) + (polyDistFromSet2 P₂ C₂ γ : ℝ) := by
      exact_mod_cast setDist_le_of_mem_forbidden1 hP₂ hC₁ (Finset.mem_sdiff.mp hγ).1
    have h1 : 1 + (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have h2 : Real.exp (-1 * (polyDistFromSet2 P₂ C₂ γ : ℝ)) ≤
        Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ) + (γ.card : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hExpD : (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2 P₂ C₂ γ : ℝ)) ≤
        Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) :=
      (mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    calc ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2 P₂ C₂ γ : ℝ))
        = (‖z γ‖ * Real.exp (γ.card : ℝ)) * ((1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2 P₂ C₂ γ : ℝ))) := by ring
      _ ≤ (‖z γ‖ * Real.exp (γ.card : ℝ)) * (Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hExpD (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      _ = Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := by
          rw [exp_three_eq_mul_two_set]; ring
  have hW : ∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2 P₂ C₂ γ : ℝ)) ≤
      Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) :=
    ((Finset.sum_le_sum hEach).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
        mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum3) (Real.exp_nonneg _))
  have hExpT1' : Real.exp (∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤ Real.exp (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) :=
    Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
      mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum1)
  have hnn : 0 ≤ 4 * (P₁.card : ℝ) + (C₁.card : ℝ) :=
    add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num)) hExpT1'
    (Real.exp_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) hnn)))

private lemma decoupled_set_term2_le (N : ℕ) (L : Fin 4 → ℕ) {P₁ P₂ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) :
    let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) N β
    let T₁ := forbiddenPolymers4D (plaqSetEdges P₁) C₁; let T₂ := forbiddenPolymers4D (plaqSetEdges P₂) C₂
    let T₁' := T₁ \ T₂; let T₁₂ := T₁ ∩ T₂
    ‖(polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) *
      (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))‖ ≤
      (Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) *
        (4 * (P₁.card : ℝ) + (C₁.card : ℝ))) * Real.exp (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ T₁' T₁₂
  have hKP := hDecay.toKoteckyPreissCond; have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁₂Sub : T₁₂ ⊆ Λ \ T₁' := fun γ hγ => by rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩; exact Finset.mem_sdiff.mpr ⟨hT₁Λ h1, fun h => (Finset.mem_sdiff.mp h).2 h2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds_set N L P₁ C₁ hDecay
  rw [norm_mul, norm_sub_rev]
  have hR1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP (S := T₁') (Finset.sdiff_subset.trans hT₁Λ)
  have hR2_0 := polymerZ_sdiff_ratio_sub_one_le incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset) hT₁₂Sub
  have hexp_sub : ∀ u : ℝ, Real.exp u - 1 ≤ u * Real.exp u := fun u => by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  have hEach : ∀ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤
      Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩
    have hDist0 := setDist_le_of_mem_forbidden1 (P₂ := P₂) (C₂ := C₂) hP₂ hC₁ h1
    rw [polyDistFromSet2_eq_zero_of_mem_forbidden hC₂ h2, add_zero] at hDist0
    have hDist : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) := by exact_mod_cast hDist0
    have h1le : 1 ≤ Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])
    exact (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) h1le).trans_eq (by rw [exp_three_eq_mul_two_set]; ring)
  have hSum12 : ∑ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤
      Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) :=
    ((Finset.sum_le_sum hEach).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ =>
        mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum3) (Real.exp_nonneg _))
  have hDisjT : Disjoint T₁' T₁₂ := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hUnionT : T₁' ∪ T₁₂ = T₁ := by
    ext γ; simp only [T₁', T₁₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun h1 => by by_cases h2 : γ ∈ T₂; exact Or.inr ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩⟩
  have hExpComb : Real.exp (∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ)) * Real.exp (∑ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤
      Real.exp (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) := by
    rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]; exact Real.exp_le_exp.mpr hSum1
  exact ((mul_le_mul hR1 (hR2_0.trans (hexp_sub _)) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul hSum12 hExpComb (by positivity) (by positivity))

private lemma decoupled_set_polyRatio_diff_le (N : ℕ) (L : Fin 4 → ℕ) {P₁ P₂ : Finset (Plaq4D' L)}
    (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) :
    ‖polyRatio N L β (plaqSetEdges P₁ ∪ plaqSetEdges P₂) (C₁ ∪ C₂) -
        polyRatio N L β (plaqSetEdges P₁) C₁ * polyRatio N L β (plaqSetEdges P₂) C₂‖ ≤
      12 * (P₁.card : ℝ) * Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ)) *
        Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ)) * Real.exp (3 * (C₁.card : ℝ)) * Real.exp (3 * (C₂.card : ℝ)) := by
  let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) N β
  let T₁ := forbiddenPolymers4D (plaqSetEdges P₁) C₁; let T₂ := forbiddenPolymers4D (plaqSetEdges P₂) C₂
  let A := Λ \ T₂; let T₁' := T₁ \ T₂; let T₁₂ := T₁ ∩ T₂
  have hKP := hDecay.toKoteckyPreissCond
  have hneΛ := polymerZ_ne_zero incompat4D_refl incompat4D_symm hKP
  have hneA := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKP.mono (A := A) Finset.sdiff_subset)
  have hneLT1' := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset)
  have hEq1 : Λ \ (T₁ ∪ T₂) = A \ T₁' := by
    ext γ; simp only [A, T₁', Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hΛ, hU⟩ => ⟨⟨hΛ, fun h2 => hU (Or.inr h2)⟩, fun h => hU (Or.inl h.1)⟩, fun ⟨⟨hΛ, h2⟩, h1⟩ => ⟨hΛ, fun h => h.elim (fun h1' => h1 ⟨h1', h2⟩) h2⟩⟩
  have hEq2 : (Λ \ T₁') \ T₁₂ = Λ \ T₁ := by
    ext γ; simp only [T₁', T₁₂, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun ⟨⟨hΛ, h1'⟩, h12⟩ => ⟨hΛ, fun h1 => by by_cases h2 : γ ∈ T₂; exact h12 ⟨h1, h2⟩; exact h1' ⟨h1, h2⟩⟩, fun ⟨hΛ, h1⟩ => ⟨⟨hΛ, fun h => h1 h.1⟩, fun h => h1 h.1⟩⟩
  have hSplit : polyRatio N L β (plaqSetEdges P₁ ∪ plaqSetEdges P₂) (C₁ ∪ C₂) -
      polyRatio N L β (plaqSetEdges P₁) C₁ * polyRatio N L β (plaqSetEdges P₂) C₂ =
      ((polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A - polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) +
        (polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) *
          (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))) *
      (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) := by
    unfold polyRatio; rw [forbiddenPolymers4D_union]
    change polymerZ (@incompat4D L) z (Λ \ (T₁ ∪ T₂)) / polymerZ (@incompat4D L) z Λ -
      (polymerZ (@incompat4D L) z (Λ \ T₁) / polymerZ (@incompat4D L) z Λ) * (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) = _
    rw [hEq1, ← hEq2]
    set zΛ := polymerZ (@incompat4D L) z Λ; set zA := polymerZ (@incompat4D L) z A
    set zLT1' := polymerZ (@incompat4D L) z (Λ \ T₁'); set zAT1' := polymerZ (@incompat4D L) z (A \ T₁')
    set zLT1 := polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂); field_simp [hneΛ, hneA, hneLT1']; ring
  have hT1 := decoupled_set_term1_le N L hP₂ hDecay hC₁ hC₂; have hT2 := decoupled_set_term2_le N L hP₂ hDecay hC₁ hC₂
  have hB₂ : ((plaqSetEdges P₂).card : ℝ) ≤ 4 * (P₂.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le P₂
  have hRA : ‖polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ‖ ≤ Real.exp (4 * (P₂.card : ℝ) + (C₂.card : ℝ)) :=
    (forbidden_ratio_le_exp N L (plaqSetEdges P₂) C₂ hKP).trans (Real.exp_le_exp.mpr (by linarith))
  set d : ℝ := (plaqSetDist4D P₁ P₂ : ℝ); set b₁ : ℝ := 4 * (P₁.card : ℝ); set b₂ : ℝ := 4 * (P₂.card : ℝ)
  set c₁ : ℝ := (C₁.card : ℝ); set c₂ : ℝ := (C₂.card : ℝ)
  have hb₁1 : 1 ≤ b₁ := by
    have h1 : (1 : ℝ) ≤ (P₁.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP₁
    dsimp only [b₁]; linarith
  have hb₁c₁ : b₁ + c₁ ≤ b₁ * Real.exp c₁ := by have he := Real.add_one_le_exp c₁; nlinarith [Nat.cast_nonneg (α := ℝ) C₁.card]
  rw [hSplit, norm_mul]
  calc _ ≤ (2 * (Real.exp (-d + 1 + c₁ + c₂) * (b₁ + c₁)) * Real.exp (b₁ + c₁) +
            (Real.exp (-d + 1 + c₁ + c₂) * (b₁ + c₁)) * Real.exp (b₁ + c₁)) * Real.exp (b₂ + c₂) :=
        mul_le_mul ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hRA (norm_nonneg _) (by positivity)
    _ = 3 * (b₁ + c₁) * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (b₁ + c₁) * Real.exp (b₂ + c₂)) := by ring
    _ ≤ 3 * (b₁ * Real.exp c₁) * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (b₁ + c₁) * Real.exp (b₂ + c₂)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb₁c₁ (by norm_num)) (by positivity)
    _ = 12 * (P₁.card : ℝ) * Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ)) * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (2 * c₂) := by
        have hE : Real.exp c₁ * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (b₁ + c₁) * Real.exp (b₂ + c₂)) =
            Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ)) * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (2 * c₂) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; simp only [b₁, b₂, Nat.cast_add]; ring
        calc 3 * (b₁ * Real.exp c₁) * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (b₁ + c₁) * Real.exp (b₂ + c₂))
            = (3 * b₁) * (Real.exp c₁ * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (b₁ + c₁) * Real.exp (b₂ + c₂))) := by ring
          _ = 12 * (P₁.card : ℝ) * (Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ)) * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (2 * c₂)) := by
              rw [hE]; dsimp only [b₁]; ring
          _ = _ := by ring
    _ ≤ 12 * (P₁.card : ℝ) * Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ)) * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (3 * c₂) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₂.card])) (by positivity)

private lemma card_biUnion_incidentPlaqs4D_le (B : Finset (Link4D L)) :
    (B.biUnion incidentPlaqs4D).card ≤ 6 * B.card := by
  have h1 : (B.biUnion incidentPlaqs4D).card ≤ ∑ _e ∈ B, 6 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)
  simp only [Finset.sum_const, smul_eq_mul] at h1; omega

private lemma sum_bdry_set_le (L : Fin 4 → ℕ) (P : Finset (Plaq4D' L)) {β : ℝ} (hW : InGapWindow β) :
    ∑ C ∈ bdryClusters4D (plaqSetEdges P), (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤
      2 * (2 : ℝ) ^ (24 * P.card) := by
  have hF : ((plaqSetEdges P).biUnion incidentPlaqs4D).card ≤ 24 * P.card := by
    have := card_biUnion_incidentPlaqs4D_le (plaqSetEdges P); have := card_plaqSetEdges_le P; omega
  exact (sum_bdryClusters_exp3_le L (plaqSetEdges P) hW.1.le (by linarith [hW.2])).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num))

private lemma sum_bdry_union_le (L : Fin 4 → ℕ) (P₁ P₂ : Finset (Plaq4D' L)) {β : ℝ} (hW : InGapWindow β) :
    ∑ C ∈ bdryClusters4D (plaqSetEdges P₁ ∪ plaqSetEdges P₂),
      (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤ 2 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) := by
  have hF : ((plaqSetEdges P₁ ∪ plaqSetEdges P₂).biUnion incidentPlaqs4D).card ≤ 24 * (P₁.card + P₂.card) := by
    have := card_biUnion_incidentPlaqs4D_le (plaqSetEdges P₁ ∪ plaqSetEdges P₂)
    have : (plaqSetEdges P₁ ∪ plaqSetEdges P₂).card ≤ 4 * P₁.card + 4 * P₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (card_plaqSetEdges_le P₁) (card_plaqSetEdges_le P₂))
    omega
  exact (sum_bdryClusters_exp3_le L _ hW.1.le (by linarith [hW.2])).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num))

private lemma sum_bdry_set_prod_le (L : Fin 4 → ℕ) (P₁ P₂ : Finset (Plaq4D' L)) {β : ℝ} (hW : InGapWindow β) :
    ∑ x ∈ bdryClusters4D (plaqSetEdges P₁) ×ˢ bdryClusters4D (plaqSetEdges P₂),
      ((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
        ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ))) ≤ 4 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) := by
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith [hW.1] : (0 : ℝ) ≤ 2 * β)]
  rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
  refine (mul_le_mul (sum_bdry_set_le L P₁ hW) (sum_bdry_set_le L P₂ hW)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)) (by positivity)).trans_eq ?_
  rw [show 24 * (P₁.card + P₂.card) = 24 * P₁.card + 24 * P₂.card by omega, pow_add]; ring

private lemma obsConnCorr4D_zero_of_const_left (N : ℕ) (L : Fin 4 → ℕ) {f₁ f₂ : Config4D N L → ℝ}
    (hf₁ : ∀ U V, f₁ U = f₁ V) (β : ℝ) : obsConnCorr4D N L f₁ f₂ β = 0 := by
  have hZ : SUND4Coupled.partitionFn4D N L β ≠ 0 := (SUND4Coupled.partitionFn4D_pos N L β).ne'
  let c : ℝ := f₁ (fun _ => 1); have h1 : ∀ U, f₁ U = c := fun U => hf₁ U (fun _ => 1)
  have hE1 : obsExpect4D N L f₁ β = c := by
    unfold obsExpect4D; simp_rw [h1]; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ hZ
  have hE12 : obsExpect4D N L (fun U => f₁ U * f₂ U) β = c * obsExpect4D N L f₂ β := by
    unfold obsExpect4D; simp_rw [h1, mul_assoc]; rw [integral_const_mul, mul_div_assoc]
  unfold obsConnCorr4D; rw [hE1, hE12, sub_self]

/-- **All-`N` Volume-Uniform Exponential Decay for Arbitrary Multi-Plaquette Local Observables.** -/
theorem obsConnCorr4D_uniform_exp_decay (N : ℕ) {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ)
    (P₁ P₂ : Finset (Plaq4D' L)) (f₁ f₂ : Config4D N L → ℝ)
    (hf₁Cont : Continuous f₁) (hf₂Cont : Continuous f₂)
    (hf₁1 : ∀ U, |f₁ U| ≤ 1) (hf₂1 : ∀ U, |f₂ U| ≤ 1)
    (hf₁Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₁, U e = V e) → f₁ U = f₁ V)
    (hf₂Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₂, U e = V e) → f₂ U = f₂ V) :
    |obsConnCorr4D N L f₁ f₂ β| ≤
      multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ)) := by
  by_cases hP₁ : P₁.Nonempty
  · by_cases hP₂ : P₂.Nonempty
    · have hβ : 0 ≤ β := hW.1.le
      have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
      have hDecay := koteckyPreissDecayCond_suN_4d N L hβ hW.2; have hKP := hDecay.toKoteckyPreissCond
      set B₁ := plaqSetEdges P₁; set B₂ := plaqSetEdges P₂; set B₁₂ := B₁ ∪ B₂
      set d : ℝ := (plaqSetDist4D P₁ P₂ : ℝ); set E0 : ℝ := Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ))
      have hB₁R : (B₁.card : ℝ) ≤ 4 * (P₁.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le P₁
      have hB₂R : (B₂.card : ℝ) ≤ 4 * (P₂.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le P₂
      have hB₁₂R : (B₁₂.card : ℝ) ≤ 4 * ((P₁.card + P₂.card : ℕ) : ℝ) := by
        have : (B₁₂.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast Finset.card_union_le B₁ B₂
        rw [Nat.cast_add]; linarith
      have hf₁₂1 : ∀ U, |f₁ U * f₂ U| ≤ 1 := fun U => by
        rw [abs_mul]; exact (mul_le_mul (hf₁1 U) (hf₂1 U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hTerm1 : ‖∑ C ∈ (bdryClusters4D B₁₂).filter
            (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
          (obsClusterInt4D N (fun U => f₁ U * f₂ U) β C : ℂ) * polyRatio N L β B₁₂ C‖ ≤
          2 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ C ∈ (bdryClusters4D B₁₂).filter
            (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
            ‖(obsClusterInt4D N (fun U => f₁ U * f₂ U) β C : ℂ) * polyRatio N L β B₁₂ C‖ ≤
              (E0 * Real.exp (-d)) * ((Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ))) := fun C hC => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hI := abs_obsClusterInt4D_le_set N (hf₁Cont.mul hf₂Cont) hf₁₂1 hβ C
          have hR : ‖polyRatio N L β B₁₂ C‖ ≤ Real.exp (4 * ((P₁.card + P₂.card : ℕ) : ℝ) + (C.card : ℝ)) :=
            (forbidden_ratio_le_exp N L B₁₂ C hKP).trans (Real.exp_le_exp.mpr (by linarith))
          have hD : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (C.card : ℝ) + 1 := by exact_mod_cast bridging_setDist_le_card_add_one (Finset.mem_filter.mp hC).2
          have hExp : Real.exp (4 * ((P₁.card + P₂.card : ℕ) : ℝ) + (C.card : ℝ)) ≤ (E0 * Real.exp (-d)) * Real.exp (3 * (C.card : ℝ)) := by
            simp only [E0, d]; rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C.card])
          exact (mul_le_mul hI (hR.trans hExp) (norm_nonneg _) (pow_nonneg he2β _)).trans_eq (by ring)
        exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans
          (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_union_le L P₁ P₂ hW) (by positivity)).trans_eq (by ring))
      have hTerm2 : ‖∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
          (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
            (polyRatio N L β B₁₂ (x.1 ∪ x.2) - polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)‖ ≤
          48 * (P₁.card : ℝ) * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
            ‖(obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
              (polyRatio N L β B₁₂ (x.1 ∪ x.2) - polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)‖ ≤
              (12 * (P₁.card : ℝ) * E0 * Real.exp (-d)) *
                (((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
                  ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hC₁, hC₂⟩
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul (abs_obsClusterInt4D_le_set N hf₁Cont hf₁1 hβ x.1)
              (abs_obsClusterInt4D_le_set N hf₂Cont hf₂1 hβ x.2) (abs_nonneg _) (pow_nonneg he2β _))
            (decoupled_set_polyRatio_diff_le N L hP₁ hP₂ hDecay hC₁ hC₂) (norm_nonneg _)
            (mul_nonneg (pow_nonneg he2β _) (pow_nonneg he2β _))).trans_eq (by ring)
        exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans
          (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_set_prod_le L P₁ P₂ hW) (by positivity)).trans_eq (by ring))
      have hTerm3 : ‖∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
          (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
            (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)‖ ≤
          4 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
            ‖(obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
              (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)‖ ≤
              (E0 * Real.exp (-d)) *
                (((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
                  ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hP, hNot⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hR1 : ‖polyRatio N L β B₁ x.1‖ ≤ Real.exp (4 * (P₁.card : ℝ) + (x.1.card : ℝ)) :=
            (forbidden_ratio_le_exp N L B₁ x.1 hKP).trans (Real.exp_le_exp.mpr (by linarith))
          have hR2 : ‖polyRatio N L β B₂ x.2‖ ≤ Real.exp (4 * (P₂.card : ℝ) + (x.2.card : ℝ)) :=
            (forbidden_ratio_le_exp N L B₂ x.2 hKP).trans (Real.exp_le_exp.mpr (by linarith))
          have hD : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (x.1.card : ℝ) + (x.2.card : ℝ) + 1 := by
            exact_mod_cast overlapping_setDist_le_cards_add_one hC₁ hC₂ hNot
          have hExp : Real.exp (4 * (P₁.card : ℝ) + (x.1.card : ℝ)) * Real.exp (4 * (P₂.card : ℝ) + (x.2.card : ℝ)) ≤
              (E0 * Real.exp (-d)) * (Real.exp (3 * (x.1.card : ℝ)) * Real.exp (3 * (x.2.card : ℝ))) := by
            simp only [E0, d]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) x.1.card, Nat.cast_nonneg (α := ℝ) x.2.card])
          exact (mul_le_mul (mul_le_mul (abs_obsClusterInt4D_le_set N hf₁Cont hf₁1 hβ x.1)
              (abs_obsClusterInt4D_le_set N hf₂Cont hf₂1 hβ x.2) (abs_nonneg _) (pow_nonneg he2β _))
            ((mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)).trans hExp)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (pow_nonneg he2β _) (pow_nonneg he2β _))).trans_eq (by ring)
        exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans
          (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_set_prod_le L P₁ P₂ hW) (by positivity)).trans_eq (by ring))
      have hTri : ∀ a b c : ℂ, ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) le_rfl)
      have hNorm : |obsConnCorr4D N L f₁ f₂ β| = ‖((obsConnCorr4D N L f₁ f₂ β : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hNorm, obsConnCorr4D_three_term_decomp N L B₁ B₂ f₁ f₂ hf₁Cont hf₂Cont hf₁Dep hf₂Dep β]
      refine (hTri _ _ _).trans ((add_le_add (add_le_add hTerm1 hTerm2) hTerm3).trans_eq ?_)
      unfold multiPlaqGapPrefactor; simp only [E0, d]; ring
    · have hEmpty : P₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₂
      have hSym : obsConnCorr4D N L f₁ f₂ β = obsConnCorr4D N L f₂ f₁ β := by
        unfold obsConnCorr4D; rw [mul_comm (obsExpect4D N L f₁ β)]
        congr 1; unfold obsExpect4D; simp_rw [mul_comm (f₁ _)]
      rw [hSym, obsConnCorr4D_zero_of_const_left N L (fun U V => hf₂Dep U V (by simp [hEmpty, plaqSetEdges])) β, abs_zero]
      exact mul_nonneg (multiPlaqGapPrefactor_pos _ _).le (Real.exp_nonneg _)
  · have hEmpty : P₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₁
    rw [obsConnCorr4D_zero_of_const_left N L (fun U V => hf₁Dep U V (by simp [hEmpty, plaqSetEdges])) β, abs_zero]
    exact mul_nonneg (multiPlaqGapPrefactor_pos _ _).le (Real.exp_nonneg _)

/-- **Euclidean-Time Multi-Plaquette Exponential Decay Corollary.** -/
theorem obsConnCorr4D_time_exp_decay (N : ℕ) {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ)
    (P₁ P₂ : Finset (Plaq4D' L)) (f₁ f₂ : Config4D N L → ℝ)
    (hf₁Cont : Continuous f₁) (hf₂Cont : Continuous f₂)
    (hf₁1 : ∀ U, |f₁ U| ≤ 1) (hf₂1 : ∀ U, |f₂ U| ≤ 1)
    (hf₁Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₁, U e = V e) → f₁ U = f₁ V)
    (hf₂Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₂, U e = V e) → f₂ U = f₂ V) :
    |obsConnCorr4D N L f₁ f₂ β| ≤
      multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetTimeDist4D P₁ P₂ : ℝ)) := by
  refine (obsConnCorr4D_uniform_exp_decay N hW L P₁ P₂ f₁ f₂ hf₁Cont hf₂Cont hf₁1 hf₂1 hf₁Dep hf₂Dep).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (multiPlaqGapPrefactor_pos _ _).le)
  have hle : (plaqSetTimeDist4D P₁ P₂ : ℝ) ≤ (plaqSetDist4D P₁ P₂ : ℝ) := by exact_mod_cast plaqSetTimeDist4D_le_plaqSetDist4D P₁ P₂
  linarith

end MultiPlaqDecay
end
end EverythingIsALie.LatticeGauge.SUND4Gap
