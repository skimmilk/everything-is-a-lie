/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.PlaquettePerturbExpansion

/-!
# Volume-Uniform Exponential Connected Decay for General Plaquette Perturbations on `Λ_L`

Proves volume-uniform multi-plaquette exponential connected decay for ANY compact measurable
link-variable space `(G, μ₀)` (`IsProbabilityMeasure μ₀`) and ANY continuous local plaquette
perturbation `η : Plaq4D' L → LinkCfg G L → ℝ` with uniform bound `|η p U| ≤ ε` obeying
`84 · 2²⁰ · e³ · ε ≤ 1`:

- `ppConnCorr_uniform_exp_decay`: for ANY two finite plaquette sets `P₁, P₂ : Finset (Plaq4D' L)`
  and ANY continuous observables `f₁, f₂ : LinkCfg G L → ℝ` with `|f_i U| ≤ 1` depending only on
  `plaqSetEdges P_i`,
  `|ppConnCorr μ₀ η f₁ f₂| ≤ multiPlaqGapPrefactor P₁.card P₂.card * exp (-plaqSetDist4D P₁ P₂)`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm bdryClusters4D
  forbiddenPolymers4D frontierClusters4D card_plaq4DEdges plaqSetEdges plaqSharesEdge4D_refl
  plaqSharesEdge4D_symm mem_PolymerBox4D mem_bdryClusters4D_iff mem_forbiddenPolymers4D_iff
  mem_frontierClusters4D_iff card_frontierClusters4D_le geom_sum_range_le')

noncomputable section

lemma sum_bdryClusters_exp3_le_pp {L : Fin 4 → ℕ} (B : Finset (Link4D L)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hu : (2 : ℝ) ^ 20 * Real.exp 3 * ε ≤ 1 / 2) :
    ∑ C ∈ bdryClusters4D B, ε ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤
      2 * (2 : ℝ) ^ (B.biUnion incidentPlaqs4D).card := by
  classical
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * ε; have hu0 : 0 ≤ u := mul_nonneg (by positivity) hε0
  set F := B.biUnion incidentPlaqs4D; set M := Fintype.card (Plaq4D' L)
  have hSub : bdryClusters4D B ⊆ (Finset.range (M + 1)).biUnion (fun m => frontierClusters4D F m) := fun C hC => by
    refine Finset.mem_biUnion.mpr ⟨C.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ C)),
      mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ?_⟩⟩
    rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩
    exact ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges hep⟩, hpq⟩
  have hDisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (fun m => frontierClusters4D F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
  calc _ ≤ ∑ C ∈ (Finset.range (M + 1)).biUnion (fun m => frontierClusters4D F m),
            ε ^ C.card * Real.exp (3 * (C.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (pow_nonneg hε0 _) (Real.exp_nonneg _)
    _ = ∑ m ∈ Finset.range (M + 1), ∑ C ∈ frontierClusters4D F m,
          ε ^ C.card * Real.exp (3 * (C.card : ℝ)) := Finset.sum_biUnion hDisj
    _ ≤ ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ F.card * u ^ m := Finset.sum_le_sum fun m _ => by
        calc ∑ C ∈ frontierClusters4D F m, ε ^ C.card * Real.exp (3 * (C.card : ℝ))
            = ((frontierClusters4D F m).card : ℝ) * (ε * Real.exp 3) ^ m := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C hC => ?_
              rw [(mem_frontierClusters4D_iff.mp hC).1, mul_pow, ← Real.exp_nat_mul, mul_comm (m : ℝ) 3]
          _ ≤ ((2 : ℝ) ^ F.card * ((2 : ℝ) ^ 20) ^ m) * (ε * Real.exp 3) ^ m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_frontierClusters4D_le m F)
                (pow_nonneg (mul_nonneg hε0 (Real.exp_nonneg 3)) m)
          _ = (2 : ℝ) ^ F.card * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    _ = (2 : ℝ) ^ F.card * ∑ m ∈ Finset.range (M + 1), u ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ F.card * 2 := mul_le_mul_of_nonneg_left
        ((geom_sum_range_le' hu0 (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)) (by positivity)
    _ = 2 * (2 : ℝ) ^ F.card := mul_comm _ _

section MultiPlaqDecay

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
variable (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : Fin 4 → ℕ}
variable (η : Plaq4D' L → LinkCfg G L → ℝ)

private lemma card_plaqSetEdges_le' (P : Finset (Plaq4D' L)) : (plaqSetEdges P).card ≤ 4 * P.card :=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => (card_plaq4DEdges p).le)).trans (by simp; omega)

private lemma exists_plaq_dist_le_card_of_mem_bdryCluster' {P C : Finset (Plaq4D' L)}
    (hC : C ∈ bdryClusters4D (plaqSetEdges P)) {q : Plaq4D' L} (hq : q ∈ C) :
    ∃ p ∈ P, plaqDist4D q p ≤ C.card := by
  rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, heP, her⟩, hrq⟩
  rcases Finset.mem_biUnion.mp heP with ⟨p, hpP, hep⟩
  have h1 := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hrC hrq
  have h2 := plaqDist4D_le_one_of_sharesEdge ⟨e, her, hep⟩
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨q, hq⟩
  have htri := plaqDist4D_triangle q r p; rw [plaqDist4D_symm q r] at htri; exact ⟨p, hpP, by omega⟩

private lemma bridging_setDist_le_card_add_one' {P₁ P₂ C : Finset (Plaq4D' L)}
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

private lemma overlapping_setDist_le_cards_add_one' {P₁ P₂ C₁ C₂ : Finset (Plaq4D' L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂))
    (hNot : ¬ IsDecoupledSet4D (plaqSetEdges P₁) (plaqSetEdges P₂) C₁ C₂) :
    plaqSetDist4D P₁ P₂ ≤ C₁.card + C₂.card + 1 := by
  rw [IsDecoupledSet4D, Finset.not_disjoint_iff] at hNot; rcases hNot with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with heB1 | heC1 <;> rcases Finset.mem_union.mp he2 with heB2 | heC2
  · rcases Finset.mem_biUnion.mp heB1 with ⟨p₁, hp₁, hep₁⟩; rcases Finset.mem_biUnion.mp heB2 with ⟨p₂, hp₂, hep₂⟩
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, hep₂⟩; omega
  · rcases Finset.mem_biUnion.mp heB1 with ⟨p₁, hp₁, hep₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    obtain ⟨p₂, hp₂, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster' hC₂ hq₂
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, heq₂⟩; have := plaqDist4D_triangle p₁ q₂ p₂; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heB2 with ⟨p₂, hp₂, hep₂⟩
    obtain ⟨p₁, hp₁, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster' hC₁ hq₁
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, hep₂⟩
    have ht := plaqDist4D_triangle p₁ q₁ p₂; rw [plaqDist4D_symm p₁ q₁] at ht; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    obtain ⟨p₁, hp₁, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster' hC₁ hq₁
    obtain ⟨p₂, hp₂, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster' hC₂ hq₂
    have := plaqSetDist4D_le_of_mem hp₁ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heq₂⟩
    have ht1 := plaqDist4D_triangle p₁ q₁ p₂; have := plaqDist4D_triangle q₁ q₂ p₂; rw [plaqDist4D_symm p₁ q₁] at ht1; omega

private def polyMinDistSet' (P₂ γ : Finset (Plaq4D' L)) : ℕ :=
  if h : γ.Nonempty ∧ P₂.Nonempty then (γ ×ˢ P₂).inf' (h.1.product h.2) (fun x => plaqDist4D x.1 x.2) else 0
private def polyDistFromSet2' (P₂ C₂ γ : Finset (Plaq4D' L)) : ℕ := polyMinDistSet' P₂ γ - (C₂.card + 1)

private lemma polyMinDistSet'_le_of_mem {P₂ γ : Finset (Plaq4D' L)} {q p₂ : Plaq4D' L}
    (hq : q ∈ γ) (hp₂ : p₂ ∈ P₂) : polyMinDistSet' P₂ γ ≤ plaqDist4D q p₂ := by
  unfold polyMinDistSet'; rw [dif_pos ⟨⟨q, hq⟩, ⟨p₂, hp₂⟩⟩]
  have hMem : (q, p₂) ∈ γ ×ˢ P₂ := Finset.mem_product.mpr ⟨hq, hp₂⟩
  exact Finset.inf'_le (fun x : Plaq4D' L × Plaq4D' L => plaqDist4D x.1 x.2) hMem

private lemma exists_mem_eq_polyMinDistSet' {P₂ γ : Finset (Plaq4D' L)} (hNe : γ.Nonempty) (hP₂ : P₂.Nonempty) :
    ∃ r ∈ γ, ∃ p₂ ∈ P₂, plaqDist4D r p₂ = polyMinDistSet' P₂ γ := by
  obtain ⟨⟨r, p₂⟩, hrp, hmin⟩ := Finset.exists_min_image (γ ×ˢ P₂) (fun x => plaqDist4D x.1 x.2) (hNe.product hP₂)
  rcases Finset.mem_product.mp hrp with ⟨hr, hp₂⟩
  refine ⟨r, hr, p₂, hp₂, le_antisymm ?_ (polyMinDistSet'_le_of_mem hr hp₂)⟩
  unfold polyMinDistSet'; rw [dif_pos ⟨hNe, hP₂⟩]; exact Finset.le_inf' (hNe.product hP₂) _ fun x hx => hmin x hx

private lemma polyDistFromSet2'_eq_zero_of_mem_forbidden {P₂ C₂ γ : Finset (Plaq4D' L)}
    (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) (hγ : γ ∈ forbiddenPolymers4D (plaqSetEdges P₂) C₂) :
    polyDistFromSet2' P₂ C₂ γ = 0 := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨_, q, hqγ, ⟨e, heB, heq⟩ | ⟨q₂, hq₂, hSh⟩⟩
  · rcases Finset.mem_biUnion.mp heB with ⟨p₂, hp₂, hep₂⟩
    have := polyMinDistSet'_le_of_mem hqγ hp₂; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq, hep₂⟩
    unfold polyDistFromSet2'; omega
  · obtain ⟨p₂, hp₂, _⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster' hC₂ hq₂
    have := polyMinDistSet'_le_of_mem hqγ hp₂; have := plaqDist4D_le_one_of_sharesEdge hSh
    have := plaqDist4D_triangle q q₂ p₂; unfold polyDistFromSet2'; omega

private lemma polyDistFromSet2'_tri {P₂ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty) (C₂ : Finset (Plaq4D' L))
    {γ γ' : Finset (Plaq4D' L)} (hγ : γ ∈ PolymerBox4D L) (hγ' : γ' ∈ PolymerBox4D L) (hInc : incompat4D γ γ') :
    polyDistFromSet2' P₂ C₂ γ ≤ polyDistFromSet2' P₂ C₂ γ' + γ'.card := by
  rcases mem_PolymerBox4D.mp hγ with ⟨hNe, _⟩; rcases mem_PolymerBox4D.mp hγ' with ⟨hNe', hConn'⟩
  have hPair : ∃ p ∈ γ, ∃ q' ∈ γ', plaqSharesEdge4D p q' :=
    hInc.elim (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := hNe; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
  rcases hPair with ⟨p, hp, q', hq', hSh⟩; obtain ⟨r', hr', p₂, hp₂, hMin'⟩ := exists_mem_eq_polyMinDistSet' hNe' hP₂
  have := polyMinDistSet'_le_of_mem hp hp₂; have := plaqDist4D_le_one_of_sharesEdge hSh
  have := plaqDist4D_le_card_sub_one_of_reach γ'.card γ' rfl hq' (hConn' q' hq' r' hr')
  have : 1 ≤ γ'.card := Finset.card_pos.mpr hNe'
  have := plaqDist4D_triangle p q' p₂; have := plaqDist4D_triangle q' r' p₂; unfold polyDistFromSet2'; omega

private lemma setDist_le_of_mem_forbidden1' {P₁ P₂ C₁ C₂ γ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty)
    (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hγ : γ ∈ forbiddenPolymers4D (plaqSetEdges P₁) C₁) :
    plaqSetDist4D P₁ P₂ ≤ C₁.card + C₂.card + 1 + γ.card + polyDistFromSet2' P₂ C₂ γ := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, q, hqγ, hTouch⟩
  rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩; obtain ⟨r, hr, p₂, hp₂, hMin⟩ := exists_mem_eq_polyMinDistSet' hNe hP₂
  have hqp1 : ∃ p₁ ∈ P₁, plaqDist4D p₁ q ≤ C₁.card + 1 := by
    rcases hTouch with ⟨e, heB, heq⟩ | ⟨q₁, hq₁, hSh⟩
    · rcases Finset.mem_biUnion.mp heB with ⟨p₁, hp₁, hep₁⟩
      exact ⟨p₁, hp₁, by have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep₁, heq⟩; omega⟩
    · obtain ⟨p₁, hp₁, h1⟩ := exists_plaq_dist_le_card_of_mem_bdryCluster' hC₁ hq₁
      have h2 := plaqDist4D_le_one_of_sharesEdge (plaqSharesEdge4D_symm hSh)
      have ht := plaqDist4D_triangle p₁ q₁ q; rw [plaqDist4D_symm p₁ q₁] at ht; exact ⟨p₁, hp₁, by omega⟩
  rcases hqp1 with ⟨p₁, hp₁, _⟩; have := plaqSetDist4D_le_of_mem hp₁ hp₂
  have := plaqDist4D_le_card_sub_one_of_reach γ.card γ rfl hqγ (hConn q hqγ r hr)
  have : 1 ≤ γ.card := Finset.card_pos.mpr hNe; have := plaqDist4D_triangle p₁ q p₂
  have := plaqDist4D_triangle q r p₂; unfold polyDistFromSet2'; omega

private lemma exp_three_eq_mul_two_pp (x : ℝ) : Real.exp (3 * x) = Real.exp x * Real.exp (2 * x) := by
  rw [← Real.exp_add]; congr 1; ring

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ₀] in
private lemma sum_forbidden_exp_bounds_pp (P C : Finset (Plaq4D' L))
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (ppActivityC μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    (∑ γ ∈ forbiddenPolymers4D (plaqSetEdges P) C, ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 * (P.card : ℝ) + (C.card : ℝ)) ∧
    (∑ γ ∈ forbiddenPolymers4D (plaqSetEdges P) C, ‖ppActivityC μ₀ η γ‖ * Real.exp (γ.card : ℝ) ≤ 4 * (P.card : ℝ) + (C.card : ℝ)) := by
  have hB : ((plaqSetEdges P).card : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le' P
  have h3 : ∑ γ ∈ forbiddenPolymers4D (plaqSetEdges P) C, ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 * (P.card : ℝ) + (C.card : ℝ) :=
    (sum_forbidden_exp3_le_pp μ₀ η (plaqSetEdges P) C hDecay).trans (by linarith)
  exact ⟨h3, (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans h3⟩

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ₀] in
private lemma decoupled_pp_term1_le {P₁ P₂ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty)
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (ppActivityC μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) :
    let Λ := PolymerBox4D L; let z := ppActivityC μ₀ η
    let T₁ := forbiddenPolymers4D (plaqSetEdges P₁) C₁; let T₂ := forbiddenPolymers4D (plaqSetEdges P₂) C₂
    let A := Λ \ T₂; let T₁' := T₁ \ T₂
    ‖polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A -
      polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ‖ ≤
      2 * (Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) *
        (4 * (P₁.card : ℝ) + (C₁.card : ℝ))) * Real.exp (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ A T₁'
  have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁'A : T₁' ⊆ A := fun γ hγ => Finset.mem_sdiff.mpr ⟨hT₁Λ (Finset.mem_sdiff.mp hγ).1, (Finset.mem_sdiff.mp hγ).2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds_pp μ₀ η P₁ C₁ hDecay
  rw [norm_sub_rev]
  have hMet := Z2D4Thermo.polymerRatio_diff_le_metric incompat4D_refl incompat4D_symm (z := z)
    (a := fun γ => (γ.card : ℝ)) (b := fun γ => 2 * (γ.card : ℝ)) (size := Finset.card)
    (dist := polyDistFromSet2' P₂ C₂) (δ := 1) (by norm_num) (Finset.sdiff_subset : A ⊆ Λ) hT₁'A hDecay
    (fun γ hγ => Finset.card_pos.mpr (mem_PolymerBox4D.mp hγ).1) (fun _ _ => by linarith)
    (fun γ hγ => polyDistFromSet2'_eq_zero_of_mem_forbidden hC₂ (by
      rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotA⟩; by_contra hNot; exact hNotA (Finset.mem_sdiff.mpr ⟨hγΛ, hNot⟩)))
    (fun γ hγ γ' hγ' hInc => polyDistFromSet2'_tri hP₂ C₂ hγ hγ' hInc)
  have hEach : ∀ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2' P₂ C₂ γ : ℝ)) ≤
      Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    have hDist : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) + (polyDistFromSet2' P₂ C₂ γ : ℝ) := by
      exact_mod_cast setDist_le_of_mem_forbidden1' hP₂ hC₁ (Finset.mem_sdiff.mp hγ).1
    have h1 : 1 + (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have h2 : Real.exp (-1 * (polyDistFromSet2' P₂ C₂ γ : ℝ)) ≤
        Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ) + (γ.card : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hExpD : (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2' P₂ C₂ γ : ℝ)) ≤
        Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) :=
      (mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    calc ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2' P₂ C₂ γ : ℝ))
        = (‖z γ‖ * Real.exp (γ.card : ℝ)) * ((1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2' P₂ C₂ γ : ℝ))) := by ring
      _ ≤ (‖z γ‖ * Real.exp (γ.card : ℝ)) * (Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hExpD (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      _ = Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := by
          rw [exp_three_eq_mul_two_pp]; ring
  have hW : ∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFromSet2' P₂ C₂ γ : ℝ)) ≤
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

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ₀] in
private lemma decoupled_pp_term2_le {P₁ P₂ : Finset (Plaq4D' L)} (hP₂ : P₂.Nonempty)
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (ppActivityC μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) :
    let Λ := PolymerBox4D L; let z := ppActivityC μ₀ η
    let T₁ := forbiddenPolymers4D (plaqSetEdges P₁) C₁; let T₂ := forbiddenPolymers4D (plaqSetEdges P₂) C₂
    let T₁' := T₁ \ T₂; let T₁₂ := T₁ ∩ T₂
    ‖(polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) *
      (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))‖ ≤
      (Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) *
        (4 * (P₁.card : ℝ) + (C₁.card : ℝ))) * Real.exp (4 * (P₁.card : ℝ) + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ T₁' T₁₂
  have hKP := hDecay.toKoteckyPreissCond; have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁₂Sub : T₁₂ ⊆ Λ \ T₁' := fun γ hγ => by rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩; exact Finset.mem_sdiff.mpr ⟨hT₁Λ h1, fun h => (Finset.mem_sdiff.mp h).2 h2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds_pp μ₀ η P₁ C₁ hDecay
  rw [norm_mul, norm_sub_rev]
  have hR1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP (S := T₁') (Finset.sdiff_subset.trans hT₁Λ)
  have hR2_0 := polymerZ_sdiff_ratio_sub_one_le incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset) hT₁₂Sub
  have hexp_sub : ∀ u : ℝ, Real.exp u - 1 ≤ u * Real.exp u := fun u => by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  have hEach : ∀ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤
      Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩
    have hDist0 := setDist_le_of_mem_forbidden1' (P₂ := P₂) (C₂ := C₂) hP₂ hC₁ h1
    rw [polyDistFromSet2'_eq_zero_of_mem_forbidden hC₂ h2, add_zero] at hDist0
    have hDist : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) := by exact_mod_cast hDist0
    have h1le : 1 ≤ Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])
    exact (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) h1le).trans_eq (by rw [exp_three_eq_mul_two_pp]; ring)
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

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ₀] in
private lemma decoupled_pp_polyRatio_diff_le {P₁ P₂ : Finset (Plaq4D' L)}
    (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty)
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (ppActivityC μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaqSetEdges P₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaqSetEdges P₂)) :
    ‖ppPolyRatio μ₀ η (plaqSetEdges P₁ ∪ plaqSetEdges P₂) (C₁ ∪ C₂) -
        ppPolyRatio μ₀ η (plaqSetEdges P₁) C₁ * ppPolyRatio μ₀ η (plaqSetEdges P₂) C₂‖ ≤
      12 * (P₁.card : ℝ) * Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ)) *
        Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ)) * Real.exp (3 * (C₁.card : ℝ)) * Real.exp (3 * (C₂.card : ℝ)) := by
  let Λ := PolymerBox4D L; let z := ppActivityC μ₀ η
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
  have hSplit : ppPolyRatio μ₀ η (plaqSetEdges P₁ ∪ plaqSetEdges P₂) (C₁ ∪ C₂) -
      ppPolyRatio μ₀ η (plaqSetEdges P₁) C₁ * ppPolyRatio μ₀ η (plaqSetEdges P₂) C₂ =
      ((polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A - polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) +
        (polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) *
          (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))) *
      (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) := by
    unfold ppPolyRatio; rw [forbiddenPolymers4D_union]
    change polymerZ (@incompat4D L) z (Λ \ (T₁ ∪ T₂)) / polymerZ (@incompat4D L) z Λ -
      (polymerZ (@incompat4D L) z (Λ \ T₁) / polymerZ (@incompat4D L) z Λ) * (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) = _
    rw [hEq1, ← hEq2]
    set zΛ := polymerZ (@incompat4D L) z Λ; set zA := polymerZ (@incompat4D L) z A
    set zLT1' := polymerZ (@incompat4D L) z (Λ \ T₁'); set zAT1' := polymerZ (@incompat4D L) z (A \ T₁')
    set zLT1 := polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂); field_simp [hneΛ, hneA, hneLT1']; ring
  have hT1 := decoupled_pp_term1_le μ₀ η hP₂ hDecay hC₁ hC₂
  have hT2 := decoupled_pp_term2_le μ₀ η hP₂ hDecay hC₁ hC₂
  have hB₂ : ((plaqSetEdges P₂).card : ℝ) ≤ 4 * (P₂.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le' P₂
  have hRA : ‖polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ‖ ≤ Real.exp (4 * (P₂.card : ℝ) + (C₂.card : ℝ)) :=
    (forbidden_ratio_le_exp_pp μ₀ η (plaqSetEdges P₂) C₂ hDecay).trans (Real.exp_le_exp.mpr (by linarith))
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

private lemma card_biUnion_incidentPlaqs4D_le' (B : Finset (Link4D L)) :
    (B.biUnion incidentPlaqs4D).card ≤ 6 * B.card := by
  have h1 : (B.biUnion incidentPlaqs4D).card ≤ ∑ _e ∈ B, 6 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)
  simp only [Finset.sum_const, smul_eq_mul] at h1; omega

private lemma sum_bdry_set_le_pp (P : Finset (Plaq4D' L)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    ∑ C ∈ bdryClusters4D (plaqSetEdges P), ε ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤
      2 * (2 : ℝ) ^ (24 * P.card) := by
  have hF : ((plaqSetEdges P).biUnion incidentPlaqs4D).card ≤ 24 * P.card := by
    have := card_biUnion_incidentPlaqs4D_le' (plaqSetEdges P); have := card_plaqSetEdges_le' P; omega
  exact (sum_bdryClusters_exp3_le_pp (plaqSetEdges P) hε0 (by linarith)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num))

private lemma sum_bdry_union_le_pp (P₁ P₂ : Finset (Plaq4D' L)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    ∑ C ∈ bdryClusters4D (plaqSetEdges P₁ ∪ plaqSetEdges P₂),
      ε ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤ 2 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) := by
  have hF : ((plaqSetEdges P₁ ∪ plaqSetEdges P₂).biUnion incidentPlaqs4D).card ≤ 24 * (P₁.card + P₂.card) := by
    have := card_biUnion_incidentPlaqs4D_le' (plaqSetEdges P₁ ∪ plaqSetEdges P₂)
    have : (plaqSetEdges P₁ ∪ plaqSetEdges P₂).card ≤ 4 * P₁.card + 4 * P₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (card_plaqSetEdges_le' P₁) (card_plaqSetEdges_le' P₂))
    omega
  exact (sum_bdryClusters_exp3_le_pp _ hε0 (by linarith)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num))

private lemma sum_bdry_set_prod_le_pp (P₁ P₂ : Finset (Plaq4D' L)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    ∑ x ∈ bdryClusters4D (plaqSetEdges P₁) ×ˢ bdryClusters4D (plaqSetEdges P₂),
      (ε ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
        (ε ^ x.2.card * Real.exp (3 * (x.2.card : ℝ))) ≤ 4 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) := by
  rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
  refine (mul_le_mul (sum_bdry_set_le_pp P₁ hε0 hSmall) (sum_bdry_set_le_pp P₂ hε0 hSmall)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hε0 _) (Real.exp_nonneg _)) (by positivity)).trans_eq ?_
  rw [show 24 * (P₁.card + P₂.card) = 24 * P₁.card + 24 * P₂.card by omega, pow_add]; ring

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
private lemma ppConnCorr_zero_of_const_left (hZpos : 0 < ppZ μ₀ η) {f₁ f₂ : LinkCfg G L → ℝ}
    (hf₁ : ∀ U V, f₁ U = f₁ V) : ppConnCorr μ₀ η f₁ f₂ = 0 := by
  obtain ⟨g₀⟩ : Nonempty G := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ₀ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  let U₀ : LinkCfg G L := fun _ => g₀
  let c : ℝ := f₁ U₀; have h1 : ∀ U, f₁ U = c := fun U => hf₁ U U₀
  have hE1 : ppExpect μ₀ η f₁ = c := by
    unfold ppExpect; simp_rw [h1]; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ hZpos.ne'
  have hE12 : ppExpect μ₀ η (fun U => f₁ U * f₂ U) = c * ppExpect μ₀ η f₂ := by
    unfold ppExpect; simp_rw [h1, mul_assoc]; rw [integral_const_mul, mul_div_assoc]
  unfold ppConnCorr; rw [hE1, hE12, sub_self]

/-- **Unified Volume-Uniform Exponential Connected Decay** for arbitrary continuous local
observables under any bounded plaquette perturbation `|η p U| ≤ ε` with `84 · 2²⁰ · e³ · ε ≤ 1`. -/
theorem ppConnCorr_uniform_exp_decay (hCont : ∀ p, Continuous (η p))
    (hDep : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η p U = η p V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hBound : ∀ p U, |η p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    (P₁ P₂ : Finset (Plaq4D' L)) (f₁ f₂ : LinkCfg G L → ℝ)
    (hf₁Cont : Continuous f₁) (hf₂Cont : Continuous f₂)
    (hf₁1 : ∀ U, |f₁ U| ≤ 1) (hf₂1 : ∀ U, |f₂ U| ≤ 1)
    (hf₁Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₁, U e = V e) → f₁ U = f₁ V)
    (hf₂Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₂, U e = V e) → f₂ U = f₂ V) :
    |ppConnCorr μ₀ η f₁ f₂| ≤
      multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ)) := by
  have hεLt1 : ε < 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * Real.exp 3 := by
      have : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      nlinarith
    nlinarith
  have hZpos : 0 < ppZ μ₀ η := ppZ_pos μ₀ η hCont hεLt1 hBound
  by_cases hP₁ : P₁.Nonempty
  · by_cases hP₂ : P₂.Nonempty
    · have hDecay := koteckyPreissDecayCond_pp μ₀ η hCont hε0 hBound hSmall
      set B₁ := plaqSetEdges P₁; set B₂ := plaqSetEdges P₂; set B₁₂ := B₁ ∪ B₂
      set d : ℝ := (plaqSetDist4D P₁ P₂ : ℝ); set E0 : ℝ := Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ))
      have hB₁R : (B₁.card : ℝ) ≤ 4 * (P₁.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le' P₁
      have hB₂R : (B₂.card : ℝ) ≤ 4 * (P₂.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le' P₂
      have hB₁₂R : (B₁₂.card : ℝ) ≤ 4 * ((P₁.card + P₂.card : ℕ) : ℝ) := by
        have : (B₁₂.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast Finset.card_union_le B₁ B₂
        rw [Nat.cast_add]; linarith
      have hf₁₂1 : ∀ U, |f₁ U * f₂ U| ≤ 1 := fun U => by
        rw [abs_mul]; exact (mul_le_mul (hf₁1 U) (hf₂1 U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hTerm1 : ‖∑ C ∈ (bdryClusters4D B₁₂).filter
            (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
          (ppClusterInt μ₀ η (fun U => f₁ U * f₂ U) C : ℂ) * ppPolyRatio μ₀ η B₁₂ C‖ ≤
          2 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ C ∈ (bdryClusters4D B₁₂).filter
            (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
            ‖(ppClusterInt μ₀ η (fun U => f₁ U * f₂ U) C : ℂ) * ppPolyRatio μ₀ η B₁₂ C‖ ≤
              (E0 * Real.exp (-d)) * (ε ^ C.card * Real.exp (3 * (C.card : ℝ))) := fun C hC => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hI := abs_ppClusterInt_le μ₀ η hCont hBound (hf₁Cont.mul hf₂Cont) hf₁₂1 C
          have hR : ‖ppPolyRatio μ₀ η B₁₂ C‖ ≤ Real.exp (4 * ((P₁.card + P₂.card : ℕ) : ℝ) + (C.card : ℝ)) :=
            (forbidden_ratio_le_exp_pp μ₀ η B₁₂ C hDecay).trans (Real.exp_le_exp.mpr (by linarith))
          have hD : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (C.card : ℝ) + 1 := by exact_mod_cast bridging_setDist_le_card_add_one' (Finset.mem_filter.mp hC).2
          have hExp : Real.exp (4 * ((P₁.card + P₂.card : ℕ) : ℝ) + (C.card : ℝ)) ≤ (E0 * Real.exp (-d)) * Real.exp (3 * (C.card : ℝ)) := by
            simp only [E0, d]; rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C.card])
          exact (mul_le_mul hI (hR.trans hExp) (norm_nonneg _) (pow_nonneg hε0 _)).trans_eq (by ring)
        exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans
          (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_union_le_pp P₁ P₂ hε0 hSmall) (by positivity)).trans_eq (by ring))
      have hTerm2 : ‖∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
          (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
            (ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2) - ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
          48 * (P₁.card : ℝ) * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
            ‖(ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
              (ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2) - ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
              (12 * (P₁.card : ℝ) * E0 * Real.exp (-d)) *
                ((ε ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
                  (ε ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hC₁, hC₂⟩
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul (abs_ppClusterInt_le μ₀ η hCont hBound hf₁Cont hf₁1 x.1)
              (abs_ppClusterInt_le μ₀ η hCont hBound hf₂Cont hf₂1 x.2) (abs_nonneg _) (pow_nonneg hε0 _))
            (decoupled_pp_polyRatio_diff_le μ₀ η hP₁ hP₂ hDecay hC₁ hC₂) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hε0 _) (pow_nonneg hε0 _))).trans_eq (by ring)
        exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans
          (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_set_prod_le_pp P₁ P₂ hε0 hSmall) (by positivity)).trans_eq (by ring))
      have hTerm3 : ‖∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
          (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
            (ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
          4 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
            ‖(ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
              (ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
              (E0 * Real.exp (-d)) *
                ((ε ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
                  (ε ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hP, hNot⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hR1 : ‖ppPolyRatio μ₀ η B₁ x.1‖ ≤ Real.exp (4 * (P₁.card : ℝ) + (x.1.card : ℝ)) :=
            (forbidden_ratio_le_exp_pp μ₀ η B₁ x.1 hDecay).trans (Real.exp_le_exp.mpr (by linarith))
          have hR2 : ‖ppPolyRatio μ₀ η B₂ x.2‖ ≤ Real.exp (4 * (P₂.card : ℝ) + (x.2.card : ℝ)) :=
            (forbidden_ratio_le_exp_pp μ₀ η B₂ x.2 hDecay).trans (Real.exp_le_exp.mpr (by linarith))
          have hD : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (x.1.card : ℝ) + (x.2.card : ℝ) + 1 := by
            exact_mod_cast overlapping_setDist_le_cards_add_one' hC₁ hC₂ hNot
          have hExp : Real.exp (4 * (P₁.card : ℝ) + (x.1.card : ℝ)) * Real.exp (4 * (P₂.card : ℝ) + (x.2.card : ℝ)) ≤
              (E0 * Real.exp (-d)) * (Real.exp (3 * (x.1.card : ℝ)) * Real.exp (3 * (x.2.card : ℝ))) := by
            simp only [E0, d]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) x.1.card, Nat.cast_nonneg (α := ℝ) x.2.card])
          exact (mul_le_mul (mul_le_mul (abs_ppClusterInt_le μ₀ η hCont hBound hf₁Cont hf₁1 x.1)
              (abs_ppClusterInt_le μ₀ η hCont hBound hf₂Cont hf₂1 x.2) (abs_nonneg _) (pow_nonneg hε0 _))
            ((mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)).trans hExp)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (pow_nonneg hε0 _) (pow_nonneg hε0 _))).trans_eq (by ring)
        exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans
          (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_set_prod_le_pp P₁ P₂ hε0 hSmall) (by positivity)).trans_eq (by ring))
      have hTri : ∀ a b c : ℂ, ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) le_rfl)
      have hNorm : |ppConnCorr μ₀ η f₁ f₂| = ‖((ppConnCorr μ₀ η f₁ f₂ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hNorm, ppConnCorr_three_term_decomp μ₀ η hCont hDep B₁ B₂ f₁ f₂ hf₁Cont hf₂Cont hf₁Dep hf₂Dep]
      refine (hTri _ _ _).trans ((add_le_add (add_le_add hTerm1 hTerm2) hTerm3).trans_eq ?_)
      unfold multiPlaqGapPrefactor; simp only [E0, d]; ring
    · have hEmpty : P₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₂
      have hSym : ppConnCorr μ₀ η f₁ f₂ = ppConnCorr μ₀ η f₂ f₁ := by
        unfold ppConnCorr; rw [mul_comm (ppExpect μ₀ η f₁)]
        congr 1; unfold ppExpect; simp_rw [mul_comm (f₁ _)]
      rw [hSym, ppConnCorr_zero_of_const_left μ₀ η hZpos (fun U V => hf₂Dep U V (by simp [hEmpty, plaqSetEdges])), abs_zero]
      exact mul_nonneg (multiPlaqGapPrefactor_pos _ _).le (Real.exp_nonneg _)
  · have hEmpty : P₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₁
    rw [ppConnCorr_zero_of_const_left μ₀ η hZpos (fun U V => hf₁Dep U V (by simp [hEmpty, plaqSetEdges])), abs_zero]
    exact mul_nonneg (multiPlaqGapPrefactor_pos _ _).le (Real.exp_nonneg _)

end MultiPlaqDecay

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
