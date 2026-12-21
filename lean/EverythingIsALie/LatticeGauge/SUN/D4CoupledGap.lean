/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4CoupledGapExpansion
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4ThermodynamicAreaLaw

/-!
# Coupled 4D Non-Abelian `SU(N)` Lattice Gauge Theory: Uniform Strong-Coupling Mass Gap

Proves volume-uniform and `N`-uniform exponential decay of connected two-point plaquette
correlations (a strong-coupling mass-gap lower bound `m(β) > 0`) for coupled 4D pure `SU(N)`
Yang–Mills lattice gauge theory for every `N ≥ 2` (including pure `SU(3)` Yang–Mills, the QCD
gauge group) at nonzero isotropic spatial and temporal coupling `β > 0` on arbitrary finite
open-boundary boxes `L : Fin 4 → ℕ`:

- Explicit `N`- and `L`-independent strong-coupling window
  `InGapWindow β := 0 < β ∧ 84 * 2^20 * e^3 * (e^{2β} - 1) ≤ 1`
  (numerically `0 < β ≤ (1 / 2) * log (1 + (84 * 2^20 * e^3)⁻¹) ≈ 2.8 × 10⁻¹⁰`),
  using `KoteckyPreissDecayCond` (`a γ = |γ|`, `b γ = 2 |γ|`, `δ = 1`).
- Exponential decay of all three terms in `connPlaqCorr4D_three_term_decomp`: bridging clusters,
  link-disjoint cluster pairs (bounded via `Z2D4Thermo.polymerRatio_diff_le_metric`), and
  overlapping product pairs, yielding
  `|connPlaqCorr4D N L p₁ p₂ β| ≤ suNGapPrefactor β * exp(-suNMassGapLowerBound β * d)`
  for both 4D `ℓ∞` separation `plaqDist4D` (`connPlaqCorr4D_uniform_exp_decay`) and Euclidean
  time separation `timeDist4D` (`connPlaqCorr4D_time_exp_decay`), with
  `suNMassGapLowerBound β = 1` and `suNGapPrefactor β = 27 * 2^49 * e^9`.
- Non-vacuity single-plaquette variance positivity `connPlaqCorr4D_singlePlaq_pos` for every
  `N ≥ 2` and every `β : ℝ`, pure `SU(3)` Yang–Mills (the QCD gauge group) benchmark
  `su3_ym_coupled_mass_gap_benchmark`, and master summary `lattice_suN_d4_coupled_mass_gap_master`.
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
  forbiddenPolymers4D singlePlaqBox singlePlaq0 plaqEdge1 plaqEdge2 plaqEdge3 plaqEdge4
  plaqEdge1_ne_edge2 plaqEdge1_ne_edge3 plaqEdge1_ne_edge4 card_plaq4DEdges plaqSetEdges
  plaqSharesEdge4D_refl plaqSharesEdge4D_symm mem_PolymerBox4D mem_bdryClusters4D_iff
  mem_forbiddenPolymers4D_iff)
noncomputable section

/-! ### 1. Cluster Distance Lower Bounds & Decoupled Polymer-Ratio Sensitivity -/

section ExponentialDecay
variable {L : Fin 4 → ℕ}

private lemma abs_obsClusterInt4D_le (N : ℕ) {f : Config4D N L → ℝ} (hfCont : Continuous f)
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

private lemma bridging_dist_le_card_add_one {p₁ p₂ : Plaq4D' L} {C : Finset (Plaq4D' L)}
    (hNot : ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C)) :
    plaqDist4D p₁ p₂ ≤ C.card + 1 := by
  rw [IsDecoupled4D, Finset.not_disjoint_iff] at hNot; rcases hNot with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with heB1 | heC1 <;> rcases Finset.mem_union.mp he2 with heB2 | heC2
  · have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heB2⟩; omega
  · rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩; rcases mem_bdryComp'.mp hq₂ with ⟨_, r₂, hr₂C, ⟨e₂, he₂B, he₂r⟩, hr₂q⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heq₂⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₂C hr₂q
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, he₂r, he₂B⟩; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₂, hr₂C⟩
    have := plaqDist4D_triangle p₁ q₂ p₂; have ht2 := plaqDist4D_triangle q₂ r₂ p₂; rw [plaqDist4D_symm q₂ r₂] at ht2; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases mem_bdryComp'.mp hq₁ with ⟨_, r₁, hr₁C, ⟨e₁, he₁B, he₁r⟩, hr₁q⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, he₁B, he₁r⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₁C hr₁q
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heB2⟩; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr₁C⟩
    have := plaqDist4D_triangle p₁ r₁ p₂; have := plaqDist4D_triangle r₁ q₁ p₂; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    rcases mem_bdryComp'.mp hq₁ with ⟨hq₁C, r₁, hr₁C, ⟨e₁, he₁B, he₁r⟩, hr₁q⟩
    rcases mem_bdryComp'.mp hq₂ with ⟨hq₂C, r₂, hr₂C, ⟨e₂, he₂B, he₂r⟩, hr₂q⟩
    have hPath : Relation.ReflTransGen (adjIn4D C) r₁ r₂ := (hr₁q.tail ⟨hq₁C, hq₂C, ⟨e, heq₁, heq₂⟩⟩).trans (reflTransGen_adjIn4D_symm' hr₂q)
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, he₁B, he₁r⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₁C hPath
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, he₂r, he₂B⟩; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr₁C⟩
    have := plaqDist4D_triangle p₁ r₁ p₂; have := plaqDist4D_triangle r₁ r₂ p₂; omega

private lemma overlapping_dist_le_cards_add_one {p₁ p₂ : Plaq4D' L} {C₁ C₂ : Finset (Plaq4D' L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂))
    (hNot : ¬ IsDecoupled4D p₁ p₂ C₁ C₂) : plaqDist4D p₁ p₂ ≤ C₁.card + C₂.card + 1 := by
  rw [IsDecoupled4D, Finset.not_disjoint_iff] at hNot; rcases hNot with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with heB1 | heC1 <;> rcases Finset.mem_union.mp he2 with heB2 | heC2
  · have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heB2⟩; omega
  · rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heq₂⟩; have := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq₂
    have := plaqDist4D_triangle p₁ q₂ p₂; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩
    have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq₁; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heB2⟩
    have ht := plaqDist4D_triangle p₁ q₁ p₂; rw [plaqDist4D_symm p₁ q₁] at ht; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq₁; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heq₂⟩
    have := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq₂; have ht1 := plaqDist4D_triangle p₁ q₁ p₂
    have := plaqDist4D_triangle q₁ q₂ p₂; rw [plaqDist4D_symm p₁ q₁] at ht1; omega

/-- Minimum `ℓ∞` distance from a polymer `γ` to `p₂`, shifted by the radius `|C₂| + 1`. -/
private def polyMinDist (p₂ : Plaq4D' L) (γ : Finset (Plaq4D' L)) : ℕ :=
  if h : γ.Nonempty then γ.inf' h (fun q => plaqDist4D q p₂) else 0
private def polyDistFrom2 (p₂ : Plaq4D' L) (C₂ : Finset (Plaq4D' L)) (γ : Finset (Plaq4D' L)) : ℕ :=
  polyMinDist p₂ γ - (C₂.card + 1)

private lemma polyMinDist_le_of_mem {p₂ : Plaq4D' L} {γ : Finset (Plaq4D' L)} {q : Plaq4D' L} (hq : q ∈ γ) :
    polyMinDist p₂ γ ≤ plaqDist4D q p₂ := by
  unfold polyMinDist; rw [dif_pos ⟨q, hq⟩]; exact Finset.inf'_le (fun r => plaqDist4D r p₂) hq

private lemma exists_mem_eq_polyMinDist {p₂ : Plaq4D' L} {γ : Finset (Plaq4D' L)} (hNe : γ.Nonempty) :
    ∃ r ∈ γ, plaqDist4D r p₂ = polyMinDist p₂ γ := by
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image γ (fun q => plaqDist4D q p₂) hNe
  refine ⟨r, hr, le_antisymm ?_ (polyMinDist_le_of_mem hr)⟩
  unfold polyMinDist; rw [dif_pos hNe]; exact Finset.le_inf' hNe _ fun q hq => hmin q hq

private lemma polyDistFrom2_eq_zero_of_mem_forbidden {p₂ : Plaq4D' L} {C₂ γ : Finset (Plaq4D' L)}
    (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) (hγ : γ ∈ forbiddenPolymers4D (plaq4DEdges p₂) C₂) :
    polyDistFrom2 p₂ C₂ γ = 0 := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨_, q, hqγ, ⟨e, heB, heq⟩ | ⟨q₂, hq₂, hSh⟩⟩
  · have h1 := polyMinDist_le_of_mem (p₂ := p₂) hqγ; have h2 := plaqDist4D_le_one_of_sharesEdge ⟨e, heq, heB⟩
    unfold polyDistFrom2; omega
  · have h1 := polyMinDist_le_of_mem (p₂ := p₂) hqγ; have h2 := plaqDist4D_le_one_of_sharesEdge hSh
    have h3 := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq₂; have ht := plaqDist4D_triangle q q₂ p₂
    unfold polyDistFrom2; omega

private lemma polyDistFrom2_tri (p₂ : Plaq4D' L) (C₂ : Finset (Plaq4D' L)) {γ γ' : Finset (Plaq4D' L)}
    (hγ : γ ∈ PolymerBox4D L) (hγ' : γ' ∈ PolymerBox4D L) (hInc : incompat4D γ γ') :
    polyDistFrom2 p₂ C₂ γ ≤ polyDistFrom2 p₂ C₂ γ' + γ'.card := by
  rcases mem_PolymerBox4D.mp hγ with ⟨hNe, _⟩; rcases mem_PolymerBox4D.mp hγ' with ⟨hNe', hConn'⟩
  have hPair : ∃ p ∈ γ, ∃ q' ∈ γ', plaqSharesEdge4D p q' :=
    hInc.elim (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := hNe; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
  rcases hPair with ⟨p, hp, q', hq', hSh⟩
  obtain ⟨r', hr', hMin'⟩ := exists_mem_eq_polyMinDist (p₂ := p₂) hNe'
  have h1 := polyMinDist_le_of_mem (p₂ := p₂) hp; have h2 := plaqDist4D_le_one_of_sharesEdge hSh
  have h3 := plaqDist4D_le_card_sub_one_of_reach γ'.card γ' rfl hq' (hConn' q' hq' r' hr')
  have hpos : 1 ≤ γ'.card := Finset.card_pos.mpr hNe'
  have ht1 := plaqDist4D_triangle p q' p₂; have ht2 := plaqDist4D_triangle q' r' p₂
  unfold polyDistFrom2; omega

private lemma dist_le_of_mem_forbidden1 {p₁ p₂ : Plaq4D' L} {C₁ C₂ γ : Finset (Plaq4D' L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hγ : γ ∈ forbiddenPolymers4D (plaq4DEdges p₁) C₁) :
    plaqDist4D p₁ p₂ ≤ C₁.card + C₂.card + 1 + γ.card + polyDistFrom2 p₂ C₂ γ := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, q, hqγ, hTouch⟩
  rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
  obtain ⟨r, hr, hMin⟩ := exists_mem_eq_polyMinDist (p₂ := p₂) hNe
  have hqp1 : plaqDist4D p₁ q ≤ C₁.card + 1 := by
    rcases hTouch with ⟨e, heB, heq⟩ | ⟨q₁, hq₁, hSh⟩
    · have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB, heq⟩; omega
    · have h1 := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq₁
      have h2 := plaqDist4D_le_one_of_sharesEdge (plaqSharesEdge4D_symm hSh)
      have ht := plaqDist4D_triangle p₁ q₁ q; rw [plaqDist4D_symm p₁ q₁] at ht; omega
  have hqr := plaqDist4D_le_card_sub_one_of_reach γ.card γ rfl hqγ (hConn q hqγ r hr)
  have hpos : 1 ≤ γ.card := Finset.card_pos.mpr hNe
  have ht1 := plaqDist4D_triangle p₁ q p₂; have ht2 := plaqDist4D_triangle q r p₂
  unfold polyDistFrom2; omega

private lemma exp_three_eq_mul_two (x : ℝ) : Real.exp (3 * x) = Real.exp x * Real.exp (2 * x) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma sum_forbidden_exp_bounds (N : ℕ) (L : Fin 4 → ℕ) (p : Plaq4D' L) (C : Finset (Plaq4D' L)) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    (∑ γ ∈ forbiddenPolymers4D (plaq4DEdges p) C, ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 + (C.card : ℝ)) ∧
    (∑ γ ∈ forbiddenPolymers4D (plaq4DEdges p) C, ‖polymerActivity4DC N β γ‖ * Real.exp (γ.card : ℝ) ≤ 4 + (C.card : ℝ)) := by
  have h3 : ∑ γ ∈ forbiddenPolymers4D (plaq4DEdges p) C, ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 + (C.card : ℝ) := by
    have h := sum_forbidden_exp3_le N L (plaq4DEdges p) C hDecay; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
  exact ⟨h3, (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans h3⟩

private lemma decoupled_term1_le (N : ℕ) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁))
    (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) :
    let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) N β
    let T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁; let T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
    let A := Λ \ T₂; let T₁' := T₁ \ T₂
    ‖polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A -
      polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ‖ ≤
      2 * (Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ))) *
        Real.exp (4 + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ A T₁'
  have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁'A : T₁' ⊆ A := fun γ hγ => Finset.mem_sdiff.mpr ⟨hT₁Λ (Finset.mem_sdiff.mp hγ).1, (Finset.mem_sdiff.mp hγ).2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds N L p₁ C₁ hDecay
  rw [norm_sub_rev]
  have hMet := Z2D4Thermo.polymerRatio_diff_le_metric incompat4D_refl incompat4D_symm (z := z)
    (a := fun γ => (γ.card : ℝ)) (b := fun γ => 2 * (γ.card : ℝ)) (size := Finset.card)
    (dist := polyDistFrom2 p₂ C₂) (δ := 1) (by norm_num) (Finset.sdiff_subset : A ⊆ Λ) hT₁'A hDecay
    (fun γ hγ => Finset.card_pos.mpr (mem_PolymerBox4D.mp hγ).1) (fun _ _ => by linarith)
    (fun γ hγ => polyDistFrom2_eq_zero_of_mem_forbidden hC₂ (by
      rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotA⟩; by_contra hNot; exact hNotA (Finset.mem_sdiff.mpr ⟨hγΛ, hNot⟩)))
    (fun γ hγ γ' hγ' hInc => polyDistFrom2_tri p₂ C₂ hγ hγ' hInc)
  have hEach : ∀ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤
      Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    have hDist : (plaqDist4D p₁ p₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) + (polyDistFrom2 p₂ C₂ γ : ℝ) := by
      exact_mod_cast dist_le_of_mem_forbidden1 hC₁ (Finset.mem_sdiff.mp hγ).1
    have h1 : 1 + (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have h2 : Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ) + (γ.card : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hExpD : (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤
        Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) :=
      (mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    have hM := mul_le_mul_of_nonneg_left hExpD (mul_nonneg (norm_nonneg (z γ)) (Real.exp_nonneg (γ.card : ℝ)))
    exact (by linarith : _ ≤ _).trans (hM.trans_eq (by rw [exp_three_eq_mul_two]; ring))
  have hW : ∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤
      Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ)) :=
    ((Finset.sum_le_sum hEach).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
        mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum3) (Real.exp_nonneg _))
  have hExpT1' : Real.exp (∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤ Real.exp (4 + (C₁.card : ℝ)) :=
    Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
      mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum1)
  have h4c1nn : 0 ≤ 4 + (C₁.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) C₁.card]
  exact hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num)) hExpT1'
    (Real.exp_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) h4c1nn)))

private lemma decoupled_term2_le (N : ℕ) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁))
    (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) :
    let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) N β
    let T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁; let T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
    let T₁' := T₁ \ T₂; let T₁₂ := T₁ ∩ T₂
    ‖(polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) *
      (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))‖ ≤
      (Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ))) *
        Real.exp (4 + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ T₁' T₁₂
  have hKP := hDecay.toKoteckyPreissCond
  have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁₂Sub : T₁₂ ⊆ Λ \ T₁' := fun γ hγ => by
    rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩; exact Finset.mem_sdiff.mpr ⟨hT₁Λ h1, fun h => (Finset.mem_sdiff.mp h).2 h2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds N L p₁ C₁ hDecay
  rw [norm_mul, norm_sub_rev]
  have hR1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP (S := T₁') (Finset.sdiff_subset.trans hT₁Λ)
  have hR2_0 := polymerZ_sdiff_ratio_sub_one_le incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset) hT₁₂Sub
  have hexp_sub : ∀ u : ℝ, Real.exp u - 1 ≤ u * Real.exp u := fun u => by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  have hEach : ∀ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤
      Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩
    have hDist0 := dist_le_of_mem_forbidden1 (p₂ := p₂) (C₂ := C₂) hC₁ h1
    rw [polyDistFrom2_eq_zero_of_mem_forbidden hC₂ h2, add_zero] at hDist0
    have hDist : (plaqDist4D p₁ p₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) := by exact_mod_cast hDist0
    have h1le : 1 ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])
    exact (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) h1le).trans_eq (by rw [exp_three_eq_mul_two]; ring)
  have hSum12 : ∑ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤
      Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ)) :=
    ((Finset.sum_le_sum hEach).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ =>
        mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum3) (Real.exp_nonneg _))
  have hDisjT : Disjoint T₁' T₁₂ := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hUnionT : T₁' ∪ T₁₂ = T₁ := by
    ext γ; simp only [T₁', T₁₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun h1 => by by_cases h2 : γ ∈ T₂; exact Or.inr ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩⟩
  have hExpComb : Real.exp (∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ)) *
      Real.exp (∑ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤ Real.exp (4 + (C₁.card : ℝ)) := by
    rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]; exact Real.exp_le_exp.mpr hSum1
  have h4c1nn : 0 ≤ 4 + (C₁.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) C₁.card]
  exact ((mul_le_mul hR1 (hR2_0.trans (hexp_sub _)) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul hSum12 hExpComb (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mul_nonneg (Real.exp_nonneg _) h4c1nn))

/-- Exponentially decaying polymer-ratio factorization error for decoupled cluster pairs `(C₁, C₂)`. -/
private lemma decoupled_polyRatio_diff_le (N : ℕ) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁))
    (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) :
    ‖polyRatio N L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (C₁ ∪ C₂) -
        polyRatio N L β (plaq4DEdges p₁) C₁ * polyRatio N L β (plaq4DEdges p₂) C₂‖ ≤
      12 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) * Real.exp (3 * (C₁.card : ℝ)) * Real.exp (3 * (C₂.card : ℝ)) := by
  let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) N β
  let T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁; let T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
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
  have hSplit : polyRatio N L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (C₁ ∪ C₂) -
      polyRatio N L β (plaq4DEdges p₁) C₁ * polyRatio N L β (plaq4DEdges p₂) C₂ =
      ((polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A - polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) +
       (polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) * (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))) *
      (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) := by
    unfold polyRatio; rw [forbiddenPolymers4D_union]
    change polymerZ (@incompat4D L) z (Λ \ (T₁ ∪ T₂)) / polymerZ (@incompat4D L) z Λ -
      (polymerZ (@incompat4D L) z (Λ \ T₁) / polymerZ (@incompat4D L) z Λ) * (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) = _
    rw [hEq1, ← hEq2]
    set zΛ := polymerZ (@incompat4D L) z Λ; set zA := polymerZ (@incompat4D L) z A; set zLT1' := polymerZ (@incompat4D L) z (Λ \ T₁')
    set zAT1' := polymerZ (@incompat4D L) z (A \ T₁'); set zLT1 := polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂); field_simp [hneΛ, hneA, hneLT1']; ring
  have hT1 := decoupled_term1_le N L p₁ p₂ hDecay hC₁ hC₂; have hT2 := decoupled_term2_le N L p₁ p₂ hDecay hC₁ hC₂
  have hRA : ‖polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ‖ ≤ Real.exp (4 + (C₂.card : ℝ)) := by
    have h := forbidden_ratio_le_exp N L (plaq4DEdges p₂) C₂ hKP; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
  set d : ℝ := (plaqDist4D p₁ p₂ : ℝ); set c₁ : ℝ := (C₁.card : ℝ); set c₂ : ℝ := (C₂.card : ℝ)
  have h4c1 : 4 + c₁ ≤ 4 * Real.exp c₁ := by linarith [Real.add_one_le_exp c₁, Nat.cast_nonneg (α := ℝ) C₁.card]
  have h4c1nn : 0 ≤ 4 + c₁ := by linarith [Nat.cast_nonneg (α := ℝ) C₁.card]
  have hExpProdNN : 0 ≤ Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂) :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hMainNN : 0 ≤ 2 * (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁) + (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) h4c1nn)) (Real.exp_nonneg _)) (mul_nonneg (mul_nonneg (Real.exp_nonneg _) h4c1nn) (Real.exp_nonneg _))
  rw [hSplit, norm_mul]
  calc _ ≤ (2 * (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁) + (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁)) * Real.exp (4 + c₂) :=
        mul_le_mul ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hRA (norm_nonneg _) hMainNN
    _ = 3 * (4 + c₁) * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂)) := by ring
    _ ≤ 3 * (4 * Real.exp c₁) * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4c1 (by norm_num)) hExpProdNN
    _ = 12 * Real.exp 9 * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (2 * c₂) := by
        have hE : Real.exp c₁ * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂)) = Real.exp 9 * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (2 * c₂) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination 12 * hE
    _ ≤ 12 * Real.exp 9 * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (3 * c₂) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₂.card]))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _))

/-! ### 2. Main Volume-Uniform and `N`-Uniform Exponential Decay Theorems -/

private lemma sum_bdry_single_le (L : Fin 4 → ℕ) (p : Plaq4D' L) {β : ℝ} (hW : InGapWindow β) :
    ∑ C ∈ bdryClusters4D (plaq4DEdges p), (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤ (2 : ℝ) ^ 25 := by
  have hF : ((plaq4DEdges p).biUnion incidentPlaqs4D).card ≤ 24 :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp [card_plaq4DEdges])
  exact (sum_bdryClusters_exp3_le L (plaq4DEdges p) hW.1.le (by linarith [hW.2])).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num)).trans_eq (by rw [← pow_succ']))

private lemma sum_bdry_prod_le (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ} (hW : InGapWindow β) :
    ∑ x ∈ bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂),
      ((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
        ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ))) ≤ (2 : ℝ) ^ 50 := by
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith [hW.1] : (0 : ℝ) ≤ 2 * β)]
  rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
  exact (mul_le_mul (sum_bdry_single_le L p₁ hW) (sum_bdry_single_le L p₂ hW)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _))
    (pow_nonneg (by norm_num) 25)).trans_eq (by rw [← pow_add])

private lemma connPlaqCorr4D_term1_le (N : ℕ) {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    ‖∑ C ∈ (bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂)).filter
        (fun C => ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C)),
      (obsClusterInt4D N (fun U => plaqObs4D N p₁ U * plaqObs4D N p₂ U) β C : ℂ) *
        polyRatio N L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) C‖ ≤
      (2 : ℝ) ^ 49 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := by
  have hβ : 0 ≤ β := hW.1.le
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  have hKP := (koteckyPreissDecayCond_suN_4d N L hβ hW.2).toKoteckyPreissCond
  have hB12 : (plaq4DEdges p₁ ∪ plaq4DEdges p₂).card ≤ 8 :=
    (Finset.card_union_le _ _).trans (by rw [card_plaq4DEdges, card_plaq4DEdges])
  have hF12 : ((plaq4DEdges p₁ ∪ plaq4DEdges p₂).biUnion incidentPlaqs4D).card ≤ 48 :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp; omega)
  have hS12 : ∑ C ∈ bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂),
      (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤ (2 : ℝ) ^ 49 :=
    (sum_bdryClusters_exp3_le L _ hβ (by linarith [hW.2])).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF12) (by norm_num)).trans_eq (by rw [← pow_succ']))
  have hf12_1 : ∀ U, |plaqObs4D N p₁ U * plaqObs4D N p₂ U| ≤ 1 := fun U => by
    rw [abs_mul]; exact (mul_le_mul (abs_plaqObs4D_le_one N p₁ U) (abs_plaqObs4D_le_one N p₂ U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hE9d : 0 ≤ Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hEach : ∀ C ∈ (bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂)).filter
      (fun C => ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C)),
      ‖(obsClusterInt4D N (fun U => plaqObs4D N p₁ U * plaqObs4D N p₂ U) β C : ℂ) *
        polyRatio N L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) C‖ ≤
        (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * ((Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ))) := fun C hC => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hI := abs_obsClusterInt4D_le N ((continuous_plaqObs4D N p₁).mul (continuous_plaqObs4D N p₂)) hf12_1 hβ C
    have hB12R : ((plaq4DEdges p₁ ∪ plaq4DEdges p₂).card : ℝ) ≤ 8 := by exact_mod_cast hB12
    have hR : ‖polyRatio N L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) C‖ ≤ Real.exp (8 + (C.card : ℝ)) :=
      (forbidden_ratio_le_exp N L _ C hKP).trans (Real.exp_le_exp.mpr (by linarith))
    have hD : (plaqDist4D p₁ p₂ : ℝ) ≤ (C.card : ℝ) + 1 := by exact_mod_cast bridging_dist_le_card_add_one (Finset.mem_filter.mp hC).2
    have hExp : Real.exp (8 + (C.card : ℝ)) ≤ (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * Real.exp (3 * (C.card : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C.card])
    exact (mul_le_mul hI (hR.trans hExp) (norm_nonneg _) (pow_nonneg he2β _)).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg hE9d (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _))))).trans
    (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hS12 hE9d).trans_eq (by ring))

private lemma connPlaqCorr4D_term2_le (N : ℕ) {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    ‖∑ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
      (obsClusterInt4D N (plaqObs4D N p₁) β x.1 : ℂ) * (obsClusterInt4D N (plaqObs4D N p₂) β x.2 : ℂ) *
        (polyRatio N L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (x.1 ∪ x.2) -
          polyRatio N L β (plaq4DEdges p₁) x.1 * polyRatio N L β (plaq4DEdges p₂) x.2)‖ ≤
      12 * (2 : ℝ) ^ 50 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := by
  have hβ : 0 ≤ β := hW.1.le
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  have hDecay := koteckyPreissDecayCond_suN_4d N L hβ hW.2
  have h12nn : 0 ≤ 12 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hEach : ∀ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
      ‖(obsClusterInt4D N (plaqObs4D N p₁) β x.1 : ℂ) * (obsClusterInt4D N (plaqObs4D N p₂) β x.2 : ℂ) *
        (polyRatio N L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (x.1 ∪ x.2) -
          polyRatio N L β (plaq4DEdges p₁) x.1 * polyRatio N L β (plaq4DEdges p₂) x.2)‖ ≤
      (12 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) *
        (((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
          ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hC₁, hC₂⟩
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul (abs_obsClusterInt4D_le N (continuous_plaqObs4D N p₁) (abs_plaqObs4D_le_one N p₁) hβ x.1)
        (abs_obsClusterInt4D_le N (continuous_plaqObs4D N p₂) (abs_plaqObs4D_le_one N p₂) hβ x.2) (abs_nonneg _) (pow_nonneg he2β _))
      (decoupled_polyRatio_diff_le N L p₁ p₂ hDecay hC₁ hC₂) (norm_nonneg _) (mul_nonneg (pow_nonneg he2β _) (pow_nonneg he2β _))).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      mul_nonneg h12nn (mul_nonneg (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)) (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)))))).trans
    (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_prod_le L p₁ p₂ hW) h12nn).trans_eq (by ring))

private lemma connPlaqCorr4D_term3_le (N : ℕ) {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    ‖∑ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
      (obsClusterInt4D N (plaqObs4D N p₁) β x.1 : ℂ) * (obsClusterInt4D N (plaqObs4D N p₂) β x.2 : ℂ) *
        (polyRatio N L β (plaq4DEdges p₁) x.1 * polyRatio N L β (plaq4DEdges p₂) x.2)‖ ≤
      (2 : ℝ) ^ 50 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := by
  have hβ : 0 ≤ β := hW.1.le
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  have hKP := (koteckyPreissDecayCond_suN_4d N L hβ hW.2).toKoteckyPreissCond
  have hE9d : 0 ≤ Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hEach : ∀ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
      ‖(obsClusterInt4D N (plaqObs4D N p₁) β x.1 : ℂ) * (obsClusterInt4D N (plaqObs4D N p₂) β x.2 : ℂ) *
        (polyRatio N L β (plaq4DEdges p₁) x.1 * polyRatio N L β (plaq4DEdges p₂) x.2)‖ ≤
      (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) *
        (((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
          ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨hP, hNot⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hR1 : ‖polyRatio N L β (plaq4DEdges p₁) x.1‖ ≤ Real.exp (4 + (x.1.card : ℝ)) := by
      have h := forbidden_ratio_le_exp N L (plaq4DEdges p₁) x.1 hKP; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
    have hR2 : ‖polyRatio N L β (plaq4DEdges p₂) x.2‖ ≤ Real.exp (4 + (x.2.card : ℝ)) := by
      have h := forbidden_ratio_le_exp N L (plaq4DEdges p₂) x.2 hKP; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
    have hD : (plaqDist4D p₁ p₂ : ℝ) ≤ (x.1.card : ℝ) + (x.2.card : ℝ) + 1 := by exact_mod_cast overlapping_dist_le_cards_add_one hC₁ hC₂ hNot
    have hExp : Real.exp (4 + (x.1.card : ℝ)) * Real.exp (4 + (x.2.card : ℝ)) ≤
        (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * (Real.exp (3 * (x.1.card : ℝ)) * Real.exp (3 * (x.2.card : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) x.1.card, Nat.cast_nonneg (α := ℝ) x.2.card])
    exact (mul_le_mul (mul_le_mul (abs_obsClusterInt4D_le N (continuous_plaqObs4D N p₁) (abs_plaqObs4D_le_one N p₁) hβ x.1)
        (abs_obsClusterInt4D_le N (continuous_plaqObs4D N p₂) (abs_plaqObs4D_le_one N p₂) hβ x.2) (abs_nonneg _) (pow_nonneg he2β _))
      ((mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)).trans hExp)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (pow_nonneg he2β _) (pow_nonneg he2β _))).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      mul_nonneg hE9d (mul_nonneg (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)) (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)))))).trans
    (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_prod_le L p₁ p₂ hW) hE9d).trans_eq (by ring))

/-- **All-`N` Volume-Uniform Exponential Decay of Connected Plaquette Correlations** in coupled 4D
pure `SU(N)` Yang–Mills lattice gauge theory across every `N : ℕ` (in particular every `N ≥ 2`),
every finite 4D box `L : Fin 4 → ℕ`, every `β` in `InGapWindow`, and every pair of plaquettes. -/
theorem connPlaqCorr4D_uniform_exp_decay (N : ℕ) {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ)
    (p₁ p₂ : Plaq4D' L) :
    |connPlaqCorr4D N L p₁ p₂ β| ≤
      suNGapPrefactor β * Real.exp (-suNMassGapLowerBound β * (plaqDist4D p₁ p₂ : ℝ)) := by
  have hTri : ∀ a b c : ℂ, ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) le_rfl)
  have h1 := connPlaqCorr4D_term1_le N hW L p₁ p₂; have h2 := connPlaqCorr4D_term2_le N hW L p₁ p₂; have h3 := connPlaqCorr4D_term3_le N hW L p₁ p₂
  have hNorm : |connPlaqCorr4D N L p₁ p₂ β| = ‖((connPlaqCorr4D N L p₁ p₂ β : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hNorm, connPlaqCorr4D_three_term_decomp]
  have h250 : (2 : ℝ) ^ 50 = 2 * (2 : ℝ) ^ 49 := by rw [← pow_succ']
  refine (hTri _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_)
  unfold suNGapPrefactor suNMassGapLowerBound; rw [neg_one_mul, h250]; ring

/-- **Euclidean-Time Exponential Decay Corollary:** connected plaquette correlations decay
exponentially in Euclidean time separation `timeDist4D p₁ p₂` with the same uniform mass-gap bound. -/
theorem connPlaqCorr4D_time_exp_decay (N : ℕ) {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ)
    (p₁ p₂ : Plaq4D' L) :
    |connPlaqCorr4D N L p₁ p₂ β| ≤
      suNGapPrefactor β * Real.exp (-suNMassGapLowerBound β * (timeDist4D p₁ p₂ : ℝ)) := by
  refine (connPlaqCorr4D_uniform_exp_decay N hW L p₁ p₂).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (suNGapPrefactor_pos β).le)
  have hle : (timeDist4D p₁ p₂ : ℝ) ≤ (plaqDist4D p₁ p₂ : ℝ) := by exact_mod_cast timeDist4D_le_plaqDist4D p₁ p₂
  have hm := suNMassGapLowerBound_pos β; nlinarith

end ExponentialDecay

/-! ### 3. Non-Vacuity Variance Positivity, Pure `SU(3)` Yang–Mills Benchmark & Master Theorem -/

section BenchmarkAndMaster

private lemma singlePlaq_unique'' (p : Plaq4D' singlePlaqBox) : p = singlePlaq0 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; fin_cases μ <;> fin_cases ν <;> simp [singlePlaqBox] at hlt hμ hν
  have hv : v = fun _ => 0 := funext fun ρ => Fin.ext (by fin_cases ρ; exact congrArg Fin.val hμ; exact Nat.lt_one_iff.mp (v 1).2; exact Nat.lt_one_iff.mp (v 2).2; exact congrArg Fin.val hν)
  subst hv; rfl

private lemma integral_plaqHol_singlePlaq_real (N : ℕ) (f : CompactSU N → ℝ) (hf : Continuous f) :
    ∫ U, f (plaqHol4D N U singlePlaq0) ∂(μConfig4D N singlePlaqBox) = ∫ g, f g ∂(suNHaarMeasure N) := by
  let e₀ := plaqEdge1 singlePlaq0
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.comp (continuous_plaqHol4D N singlePlaq0)).continuousOn
  have hInt : Integrable (fun z => f (plaqHol4D N ((splitLinkEquiv N e₀).symm z) singlePlaq0))
      ((suNHaarMeasure N).prod (Measure.pi fun _ : {l : Link4D singlePlaqBox // l ≠ e₀} => suNHaarMeasure N)) :=
    Integrable.of_bound ((hf.measurable.comp (measurable_plaqHol4D N singlePlaq0)).comp (splitLinkEquiv N e₀).symm.measurable).aestronglyMeasurable M (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  rw [← (measurePreserving_splitLinkEquiv_symm N e₀).integral_comp' (g := fun U => f (plaqHol4D N U singlePlaq0)), integral_prod_symm _ hInt]
  have hInner : ∀ v : {l : Link4D singlePlaqBox // l ≠ e₀} → CompactSU N,
      ∫ u, f (plaqHol4D N ((splitLinkEquiv N e₀).symm (u, v)) singlePlaq0) ∂(suNHaarMeasure N) = ∫ g, f g ∂(suNHaarMeasure N) := fun v => by
    have h12 := plaqEdge1_ne_edge2 singlePlaq0; have h13 := plaqEdge1_ne_edge3 singlePlaq0; have h14 := plaqEdge1_ne_edge4 singlePlaq0
    let B : CompactSU N := v ⟨plaqEdge2 singlePlaq0, h12.symm⟩ * (v ⟨plaqEdge3 singlePlaq0, h13.symm⟩)⁻¹ * (v ⟨plaqEdge4 singlePlaq0, h14.symm⟩)⁻¹
    simp_rw [show ∀ u : CompactSU N, plaqHol4D N ((splitLinkEquiv N e₀).symm (u, v)) singlePlaq0 = u * B from fun u => by simp [plaqHol4D, splitLinkEquiv, e₀, h12.symm, h13.symm, h14.symm, B, mul_assoc]]
    exact integral_mul_right_eq_self (μ := suNHaarMeasure N) f B
  simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]

/-- **Non-Vacuity Single-Plaquette Variance Positivity:** on `singlePlaqBox = ![1, 0, 0, 1]`, for
every `N ≥ 2` and every `β : ℝ`, `0 < connPlaqCorr4D N singlePlaqBox singlePlaq0 singlePlaq0 β`. -/
theorem connPlaqCorr4D_singlePlaq_pos {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    0 < connPlaqCorr4D N singlePlaqBox singlePlaq0 singlePlaq0 β := by
  have huniv : (Finset.univ : Finset (Plaq4D' singlePlaqBox)) = {singlePlaq0} := by ext p; simp [singlePlaq_unique'' p]
  have hBoltz : ∀ U : Config4D N singlePlaqBox, boltzmann4D N β U = linkWeight N β (plaqHol4D N U singlePlaq0) := fun U => by unfold boltzmann4D; rw [huniv, Finset.prod_singleton]
  let φ : CompactSU N → ℝ := fun g => suNReTr N g / (N : ℝ); have hφCont : Continuous φ := (suNReTr_continuous N).div_const _
  have hZ : SUND4Coupled.partitionFn4D N singlePlaqBox β = linkPartition N β := by
    unfold SUND4Coupled.partitionFn4D; simp_rw [hBoltz]; rw [integral_plaqHol_singlePlaq_real N (linkWeight N β) (continuous_linkWeight N β), linkPartition]
  have hE1 : plaqExpect4D N singlePlaqBox singlePlaq0 β = (∫ g, φ g * linkWeight N β g ∂(suNHaarMeasure N)) / linkPartition N β := by
    unfold plaqExpect4D; rw [hZ]; congr 1; simp_rw [hBoltz]; exact integral_plaqHol_singlePlaq_real N _ (hφCont.mul (continuous_linkWeight N β))
  have hE2 : twoPlaqExpect4D N singlePlaqBox singlePlaq0 singlePlaq0 β = (∫ g, (φ g * φ g) * linkWeight N β g ∂(suNHaarMeasure N)) / linkPartition N β := by
    unfold twoPlaqExpect4D; rw [hZ]; congr 1; simp_rw [hBoltz]; exact integral_plaqHol_singlePlaq_real N _ ((hφCont.mul hφCont).mul (continuous_linkWeight N β))
  set m : ℝ := plaqExpect4D N singlePlaqBox singlePlaq0 β; let h : CompactSU N → ℝ := fun g => (φ g - m) ^ 2 * linkWeight N β g
  have hhCont : Continuous h := ((hφCont.sub continuous_const).pow 2).mul (continuous_linkWeight N β)
  have hVar : connPlaqCorr4D N singlePlaqBox singlePlaq0 singlePlaq0 β = (∫ g, h g ∂(suNHaarMeasure N)) / linkPartition N β := by
    have hi1 : Integrable (fun g => (φ g * φ g) * linkWeight N β g) (suNHaarMeasure N) := ((hφCont.mul hφCont).mul (continuous_linkWeight N β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun g => 2 * m * (φ g * linkWeight N β g)) (suNHaarMeasure N) := (continuous_const.mul (hφCont.mul (continuous_linkWeight N β))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi12 : Integrable (fun g => (φ g * φ g) * linkWeight N β g - 2 * m * (φ g * linkWeight N β g)) (suNHaarMeasure N) := hi1.sub hi2
    have hi3 : Integrable (fun g => m ^ 2 * linkWeight N β g) (suNHaarMeasure N) := (continuous_const.mul (continuous_linkWeight N β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hExpH : ∫ g, h g ∂(suNHaarMeasure N) = (∫ g, (φ g * φ g) * linkWeight N β g ∂(suNHaarMeasure N)) - 2 * m * (∫ g, φ g * linkWeight N β g ∂(suNHaarMeasure N)) + m ^ 2 * linkPartition N β := by
      simp_rw [show ∀ g : CompactSU N, h g = (φ g * φ g) * linkWeight N β g - 2 * m * (φ g * linkWeight N β g) + m ^ 2 * linkWeight N β g from fun g => by dsimp only [h]; ring]
      rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, linkPartition]
    have hZne := (linkPartition_pos N β).ne'; have hmEq : ∫ g, φ g * linkWeight N β g ∂(suNHaarMeasure N) = m * linkPartition N β := by rw [hE1, div_mul_cancel₀ _ hZne]
    rw [connPlaqCorr4D, hE2, hExpH, hmEq]; field_simp [hZne]; ring
  have hDiffVal : φ 1 ≠ φ (suNCenterGen N hN) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hφ1 : φ 1 = 1 := by dsimp only [φ]; rw [suNReTr_one, div_self hNpos.ne']
    have hφc : φ (suNCenterGen N hN) = (suNCenterPhase N).re := by
      dsimp only [φ]; unfold suNReTr
      rw [suNCenterGen_val, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, mul_div_cancel_right₀ _ hNpos.ne']
    rw [hφ1, hφc]; intro hEq
    have hNorm : (suNCenterPhase N).re ^ 2 + (suNCenterPhase N).im ^ 2 = 1 := by
      have hms := congrArg Complex.re (suNCenterPhase_mul_star N); simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re] at hms; linarith
    have him : (suNCenterPhase N).im = 0 := by nlinarith [sq_nonneg (suNCenterPhase N).im]
    exact suNCenterPhase_ne_one hN (Complex.ext (by simp [hEq.symm]) (by simp [him]))
  have hg0 : ∃ g₀ : CompactSU N, 0 < h g₀ := by
    by_cases h1 : φ 1 = m
    · exact ⟨suNCenterGen N hN, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (h1 ▸ hDiffVal.symm))) (linkWeight_pos N β _)⟩
    · exact ⟨1, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) (linkWeight_pos N β _)⟩
  obtain ⟨g₀, hg₀_pos⟩ := hg0; let S : Set (CompactSU N) := {g | h g₀ / 2 < h g}; have hS_open : IsOpen S := isOpen_lt continuous_const hhCont
  have hS_meas : 0 < (suNHaarMeasure N).real S := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨pos_iff_ne_zero.mpr (hS_open.measure_ne_zero (suNHaarMeasure N) ⟨g₀, by show h g₀ / 2 < h g₀; linarith⟩), measure_lt_top _ S⟩
  have hh_int_pos : 0 < ∫ g, h g ∂(suNHaarMeasure N) := by
    have hmono : ∫ g, S.indicator (fun _ => h g₀ / 2) g ∂(suNHaarMeasure N) ≤ ∫ g, h g ∂(suNHaarMeasure N) :=
      integral_mono ((integrable_const _).indicator hS_open.measurableSet) (hhCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g => by
        by_cases hg : g ∈ S; (rw [Set.indicator_of_mem hg]; exact (show h g₀ / 2 < h g from hg).le)
        rw [Set.indicator_of_notMem hg]; exact mul_nonneg (sq_nonneg _) (linkWeight_pos N β g).le
    rw [integral_indicator_const _ hS_open.measurableSet, smul_eq_mul] at hmono; nlinarith
  rw [hVar]; exact div_pos hh_int_pos (linkPartition_pos N β)

/-- **Pure `SU(3)` Yang–Mills (the QCD gauge group, `N = 3`) Coupled 4D Mass-Gap Benchmark.** -/
theorem su3_ym_coupled_mass_gap_benchmark :
    (∃ β₀ : ℝ, 0 < β₀ ∧ InGapWindow β₀ ∧ 0 < suNGapPrefactor β₀ ∧ 0 < suNMassGapLowerBound β₀ ∧
      0 < connPlaqCorr4D 3 singlePlaqBox singlePlaq0 singlePlaq0 β₀) ∧
    (∀ {β : ℝ}, InGapWindow β →
      0 < suNGapPrefactor β ∧ 0 < suNMassGapLowerBound β ∧
      ∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L),
        |connPlaqCorr4D 3 L p₁ p₂ β| ≤ suNGapPrefactor β * Real.exp (-suNMassGapLowerBound β * (plaqDist4D p₁ p₂ : ℝ)) ∧
        |connPlaqCorr4D 3 L p₁ p₂ β| ≤ suNGapPrefactor β * Real.exp (-suNMassGapLowerBound β * (timeDist4D p₁ p₂ : ℝ))) ∧
    (∀ β : ℝ, 0 < connPlaqCorr4D 3 singlePlaqBox singlePlaq0 singlePlaq0 β) := by
  refine ⟨?_, fun {_β} hW => ⟨suNGapPrefactor_pos _, suNMassGapLowerBound_pos _, fun L p₁ p₂ =>
    ⟨connPlaqCorr4D_uniform_exp_decay 3 hW L p₁ p₂, connPlaqCorr4D_time_exp_decay 3 hW L p₁ p₂⟩⟩,
    fun β => connPlaqCorr4D_singlePlaq_pos (N := 3) (by decide) β⟩
  obtain ⟨β₀, hβ₀, hW₀, hC₀, hm₀⟩ := gapWindow_nonempty
  exact ⟨β₀, hβ₀, hW₀, hC₀, hm₀, connPlaqCorr4D_singlePlaq_pos (N := 3) (by decide) β₀⟩

/-- **Master Summary Theorem for Coupled 4D Pure `SU(N)` Yang–Mills (`N ≥ 2`) Mass Gap.** -/
theorem lattice_suN_d4_coupled_mass_gap_master :
    (∀ (N : ℕ) (L : Fin 4 → ℕ) (p : Plaq4D' L) (g : GaugeTransform4D N L) (U : Config4D N L),
      |plaqObs4D N p U| ≤ 1 ∧ plaqObs4D N p (gaugeAct4D N g U) = plaqObs4D N p U) ∧
    (∃ β₀ : ℝ, 0 < β₀ ∧ InGapWindow β₀ ∧ 0 < suNGapPrefactor β₀ ∧ 0 < suNMassGapLowerBound β₀ ∧
      ∀ {N : ℕ}, 2 ≤ N → 0 < connPlaqCorr4D N singlePlaqBox singlePlaq0 singlePlaq0 β₀) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ {β : ℝ}, InGapWindow β →
      0 < suNGapPrefactor β ∧ 0 < suNMassGapLowerBound β ∧
      (∀ L : Fin 4 → ℕ, KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
        (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) ∧
      (∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L),
        |connPlaqCorr4D N L p₁ p₂ β| ≤ suNGapPrefactor β * Real.exp (-suNMassGapLowerBound β * (plaqDist4D p₁ p₂ : ℝ)) ∧
        |connPlaqCorr4D N L p₁ p₂ β| ≤ suNGapPrefactor β * Real.exp (-suNMassGapLowerBound β * (timeDist4D p₁ p₂ : ℝ)))) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ β : ℝ, 0 < connPlaqCorr4D N singlePlaqBox singlePlaq0 singlePlaq0 β) := by
  refine ⟨fun N L p g U => ⟨abs_plaqObs4D_le_one N p U, plaqObs4D_gauge_invariant N g U p⟩, ?_,
    fun {N} _ {_β} hW => ⟨suNGapPrefactor_pos _, suNMassGapLowerBound_pos _,
      fun L => koteckyPreissDecayCond_suN_4d N L hW.1.le hW.2,
      fun L p₁ p₂ => ⟨connPlaqCorr4D_uniform_exp_decay N hW L p₁ p₂, connPlaqCorr4D_time_exp_decay N hW L p₁ p₂⟩⟩,
    fun hN β => connPlaqCorr4D_singlePlaq_pos hN β⟩
  obtain ⟨β₀, hβ₀, hW₀, hC₀, hm₀⟩ := gapWindow_nonempty
  exact ⟨β₀, hβ₀, hW₀, hC₀, hm₀, fun hN => connPlaqCorr4D_singlePlaq_pos hN β₀⟩

end BenchmarkAndMaster
end
end EverythingIsALie.LatticeGauge.SUND4Gap
