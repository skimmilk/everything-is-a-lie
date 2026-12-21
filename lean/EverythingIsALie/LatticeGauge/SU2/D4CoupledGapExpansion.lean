/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.D4CoupledAreaLaw

/-!
# Coupled 4D `SU(2)` Lattice Gauge Theory: Observables, 4D Metric, and Connected Expansion

Foundations for the strong-coupling mass-gap bound in coupled 4D Euclidean `SU(2)` Wilson lattice
gauge theory (`LatticeSU2D4CoupledGap.lean`):
1. Gauge-invariant fundamental plaquette observable `plaqObs4D`, finite-volume expectations
   `plaqExpect4D`, `twoPlaqExpect4D`, connected correlator `connPlaqCorr4D`, and Haar integrals.
2. The 4D `ℓ∞` basepoint distance `plaqDist4D` dominating Euclidean time separation `timeDist4D`,
   connected diameter bounds, and minimum polymer distance `polyMinDist`.
3. General boundary-cluster polymer expansion `expect4D_eq_sum_bdryClusters` and exact three-term
   factorization `connPlaqCorr4D_eq_three_sums` into bridging clusters, overlapping pairs, and
   link-separated pairs.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4Gap
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 (Plaq4D Link4D Site4D stepSite plaq4DEdges plaqSharesEdge4D
  adjIn4D reachIn4D bdryComponent4D plaqNeighbors4D card_plaqNeighbors4D_le_twenty
  incidentPlaqs4D card_incidentPlaqs4D_le_six mem_incidentPlaqs4D_of_mem_edges)
open EverythingIsALie.LatticeGauge.SU2D4Coupled MeasureTheory
noncomputable section

/-! ### 1. Gauge-Invariant Plaquette Observables, Connected Correlator, and 4D Plaquette Metric -/

section ObservablesAndMetric
variable {L : Fin 4 → ℕ}

/-- Locally gauge-invariant normalized fundamental plaquette observable `χ₁(U_p) / 2`. -/
def plaqObs4D (p : Plaq4D L) (U : Config4D L) : ℝ := su2CharOnGroup 1 (plaqHol4D U p) / 2
lemma continuous_plaqObs4D (p : Plaq4D L) : Continuous (plaqObs4D p) := ((continuous_su2CharOnGroup 1).comp (continuous_plaqHol4D p)).div_const 2
lemma measurable_plaqObs4D (p : Plaq4D L) : Measurable (plaqObs4D p) := ((continuous_su2CharOnGroup 1).measurable.comp (measurable_plaqHol4D p)).div_const 2
lemma abs_plaqObs4D_le_one (p : Plaq4D L) (U : Config4D L) : |plaqObs4D p U| ≤ 1 := by
  have h1 := abs_su2CharOnGroup_le 1 (plaqHol4D U p); norm_num at h1; unfold plaqObs4D; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
lemma plaqObs4D_eq_of_eq_on_edges {U V : Config4D L} {p : Plaq4D L} (h : ∀ e ∈ plaq4DEdges p, U e = V e) : plaqObs4D p U = plaqObs4D p V := by
  unfold plaqObs4D; rw [plaqHol4D_eq_of_eq_on_edges h]
theorem plaqObs4D_gauge_invariant (g : GaugeTransform4D L) (U : Config4D L) (p : Plaq4D L) : plaqObs4D p (gaugeAct4D g U) = plaqObs4D p U := by
  unfold plaqObs4D; rw [plaqHol4D_gaugeAct, su2CharOnGroup_conj]

/-- Finite-volume plaquette expectations and connected two-plaquette correlator. -/
def plaqExpect4D (L : Fin 4 → ℕ) (p : Plaq4D L) (β : ℝ) : ℝ :=
  (∫ U, plaqObs4D p U * boltzmann4D β U ∂(μConfig4D L)) / partitionFn4D L β
def twoPlaqExpect4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β : ℝ) : ℝ :=
  (∫ U, plaqObs4D p₁ U * plaqObs4D p₂ U * boltzmann4D β U ∂(μConfig4D L)) / partitionFn4D L β
def connPlaqCorr4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β : ℝ) : ℝ :=
  twoPlaqExpect4D L p₁ p₂ β - plaqExpect4D L p₁ β * plaqExpect4D L p₂ β

lemma boltzmann4D_ge_exp_neg (β : ℝ) (U : Config4D L) : Real.exp (-|β|) ^ Fintype.card (Plaq4D L) ≤ boltzmann4D β U := by
  rw [boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
  obtain ⟨h, hh⟩ := su2_exists_conj_torus (plaqHol4D U p); rw [← linkWeight_conj β _ h, hh, linkWeight_torus]
  exact Real.exp_le_exp.mpr (by have h1 : |β * Real.cos (Real.arccos ((plaqHol4D U p).1 0 0).re)| ≤ |β| := (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one _)); linarith [(abs_le.mp h1).1])
lemma boltzmann4D_pos (β : ℝ) (U : Config4D L) : 0 < boltzmann4D β U := lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) (boltzmann4D_ge_exp_neg β U)
private lemma abs_expect_le_one {f : Config4D L → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) (β : ℝ) :
    |(∫ U, f U * boltzmann4D β U ∂(μConfig4D L)) / partitionFn4D L β| ≤ 1 := by
  have hZ := partitionFn4D_pos L β; rw [abs_div, abs_of_pos hZ, div_le_one hZ]
  have hint := integrable_of_continuous_config4D (L := L) (hf.mul (continuous_boltzmann4D β))
  calc |∫ U, f U * boltzmann4D β U ∂(μConfig4D L)|
      ≤ ∫ U, ‖f U * boltzmann4D β U‖ ∂(μConfig4D L) := (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ U, boltzmann4D β U ∂(μConfig4D L) := integral_mono hint.norm (integrable_of_continuous_config4D (continuous_boltzmann4D β)) fun U => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (boltzmann4D_pos β U)]; exact mul_le_of_le_one_left (boltzmann4D_pos β U).le (hb U)
    _ = partitionFn4D L β := rfl
lemma abs_connPlaqCorr4D_le_two (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β : ℝ) : |connPlaqCorr4D L p₁ p₂ β| ≤ 2 := by
  have h1 : |plaqExpect4D L p₁ β| ≤ 1 := abs_expect_le_one (continuous_plaqObs4D p₁) (abs_plaqObs4D_le_one p₁) β
  have h2 : |plaqExpect4D L p₂ β| ≤ 1 := abs_expect_le_one (continuous_plaqObs4D p₂) (abs_plaqObs4D_le_one p₂) β
  have h12 : |twoPlaqExpect4D L p₁ p₂ β| ≤ 1 := abs_expect_le_one (f := fun U => plaqObs4D p₁ U * plaqObs4D p₂ U)
    ((continuous_plaqObs4D p₁).mul (continuous_plaqObs4D p₂)) (fun U => by rw [abs_mul]; exact mul_le_one₀ (abs_plaqObs4D_le_one p₁ U) (abs_nonneg _) (abs_plaqObs4D_le_one p₂ U)) β
  have hprod : |plaqExpect4D L p₁ β * plaqExpect4D L p₂ β| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
  exact (abs_sub _ _).trans (by linarith)

/-- Pushforward of the product Haar measure to any single plaquette holonomy equals `su2HaarMeasure`. -/
lemma integral_plaqHol_eq_haar (p : Plaq4D L) (f : CompactSU 2 → ℝ) (hf : Continuous f) :
    ∫ U, f (plaqHol4D U p) ∂(μConfig4D L) = ∫ g, f g ∂su2HaarMeasure := by
  let e₀ := plaqEdge1 p
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.comp (continuous_plaqHol4D p)).continuousOn
  have hInt : Integrable (fun z => f (plaqHol4D ((splitLinkEquiv e₀).symm z) p))
      (su2HaarMeasure.prod (Measure.pi fun _ : {l : Link4D L // l ≠ e₀} => su2HaarMeasure)) :=
    Integrable.of_bound ((hf.measurable.comp (measurable_plaqHol4D p)).comp (splitLinkEquiv e₀).symm.measurable).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  rw [← (measurePreserving_splitLinkEquiv_symm e₀).integral_comp' (g := fun U => f (plaqHol4D U p)), integral_prod_symm _ hInt]
  have hInner : ∀ v : {l : Link4D L // l ≠ e₀} → CompactSU 2,
      ∫ u, f (plaqHol4D ((splitLinkEquiv e₀).symm (u, v)) p) ∂su2HaarMeasure = ∫ g, f g ∂su2HaarMeasure := fun v => by
    have h12 := plaqEdge1_ne_edge2 p; have h13 := plaqEdge1_ne_edge3 p; have h14 := plaqEdge1_ne_edge4 p
    let B : CompactSU 2 := v ⟨plaqEdge2 p, h12.symm⟩ * (v ⟨plaqEdge3 p, h13.symm⟩)⁻¹ * (v ⟨plaqEdge4 p, h14.symm⟩)⁻¹
    simp_rw [show ∀ u : CompactSU 2, plaqHol4D ((splitLinkEquiv e₀).symm (u, v)) p = u * B from fun u => by
      simp [plaqHol4D, splitLinkEquiv, e₀, h12.symm, h13.symm, h14.symm, B, mul_assoc]]
    exact integral_mul_right_eq_self (μ := su2HaarMeasure) f B
  simp_rw [hInner]; simp
lemma integral_plaqObs4D_eq_zero (p : Plaq4D L) : ∫ U, plaqObs4D p U ∂(μConfig4D L) = 0 := by
  change ∫ U, (fun g => su2CharOnGroup 1 g / 2) (plaqHol4D U p) ∂(μConfig4D L) = 0
  rw [integral_plaqHol_eq_haar p _ ((continuous_su2CharOnGroup 1).div_const 2), integral_div]
  have h := integral_su2CharOnGroup_mul_left 1 1; simp only [one_mul, Nat.one_ne_zero, ↓reduceIte] at h; rw [h, zero_div]
lemma integral_plaqObs4D_sq_eq_quarter (p : Plaq4D L) : ∫ U, plaqObs4D p U * plaqObs4D p U ∂(μConfig4D L) = 1 / 4 := by
  let f : CompactSU 2 → ℝ := fun g => (su2CharOnGroup 1 g / 2) * (su2CharOnGroup 1 g / 2)
  have hf : Continuous f := ((continuous_su2CharOnGroup 1).div_const 2).mul ((continuous_su2CharOnGroup 1).div_const 2)
  change ∫ U, f (plaqHol4D U p) ∂(μConfig4D L) = 1 / 4
  rw [integral_plaqHol_eq_haar p f hf, show f = fun g => (1 / 4 : ℝ) * (su2CharOnGroup 1 g * su2CharOnGroup 1 g) from funext fun g => by simp only [f]; ring,
    integral_const_mul, integral_su2CharOnGroup_mul 1 1]; simp

private lemma plaq4DEdges_injective {p₁ p₂ : Plaq4D L} (h : plaq4DEdges p₁ = plaq4DEdges p₂) : p₁ = p₂ := by
  rcases p₁ with ⟨μ₁, ν₁, ⟨v₁, hlt₁, hμ₁, hν₁⟩⟩; rcases p₂ with ⟨μ₂, ν₂, ⟨v₂, hlt₂, hμ₂, hν₂⟩⟩
  have hmem : ∀ e, e ∈ plaq4DEdges (⟨μ₁, ν₁, ⟨v₁, hlt₁, hμ₁, hν₁⟩⟩ : Plaq4D L) ↔
      e ∈ plaq4DEdges (⟨μ₂, ν₂, ⟨v₂, hlt₂, hμ₂, hν₂⟩⟩ : Plaq4D L) := fun e => by rw [h]
  have hdir : ∀ e, e ∈ plaq4DEdges (⟨μ₂, ν₂, ⟨v₂, hlt₂, hμ₂, hν₂⟩⟩ : Plaq4D L) → e.1 = μ₂ ∨ e.1 = ν₂ := fun e he => by
    rw [plaq4DEdges_eq_four] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4]
  have hdir1 := hdir (plaqEdge1 ⟨μ₁, ν₁, ⟨v₁, hlt₁, hμ₁, hν₁⟩⟩) ((hmem _).mp (by rw [plaq4DEdges_eq_four]; simp))
  have hdir2 := hdir (plaqEdge4 ⟨μ₁, ν₁, ⟨v₁, hlt₁, hμ₁, hν₁⟩⟩) ((hmem _).mp (by rw [plaq4DEdges_eq_four]; simp))
  simp only [plaqEdge1, plaqEdge4] at hdir1 hdir2
  have hμeq : μ₁ = μ₂ := by rcases hdir1 with rfl | rfl <;> rcases hdir2 with rfl | rfl <;> first | rfl | exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _) | exact absurd hlt₁ (lt_irrefl _)
  have hνeq : ν₁ = ν₂ := by subst hμeq; rcases hdir2 with rfl | rfl; exact absurd hlt₁ (lt_irrefl _); rfl
  subst hμeq hνeq
  have hbase : ∀ (a b : Site4D L) (haμ : (a μ₁).1 < L μ₁) (haν : (a ν₁).1 < L ν₁) (hbμ : (b μ₁).1 < L μ₁) (hbν : (b ν₁).1 < L ν₁),
      plaqEdge1 (⟨μ₁, ν₁, ⟨a, hlt₁, haμ, haν⟩⟩ : Plaq4D L) ∈ plaq4DEdges (⟨μ₁, ν₁, ⟨b, hlt₁, hbμ, hbν⟩⟩ : Plaq4D L) →
      a = b ∨ a = stepSite b ν₁ hbν := fun a b _ _ _ _ hm => by
    rw [plaq4DEdges_eq_four] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h' | h' | h' | h'
    · exact Or.inl (by simpa [plaqEdge1] using congrArg (fun e : Link4D L => e.2.1) h')
    · exact absurd (congrArg Sigma.fst h') (ne_of_lt hlt₁)
    · exact Or.inr (by simpa [plaqEdge1, plaqEdge3] using congrArg (fun e : Link4D L => e.2.1) h')
    · exact absurd (congrArg Sigma.fst h') (ne_of_lt hlt₁)
  have hv1 := hbase v₁ v₂ hμ₁ hν₁ hμ₂ hν₂ ((hmem _).mp (by rw [plaq4DEdges_eq_four]; simp))
  have hv2 := hbase v₂ v₁ hμ₂ hν₂ hμ₁ hν₁ ((hmem _).mpr (by rw [plaq4DEdges_eq_four]; simp))
  have hveq : v₁ = v₂ := by
    rcases hv1 with rfl | h1; · rfl
    rcases hv2 with rfl | h2; · rfl
    exfalso; have c1 := congrArg (fun s : Site4D L => (s ν₁).1) h1; have c2 := congrArg (fun s : Site4D L => (s ν₁).1) h2; simp [stepSite] at c1 c2; omega
  subst hveq; rfl

private lemma integral_plaqObs4D_single_edge (p : Plaq4D L) (e₀ : Link4D L) (he₀ : e₀ ∈ plaq4DEdges p) (U : Config4D L) :
    ∫ u, plaqObs4D p (Function.update U e₀ u) ∂su2HaarMeasure = 0 := by
  have hzero : ∫ u, su2CharOnGroup 1 u ∂su2HaarMeasure = 0 := by simpa [one_mul] using integral_su2CharOnGroup_mul_left 1 1
  have hleft : ∀ A : CompactSU 2, ∫ u, su2CharOnGroup 1 (A * u) ∂su2HaarMeasure = 0 := fun A => by
    rw [integral_mul_left_eq_self (μ := su2HaarMeasure) (su2CharOnGroup 1) A, hzero]
  rw [plaq4DEdges_eq_four] at he₀; simp only [Finset.mem_insert, Finset.mem_singleton] at he₀
  have h12 := plaqEdge1_ne_edge2 p; have h13 := plaqEdge1_ne_edge3 p; have h14 := plaqEdge1_ne_edge4 p
  have h23 := plaqEdge2_ne_edge3 p; have h24 := plaqEdge2_ne_edge4 p; have h34 := plaqEdge3_ne_edge4 p
  unfold plaqObs4D; rw [integral_div]
  suffices h : ∫ u, su2CharOnGroup 1 (plaqHol4D (Function.update U e₀ u) p) ∂su2HaarMeasure = 0 by rw [h, zero_div]
  rcases he₀ with rfl | rfl | rfl | rfl
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne h13.symm, Function.update_of_ne h14.symm, mul_assoc]
    rw [integral_mul_right_eq_self (μ := su2HaarMeasure) (su2CharOnGroup 1), hzero]
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h12, Function.update_of_ne h23.symm, Function.update_of_ne h24.symm]
    simp_rw [show ∀ u, su2CharOnGroup 1 (U (plaqEdge1 p) * u * (U (plaqEdge3 p))⁻¹ * (U (plaqEdge4 p))⁻¹) =
      su2CharOnGroup 1 (((U (plaqEdge3 p))⁻¹ * (U (plaqEdge4 p))⁻¹ * U (plaqEdge1 p)) * u) from fun u => by
        rw [← su2CharOnGroup_conj 1 _ ((U (plaqEdge3 p))⁻¹ * (U (plaqEdge4 p))⁻¹)]; congr 1; group]; exact hleft _
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23, Function.update_of_ne h34.symm]
    simp_rw [show ∀ u, su2CharOnGroup 1 (U (plaqEdge1 p) * U (plaqEdge2 p) * u⁻¹ * (U (plaqEdge4 p))⁻¹) =
      su2CharOnGroup 1 (((U (plaqEdge4 p))⁻¹ * U (plaqEdge1 p) * U (plaqEdge2 p)) * u⁻¹) from fun u => by
        rw [← su2CharOnGroup_conj 1 _ (U (plaqEdge4 p))⁻¹]; congr 1; group,
      integral_su2_inv (fun u => su2CharOnGroup 1 (((U (plaqEdge4 p))⁻¹ * U (plaqEdge1 p) * U (plaqEdge2 p)) * u))
        ((continuous_su2CharOnGroup 1).comp (continuous_const.mul continuous_id))]; exact hleft _
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h14, Function.update_of_ne h24, Function.update_of_ne h34,
      integral_su2_inv (fun u => su2CharOnGroup 1 (U (plaqEdge1 p) * U (plaqEdge2 p) * (U (plaqEdge3 p))⁻¹ * u))
        ((continuous_su2CharOnGroup 1).comp (continuous_const.mul continuous_id))]; exact hleft _

lemma integral_twoPlaqObs4D_eq_zero_of_ne {p₁ p₂ : Plaq4D L} (hne : p₁ ≠ p₂) :
    ∫ U, plaqObs4D p₁ U * plaqObs4D p₂ U ∂(μConfig4D L) = 0 := by
  have hnotSub : ¬ plaq4DEdges p₁ ⊆ plaq4DEdges p₂ := fun hsub =>
    hne (plaq4DEdges_injective (Finset.eq_of_subset_of_card_le hsub (by rw [card_plaq4DEdges, card_plaq4DEdges])))
  obtain ⟨e₀, he1, he2⟩ := Finset.not_subset.mp hnotSub
  let F : Config4D L → ℝ := fun U => plaqObs4D p₁ U * plaqObs4D p₂ U
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn ((continuous_plaqObs4D p₁).mul (continuous_plaqObs4D p₂)).continuousOn
  have hF_int : Integrable (fun z => F ((splitLinkEquiv e₀).symm z))
      (su2HaarMeasure.prod (Measure.pi fun _ : {l : Link4D L // l ≠ e₀} => su2HaarMeasure)) :=
    Integrable.of_bound (((measurable_plaqObs4D p₁).mul (measurable_plaqObs4D p₂)).comp (splitLinkEquiv e₀).symm.measurable).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  change ∫ U, F U ∂(μConfig4D L) = 0
  rw [← (measurePreserving_splitLinkEquiv_symm e₀).integral_comp' (g := F), integral_prod_symm _ hF_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
  let U₀ : Config4D L := (splitLinkEquiv e₀).symm (1, v)
  have hUpd : ∀ u : CompactSU 2, (splitLinkEquiv e₀).symm (u, v) = Function.update U₀ e₀ u := fun u => funext fun l => by
    by_cases hl : l = e₀ <;> simp [splitLinkEquiv, U₀, hl]
  have hp2 : ∀ u : CompactSU 2, plaqObs4D p₂ ((splitLinkEquiv e₀).symm (u, v)) = plaqObs4D p₂ U₀ := fun u =>
    plaqObs4D_eq_of_eq_on_edges fun l hl => by have hne' : l ≠ e₀ := fun h => he2 (h ▸ hl); simp [splitLinkEquiv, U₀, hne']
  have hEq : ∫ u, F ((splitLinkEquiv e₀).symm (u, v)) ∂su2HaarMeasure =
      (∫ u, plaqObs4D p₁ (Function.update U₀ e₀ u) ∂su2HaarMeasure) * plaqObs4D p₂ U₀ := by
    rw [← integral_mul_const]; exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only [F]; rw [hp2 u, hUpd u])
  dsimp only; rw [hEq, integral_plaqObs4D_single_edge p₁ e₀ he1 U₀, zero_mul]; rfl

/-- Coordinate distance, 4D `ℓ∞` basepoint distance, and Euclidean-time distance on `Plaq4D L`. -/
def coordDist4D (ρ : Fin 4) (p q : Plaq4D L) : ℕ := Int.natAbs (((p.2.2.1 ρ).1 : ℤ) - ((q.2.2.1 ρ).1 : ℤ))
def plaqDist4D (p q : Plaq4D L) : ℕ := (Finset.univ : Finset (Fin 4)).sup (fun ρ => coordDist4D ρ p q)
def timeDist4D (p q : Plaq4D L) : ℕ := coordDist4D 3 p q

lemma timeDist4D_le_plaqDist4D (p q : Plaq4D L) : timeDist4D p q ≤ plaqDist4D p q := Finset.le_sup (f := fun ρ => coordDist4D ρ p q) (Finset.mem_univ (3 : Fin 4))
lemma plaqDist4D_self (p : Plaq4D L) : plaqDist4D p p = 0 := by unfold plaqDist4D coordDist4D; simp
lemma plaqDist4D_symm (p q : Plaq4D L) : plaqDist4D p q = plaqDist4D q p := by
  unfold plaqDist4D; refine Finset.sup_congr rfl fun ρ _ => ?_; unfold coordDist4D; rw [← Int.natAbs_neg, neg_sub]
lemma plaqDist4D_triangle (p q r : Plaq4D L) : plaqDist4D p r ≤ plaqDist4D p q + plaqDist4D q r := by
  unfold plaqDist4D; refine Finset.sup_le fun ρ _ => ?_
  have h1 := Finset.le_sup (f := fun ρ => coordDist4D ρ p q) (Finset.mem_univ ρ)
  have h2 := Finset.le_sup (f := fun ρ => coordDist4D ρ q r) (Finset.mem_univ ρ)
  have h3 : coordDist4D ρ p r ≤ coordDist4D ρ p q + coordDist4D ρ q r := by unfold coordDist4D; omega
  omega

private lemma link_coord_bounds (p : Plaq4D L) {e : Link4D L} (he : e ∈ plaq4DEdges p) (ρ : Fin 4) :
    (p.2.2.1 ρ).1 ≤ (e.2.1 ρ).1 ∧ (e.2.1 ρ).1 ≤ (p.2.2.1 ρ).1 + 1 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  rw [plaq4DEdges_eq_four] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · by_cases h : ρ = μ
    · subst h; simp [plaqEdge2, stepSite]
    · simp [plaqEdge2, stepSite, h]
  · by_cases h : ρ = ν
    · subst h; simp [plaqEdge3, stepSite]
    · simp [plaqEdge3, stepSite, h]
  · exact ⟨le_rfl, Nat.le_succ _⟩

/-- Sharing a link shifts every 4D basepoint coordinate by at most `1`. -/
lemma plaqDist4D_le_one_of_sharesEdge {p q : Plaq4D L} (h : plaqSharesEdge4D p q) : plaqDist4D p q ≤ 1 := by
  rcases h with ⟨e, hp, hq⟩; unfold plaqDist4D; refine Finset.sup_le fun ρ _ => ?_
  have := link_coord_bounds p hp ρ; have := link_coord_bounds q hq ρ; unfold coordDist4D; omega

lemma plaqDist4D_le_card_sub_one_of_reach : ∀ (n : ℕ) (S : Finset (Plaq4D L)) {p q : Plaq4D L},
    S.card = n → p ∈ S → Relation.ReflTransGen (adjIn4D S) p q → plaqDist4D p q ≤ n - 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath
    by_cases hqp : q = p; · subst hqp; rw [plaqDist4D_self]; exact Nat.zero_le _
    have hLift : ∀ {b}, Relation.ReflTransGen (adjIn4D S) p b → b ≠ p →
        ∃ r ∈ S.erase p, plaqSharesEdge4D p r ∧ Relation.ReflTransGen (adjIn4D (S.erase p)) r b := by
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
    have := plaqDist4D_le_one_of_sharesEdge hpr; have := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq
    have := plaqDist4D_triangle p r q; omega

lemma plaqDist4D_le_card_of_mem_bdryCluster {p q : Plaq4D L} {C : Finset (Plaq4D L)}
    (hC : C ∈ bdryClusters4D (plaq4DEdges p)) (hq : q ∈ C) : plaqDist4D p q ≤ C.card := by
  rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, hep, her⟩, hrq⟩
  have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep, her⟩
  have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hrC hrq
  have := plaqDist4D_triangle p r q; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r, hrC⟩; omega

/-- Minimum `ℓ∞` distance from a polymer `γ` to a target plaquette `p₂`. -/
def polyMinDist (p₂ : Plaq4D L) (γ : Finset (Plaq4D L)) : ℕ := if h : γ.Nonempty then γ.inf' h (fun p => plaqDist4D p p₂) else 0
lemma polyMinDist_le_of_incompat {p₂ : Plaq4D L} {γ γ' : Finset (Plaq4D L)}
    (hγ : γ ∈ PolymerBox4D L) (hγ' : γ' ∈ PolymerBox4D L) (hInc : incompat4D γ γ') : polyMinDist p₂ γ ≤ polyMinDist p₂ γ' + γ'.card := by
  obtain ⟨hNe, _⟩ := mem_PolymerBox4D.mp hγ; obtain ⟨hNe', hConn'⟩ := mem_PolymerBox4D.mp hγ'
  obtain ⟨q', hq'γ', hq'Min⟩ := Finset.exists_mem_eq_inf' hNe' (fun p => plaqDist4D p p₂)
  rcases hInc.elim (fun hEq => by subst hEq; exact ⟨q', hq'γ', q', hq'γ', plaqSharesEdge4D_refl q'⟩) id with ⟨p, hpγ, r', hr'γ', hSh⟩
  have hmin : polyMinDist p₂ γ ≤ plaqDist4D p p₂ := by simp only [polyMinDist, dif_pos hNe]; exact Finset.inf'_le _ hpγ
  have hmin' : polyMinDist p₂ γ' = plaqDist4D q' p₂ := by simp only [polyMinDist, dif_pos hNe', ← hq'Min]
  have := plaqDist4D_le_one_of_sharesEdge hSh; have := plaqDist4D_le_card_sub_one_of_reach γ'.card γ' rfl hr'γ' (hConn' r' hr'γ' q' hq'γ')
  have := plaqDist4D_triangle p r' q'; have := plaqDist4D_triangle p q' p₂; have : 1 ≤ γ'.card := Finset.card_pos.mpr hNe'; omega
lemma polyMinDist_le_of_mem_forbidden {p₂ : Plaq4D L} {C₂ γ : Finset (Plaq4D L)}
    (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) (hγ : γ ∈ forbiddenPolymers4D (plaq4DEdges p₂) C₂) : polyMinDist p₂ γ ≤ C₂.card + 1 := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, x, hxγ, hTouch⟩
  have hmin : polyMinDist p₂ γ ≤ plaqDist4D x p₂ := by simp only [polyMinDist, dif_pos (mem_PolymerBox4D.mp hBox).1]; exact Finset.inf'_le _ hxγ
  rcases hTouch with ⟨e, hep2, hex⟩ | ⟨q, hqC2, hSh⟩
  · have := plaqDist4D_le_one_of_sharesEdge ⟨e, hex, hep2⟩; omega
  · have := plaqDist4D_le_one_of_sharesEdge hSh; have h2 := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hqC2
    have := plaqDist4D_triangle x q p₂; rw [plaqDist4D_symm] at h2; omega
lemma plaqDist4D_le_of_mem_forbidden_shift {p₁ p₂ : Plaq4D L} {C₁ C₂ γ : Finset (Plaq4D L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hγ : γ ∈ forbiddenPolymers4D (plaq4DEdges p₁) C₁) :
    plaqDist4D p₁ p₂ ≤ C₁.card + C₂.card + 1 + γ.card + (polyMinDist p₂ γ - (C₂.card + 1)) := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, x, hxγ, hTouch⟩; obtain ⟨hNe, hConn⟩ := mem_PolymerBox4D.mp hBox
  obtain ⟨y, hyγ, hyMin⟩ := Finset.exists_mem_eq_inf' hNe (fun a => plaqDist4D a p₂)
  have hmin : polyMinDist p₂ γ = plaqDist4D y p₂ := by simp only [polyMinDist, dif_pos hNe, ← hyMin]
  have hp1x : plaqDist4D p₁ x ≤ C₁.card + 1 := by
    rcases hTouch with ⟨e, hep1, hex⟩ | ⟨q, hqC1, hSh⟩
    · have := plaqDist4D_le_one_of_sharesEdge ⟨e, hep1, hex⟩; omega
    · have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hqC1; have := plaqDist4D_le_one_of_sharesEdge (plaqSharesEdge4D_symm hSh); have := plaqDist4D_triangle p₁ q x; omega
  have := plaqDist4D_le_card_sub_one_of_reach γ.card γ rfl hxγ (hConn x hxγ y hyγ)
  have : 1 ≤ γ.card := Finset.card_pos.mpr hNe; have := plaqDist4D_triangle p₁ x y; have := plaqDist4D_triangle p₁ y p₂; omega

end ObservablesAndMetric

/-! ### 2. Boundary-Cluster Polymer Expansion and Exact Connected-Correlation Factorization -/

section ConnectedExpansion
variable {L : Fin 4 → ℕ}

def clusterInt4D (f : Config4D L → ℝ) (β : ℝ) (C : Finset (Plaq4D L)) : ℝ :=
  ∫ U, f U * (∏ p ∈ C, plaqPerturb β (plaqHol4D U p)) ∂(μConfig4D L)

lemma abs_clusterInt4D_le {f : Config4D L → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1)
    {β : ℝ} (hβ : 0 ≤ β) (C : Finset (Plaq4D L)) : |clusterInt4D f β C| ≤ (Real.exp (2 * β) - 1) ^ C.card := by
  have hint := integrable_of_continuous_config4D (L := L)
    (hf.mul (continuous_finsetProd C fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHol4D p)))
  calc |clusterInt4D f β C|
      ≤ ∫ U, ‖f U * (∏ p ∈ C, plaqPerturb β (plaqHol4D U p))‖ ∂(μConfig4D L) := (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ C.card ∂(μConfig4D L) := integral_mono hint.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hb U)).trans ?_
        rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le_exp_two_mul_sub_one hβ (plaqHol4D U p)
    _ = (Real.exp (2 * β) - 1) ^ C.card := by simp

private lemma mem_validExt4D_iff' {B : Finset (Link4D L)} {C₀ : Finset (Plaq4D L)} {Γ : Finset (Finset (Plaq4D L))} :
    Γ ∈ validExt4D B C₀ ↔ (∀ γ ∈ Γ, γ ∈ PolymerBox4D L ∧ γ ∉ forbiddenPolymers4D B C₀) ∧ IsCompatible (@incompat4D L) Γ := by classical simp [validExt4D, Finset.subset_iff]
private lemma mem_bdryComp_iff {B : Finset (Link4D L)} {S : Finset (Plaq4D L)} {x : Plaq4D L} : x ∈ bdryComponent4D B S ↔ x ∈ S ∧ reachIn4D B S x := by classical unfold bdryComponent4D; simp
private lemma bdryComp_subset (B : Finset (Link4D L)) (S : Finset (Plaq4D L)) : bdryComponent4D B S ⊆ S := fun _ hx => (mem_bdryComp_iff.mp hx).1
private lemma bdryComp_mem_bdryClusters (B : Finset (Link4D L)) (S : Finset (Plaq4D L)) : bdryComponent4D B S ∈ bdryClusters4D B :=
  mem_bdryClusters4D_iff.mpr fun q hq => by
    rcases mem_bdryComp_iff.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
    refine ⟨r, mem_bdryComp_iff.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with | refl => exact .refl | @tail a b hra hab ih => exact ih.tail ⟨mem_bdryComp_iff.mpr ⟨hab.1, r, hrS, hrB, hra⟩, mem_bdryComp_iff.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩
private lemma bdryComp_eq_of_disjoint_union {B : Finset (Link4D L)} {C₀ S' : Finset (Plaq4D L)}
    (hC₀ : C₀ ∈ bdryClusters4D B) (hNoB : ∀ p ∈ S', ∀ e ∈ B, e ∉ plaq4DEdges p) (hNoC : ∀ p ∈ S', ∀ q ∈ C₀, ¬ plaqSharesEdge4D p q) :
    bdryComponent4D B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := by
  refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (plaqSharesEdge4D_refl p)⟩
  ext q; rw [mem_bdryComp_iff]; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with | refl => exact hrC | @tail a b _ hab ih => exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (plaqSharesEdge4D_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with | refl => exact .refl | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

/-- General exact boundary-cluster / polymer-ratio expansion for any local observable supported on `B`. -/
theorem expect4D_eq_sum_bdryClusters (B : Finset (Link4D L)) (f : Config4D L → ℝ)
    (hf_cont : Continuous f) (hf_dep : ∀ U V : Config4D L, (∀ e ∈ B, U e = V e) → f U = f V) (β : ℝ) :
    (((∫ U, f U * boltzmann4D β U ∂(μConfig4D L)) / partitionFn4D L β : ℝ) : ℂ) =
      ∑ C₀ ∈ bdryClusters4D B, (clusterInt4D f β C₀ : ℂ) *
        (polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) /
          polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L)) := by
  classical
  have hNum : (∫ U, f U * boltzmann4D β U ∂(μConfig4D L)) = (plaqCharCoeff 0 β) ^ Fintype.card (Plaq4D L) *
      ∑ C₀ ∈ bdryClusters4D B, clusterInt4D f β C₀ * ∑ Γ ∈ validExt4D B C₀, ∏ γ ∈ Γ, polymerActivity4D β γ := by
    simp_rw [show ∀ U : Config4D L, f U * boltzmann4D β U = (plaqCharCoeff 0 β) ^ Fintype.card (Plaq4D L) *
      ∑ S ∈ (Finset.univ : Finset (Plaq4D L)).powerset, f U * ∏ p ∈ S, plaqPerturb β (plaqHol4D U p) from fun U => by
        rw [boltzmann4D_eq_charCoeff_mul_sum, mul_left_comm, Finset.mul_sum]]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D L)).powerset
      (f := fun S U => f U * ∏ p ∈ S, plaqPerturb β (plaqHol4D U p))
      fun S _ => integrable_of_continuous_config4D (hf_cont.mul (continuous_finsetProd S fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHol4D p)))]
    refine congrArg (_ * ·) ?_; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (s := bdryClusters4D B) (t := validExt4D B) (f := fun x => clusterInt4D f β x.1 * ∏ γ ∈ x.2, polymerActivity4D β γ)]
    refine Finset.sum_nbij' (fun S => ⟨bdryComponent4D B S, components4D (S \ bdryComponent4D B S)⟩)
      (fun x => x.1 ∪ x.2.biUnion id) ?_ (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
    · intro S _; rcases Finset.mem_filter.mp (components4D_mem_valid (S \ bdryComponent4D B S)) with ⟨hSub, hComp⟩; rw [Finset.mem_powerset] at hSub
      refine Finset.mem_sigma.mpr ⟨bdryComp_mem_bdryClusters B S, mem_validExt4D_iff'.mpr ⟨fun γ hγ => ⟨hSub hγ, fun hForb => ?_⟩, hComp⟩⟩
      rcases mem_forbiddenPolymers4D_iff.mp hForb with ⟨_, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        rcases mem_bdryComp_iff.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, plaqSharesEdge4D_symm hSh⟩⟩)
    · intro S _; rw [biUnion_components4D]; exact Finset.union_sdiff_of_subset (bdryComp_subset B S)
    · rintro ⟨C₀, Γ⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩; rcases mem_validExt4D_iff'.mp hΓ with ⟨hSub, hComp⟩
      have hΓValid : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => (hSub γ hγ).1, hComp⟩
      obtain ⟨hBC, hDisj⟩ := bdryComp_eq_of_disjoint_union (S' := Γ.biUnion id) hC₀
        (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
        (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
      refine Sigma.ext hBC (heq_of_eq ?_)
      change components4D ((C₀ ∪ Γ.biUnion id) \ bdryComponent4D B (C₀ ∪ Γ.biUnion id)) = Γ
      rw [hBC, Finset.union_sdiff_cancel_left hDisj, components4D_biUnion hΓValid]
    · intro S _; set C₀ := bdryComponent4D B S; set S' := S \ C₀
      have hEdgeDisj : Disjoint (B ∪ plaqSetEdges C₀) (plaqSetEdges S') := Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
        · exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
        · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases mem_bdryComp_iff.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
          exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
      simp_rw [show ∀ U : Config4D L, f U * (∏ p ∈ S, plaqPerturb β (plaqHol4D U p)) =
        (f U * ∏ p ∈ C₀, plaqPerturb β (plaqHol4D U p)) * ∏ p ∈ S', plaqPerturb β (plaqHol4D U p) from fun U => by
        rw [← Finset.union_sdiff_of_subset (bdryComp_subset B S), Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
      rw [integral_mul_of_disjoint_linkDeps (B ∪ plaqSetEdges C₀) (f := fun U => f U * ∏ p ∈ C₀, plaqPerturb β (plaqHol4D U p))
        (g := fun U => ∏ p ∈ S', plaqPerturb β (plaqHol4D U p))
        (fun U V hUV => by
          rw [hf_dep U V fun e he => hUV e (Finset.mem_union_left _ he)]
          exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp =>
            congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
        (fun U V hUV => Finset.prod_congr rfl fun p hp =>
          congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hEdgeDisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))]
      have hAct := integral_prod_plaqPerturb_eq_prod_activity β (components4D_mem_valid S'); rw [biUnion_components4D] at hAct; exact congrArg (_ * ·) hAct
  have hc0ne : ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D L) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (plaqCharCoeff_zero_pos β).ne')
  have hNumC : ((∫ U, f U * boltzmann4D β U ∂(μConfig4D L) : ℝ) : ℂ) = ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D L) *
      ∑ C₀ ∈ bdryClusters4D B, (clusterInt4D f β C₀ : ℂ) * polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) := by
    rw [hNum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]; refine congrArg (_ * ·) (Finset.sum_congr rfl fun C₀ _ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_sum, polymerZ]
    refine congrArg (_ * ·) (Finset.sum_congr (by ext Γ; simp [validExt4D]) fun Γ _ => ?_); rw [Complex.ofReal_prod]; rfl
  rw [Complex.ofReal_div, hNumC, partitionFn4D_eq_polymerZ, mul_div_mul_left _ _ hc0ne, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-- Two boundary clusters `C₁, C₂` around `p₁, p₂` are link-separated when their augmented link supports are disjoint. -/
def AreLinkSeparated (p₁ p₂ : Plaq4D L) (C₁ C₂ : Finset (Plaq4D L)) : Prop :=
  Disjoint (plaq4DEdges p₁ ∪ plaqSetEdges C₁) (plaq4DEdges p₂ ∪ plaqSetEdges C₂)

def bridgingClusters4D (p₁ p₂ : Plaq4D L) : Finset (Finset (Plaq4D L)) := by
  classical exact (bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂)).filter (fun C => ¬ AreLinkSeparated p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C))
def overlappingPairs4D (p₁ p₂ : Plaq4D L) : Finset (Finset (Plaq4D L) × Finset (Plaq4D L)) := by
  classical exact (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => ¬ AreLinkSeparated p₁ p₂ x.1 x.2)
def separatedPairs4D (p₁ p₂ : Plaq4D L) : Finset (Finset (Plaq4D L) × Finset (Plaq4D L)) := by
  classical exact (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => AreLinkSeparated p₁ p₂ x.1 x.2)

lemma mem_bridgingClusters4D_iff {p₁ p₂ : Plaq4D L} {C : Finset (Plaq4D L)} :
    C ∈ bridgingClusters4D p₁ p₂ ↔ C ∈ bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂) ∧
      ¬ AreLinkSeparated p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C) := by classical simp [bridgingClusters4D]
lemma mem_overlappingPairs4D_iff {p₁ p₂ : Plaq4D L} {x : Finset (Plaq4D L) × Finset (Plaq4D L)} :
    x ∈ overlappingPairs4D p₁ p₂ ↔ x.1 ∈ bdryClusters4D (plaq4DEdges p₁) ∧ x.2 ∈ bdryClusters4D (plaq4DEdges p₂) ∧ ¬ AreLinkSeparated p₁ p₂ x.1 x.2 := by
  classical simp [overlappingPairs4D, and_assoc]
lemma mem_separatedPairs4D_iff {p₁ p₂ : Plaq4D L} {x : Finset (Plaq4D L) × Finset (Plaq4D L)} :
    x ∈ separatedPairs4D p₁ p₂ ↔ x.1 ∈ bdryClusters4D (plaq4DEdges p₁) ∧ x.2 ∈ bdryClusters4D (plaq4DEdges p₂) ∧ AreLinkSeparated p₁ p₂ x.1 x.2 := by
  classical simp [separatedPairs4D, and_assoc]

private lemma reflTransGen_adjIn4D_symm' {S : Finset (Plaq4D L)} {a b : Plaq4D L}
    (h : Relation.ReflTransGen (adjIn4D S) a b) : Relation.ReflTransGen (adjIn4D S) b a := by
  induction h with | refl => exact .refl | @tail x y _ hxy ih => exact (Relation.ReflTransGen.single ⟨hxy.2.1, hxy.1, plaqSharesEdge4D_symm hxy.2.2⟩).trans ih

lemma plaqDist4D_le_card_add_one_of_bridging {p₁ p₂ : Plaq4D L} {C : Finset (Plaq4D L)}
    (hC : C ∈ bridgingClusters4D p₁ p₂) : plaqDist4D p₁ p₂ ≤ C.card + 1 := by
  rcases (mem_bridgingClusters4D_iff.mp hC).2 |> fun h => Finset.not_disjoint_iff.mp h with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with he1p | he1C <;> rcases Finset.mem_union.mp he2 with he2p | he2C
  · have := plaqDist4D_le_one_of_sharesEdge ⟨e, he1p, he2p⟩; omega
  · rcases Finset.mem_biUnion.mp he2C with ⟨q₂, hq2, heq2⟩; rcases mem_bdryComp_iff.mp hq2 with ⟨_, r₂, hr2C, ⟨e₂, he2', her2⟩, hr2q2⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, he1p, heq2⟩; have h2 := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr2C hr2q2
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, her2, he2'⟩; have := plaqDist4D_triangle p₁ q₂ r₂; have := plaqDist4D_triangle p₁ r₂ p₂
    rw [plaqDist4D_symm] at h2; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₂, hr2C⟩; omega
  · rcases Finset.mem_biUnion.mp he1C with ⟨q₁, hq1, heq1⟩; rcases mem_bdryComp_iff.mp hq1 with ⟨_, r₁, hr1C, ⟨e₁, he1', her1⟩, hr1q1⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, he1', her1⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr1C hr1q1
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq1, he2p⟩; have := plaqDist4D_triangle p₁ r₁ q₁; have := plaqDist4D_triangle p₁ q₁ p₂
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr1C⟩; omega
  · rcases Finset.mem_biUnion.mp he1C with ⟨q₁, hq1, heq1⟩; rcases Finset.mem_biUnion.mp he2C with ⟨q₂, hq2, heq2⟩
    rcases mem_bdryComp_iff.mp hq1 with ⟨hq1C, r₁, hr1C, ⟨e₁, he1', her1⟩, hr1q1⟩
    rcases mem_bdryComp_iff.mp hq2 with ⟨hq2C, r₂, hr2C, ⟨e₂, he2', her2⟩, hr2q2⟩
    have hpath : Relation.ReflTransGen (adjIn4D C) r₁ r₂ := (hr1q1.tail ⟨hq1C, hq2C, ⟨e, heq1, heq2⟩⟩).trans (reflTransGen_adjIn4D_symm' hr2q2)
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, he1', her1⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr1C hpath
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, her2, he2'⟩; have := plaqDist4D_triangle p₁ r₁ r₂; have := plaqDist4D_triangle p₁ r₂ p₂
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr1C⟩; omega

lemma plaqDist4D_le_card_add_card_add_one_of_overlapping {p₁ p₂ : Plaq4D L} {C₁ C₂ : Finset (Plaq4D L)}
    (h : (C₁, C₂) ∈ overlappingPairs4D p₁ p₂) : plaqDist4D p₁ p₂ ≤ C₁.card + C₂.card + 1 := by
  rcases mem_overlappingPairs4D_iff.mp h with ⟨hC₁, hC₂, hNotSep⟩; dsimp only at hC₁ hC₂ hNotSep
  rcases Finset.not_disjoint_iff.mp hNotSep with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with he1p | he1C <;> rcases Finset.mem_union.mp he2 with he2p | he2C
  · have := plaqDist4D_le_one_of_sharesEdge ⟨e, he1p, he2p⟩; omega
  · rcases Finset.mem_biUnion.mp he2C with ⟨q₂, hq2, heq2⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, he1p, heq2⟩; have h2 := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq2
    rw [plaqDist4D_symm] at h2; have := plaqDist4D_triangle p₁ q₂ p₂; omega
  · rcases Finset.mem_biUnion.mp he1C with ⟨q₁, hq1, heq1⟩
    have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq1; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq1, he2p⟩
    have := plaqDist4D_triangle p₁ q₁ p₂; omega
  · rcases Finset.mem_biUnion.mp he1C with ⟨q₁, hq1, heq1⟩; rcases Finset.mem_biUnion.mp he2C with ⟨q₂, hq2, heq2⟩
    have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq1; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq1, heq2⟩
    have h3 := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq2; rw [plaqDist4D_symm] at h3
    have := plaqDist4D_triangle p₁ q₁ q₂; have := plaqDist4D_triangle p₁ q₂ p₂; omega

private lemma bdryComp_union_eq_of_separated {p₁ p₂ : Plaq4D L} {C₁ C₂ : Finset (Plaq4D L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂))
    (hSep : AreLinkSeparated p₁ p₂ C₁ C₂) :
    bdryComponent4D (plaq4DEdges p₁) (C₁ ∪ C₂) = C₁ ∧ bdryComponent4D (plaq4DEdges p₂) (C₁ ∪ C₂) = C₂ := by
  have hNoE1 : ∀ p ∈ C₂, ∀ e ∈ plaq4DEdges p₁, e ∉ plaq4DEdges p := fun p hp e he1 hep =>
    Finset.disjoint_left.mp hSep (Finset.mem_union_left _ he1) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩))
  have hNoE2 : ∀ p ∈ C₁, ∀ e ∈ plaq4DEdges p₂, e ∉ plaq4DEdges p := fun p hp e he2 hep =>
    Finset.disjoint_right.mp hSep (Finset.mem_union_left _ he2) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩))
  have hNoSh : ∀ p ∈ C₂, ∀ q ∈ C₁, ¬ plaqSharesEdge4D p q := fun p hp q hq ⟨e, hep, heq⟩ =>
    Finset.disjoint_left.mp hSep (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩))
  exact ⟨(bdryComp_eq_of_disjoint_union hC₁ hNoE1 hNoSh).1,
    by rw [Finset.union_comm]; exact (bdryComp_eq_of_disjoint_union hC₂ hNoE2 fun p hp q hq h => hNoSh q hq p hp (plaqSharesEdge4D_symm h)).1⟩

private lemma union_bdryComp_eq_of_mem {E₁ E₂ : Finset (Link4D L)} {C : Finset (Plaq4D L)}
    (hC : C ∈ bdryClusters4D (E₁ ∪ E₂)) : bdryComponent4D E₁ C ∪ bdryComponent4D E₂ C = C := by
  ext q; refine ⟨fun hq => (Finset.mem_union.mp hq).elim (fun h => (mem_bdryComp_iff.mp h).1) (fun h => (mem_bdryComp_iff.mp h).1), fun hq => ?_⟩
  rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, he12, her⟩, hrq⟩
  exact (Finset.mem_union.mp he12).elim (fun h => Finset.mem_union_left _ (mem_bdryComp_iff.mpr ⟨hq, r, hrC, ⟨e, h, her⟩, hrq⟩))
    (fun h => Finset.mem_union_right _ (mem_bdryComp_iff.mpr ⟨hq, r, hrC, ⟨e, h, her⟩, hrq⟩))

private lemma clusterInt4D_union_of_separated {p₁ p₂ : Plaq4D L} {C₁ C₂ : Finset (Plaq4D L)}
    (hSep : AreLinkSeparated p₁ p₂ C₁ C₂) (β : ℝ) :
    clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β (C₁ ∪ C₂) =
      clusterInt4D (plaqObs4D p₁) β C₁ * clusterInt4D (plaqObs4D p₂) β C₂ := by
  have hDisjC : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun q hq1 hq2 => by
    have heq : plaqEdge1 q ∈ plaq4DEdges q := by rw [plaq4DEdges_eq_four]; simp
    exact Finset.disjoint_left.mp hSep (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq1, heq⟩))
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq2, heq⟩))
  unfold clusterInt4D
  simp_rw [show ∀ U : Config4D L, plaqObs4D p₁ U * plaqObs4D p₂ U * ∏ p ∈ C₁ ∪ C₂, plaqPerturb β (plaqHol4D U p) =
    (plaqObs4D p₁ U * ∏ p ∈ C₁, plaqPerturb β (plaqHol4D U p)) * (plaqObs4D p₂ U * ∏ p ∈ C₂, plaqPerturb β (plaqHol4D U p)) from fun U => by
      rw [Finset.prod_union hDisjC]; ring]
  exact integral_mul_of_disjoint_linkDeps (plaq4DEdges p₁ ∪ plaqSetEdges C₁)
    (fun U V hUV => by
      rw [plaqObs4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_left _ he)]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp =>
        congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
    (fun U V hUV => by
      rw [plaqObs4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hSep (Finset.mem_union_left _ he))]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp =>
        congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hSep (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))))

private lemma forbiddenPolymers4D_union (E₁ E₂ : Finset (Link4D L)) (C₁ C₂ : Finset (Plaq4D L)) :
    forbiddenPolymers4D (E₁ ∪ E₂) (C₁ ∪ C₂) = forbiddenPolymers4D E₁ C₁ ∪ forbiddenPolymers4D E₂ C₂ := by
  ext γ; simp only [Finset.mem_union, mem_forbiddenPolymers4D_iff]
  refine ⟨fun ⟨hBox, p, hpγ, h⟩ => ?_, fun h => ?_⟩
  · rcases h with ⟨e, he1 | he2, hep⟩ | ⟨q, hq1 | hq2, hSh⟩
    · exact Or.inl ⟨hBox, p, hpγ, Or.inl ⟨e, he1, hep⟩⟩
    · exact Or.inr ⟨hBox, p, hpγ, Or.inl ⟨e, he2, hep⟩⟩
    · exact Or.inl ⟨hBox, p, hpγ, Or.inr ⟨q, hq1, hSh⟩⟩
    · exact Or.inr ⟨hBox, p, hpγ, Or.inr ⟨q, hq2, hSh⟩⟩
  · rcases h with ⟨hBox, p, hpγ, ⟨e, he1, hep⟩ | ⟨q, hq1, hSh⟩⟩ | ⟨hBox, p, hpγ, ⟨e, he2, hep⟩ | ⟨q, hq2, hSh⟩⟩
    · exact ⟨hBox, p, hpγ, Or.inl ⟨e, Or.inl he1, hep⟩⟩
    · exact ⟨hBox, p, hpγ, Or.inr ⟨q, Or.inl hq1, hSh⟩⟩
    · exact ⟨hBox, p, hpγ, Or.inl ⟨e, Or.inr he2, hep⟩⟩
    · exact ⟨hBox, p, hpγ, Or.inr ⟨q, Or.inr hq2, hSh⟩⟩

/-- Exact three-term decomposition of the connected two-plaquette correlator into bridging clusters,
overlapping pairs, and link-separated pairs. -/
theorem connPlaqCorr4D_eq_three_sums (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β : ℝ) :
    let Λ := PolymerBox4D L
    let Z := polymerZ (@incompat4D L) (polymerActivity4DC β)
    let E₁ := plaq4DEdges p₁
    let E₂ := plaq4DEdges p₂
    ((connPlaqCorr4D L p₁ p₂ β : ℝ) : ℂ) =
      (∑ C ∈ bridgingClusters4D p₁ p₂,
          (clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ) * (Z (Λ \ forbiddenPolymers4D (E₁ ∪ E₂) C) / Z Λ)) -
      (∑ x ∈ overlappingPairs4D p₁ p₂,
          (clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
            ((Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))) +
      (∑ x ∈ separatedPairs4D p₁ p₂,
          (clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
            (Z (Λ \ (forbiddenPolymers4D E₁ x.1 ∪ forbiddenPolymers4D E₂ x.2)) / Z Λ -
              (Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))) := by
  classical
  set Λ := PolymerBox4D L; set Z := polymerZ (@incompat4D L) (polymerActivity4DC β)
  set E₁ := plaq4DEdges p₁; set E₂ := plaq4DEdges p₂
  let term12 : Finset (Plaq4D L) → ℂ := fun C => (clusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ) * (Z (Λ \ forbiddenPolymers4D (E₁ ∪ E₂) C) / Z Λ)
  let termProd : Finset (Plaq4D L) × Finset (Plaq4D L) → ℂ := fun x =>
    (clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) * ((Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))
  let termSep : Finset (Plaq4D L) × Finset (Plaq4D L) → ℂ := fun x =>
    (clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) * (Z (Λ \ (forbiddenPolymers4D E₁ x.1 ∪ forbiddenPolymers4D E₂ x.2)) / Z Λ)
  have h1 := expect4D_eq_sum_bdryClusters E₁ (plaqObs4D p₁) (continuous_plaqObs4D p₁) (fun _ _ h => plaqObs4D_eq_of_eq_on_edges h) β
  have h2 := expect4D_eq_sum_bdryClusters E₂ (plaqObs4D p₂) (continuous_plaqObs4D p₂) (fun _ _ h => plaqObs4D_eq_of_eq_on_edges h) β
  have h12 := expect4D_eq_sum_bdryClusters (E₁ ∪ E₂) (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U)
    ((continuous_plaqObs4D p₁).mul (continuous_plaqObs4D p₂))
    (fun _ _ h => congrArg₂ (· * ·) (plaqObs4D_eq_of_eq_on_edges fun e he => h e (Finset.mem_union_left _ he))
      (plaqObs4D_eq_of_eq_on_edges fun e he => h e (Finset.mem_union_right _ he))) β
  set Disconn := (bdryClusters4D (E₁ ∪ E₂)).filter (fun C => AreLinkSeparated p₁ p₂ (bdryComponent4D E₁ C) (bdryComponent4D E₂ C))
  have hSplit12 : (twoPlaqExpect4D L p₁ p₂ β : ℂ) = (∑ C ∈ bridgingClusters4D p₁ p₂, term12 C) + (∑ C ∈ Disconn, term12 C) := by
    rw [twoPlaqExpect4D, h12, add_comm]
    have hEqBr : bridgingClusters4D p₁ p₂ = (bdryClusters4D (E₁ ∪ E₂)).filter (fun C => ¬ AreLinkSeparated p₁ p₂ (bdryComponent4D E₁ C) (bdryComponent4D E₂ C)) := by
      ext C; simp [mem_bridgingClusters4D_iff, E₁, E₂]
    rw [hEqBr]; exact (Finset.sum_filter_add_sum_filter_not (bdryClusters4D (E₁ ∪ E₂)) (fun C => AreLinkSeparated p₁ p₂ (bdryComponent4D E₁ C) (bdryComponent4D E₂ C)) term12).symm
  have hDisconnEq : (∑ C ∈ Disconn, term12 C) = ∑ x ∈ separatedPairs4D p₁ p₂, termSep x := by
    refine Finset.sum_nbij' (fun C => (bdryComponent4D E₁ C, bdryComponent4D E₂ C)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro C hC; exact mem_separatedPairs4D_iff.mpr ⟨bdryComp_mem_bdryClusters E₁ C, bdryComp_mem_bdryClusters E₂ C, (Finset.mem_filter.mp hC).2⟩
    · rintro ⟨C₁, C₂⟩ hx; rcases mem_separatedPairs4D_iff.mp hx with ⟨hC₁, hC₂, hSep⟩
      obtain ⟨hB1, hB2⟩ := bdryComp_union_eq_of_separated hC₁ hC₂ hSep
      refine Finset.mem_filter.mpr ⟨mem_bdryClusters4D_iff.mpr fun q hq => ?_, by rw [hB1, hB2]; exact hSep⟩
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · rcases mem_bdryClusters4D_iff.mp hC₁ q hq1 with ⟨r, hr, ⟨e, he1, her⟩, hrq⟩; clear hq hq1
        refine ⟨r, Finset.mem_union_left _ hr, ⟨e, Finset.mem_union_left _ he1, her⟩, ?_⟩
        induction hrq with | refl => exact .refl | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩
      · rcases mem_bdryClusters4D_iff.mp hC₂ q hq2 with ⟨r, hr, ⟨e, he2, her⟩, hrq⟩; clear hq hq2
        refine ⟨r, Finset.mem_union_right _ hr, ⟨e, Finset.mem_union_right _ he2, her⟩, ?_⟩
        induction hrq with | refl => exact .refl | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_right _ hab.1, Finset.mem_union_right _ hab.2.1, hab.2.2⟩
    · intro C hC; exact union_bdryComp_eq_of_mem (Finset.mem_filter.mp hC).1
    · rintro ⟨C₁, C₂⟩ hx; rcases mem_separatedPairs4D_iff.mp hx with ⟨hC₁, hC₂, hSep⟩
      obtain ⟨hB1, hB2⟩ := bdryComp_union_eq_of_separated hC₁ hC₂ hSep; exact Prod.ext hB1 hB2
    · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hBC, hSep⟩
      have hU := union_bdryComp_eq_of_mem hBC
      dsimp only [term12, termSep]; conv_lhs => rw [← hU]
      rw [clusterInt4D_union_of_separated hSep β, Complex.ofReal_mul, forbiddenPolymers4D_union]
  have hProd : ((plaqExpect4D L p₁ β * plaqExpect4D L p₂ β : ℝ) : ℂ) =
      (∑ x ∈ overlappingPairs4D p₁ p₂, termProd x) + (∑ x ∈ separatedPairs4D p₁ p₂, termProd x) := by
    rw [Complex.ofReal_mul, plaqExpect4D, plaqExpect4D, h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
    have hRearr : (∑ x ∈ bdryClusters4D E₁ ×ˢ bdryClusters4D E₂,
        ((clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ)) *
          ((clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))) =
        ∑ x ∈ bdryClusters4D E₁ ×ˢ bdryClusters4D E₂, termProd x := Finset.sum_congr rfl fun _ _ => by dsimp only [termProd]; ring
    have hEqO : overlappingPairs4D p₁ p₂ = (bdryClusters4D E₁ ×ˢ bdryClusters4D E₂).filter (fun x => ¬ AreLinkSeparated p₁ p₂ x.1 x.2) := by
      ext ⟨a, b⟩; simp [mem_overlappingPairs4D_iff, E₁, E₂, and_assoc]
    have hEqS : separatedPairs4D p₁ p₂ = (bdryClusters4D E₁ ×ˢ bdryClusters4D E₂).filter (fun x => AreLinkSeparated p₁ p₂ x.1 x.2) := by
      ext ⟨a, b⟩; simp [mem_separatedPairs4D_iff, E₁, E₂, and_assoc]
    rw [hRearr, hEqO, hEqS, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (bdryClusters4D E₁ ×ˢ bdryClusters4D E₂) (fun x => AreLinkSeparated p₁ p₂ x.1 x.2) termProd).symm
  have hSubSep : (∑ x ∈ separatedPairs4D p₁ p₂, (clusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (clusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
      (Z (Λ \ (forbiddenPolymers4D E₁ x.1 ∪ forbiddenPolymers4D E₂ x.2)) / Z Λ - (Z (Λ \ forbiddenPolymers4D E₁ x.1) / Z Λ) * (Z (Λ \ forbiddenPolymers4D E₂ x.2) / Z Λ))) =
      (∑ x ∈ separatedPairs4D p₁ p₂, termSep x) - (∑ x ∈ separatedPairs4D p₁ p₂, termProd x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [termSep, termProd]; ring
  change ((connPlaqCorr4D L p₁ p₂ β : ℝ) : ℂ) = (∑ C ∈ bridgingClusters4D p₁ p₂, term12 C) - (∑ x ∈ overlappingPairs4D p₁ p₂, termProd x) + _
  rw [connPlaqCorr4D, Complex.ofReal_sub, hSplit12, hDisconnEq, hProd, hSubSep]; ring

end ConnectedExpansion
end
end EverythingIsALie.LatticeGauge.SU2D4Gap
