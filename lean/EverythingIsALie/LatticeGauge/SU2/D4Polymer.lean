/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.PolymerClusterExpansion
import EverythingIsALie.LatticeGauge.SU2.CharacterExpansion
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4AreaLaw

/-!
# Coupled 4D Non-Abelian `SU(2)` Lattice Gauge Theory: Polymer Expansion and Kotecký–Preiss Convergence

Constructs the coupled 4D Euclidean `SU(2)` Wilson lattice gauge theory on arbitrary finite
open-boundary boxes `L : Fin 4 → ℕ` (nonzero isotropic coupling `β > 0` on all 6 spatial and
temporal plaquette planes), and proves:
1. Exact local 4D `SU(2)` gauge invariance of plaquette holonomies and Boltzmann weights, and
   strict positivity `0 < partitionFn4D L β`.
2. Product Haar Fubini factorization over link-disjoint supports and single-link dangling-link
   vanishing (`integral_prod_plaqPerturb_eq_zero_of_dangling`).
3. Exact non-Abelian polymer expansion
   `(partitionFn4D L β : ℂ) = (plaqCharCoeff 0 β : ℂ)^|Plaq4D L| * polymerZ ...`.
4. Uniform activity bound `|polymerActivity4D β γ| ≤ (e^{2β} - 1)^|γ|`, Klarner frontier cluster
   counting, and volume-uniform Kotecký–Preiss convergence across all 4D boxes `L : Fin 4 → ℕ`.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4Coupled
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
noncomputable section

/-! ### 1. Coupled 4D `SU(2)` Lattice Gauge Theory, Local Gauge Invariance, and Positivity -/

abbrev Config4D (L : Fin 4 → ℕ) := Link4D L → CompactSU 2
abbrev GaugeTransform4D (L : Fin 4 → ℕ) := Site4D L → CompactSU 2
def μConfig4D (L : Fin 4 → ℕ) : Measure (Config4D L) := Measure.pi (fun _ : Link4D L => su2HaarMeasure)
instance instIsProbabilityμConfig4D (L : Fin 4 → ℕ) : IsProbabilityMeasure (μConfig4D L) := by
  unfold μConfig4D; infer_instance

lemma secondCountable_compactSU2 : SecondCountableTopology (CompactSU 2) :=
  su2EquivS3.isInducing.secondCountableTopology

lemma integrable_of_continuous_config4D {L : Fin 4 → ℕ} {f : Config4D L → ℝ} (hf : Continuous f) :
    Integrable f (μConfig4D L) := by
  have : SecondCountableTopology (CompactSU 2) := secondCountable_compactSU2
  have : BorelSpace (Config4D L) := Pi.borelSpace
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section PlaquetteGeometry
variable {L : Fin 4 → ℕ}

private lemma stepSite_ne_self' (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) : stepSite v μ h ≠ v :=
  fun hEq => by have hv := congrArg (fun s : Site4D L => (s μ).1) hEq; simp [stepSite] at hv

lemma stepSite_comm' (v : Site4D L) {μ ν : Fin 4} (hne : μ ≠ ν) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) :
    stepSite (stepSite v μ hμ) ν (by simpa [stepSite, hne.symm] using hν) =
      stepSite (stepSite v ν hν) μ (by simpa [stepSite, hne] using hμ) := by
  funext ρ; by_cases h1 : ρ = ν
  · subst h1; exact Fin.ext (by simp [stepSite, hne.symm])
  · by_cases h2 : ρ = μ
    · subst h2; exact Fin.ext (by simp [stepSite, hne])
    · simp [stepSite, h1, h2]

def plaqEdge1 : Plaq4D L → Link4D L | ⟨μ, _, ⟨v, _, hμ, _⟩⟩ => ⟨μ, ⟨v, hμ⟩⟩
def plaqEdge2 : Plaq4D L → Link4D L | ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ => ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩
def plaqEdge3 : Plaq4D L → Link4D L | ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ => ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩
def plaqEdge4 : Plaq4D L → Link4D L | ⟨_, ν, ⟨v, _, _, hν⟩⟩ => ⟨ν, ⟨v, hν⟩⟩

lemma plaq4DEdges_eq_four (p : Plaq4D L) : plaq4DEdges p = {plaqEdge1 p, plaqEdge2 p, plaqEdge3 p, plaqEdge4 p} := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; rfl
lemma plaqEdge1_ne_edge2 (p : Plaq4D L) : plaqEdge1 p ≠ plaqEdge2 p := fun h => by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; exact (ne_of_lt hlt) (congrArg Sigma.fst h)
lemma plaqEdge1_ne_edge3 (p : Plaq4D L) : plaqEdge1 p ≠ plaqEdge3 p := fun h => by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; exact (stepSite_ne_self' v ν hν).symm (by simpa [plaqEdge1, plaqEdge3] using congrArg (fun e : Link4D L => e.2.1) h)
lemma plaqEdge1_ne_edge4 (p : Plaq4D L) : plaqEdge1 p ≠ plaqEdge4 p := fun h => by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; exact (ne_of_lt hlt) (congrArg Sigma.fst h)
lemma plaqEdge2_ne_edge3 (p : Plaq4D L) : plaqEdge2 p ≠ plaqEdge3 p := fun h => by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; exact (ne_of_gt hlt) (congrArg Sigma.fst h)
lemma plaqEdge2_ne_edge4 (p : Plaq4D L) : plaqEdge2 p ≠ plaqEdge4 p := fun h => by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; exact stepSite_ne_self' v μ hμ (by simpa [plaqEdge2, plaqEdge4] using congrArg (fun e : Link4D L => e.2.1) h)
lemma plaqEdge3_ne_edge4 (p : Plaq4D L) : plaqEdge3 p ≠ plaqEdge4 p := fun h => by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; exact (ne_of_lt hlt) (congrArg Sigma.fst h)
lemma card_plaq4DEdges (p : Plaq4D L) : (plaq4DEdges p).card = 4 := by
  rw [plaq4DEdges_eq_four, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [plaqEdge3_ne_edge4 p]
  · simp [plaqEdge2_ne_edge3 p, plaqEdge2_ne_edge4 p]
  · simp [plaqEdge1_ne_edge2 p, plaqEdge1_ne_edge3 p, plaqEdge1_ne_edge4 p]
lemma plaqSharesEdge4D_refl (p : Plaq4D L) : plaqSharesEdge4D p p :=
  ⟨plaqEdge1 p, by rw [plaq4DEdges_eq_four]; simp, by rw [plaq4DEdges_eq_four]; simp⟩
lemma plaqSharesEdge4D_symm {p q : Plaq4D L} (h : plaqSharesEdge4D p q) : plaqSharesEdge4D q p :=
  let ⟨e, hp, hq⟩ := h; ⟨e, hq, hp⟩

/-- Ordered `SU(2)` plaquette holonomy `U(e₁) U(e₂) U(e₃)⁻¹ U(e₄)⁻¹`. -/
def plaqHol4D (U : Config4D L) (p : Plaq4D L) : CompactSU 2 :=
  U (plaqEdge1 p) * U (plaqEdge2 p) * (U (plaqEdge3 p))⁻¹ * (U (plaqEdge4 p))⁻¹
lemma continuous_plaqHol4D (p : Plaq4D L) : Continuous (fun U : Config4D L => plaqHol4D U p) :=
  (((continuous_apply (plaqEdge1 p)).mul (continuous_apply (plaqEdge2 p))).mul
    (continuous_apply (plaqEdge3 p)).inv).mul (continuous_apply (plaqEdge4 p)).inv
lemma measurable_plaqHol4D (p : Plaq4D L) : Measurable (fun U : Config4D L => plaqHol4D U p) := by
  have : SecondCountableTopology (CompactSU 2) := secondCountable_compactSU2
  exact (((measurable_pi_apply (plaqEdge1 p)).mul (measurable_pi_apply (plaqEdge2 p))).mul
    (measurable_pi_apply (plaqEdge3 p)).inv).mul (measurable_pi_apply (plaqEdge4 p)).inv
lemma plaqHol4D_eq_of_eq_on_edges {U V : Config4D L} {p : Plaq4D L}
    (h : ∀ e ∈ plaq4DEdges p, U e = V e) : plaqHol4D U p = plaqHol4D V p := by
  have hm : plaqEdge1 p ∈ plaq4DEdges p ∧ plaqEdge2 p ∈ plaq4DEdges p ∧
      plaqEdge3 p ∈ plaq4DEdges p ∧ plaqEdge4 p ∈ plaq4DEdges p := by rw [plaq4DEdges_eq_four]; simp
  simp only [plaqHol4D, h _ hm.1, h _ hm.2.1, h _ hm.2.2.1, h _ hm.2.2.2]

/-- Local 4D `SU(2)` gauge transformation and exact gauge covariance of plaquette holonomies. -/
def gaugeAct4D (g : GaugeTransform4D L) (U : Config4D L) : Config4D L :=
  fun ⟨μ, ⟨v, hμ⟩⟩ => g v * U ⟨μ, ⟨v, hμ⟩⟩ * (g (stepSite v μ hμ))⁻¹
theorem plaqHol4D_gaugeAct (g : GaugeTransform4D L) (U : Config4D L) (p : Plaq4D L) :
    plaqHol4D (gaugeAct4D g U) p = g p.2.2.1 * plaqHol4D U p * (g p.2.2.1)⁻¹ := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  simp only [plaqHol4D, plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4, gaugeAct4D]
  rw [stepSite_comm' v (ne_of_lt hlt) hμ hν]; group
theorem linkWeight_plaqHol4D_gauge_invariant (g : GaugeTransform4D L) (U : Config4D L) (p : Plaq4D L) (β : ℝ) :
    linkWeight β (plaqHol4D (gaugeAct4D g U) p) = linkWeight β (plaqHol4D U p) := by rw [plaqHol4D_gaugeAct, linkWeight_conj]
lemma plaqPerturb_conj (β : ℝ) (U h : CompactSU 2) : plaqPerturb β (h * U * h⁻¹) = plaqPerturb β U := by
  simp only [plaqPerturb, plaqWeight, linkWeight_conj]

/-- Coupled 4D `SU(2)` Wilson Boltzmann weight and partition function on the finite box `L`. -/
def boltzmann4D (β : ℝ) (U : Config4D L) : ℝ := ∏ p : Plaq4D L, linkWeight β (plaqHol4D U p)
lemma continuous_boltzmann4D (β : ℝ) : Continuous (boltzmann4D (L := L) β) :=
  continuous_finsetProd _ fun p _ => (continuous_linkWeight β).comp (continuous_plaqHol4D p)
theorem boltzmann4D_gauge_invariant (g : GaugeTransform4D L) (U : Config4D L) (β : ℝ) :
    boltzmann4D β (gaugeAct4D g U) = boltzmann4D β U :=
  Finset.prod_congr rfl fun p _ => linkWeight_plaqHol4D_gauge_invariant g U p β
def partitionFn4D (L : Fin 4 → ℕ) (β : ℝ) : ℝ := ∫ U, boltzmann4D β U ∂(μConfig4D L)

/-- Strict positivity `0 < partitionFn4D L β` for every 4D box `L` and every real coupling `β`. -/
theorem partitionFn4D_pos (L : Fin 4 → ℕ) (β : ℝ) : 0 < partitionFn4D L β := by
  have hlb : ∀ U : Config4D L, Real.exp (-|β|) ^ Fintype.card (Plaq4D L) ≤ boltzmann4D β U := fun U => by
    rw [boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
    obtain ⟨h, hh⟩ := su2_exists_conj_torus (plaqHol4D U p); rw [← linkWeight_conj β _ h, hh, linkWeight_torus]
    exact Real.exp_le_exp.mpr (by
      have h1 : |β * Real.cos (Real.arccos ((plaqHol4D U p).1 0 0).re)| ≤ |β| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one _)
      linarith [(abs_le.mp h1).1])
  have hle : Real.exp (-|β|) ^ Fintype.card (Plaq4D L) ≤ partitionFn4D L β :=
    (by simp : Real.exp (-|β|) ^ Fintype.card (Plaq4D L) = ∫ _U, Real.exp (-|β|) ^ Fintype.card (Plaq4D L) ∂(μConfig4D L)) ▸
      integral_mono (integrable_const _) (integrable_of_continuous_config4D (continuous_boltzmann4D β)) hlb
  exact lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hle

end PlaquetteGeometry

/-! ### 2. Product Haar Factorization and Dangling-Link Vanishing -/

section HaarFactorization
variable {L : Fin 4 → ℕ}

def plaqSetEdges (S : Finset (Plaq4D L)) : Finset (Link4D L) := S.biUnion plaq4DEdges

/-- Exact product Haar factorization for functions depending on complementary link subsets. -/
theorem integral_mul_of_disjoint_linkDeps (E : Finset (Link4D L)) {f g : Config4D L → ℝ}
    (hfE : ∀ U V : Config4D L, (∀ e ∈ E, U e = V e) → f U = f V)
    (hgE : ∀ U V : Config4D L, (∀ e ∉ E, U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μConfig4D L) = (∫ U, f U ∂(μConfig4D L)) * (∫ U, g U ∂(μConfig4D L)) := by
  let p : Link4D L → Prop := fun l => l ∈ E
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => CompactSU 2) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => su2HaarMeasure) p
  let f₁ : (Subtype p → CompactSU 2) → ℝ := fun u => f (e.symm (u, fun _ => 1))
  let g₂ : ({i : Link4D L // ¬ p i} → CompactSU 2) → ℝ := fun v => g (e.symm (fun _ => 1, v))
  have hf_eq : ∀ U : Config4D L, f U = f₁ (e U).1 := fun U => hfE U _ fun l hl => by
    have h := congrFun (e.symm_apply_apply U) l
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos (show p l from hl)] at h ⊢
  have hg_eq : ∀ U : Config4D L, g U = g₂ (e U).2 := fun U => hgE U _ fun l hl => by
    have h := congrFun (e.symm_apply_apply U) l
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg (show ¬ p l from hl)] at h ⊢
  have hfg := hmp.integral_comp' (g := fun z => f₁ z.1 * g₂ z.2); rw [integral_prod_mul] at hfg
  have hfI := hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : ℝ)) z.2)
  rw [integral_prod_mul f₁ (fun _ => (1 : ℝ))] at hfI; simp only [integral_const, probReal_univ, one_smul, mul_one] at hfI
  have hgI := hmp.integral_comp' (g := fun z => (fun _ => (1 : ℝ)) z.1 * g₂ z.2)
  rw [integral_prod_mul (fun _ => (1 : ℝ)) g₂] at hgI; simp only [integral_const, probReal_univ, one_smul, one_mul] at hgI
  have h1 : ∫ U, f U * g U ∂(μConfig4D L) = ∫ x, f₁ (e x).1 * g₂ (e x).2 ∂(Measure.pi fun _ => su2HaarMeasure) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hf_eq U, hg_eq U])
  have h2 : ∫ U, f U ∂(μConfig4D L) = ∫ x, f₁ (e x).1 ∂(Measure.pi fun _ => su2HaarMeasure) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => hf_eq U)
  have h3 : ∫ U, g U ∂(μConfig4D L) = ∫ x, g₂ (e x).2 ∂(Measure.pi fun _ => su2HaarMeasure) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => hg_eq U)
  rw [h1, hfg, h2, hfI, h3, hgI]

/-- Iterated product Haar factorization over pairwise link-disjoint plaquette families. -/
theorem integral_prod_of_pairwise_disjoint_linkDeps {ι : Type*} [DecidableEq ι] (Γ : Finset ι)
    (E : ι → Finset (Link4D L)) (F : ι → Config4D L → ℝ)
    (hDep : ∀ i ∈ Γ, ∀ U V : Config4D L, (∀ e ∈ E i, U e = V e) → F i U = F i V)
    (hDisj : ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → Disjoint (E i) (E j)) :
    ∫ U, (∏ i ∈ Γ, F i U) ∂(μConfig4D L) = ∏ i ∈ Γ, ∫ U, F i U ∂(μConfig4D L) := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a Γ ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_of_disjoint_linkDeps (E a) (hDep a (Finset.mem_insert_self a Γ)) fun U V hUV =>
      Finset.prod_congr rfl fun j hj => hDep j (Finset.mem_insert_of_mem hj) U V fun e he =>
        hUV e (Finset.disjoint_right.mp (hDisj a (Finset.mem_insert_self a Γ) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) he),
      ih (fun i hi => hDep i (Finset.mem_insert_of_mem hi)) (fun i hi j hj => hDisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

private lemma integral_plaqPerturb_single_edge (β : ℝ) (p : Plaq4D L) (e₀ : Link4D L) (he₀ : e₀ ∈ plaq4DEdges p) (U : Config4D L) :
    ∫ u, plaqPerturb β (plaqHol4D (Function.update U e₀ u) p) ∂su2HaarMeasure = 0 := by
  rw [plaq4DEdges_eq_four] at he₀
  have h12 := plaqEdge1_ne_edge2 p; have h13 := plaqEdge1_ne_edge3 p; have h14 := plaqEdge1_ne_edge4 p
  have h23 := plaqEdge2_ne_edge3 p; have h24 := plaqEdge2_ne_edge4 p; have h34 := plaqEdge3_ne_edge4 p
  simp only [Finset.mem_insert, Finset.mem_singleton] at he₀
  rcases he₀ with rfl | rfl | rfl | rfl
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne h13.symm, Function.update_of_ne h14.symm, mul_assoc]
    rw [integral_mul_right_eq_self (μ := su2HaarMeasure) (plaqPerturb β), integral_plaqPerturb]
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h12, Function.update_of_ne h23.symm, Function.update_of_ne h24.symm]
    have hconj : ∀ u, plaqPerturb β (U (plaqEdge1 p) * u * (U (plaqEdge3 p))⁻¹ * (U (plaqEdge4 p))⁻¹) =
        plaqPerturb β (((U (plaqEdge3 p))⁻¹ * (U (plaqEdge4 p))⁻¹ * U (plaqEdge1 p)) * u) := fun u => by
      rw [← plaqPerturb_conj β _ ((U (plaqEdge3 p))⁻¹ * (U (plaqEdge4 p))⁻¹)]; congr 1; group
    simp_rw [hconj]; exact integral_plaqPerturb_mul_left β _
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23, Function.update_of_ne h34.symm]
    have hconj : ∀ u, plaqPerturb β (U (plaqEdge1 p) * U (plaqEdge2 p) * u⁻¹ * (U (plaqEdge4 p))⁻¹) =
        plaqPerturb β (((U (plaqEdge4 p))⁻¹ * U (plaqEdge1 p) * U (plaqEdge2 p)) * u⁻¹) := fun u => by
      rw [← plaqPerturb_conj β _ (U (plaqEdge4 p))⁻¹]; congr 1; group
    simp_rw [hconj, integral_su2_inv (fun u => plaqPerturb β (((U (plaqEdge4 p))⁻¹ * U (plaqEdge1 p) * U (plaqEdge2 p)) * u))
      ((continuous_plaqPerturb β).comp (continuous_const.mul continuous_id))]; exact integral_plaqPerturb_mul_left β _
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h14, Function.update_of_ne h24, Function.update_of_ne h34,
      integral_su2_inv (fun u => plaqPerturb β (U (plaqEdge1 p) * U (plaqEdge2 p) * (U (plaqEdge3 p))⁻¹ * u))
      ((continuous_plaqPerturb β).comp (continuous_const.mul continuous_id))]; exact integral_plaqPerturb_mul_left β _

/-- Single-link coordinate splitting `Config4D L ≃ᵐ SU(2) × (Link4D L \ {e₀} → SU(2))`. -/
def splitLinkEquiv (e₀ : Link4D L) : Config4D L ≃ᵐ CompactSU 2 × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU 2) where
  toFun U := (U e₀, fun l => U l.1)
  invFun uv l := if h : l = e₀ then uv.1 else uv.2 ⟨l, h⟩
  left_inv U := funext fun l => by by_cases h : l = e₀ <;> simp [h]
  right_inv uv := Prod.ext (by simp) (funext fun ⟨l, hl⟩ => by simp [hl])
  measurable_toFun := (measurable_pi_apply e₀).prodMk (measurable_pi_lambda _ fun l => measurable_pi_apply l.1)
  measurable_invFun := measurable_pi_lambda _ fun l => by
    change Measurable fun uv : CompactSU 2 × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU 2) => if h : l = e₀ then uv.1 else uv.2 ⟨l, h⟩
    by_cases h : l = e₀
    · rw [show (fun uv : CompactSU 2 × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU 2) => if h' : l = e₀ then uv.1 else uv.2 ⟨l, h'⟩) = Prod.fst from funext fun _ => dif_pos h]; exact measurable_fst
    · rw [show (fun uv : CompactSU 2 × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU 2) => if h' : l = e₀ then uv.1 else uv.2 ⟨l, h'⟩) = (fun f => f ⟨l, h⟩) ∘ Prod.snd from funext fun _ => dif_neg h]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : Link4D L // l ≠ e₀})).comp measurable_snd

lemma measurePreserving_splitLinkEquiv_symm (e₀ : Link4D L) :
    MeasurePreserving (splitLinkEquiv e₀).symm
      (su2HaarMeasure.prod (Measure.pi fun _ : {l : Link4D L // l ≠ e₀} => su2HaarMeasure)) (μConfig4D L) := by
  refine ⟨(splitLinkEquiv e₀).symm.measurable, ?_⟩
  rw [μConfig4D]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (splitLinkEquiv e₀).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitLinkEquiv e₀).symm ⁻¹' (Set.univ.pi s) = s e₀ ×ˢ Set.univ.pi (fun l : {l : Link4D L // l ≠ e₀} => s l.1) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitLinkEquiv]
    refine ⟨fun h => ⟨by simpa using h e₀, fun ⟨l, hl⟩ => by simpa [hl] using h l⟩, fun ⟨h1, h2⟩ l => ?_⟩
    by_cases hl : l = e₀; (subst hl; simpa using h1); simpa [hl] using h2 ⟨l, hl⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]; symm
  rw [← Finset.mul_prod_erase Finset.univ (fun l => su2HaarMeasure (s l)) (Finset.mem_univ e₀)]; congr 1
  exact (Finset.prod_bij (fun (l : {l : Link4D L // l ≠ e₀}) _ => l.1) (fun l _ => Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h) (fun l hl => ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm

/-- **Dangling-link vanishing:** If a link `e₀` belongs to a unique plaquette `p₀ ∈ S`, then the
product perturbation integral over `S` vanishes identically. -/
theorem integral_prod_plaqPerturb_eq_zero_of_dangling (β : ℝ) (S : Finset (Plaq4D L))
    {p₀ : Plaq4D L} (hp₀ : p₀ ∈ S) {e₀ : Link4D L} (he₀ : e₀ ∈ plaq4DEdges p₀)
    (hUniq : ∀ q ∈ S, e₀ ∈ plaq4DEdges q → q = p₀) :
    ∫ U, (∏ p ∈ S, plaqPerturb β (plaqHol4D U p)) ∂(μConfig4D L) = 0 := by
  let F : Config4D L → ℝ := fun U => ∏ p ∈ S, plaqPerturb β (plaqHol4D U p)
  have hF_cont : Continuous F := continuous_finsetProd _ fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHol4D p)
  have hF_meas : Measurable F := Finset.measurable_prod S fun p _ => (continuous_plaqPerturb β).measurable.comp (measurable_plaqHol4D p)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  have hF_int : Integrable (fun z => F ((splitLinkEquiv e₀).symm z))
      (su2HaarMeasure.prod (Measure.pi fun _ : {l : Link4D L // l ≠ e₀} => su2HaarMeasure)) :=
    Integrable.of_bound (hF_meas.comp (splitLinkEquiv e₀).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  change ∫ U, F U ∂(μConfig4D L) = 0
  rw [← (measurePreserving_splitLinkEquiv_symm e₀).integral_comp' (g := F), integral_prod_symm _ hF_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
  let U₀ : Config4D L := (splitLinkEquiv e₀).symm (1, v)
  have hUpd : ∀ u : CompactSU 2, (splitLinkEquiv e₀).symm (u, v) = Function.update U₀ e₀ u := fun u => funext fun l => by
    by_cases hl : l = e₀ <;> simp [splitLinkEquiv, U₀, hl]
  have hRest : ∀ u : CompactSU 2, ∏ p ∈ S.erase p₀, plaqPerturb β (plaqHol4D ((splitLinkEquiv e₀).symm (u, v)) p) =
      ∏ p ∈ S.erase p₀, plaqPerturb β (plaqHol4D U₀ p) := fun u => Finset.prod_congr rfl fun q hq => by
    rcases Finset.mem_erase.mp hq with ⟨hne, hqS⟩
    exact congrArg (plaqPerturb β) <| plaqHol4D_eq_of_eq_on_edges fun l hl => by
      have hne' : l ≠ e₀ := fun h => hne (hUniq q hqS (h ▸ hl)); simp [splitLinkEquiv, U₀, hne']
  have hEq : ∫ u, F ((splitLinkEquiv e₀).symm (u, v)) ∂su2HaarMeasure =
      (∫ u, plaqPerturb β (plaqHol4D (Function.update U₀ e₀ u) p₀) ∂su2HaarMeasure) *
        ∏ p ∈ S.erase p₀, plaqPerturb β (plaqHol4D U₀ p) := by
    rw [← integral_mul_const]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [F]; rw [← Finset.mul_prod_erase S _ hp₀, hRest u, hUpd u]
  dsimp only; rw [hEq, integral_plaqPerturb_single_edge β p₀ e₀ he₀ U₀, zero_mul]; rfl

end HaarFactorization

/-! ### 3. Link-Connected 4D Polymers, Exact Polymer Expansion, and Kotecký–Preiss Convergence -/

section PolymerExpansion
variable {L : Fin 4 → ℕ}

def IsLinkConnected4D (γ : Finset (Plaq4D L)) : Prop := ∀ p ∈ γ, ∀ q ∈ γ, Relation.ReflTransGen (adjIn4D γ) p q
def PolymerBox4D (L : Fin 4 → ℕ) : Finset (Finset (Plaq4D L)) := by
  classical exact (Finset.univ : Finset (Plaq4D L)).powerset.filter (fun γ => γ.Nonempty ∧ IsLinkConnected4D γ)
def incompat4D (γ₁ γ₂ : Finset (Plaq4D L)) : Prop := γ₁ = γ₂ ∨ ∃ p ∈ γ₁, ∃ q ∈ γ₂, plaqSharesEdge4D p q
instance instDecidableRelIncompat4D : DecidableRel (@incompat4D L) := by intro γ₁ γ₂; unfold incompat4D; infer_instance
instance instDecidablePredIsCompatible4D : DecidablePred (IsCompatible (@incompat4D L)) := instDecidableIsCompatible (@incompat4D L)
lemma incompat4D_refl (γ : Finset (Plaq4D L)) : incompat4D γ γ := Or.inl rfl
lemma incompat4D_symm (γ₁ γ₂ : Finset (Plaq4D L)) (h : incompat4D γ₁ γ₂) : incompat4D γ₂ γ₁ :=
  h.elim (fun hEq => Or.inl hEq.symm) fun ⟨p, hp, q, hq, hSh⟩ => Or.inr ⟨q, hq, p, hp, plaqSharesEdge4D_symm hSh⟩

def polymerActivity4D (β : ℝ) (γ : Finset (Plaq4D L)) : ℝ := ∫ U, (∏ p ∈ γ, plaqPerturb β (plaqHol4D U p)) ∂(μConfig4D L)
def polymerActivity4DC (β : ℝ) (γ : Finset (Plaq4D L)) : ℂ := (polymerActivity4D β γ : ℂ)

/-- Uniform activity bound `|z_β(γ)| ≤ (e^{2β} - 1)^|γ|` for all `β ≥ 0` and polymers `γ`. -/
theorem abs_polymerActivity4D_le {β : ℝ} (hβ : 0 ≤ β) (γ : Finset (Plaq4D L)) :
    |polymerActivity4D β γ| ≤ (Real.exp (2 * β) - 1) ^ γ.card := by
  have hint := integrable_of_continuous_config4D (L := L)
    (continuous_finsetProd γ fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHol4D p))
  calc |polymerActivity4D β γ| = ‖∫ U, (∏ p ∈ γ, plaqPerturb β (plaqHol4D U p)) ∂(μConfig4D L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖∏ p ∈ γ, plaqPerturb β (plaqHol4D U p)‖ ∂(μConfig4D L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ γ.card ∂(μConfig4D L) := integral_mono hint.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le_exp_two_mul_sub_one hβ (plaqHol4D U p)
    _ = (Real.exp (2 * β) - 1) ^ γ.card := by simp

def connComp4D (S : Finset (Plaq4D L)) (p : Plaq4D L) : Finset (Plaq4D L) := by
  classical exact S.filter (fun q => Relation.ReflTransGen (adjIn4D S) p q)
def components4D (S : Finset (Plaq4D L)) : Finset (Finset (Plaq4D L)) := S.image (connComp4D S)
lemma mem_PolymerBox4D {γ : Finset (Plaq4D L)} : γ ∈ PolymerBox4D L ↔ γ.Nonempty ∧ IsLinkConnected4D γ := by classical simp [PolymerBox4D]
lemma mem_connComp4D {S : Finset (Plaq4D L)} {p q : Plaq4D L} : q ∈ connComp4D S p ↔ q ∈ S ∧ Relation.ReflTransGen (adjIn4D S) p q := by classical simp [connComp4D]
lemma mem_components4D {S : Finset (Plaq4D L)} {γ : Finset (Plaq4D L)} : γ ∈ components4D S ↔ ∃ p ∈ S, connComp4D S p = γ := Finset.mem_image

private lemma reflTransGen_adjIn4D_symm {S : Finset (Plaq4D L)} {a b : Plaq4D L}
    (h : Relation.ReflTransGen (adjIn4D S) a b) : Relation.ReflTransGen (adjIn4D S) b a := by
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih => exact (Relation.ReflTransGen.single ⟨hxy.2.1, hxy.1, plaqSharesEdge4D_symm hxy.2.2⟩).trans ih

private lemma lift_path_to_connComp {S : Finset (Plaq4D L)} {p a b : Plaq4D L}
    (hpa : Relation.ReflTransGen (adjIn4D S) p a) (hab : Relation.ReflTransGen (adjIn4D S) a b) :
    Relation.ReflTransGen (adjIn4D (connComp4D S p)) a b := by
  induction hab with
  | refl => exact .refl
  | @tail x y hax hxy ih => exact ih.tail ⟨mem_connComp4D.mpr ⟨hxy.1, hpa.trans hax⟩, mem_connComp4D.mpr ⟨hxy.2.1, (hpa.trans hax).tail hxy⟩, hxy.2.2⟩

lemma components4D_mem_valid (S : Finset (Plaq4D L)) :
    components4D S ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, fun γ₁ h₁ γ₂ h₂ hne hinc => ?_⟩
  · rcases mem_components4D.mp hγ with ⟨p, hp, rfl⟩
    refine mem_PolymerBox4D.mpr ⟨⟨p, mem_connComp4D.mpr ⟨hp, .refl⟩⟩, fun a ha b hb =>
      lift_path_to_connComp (mem_connComp4D.mp ha).2 ((reflTransGen_adjIn4D_symm (mem_connComp4D.mp ha).2).trans (mem_connComp4D.mp hb).2)⟩
  · rcases hinc with rfl | ⟨a, ha, b, hb, hSh⟩
    · exact hne rfl
    · rcases mem_components4D.mp h₁ with ⟨p₁, _, rfl⟩; rcases mem_components4D.mp h₂ with ⟨p₂, _, rfl⟩
      have h1a := mem_connComp4D.mp ha; have h2b := mem_connComp4D.mp hb
      have h12 : Relation.ReflTransGen (adjIn4D S) p₁ p₂ := (h1a.2.tail ⟨h1a.1, h2b.1, hSh⟩).trans (reflTransGen_adjIn4D_symm h2b.2)
      exact hne (by ext x; simp only [mem_connComp4D]; exact ⟨fun ⟨hx, h⟩ => ⟨hx, (reflTransGen_adjIn4D_symm h12).trans h⟩, fun ⟨hx, h⟩ => ⟨hx, h12.trans h⟩⟩)

lemma biUnion_components4D (S : Finset (Plaq4D L)) : (components4D S).biUnion id = S := by
  ext p; simp only [Finset.mem_biUnion, mem_components4D, id_eq]
  exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hp⟩ => (mem_connComp4D.mp hp).1, fun hp => ⟨connComp4D S p, ⟨p, hp, rfl⟩, mem_connComp4D.mpr ⟨hp, .refl⟩⟩⟩

lemma components4D_biUnion {Γ : Finset (Finset (Plaq4D L))}
    (hΓ : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L))) : components4D (Γ.biUnion id) = Γ := by
  rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩; rw [Finset.mem_powerset] at hSub; set S := Γ.biUnion id
  have hStep : ∀ {γ : Finset (Plaq4D L)}, γ ∈ Γ → ∀ {a b : Plaq4D L}, a ∈ γ → Relation.ReflTransGen (adjIn4D S) a b → b ∈ γ := by
    intro γ hγ a b ha hab
    induction hab with
    | refl => exact ha
    | @tail x y _ hxy ih =>
      rcases Finset.mem_biUnion.mp hxy.2.1 with ⟨γ', hγ', hyγ'⟩
      by_cases hEq : γ = γ'; (exact hEq ▸ hyγ'); exact absurd (Or.inr ⟨x, ih, y, hyγ', hxy.2.2⟩) (hComp γ hγ γ' hγ' hEq)
  have hConnEq : ∀ {γ : Finset (Plaq4D L)}, γ ∈ Γ → ∀ p ∈ γ, connComp4D S p = γ := by
    intro γ hγ p hp; ext q; simp only [mem_connComp4D]
    refine ⟨fun ⟨_, hpq⟩ => hStep hγ hp hpq, fun hq => ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hq⟩, ?_⟩⟩
    have hLift : ∀ {b}, Relation.ReflTransGen (adjIn4D γ) p b → Relation.ReflTransGen (adjIn4D S) p b := by
      intro b hpb
      induction hpb with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact ih.tail ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hxy.1⟩, Finset.mem_biUnion.mpr ⟨γ, hγ, hxy.2.1⟩, hxy.2.2⟩
    exact hLift ((mem_PolymerBox4D.mp (hSub hγ)).2 p hp q hq)
  ext γ; simp only [mem_components4D]
  refine ⟨fun ⟨p, hpS, hEq⟩ => ?_, fun hγ => ?_⟩
  · rcases Finset.mem_biUnion.mp hpS with ⟨γ', hγ', hpγ'⟩; rwa [← hEq, hConnEq hγ' p hpγ']
  · obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp (hSub hγ)).1; exact ⟨p, Finset.mem_biUnion.mpr ⟨γ, hγ, hp⟩, hConnEq hγ p hp⟩

/-- Exact Haar factorization of a plaquette perturbation product over its polymer components. -/
theorem integral_prod_plaqPerturb_eq_prod_activity (β : ℝ) {Γ : Finset (Finset (Plaq4D L))}
    (hΓ : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L))) :
    ∫ U, (∏ p ∈ Γ.biUnion id, plaqPerturb β (plaqHol4D U p)) ∂(μConfig4D L) = ∏ γ ∈ Γ, polymerActivity4D β γ := by
  have hComp := (Finset.mem_filter.mp hΓ).2
  have hDisjPlaq : Set.PairwiseDisjoint (Γ : Set (Finset (Plaq4D L))) id := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp1, p, hp2, plaqSharesEdge4D_refl p⟩)
  have hDisjEdge : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint (plaqSetEdges γ₁) (plaqSetEdges γ₂) := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
      exact hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp, q, hq, ⟨e, hep, heq⟩⟩)
  simp_rw [Finset.prod_biUnion hDisjPlaq]
  exact integral_prod_of_pairwise_disjoint_linkDeps Γ plaqSetEdges (fun γ U => ∏ p ∈ γ, plaqPerturb β (plaqHol4D U p))
    (fun γ _ U V hUV => Finset.prod_congr rfl fun p hp =>
      congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))) hDisjEdge

lemma boltzmann4D_eq_charCoeff_mul_sum (β : ℝ) (U : Config4D L) :
    boltzmann4D β U = (plaqCharCoeff 0 β) ^ Fintype.card (Plaq4D L) *
      ∑ S ∈ (Finset.univ : Finset (Plaq4D L)).powerset, ∏ p ∈ S, plaqPerturb β (plaqHol4D U p) := by
  have hstep : ∀ p : Plaq4D L, linkWeight β (plaqHol4D U p) = plaqCharCoeff 0 β * (plaqPerturb β (plaqHol4D U p) + 1) := fun p => by
    have hc0 := (plaqCharCoeff_zero_pos β).ne'; unfold plaqPerturb plaqWeight; field_simp [hc0]; ring
  rw [boltzmann4D]; simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_add]
  congr 1; exact Finset.sum_congr rfl fun S _ => by simp

/-- **Exact Non-Abelian 4D `SU(2)` Polymer Expansion:**
`(Z_Λ(β) : ℂ) = (c_0(β) : ℂ)^|P| · polymerZ incompat4D (polymerActivity4DC β) (PolymerBox4D L)`. -/
theorem partitionFn4D_eq_polymerZ (L : Fin 4 → ℕ) (β : ℝ) :
    (partitionFn4D L β : ℂ) = ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D L) *
        polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L) := by
  have hSum : (∑ S ∈ (Finset.univ : Finset (Plaq4D L)).powerset, ∫ U, (∏ p ∈ S, plaqPerturb β (plaqHol4D U p)) ∂(μConfig4D L)) =
      ∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)), ∏ γ ∈ Γ, polymerActivity4D β γ := by
    refine Finset.sum_nbij' (fun S => components4D S) (fun Γ => Γ.biUnion id)
      (fun S _ => components4D_mem_valid S) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun S _ => biUnion_components4D S) (fun Γ hΓ => components4D_biUnion hΓ) fun S _ => ?_
    have hEq := integral_prod_plaqPerturb_eq_prod_activity β (components4D_mem_valid S); rwa [biUnion_components4D] at hEq
  have hReal : partitionFn4D L β = (plaqCharCoeff 0 β) ^ Fintype.card (Plaq4D L) *
      ∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)), ∏ γ ∈ Γ, polymerActivity4D β γ := by
    rw [partitionFn4D]; simp_rw [boltzmann4D_eq_charCoeff_mul_sum]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D L)).powerset
      (f := fun S U => ∏ p ∈ S, plaqPerturb β (plaqHol4D U p)) fun S _ =>
      integrable_of_continuous_config4D (continuous_finsetProd _ fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHol4D p)), hSum]
  have hCast : ((∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)), ∏ γ ∈ Γ, polymerActivity4D β γ : ℝ) : ℂ) =
      polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L) := by
    rw [polymerZ, Complex.ofReal_sum]
    refine Finset.sum_congr (by ext Γ; simp only [Finset.mem_filter]) fun Γ _ => ?_
    rw [Complex.ofReal_prod]; simp only [polymerActivity4DC]
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_pow, hCast]

/-! ### 4. Klarner Frontier Cluster Counting and Volume-Uniform Kotecký–Preiss Convergence -/

def frontierClusters4D (F : Finset (Plaq4D L)) (m : ℕ) : Finset (Finset (Plaq4D L)) := by
  classical exact (Finset.univ : Finset (Plaq4D L)).powerset.filter fun S =>
    S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn4D S) p q
lemma mem_frontierClusters4D_iff {F S : Finset (Plaq4D L)} {m : ℕ} :
    S ∈ frontierClusters4D F m ↔ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn4D S) p q := by
  unfold frontierClusters4D; simp

/-- Klarner cluster counting bound: `|frontierClusters4D F m| ≤ 2^|F| * (2^20)^m`, uniform in `L`. -/
theorem card_frontierClusters4D_le : ∀ (m : ℕ) (F : Finset (Plaq4D L)), (frontierClusters4D F m).card ≤ 2 ^ F.card * (2 ^ 20) ^ m
  | 0, F => by
    classical
    have hSub : frontierClusters4D F 0 ⊆ {∅} := fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_frontierClusters4D_iff.mp hS).1)
    calc (frontierClusters4D F 0).card ≤ ({∅} : Finset (Finset (Plaq4D L))).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 ^ F.card * (2 ^ 20) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (Plaq4D L)), G.card = k → (frontierClusters4D G (m + 1)).card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG
      have hEmp : frontierClusters4D G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_frontierClusters4D_iff.mp hS with ⟨hCardS, hReach⟩; rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (frontierClusters4D G (m + 1)).filter (fun S => r ∈ S); set C0 := (frontierClusters4D G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (frontierClusters4D G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (frontierClusters4D G (m + 1)).card = ∑ _S ∈ frontierClusters4D G (m + 1), 1 := by simp
          _ = ∑ S ∈ frontierClusters4D G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
              Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_frontierClusters4D_iff.mp hFC with ⟨hCard, hReach⟩
        refine mem_frontierClusters4D_iff.mpr ⟨hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ frontierClusters4D (G' ∪ plaqNeighbors4D r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_frontierClusters4D_iff.mp hFC with ⟨hCard, hReach⟩
          refine mem_frontierClusters4D_iff.mpr ⟨by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (adjIn4D S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ plaqNeighbors4D r ∧ Relation.ReflTransGen (adjIn4D (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.2.2⟩⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩; exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset (Plaq4D L) => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ plaqNeighbors4D r).card ≤ k + 20 := by have := Finset.card_union_le G' (plaqNeighbors4D r); have := card_plaqNeighbors4D_le_twenty r; omega
        calc C1.card ≤ (frontierClusters4D (G' ∪ plaqNeighbors4D r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ plaqNeighbors4D r).card * (2 ^ 20) ^ m := card_frontierClusters4D_le m _
          _ ≤ 2 ^ (k + 20) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 20) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

lemma geom_sum_range_le' {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : (∑ k ∈ Finset.range n, q ^ k) ≤ 1 / (1 - q) := by
  have hId : (1 - q) * (∑ k ∈ Finset.range n, q ^ k) = 1 - q ^ n := by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀' (by linarith : 0 < 1 - q), hId]; linarith [pow_nonneg hq0 n]

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    have hUI := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f); linarith

/-- **Volume-uniform Kotecký–Preiss convergence** for coupled 4D `SU(2)` lattice gauge theory
across all finite 4D boxes `L : Fin 4 → ℕ`, whenever `84 * 2^20 * e * (e^{2β} - 1) ≤ 1`. -/
theorem koteckyPreissCond_su2_4d (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (PolymerBox4D L) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : Plaq4D L,
      ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'), ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set N := Fintype.card (Plaq4D L)
    have hSub : P₀ ⊆ (Finset.Icc 1 N).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
        mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) (fun m => frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 N,
        ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ) ≤ 2 * u ^ m := fun m _ => by
      calc ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ)
          ≤ ∑ _γ' ∈ frontierClusters4D {q₀} m, ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m := Finset.sum_le_sum fun γ' hγ' => by
              rw [← (mem_frontierClusters4D_iff.mp hγ').1, polymerActivity4DC, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Real.exp_nat_mul, mul_one]
              exact mul_le_mul_of_nonneg_right (abs_polymerActivity4D_le hβ γ') (Real.exp_nonneg _)
        _ = ((frontierClusters4D {q₀} m).card : ℝ) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m := mul_le_mul_of_nonneg_right (by
              have hc := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D L)); simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc)
              (pow_nonneg (mul_nonneg he2β (Real.exp_nonneg 1)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 N, u ^ m ≤ u / (1 - u) := by
      by_cases hN : 1 ≤ N
      · have hRe : ∑ m ∈ Finset.Icc 1 N, u ^ m = u * ∑ k ∈ Finset.range N, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
            (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le' hu0 hu1 N) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc ∑ γ' ∈ P₀, ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ)
        ≤ ∑ γ' ∈ (Finset.Icc 1 N).biUnion (fun m => frontierClusters4D {q₀} m), ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ) := Finset.sum_biUnion hDisjM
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
    by_cases hEq : q₀ = p; (subst hEq; exact Finset.mem_insert_self _ _); exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc ∑ γ' ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) γ, ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ)
      ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ) := sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
          ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ) := Finset.sum_le_sum fun p _ => sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'), ‖polymerActivity4DC β γ'‖ * Real.exp (γ'.card : ℝ)
            ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p))) (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

theorem polymerZ_su2_4d_ne_zero (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1) :
    polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L) ≠ 0 :=
  polymerZ_ne_zero incompat4D_refl incompat4D_symm (koteckyPreissCond_su2_4d L hβ hSmall)

end PolymerExpansion
end
end EverythingIsALie.LatticeGauge.SU2D4Coupled
