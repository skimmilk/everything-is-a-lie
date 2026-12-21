/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.TemporalKernel
import EverythingIsALie.LatticeGauge.SU2.D4Polymer

/-!
# Coupled 4D Non-Abelian `SU(N)` Lattice Gauge Theory: Polymer Expansion and Kotecký–Preiss Convergence

Constructs the coupled 4D Euclidean `SU(N)` Wilson lattice gauge theory for all ranks `N` (in
particular all `N ≥ 2`, including pure `SU(3)` Yang–Mills, the QCD gauge group) on arbitrary
finite open-boundary boxes `L : Fin 4 → ℕ` with nonzero isotropic coupling `β > 0` on all 6
spatial and temporal plaquette planes, and proves:
1. Exact local 4D `SU(N)` gauge invariance of plaquette holonomies and Boltzmann weights, and
   strict positivity `0 < partitionFn4D N L β`.
2. Universal `N`-independent single-plaquette perturbation bounds
   `∫ plaqPerturb N β g dμ = 0` and `|plaqPerturb N β g| ≤ exp (2 * β) - 1` (`β ≥ 0`).
3. Product Haar Fubini factorization over link-disjoint supports (both real- and complex-valued)
   and single-link dangling-link vanishing (`integral_prod_plaqPerturb_eq_zero_of_dangling`).
4. Exact non-Abelian polymer expansion
   `(partitionFn4D N L β : ℂ) = (linkPartition N β : ℂ)^|Z2D4.Plaq4D L| * polymerZ ...`.
5. `N`-uniform and volume-uniform activity bound `|polymerActivity4D N β γ| ≤ (e^{2β} - 1)^|γ|`
   and Kotecký–Preiss convergence across all ranks `N` and all 4D boxes `L : Fin 4 → ℕ`
   whenever `84 * 2^20 * e * (e^{2β} - 1) ≤ 1`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
noncomputable section

/-! ### 1. Universal `N`-Independent Plaquette Perturbation and Haar Bounds -/

/-- Centered single-plaquette perturbation `w_{N,β}(g) / Z₁(N, β) - 1` on `CompactSU N`. -/
def plaqPerturb (N : ℕ) (β : ℝ) (g : CompactSU N) : ℝ :=
  linkWeight N β g / linkPartition N β - 1

lemma continuous_plaqPerturb (N : ℕ) (β : ℝ) : Continuous (plaqPerturb N β) :=
  ((continuous_linkWeight N β).div_const _).sub continuous_const

lemma plaqPerturb_inv (N : ℕ) (β : ℝ) (g : CompactSU N) :
    plaqPerturb N β g⁻¹ = plaqPerturb N β g := by unfold plaqPerturb; rw [linkWeight_inv]

lemma plaqPerturb_conj (N : ℕ) (β : ℝ) (h g : CompactSU N) :
    plaqPerturb N β (h * g * h⁻¹) = plaqPerturb N β g := by unfold plaqPerturb; rw [linkWeight_conj]

lemma integral_suN_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (f : CompactSU N → E) :
    ∫ g, f g⁻¹ ∂(suNHaarMeasure N) = ∫ g, f g ∂(suNHaarMeasure N) := by
  have hmp : MeasurePreserving (MeasurableEquiv.inv (CompactSU N))
      (suNHaarMeasure N) (suNHaarMeasure N) := measurePreserving_inv_suN N
  exact hmp.integral_comp' (g := f)

/-- Mean-zero normalization of the centered plaquette perturbation on `CompactSU N`. -/
theorem integral_plaqPerturb_zero (N : ℕ) (β : ℝ) :
    ∫ g, plaqPerturb N β g ∂(suNHaarMeasure N) = 0 := by
  have hint : Integrable (fun g => linkWeight N β g / linkPartition N β) (suNHaarMeasure N) :=
    ((continuous_linkWeight N β).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold plaqPerturb
  rw [integral_sub hint (integrable_const 1), integral_div, ← linkPartition,
    div_self (linkPartition_pos N β).ne', integral_const, probReal_univ, one_smul, sub_self]

lemma integral_plaqPerturb_mul_left (N : ℕ) (β : ℝ) (a : CompactSU N) :
    ∫ g, plaqPerturb N β (a * g) ∂(suNHaarMeasure N) = 0 := by
  rw [integral_mul_left_eq_self (μ := suNHaarMeasure N) (plaqPerturb N β) a, integral_plaqPerturb_zero]

lemma integral_plaqPerturb_mul_right (N : ℕ) (β : ℝ) (a : CompactSU N) :
    ∫ g, plaqPerturb N β (g * a) ∂(suNHaarMeasure N) = 0 := by
  rw [integral_mul_right_eq_self (μ := suNHaarMeasure N) (plaqPerturb N β) a, integral_plaqPerturb_zero]

/-- Universal `N`-independent perturbation envelope `|plaqPerturb N β g| ≤ exp (2 * β) - 1`
for every `N : ℕ`, every `β ≥ 0`, and every `g : CompactSU N`. -/
theorem abs_plaqPerturb_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (g : CompactSU N) :
    |plaqPerturb N β g| ≤ Real.exp (2 * β) - 1 := by
  have hw := linkWeight_bounds N hβ g; have hZ := linkPartition_bounds N hβ
  have hlo : Real.exp (-2 * β) ≤ linkWeight N β g / linkPartition N β := by
    calc Real.exp (-2 * β) = Real.exp (-β) / Real.exp β := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ linkWeight N β g / linkPartition N β :=
          div_le_div₀ (Real.exp_nonneg _) hw.1 (linkPartition_pos N β) hZ.2
  have hhi : linkWeight N β g / linkPartition N β ≤ Real.exp (2 * β) := by
    calc linkWeight N β g / linkPartition N β ≤ Real.exp β / Real.exp (-β) :=
          div_le_div₀ (Real.exp_nonneg _) hw.2 (Real.exp_pos _) hZ.1
      _ = Real.exp (2 * β) := by rw [← Real.exp_sub]; congr 1; ring
  have hsym : 2 ≤ Real.exp (2 * β) + Real.exp (-2 * β) := by
    have hsq : 0 ≤ (Real.exp β - Real.exp (-β)) ^ 2 := sq_nonneg _
    have h1 : Real.exp β * Real.exp β = Real.exp (2 * β) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-β) * Real.exp (-β) = Real.exp (-2 * β) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  rw [plaqPerturb, abs_le]; constructor <;> linarith

/-! ### 2. Coupled 4D `SU(N)` Lattice Gauge Theory, Local Gauge Invariance, and Positivity -/

abbrev Config4D (N : ℕ) (L : Fin 4 → ℕ) := Link4D L → CompactSU N
abbrev GaugeTransform4D (N : ℕ) (L : Fin 4 → ℕ) := Site4D L → CompactSU N
def μConfig4D (N : ℕ) (L : Fin 4 → ℕ) : Measure (Config4D N L) :=
  Measure.pi (fun _ : Link4D L => suNHaarMeasure N)
instance instIsProbabilityμConfig4D (N : ℕ) (L : Fin 4 → ℕ) :
    IsProbabilityMeasure (μConfig4D N L) := by unfold μConfig4D; infer_instance

lemma integrable_of_continuous_config4D {N : ℕ} {L : Fin 4 → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Config4D N L → E} (hf : Continuous f) :
    Integrable f (μConfig4D N L) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section PlaquetteGeometry
variable {L : Fin 4 → ℕ}

/-- Ordered `SU(N)` plaquette holonomy `U(e₁) U(e₂) U(e₃)⁻¹ U(e₄)⁻¹`. -/
def plaqHol4D (N : ℕ) (U : Config4D N L) (p : Z2D4.Plaq4D L) : CompactSU N :=
  U (SU2D4Coupled.plaqEdge1 p) * U (SU2D4Coupled.plaqEdge2 p) *
    (U (SU2D4Coupled.plaqEdge3 p))⁻¹ * (U (SU2D4Coupled.plaqEdge4 p))⁻¹

lemma continuous_plaqHol4D (N : ℕ) (p : Z2D4.Plaq4D L) :
    Continuous (fun U : Config4D N L => plaqHol4D N U p) :=
  (((continuous_apply (SU2D4Coupled.plaqEdge1 p)).mul
    (continuous_apply (SU2D4Coupled.plaqEdge2 p))).mul
    (continuous_apply (SU2D4Coupled.plaqEdge3 p)).inv).mul
    (continuous_apply (SU2D4Coupled.plaqEdge4 p)).inv

lemma measurable_plaqHol4D (N : ℕ) (p : Z2D4.Plaq4D L) :
    Measurable (fun U : Config4D N L => plaqHol4D N U p) := (continuous_plaqHol4D N p).measurable

lemma plaqHol4D_eq_of_eq_on_edges {N : ℕ} {U V : Config4D N L} {p : Z2D4.Plaq4D L}
    (h : ∀ e ∈ plaq4DEdges p, U e = V e) : plaqHol4D N U p = plaqHol4D N V p := by
  have hm : SU2D4Coupled.plaqEdge1 p ∈ plaq4DEdges p ∧ SU2D4Coupled.plaqEdge2 p ∈ plaq4DEdges p ∧
      SU2D4Coupled.plaqEdge3 p ∈ plaq4DEdges p ∧ SU2D4Coupled.plaqEdge4 p ∈ plaq4DEdges p := by
    rw [SU2D4Coupled.plaq4DEdges_eq_four]; simp
  simp only [plaqHol4D, h _ hm.1, h _ hm.2.1, h _ hm.2.2.1, h _ hm.2.2.2]

/-- Local 4D `SU(N)` gauge transformation and exact gauge covariance of plaquette holonomies. -/
def gaugeAct4D (N : ℕ) (g : GaugeTransform4D N L) (U : Config4D N L) : Config4D N L :=
  fun ⟨μ, ⟨v, hμ⟩⟩ => g v * U ⟨μ, ⟨v, hμ⟩⟩ * (g (stepSite v μ hμ))⁻¹

theorem plaqHol4D_gaugeAct (N : ℕ) (g : GaugeTransform4D N L) (U : Config4D N L)
    (p : Z2D4.Plaq4D L) :
    plaqHol4D N (gaugeAct4D N g U) p = g p.2.2.1 * plaqHol4D N U p * (g p.2.2.1)⁻¹ := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  simp only [plaqHol4D, SU2D4Coupled.plaqEdge1, SU2D4Coupled.plaqEdge2,
    SU2D4Coupled.plaqEdge3, SU2D4Coupled.plaqEdge4, gaugeAct4D]
  rw [SU2D4Coupled.stepSite_comm' v (ne_of_lt hlt) hμ hν]; group

theorem linkWeight_plaqHol4D_gauge_invariant (N : ℕ) (g : GaugeTransform4D N L)
    (U : Config4D N L) (p : Z2D4.Plaq4D L) (β : ℝ) :
    linkWeight N β (plaqHol4D N (gaugeAct4D N g U) p) = linkWeight N β (plaqHol4D N U p) := by
  rw [plaqHol4D_gaugeAct, linkWeight_conj]

/-- Coupled 4D `SU(N)` Wilson Boltzmann weight and partition function on the finite box `L`. -/
def boltzmann4D (N : ℕ) (β : ℝ) (U : Config4D N L) : ℝ :=
  ∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)

lemma continuous_boltzmann4D (N : ℕ) (β : ℝ) : Continuous (boltzmann4D (L := L) N β) :=
  continuous_finsetProd _ fun p _ => (continuous_linkWeight N β).comp (continuous_plaqHol4D N p)

theorem boltzmann4D_gauge_invariant (N : ℕ) (g : GaugeTransform4D N L)
    (U : Config4D N L) (β : ℝ) : boltzmann4D N β (gaugeAct4D N g U) = boltzmann4D N β U :=
  Finset.prod_congr rfl fun p _ => linkWeight_plaqHol4D_gauge_invariant N g U p β

def partitionFn4D (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) : ℝ :=
  ∫ U, boltzmann4D N β U ∂(μConfig4D N L)

/-- Strict positivity `0 < partitionFn4D N L β` for every rank `N`, box `L`, and coupling `β`. -/
theorem partitionFn4D_pos (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) : 0 < partitionFn4D N L β := by
  have hlb : ∀ U : Config4D N L,
      Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) ≤ boltzmann4D N β U := fun U => by
    rw [boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ =>
      (linkWeight_abs_bounds N β (plaqHol4D N U p)).1
  have hle : Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) ≤ partitionFn4D N L β :=
    (by simp : Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) =
        ∫ _U, Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) ∂(μConfig4D N L)) ▸
      integral_mono (integrable_const _)
        (integrable_of_continuous_config4D (continuous_boltzmann4D N β)) hlb
  exact lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hle

end PlaquetteGeometry

/-! ### 3. Product Haar Factorization and Dangling-Link Vanishing -/

section HaarFactorization
variable {N : ℕ} {L : Fin 4 → ℕ}

/-- Exact product Haar factorization for functions depending on complementary link subsets,
over `ℝ` or `ℂ`. -/
theorem integral_mul_of_disjoint_linkDeps_rclike {𝕜 : Type*} [RCLike 𝕜]
    (E : Finset (Link4D L)) {f g : Config4D N L → 𝕜}
    (hfE : ∀ U V : Config4D N L, (∀ e ∈ E, U e = V e) → f U = f V)
    (hgE : ∀ U V : Config4D N L, (∀ e ∉ E, U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μConfig4D N L) =
      (∫ U, f U ∂(μConfig4D N L)) * (∫ U, g U ∂(μConfig4D N L)) := by
  let p : Link4D L → Prop := fun l => l ∈ E
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => CompactSU N) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => suNHaarMeasure N) p
  let f₁ : (Subtype p → CompactSU N) → 𝕜 := fun u => f (e.symm (u, fun _ => 1))
  let g₂ : ({i : Link4D L // ¬ p i} → CompactSU N) → 𝕜 := fun v => g (e.symm (fun _ => 1, v))
  have hf_eq : ∀ U : Config4D N L, f U = f₁ (e U).1 := fun U => hfE U _ fun l hl => by
    have h := congrFun (e.symm_apply_apply U) l
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos (show p l from hl)] at h ⊢
  have hg_eq : ∀ U : Config4D N L, g U = g₂ (e U).2 := fun U => hgE U _ fun l hl => by
    have h := congrFun (e.symm_apply_apply U) l
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg (show ¬ p l from hl)] at h ⊢
  have hfg := hmp.integral_comp' (g := fun z => f₁ z.1 * g₂ z.2); rw [integral_prod_mul] at hfg
  have hfI := hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : 𝕜)) z.2)
  rw [integral_prod_mul f₁ (fun _ => (1 : 𝕜))] at hfI
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hfI
  have hgI := hmp.integral_comp' (g := fun z => (fun _ => (1 : 𝕜)) z.1 * g₂ z.2)
  rw [integral_prod_mul (fun _ => (1 : 𝕜)) g₂] at hgI
  simp only [integral_const, probReal_univ, one_smul, one_mul] at hgI
  have h1 : ∫ U, f U * g U ∂(μConfig4D N L) =
      ∫ x, f₁ (e x).1 * g₂ (e x).2 ∂(Measure.pi fun _ => suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hf_eq U, hg_eq U])
  have h2 : ∫ U, f U ∂(μConfig4D N L) =
      ∫ x, f₁ (e x).1 ∂(Measure.pi fun _ => suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => hf_eq U)
  have h3 : ∫ U, g U ∂(μConfig4D N L) =
      ∫ x, g₂ (e x).2 ∂(Measure.pi fun _ => suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => hg_eq U)
  rw [h1, hfg, h2, hfI, h3, hgI]

theorem integral_mul_of_disjoint_linkDeps (E : Finset (Link4D L)) {f g : Config4D N L → ℝ}
    (hfE : ∀ U V : Config4D N L, (∀ e ∈ E, U e = V e) → f U = f V)
    (hgE : ∀ U V : Config4D N L, (∀ e ∉ E, U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μConfig4D N L) =
      (∫ U, f U ∂(μConfig4D N L)) * (∫ U, g U ∂(μConfig4D N L)) :=
  integral_mul_of_disjoint_linkDeps_rclike E hfE hgE

/-- Iterated product Haar factorization over pairwise link-disjoint plaquette families. -/
theorem integral_prod_of_pairwise_disjoint_linkDeps {ι : Type*} [DecidableEq ι] (Γ : Finset ι)
    (E : ι → Finset (Link4D L)) (F : ι → Config4D N L → ℝ)
    (hDep : ∀ i ∈ Γ, ∀ U V : Config4D N L, (∀ e ∈ E i, U e = V e) → F i U = F i V)
    (hDisj : ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → Disjoint (E i) (E j)) :
    ∫ U, (∏ i ∈ Γ, F i U) ∂(μConfig4D N L) = ∏ i ∈ Γ, ∫ U, F i U ∂(μConfig4D N L) := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a Γ ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_of_disjoint_linkDeps (E a) (hDep a (Finset.mem_insert_self a Γ)) fun U V hUV =>
      Finset.prod_congr rfl fun j hj => hDep j (Finset.mem_insert_of_mem hj) U V fun e he =>
        hUV e (Finset.disjoint_right.mp (hDisj a (Finset.mem_insert_self a Γ) j
          (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) he),
      ih (fun i hi => hDep i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj => hDisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

private lemma integral_plaqPerturb_single_edge (β : ℝ) (p : Z2D4.Plaq4D L) (e₀ : Link4D L)
    (he₀ : e₀ ∈ plaq4DEdges p) (U : Config4D N L) :
    ∫ u, plaqPerturb N β (plaqHol4D N (Function.update U e₀ u) p) ∂(suNHaarMeasure N) = 0 := by
  rw [SU2D4Coupled.plaq4DEdges_eq_four] at he₀
  have h12 := SU2D4Coupled.plaqEdge1_ne_edge2 p; have h13 := SU2D4Coupled.plaqEdge1_ne_edge3 p
  have h14 := SU2D4Coupled.plaqEdge1_ne_edge4 p; have h23 := SU2D4Coupled.plaqEdge2_ne_edge3 p
  have h24 := SU2D4Coupled.plaqEdge2_ne_edge4 p; have h34 := SU2D4Coupled.plaqEdge3_ne_edge4 p
  simp only [Finset.mem_insert, Finset.mem_singleton] at he₀
  rcases he₀ with rfl | rfl | rfl | rfl
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h12.symm,
      Function.update_of_ne h13.symm, Function.update_of_ne h14.symm, mul_assoc]
    exact integral_plaqPerturb_mul_right N β _
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h12,
      Function.update_of_ne h23.symm, Function.update_of_ne h24.symm]
    have hconj : ∀ u,
        plaqPerturb N β (U (SU2D4Coupled.plaqEdge1 p) * u * (U (SU2D4Coupled.plaqEdge3 p))⁻¹ *
            (U (SU2D4Coupled.plaqEdge4 p))⁻¹) =
          plaqPerturb N β (((U (SU2D4Coupled.plaqEdge3 p))⁻¹ * (U (SU2D4Coupled.plaqEdge4 p))⁻¹ *
            U (SU2D4Coupled.plaqEdge1 p)) * u) := fun u => by
      rw [← plaqPerturb_conj N β ((U (SU2D4Coupled.plaqEdge3 p))⁻¹ *
        (U (SU2D4Coupled.plaqEdge4 p))⁻¹)]; congr 1; group
    simp_rw [hconj]; exact integral_plaqPerturb_mul_left N β _
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h13,
      Function.update_of_ne h23, Function.update_of_ne h34.symm]
    have hconj : ∀ u,
        plaqPerturb N β (U (SU2D4Coupled.plaqEdge1 p) * U (SU2D4Coupled.plaqEdge2 p) * u⁻¹ *
            (U (SU2D4Coupled.plaqEdge4 p))⁻¹) =
          plaqPerturb N β (((U (SU2D4Coupled.plaqEdge4 p))⁻¹ * U (SU2D4Coupled.plaqEdge1 p) *
            U (SU2D4Coupled.plaqEdge2 p)) * u⁻¹) := fun u => by
      rw [← plaqPerturb_conj N β (U (SU2D4Coupled.plaqEdge4 p))⁻¹]; congr 1; group
    simp_rw [hconj]
    rw [integral_suN_inv N (fun u => plaqPerturb N β
      (((U (SU2D4Coupled.plaqEdge4 p))⁻¹ * U (SU2D4Coupled.plaqEdge1 p) *
        U (SU2D4Coupled.plaqEdge2 p)) * u))]
    exact integral_plaqPerturb_mul_left N β _
  · simp_rw [plaqHol4D, Function.update_self, Function.update_of_ne h14,
      Function.update_of_ne h24, Function.update_of_ne h34]
    rw [integral_suN_inv N (fun u => plaqPerturb N β
      (U (SU2D4Coupled.plaqEdge1 p) * U (SU2D4Coupled.plaqEdge2 p) *
        (U (SU2D4Coupled.plaqEdge3 p))⁻¹ * u))]
    exact integral_plaqPerturb_mul_left N β _

/-- Single-link coordinate splitting `Config4D N L ≃ᵐ SU(N) × (Link4D L \ {e₀} → SU(N))`. -/
def splitLinkEquiv (N : ℕ) (e₀ : Link4D L) :
    Config4D N L ≃ᵐ CompactSU N × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU N) where
  toFun U := (U e₀, fun l => U l.1)
  invFun uv l := if h : l = e₀ then uv.1 else uv.2 ⟨l, h⟩
  left_inv U := funext fun l => by by_cases h : l = e₀ <;> simp [h]
  right_inv uv := Prod.ext (by simp) (funext fun ⟨l, hl⟩ => by simp [hl])
  measurable_toFun :=
    (measurable_pi_apply e₀).prodMk (measurable_pi_lambda _ fun l => measurable_pi_apply l.1)
  measurable_invFun := measurable_pi_lambda _ fun l => by
    change Measurable fun uv : CompactSU N × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU N) =>
      if h : l = e₀ then uv.1 else uv.2 ⟨l, h⟩
    by_cases h : l = e₀
    · rw [show (fun uv : CompactSU N × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU N) =>
          if h' : l = e₀ then uv.1 else uv.2 ⟨l, h'⟩) = Prod.fst from funext fun _ => dif_pos h]
      exact measurable_fst
    · rw [show (fun uv : CompactSU N × (∀ _ : {l : Link4D L // l ≠ e₀}, CompactSU N) =>
          if h' : l = e₀ then uv.1 else uv.2 ⟨l, h'⟩) = (fun f => f ⟨l, h⟩) ∘ Prod.snd from
        funext fun _ => dif_neg h]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : Link4D L // l ≠ e₀})).comp measurable_snd

lemma measurePreserving_splitLinkEquiv_symm (N : ℕ) (e₀ : Link4D L) :
    MeasurePreserving (splitLinkEquiv N e₀).symm
      ((suNHaarMeasure N).prod (Measure.pi fun _ : {l : Link4D L // l ≠ e₀} => suNHaarMeasure N))
      (μConfig4D N L) := by
  refine ⟨(splitLinkEquiv N e₀).symm.measurable, ?_⟩
  rw [μConfig4D]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (splitLinkEquiv N e₀).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitLinkEquiv N e₀).symm ⁻¹' (Set.univ.pi s) =
      s e₀ ×ˢ Set.univ.pi (fun l : {l : Link4D L // l ≠ e₀} => s l.1) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitLinkEquiv]
    refine ⟨fun h => ⟨by simpa using h e₀, fun ⟨l, hl⟩ => by simpa [hl] using h l⟩,
      fun ⟨h1, h2⟩ l => ?_⟩
    by_cases hl : l = e₀; (subst hl; simpa using h1); simpa [hl] using h2 ⟨l, hl⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]; symm
  rw [← Finset.mul_prod_erase Finset.univ (fun l => suNHaarMeasure N (s l)) (Finset.mem_univ e₀)]
  congr 1
  exact (Finset.prod_bij (fun (l : {l : Link4D L // l ≠ e₀}) _ => l.1)
    (fun l _ => Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩) (fun _ _ _ _ h => Subtype.ext h)
    (fun l hl => ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm

/-- **Dangling-link vanishing:** If a link `e₀` belongs to a unique plaquette `p₀ ∈ S`, then the
product perturbation integral over `S` vanishes identically for every rank `N`. -/
theorem integral_prod_plaqPerturb_eq_zero_of_dangling (N : ℕ) (β : ℝ) (S : Finset (Z2D4.Plaq4D L))
    {p₀ : Z2D4.Plaq4D L} (hp₀ : p₀ ∈ S) {e₀ : Link4D L} (he₀ : e₀ ∈ plaq4DEdges p₀)
    (hUniq : ∀ q ∈ S, e₀ ∈ plaq4DEdges q → q = p₀) :
    ∫ U, (∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) ∂(μConfig4D N L) = 0 := by
  let F : Config4D N L → ℝ := fun U => ∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)
  have hF_cont : Continuous F :=
    continuous_finsetProd _ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  have hF_int : Integrable (fun z => F ((splitLinkEquiv N e₀).symm z))
      ((suNHaarMeasure N).prod (Measure.pi fun _ : {l : Link4D L // l ≠ e₀} => suNHaarMeasure N)) :=
    Integrable.of_bound (hF_cont.measurable.comp (splitLinkEquiv N e₀).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  change ∫ U, F U ∂(μConfig4D N L) = 0
  rw [← (measurePreserving_splitLinkEquiv_symm N e₀).integral_comp' (g := F), integral_prod_symm _ hF_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
  let U₀ : Config4D N L := (splitLinkEquiv N e₀).symm (1, v)
  have hUpd : ∀ u : CompactSU N, (splitLinkEquiv N e₀).symm (u, v) = Function.update U₀ e₀ u :=
    fun u => funext fun l => by by_cases hl : l = e₀ <;> simp [splitLinkEquiv, U₀, hl]
  have hRest : ∀ u : CompactSU N,
      ∏ p ∈ S.erase p₀, plaqPerturb N β (plaqHol4D N ((splitLinkEquiv N e₀).symm (u, v)) p) =
        ∏ p ∈ S.erase p₀, plaqPerturb N β (plaqHol4D N U₀ p) := fun u =>
    Finset.prod_congr rfl fun q hq => by
      rcases Finset.mem_erase.mp hq with ⟨hne, hqS⟩
      exact congrArg (plaqPerturb N β) <| plaqHol4D_eq_of_eq_on_edges fun l hl => by
        have hne' : l ≠ e₀ := fun h => hne (hUniq q hqS (h ▸ hl)); simp [splitLinkEquiv, U₀, hne']
  have hEq : ∫ u, F ((splitLinkEquiv N e₀).symm (u, v)) ∂(suNHaarMeasure N) =
      (∫ u, plaqPerturb N β (plaqHol4D N (Function.update U₀ e₀ u) p₀) ∂(suNHaarMeasure N)) *
        ∏ p ∈ S.erase p₀, plaqPerturb N β (plaqHol4D N U₀ p) := by
    rw [← integral_mul_const]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [F]; rw [← Finset.mul_prod_erase S _ hp₀, hRest u, hUpd u]
  dsimp only; rw [hEq, integral_plaqPerturb_single_edge β p₀ e₀ he₀ U₀, zero_mul]; rfl

end HaarFactorization

/-! ### 4. Exact All-`N` Polymer Expansion and `N`-Uniform Kotecký–Preiss Convergence -/

section PolymerExpansion
variable {L : Fin 4 → ℕ}

/-- Real and complex polymer activities `z_{N,β}(γ) = ∫ ∏_{p ∈ γ} plaqPerturb N β (U_p) dμ`. -/
def polymerActivity4D (N : ℕ) (β : ℝ) (γ : Finset (Z2D4.Plaq4D L)) : ℝ :=
  ∫ U, (∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p)) ∂(μConfig4D N L)
def polymerActivity4DC (N : ℕ) (β : ℝ) (γ : Finset (Z2D4.Plaq4D L)) : ℂ :=
  (polymerActivity4D N β γ : ℂ)

/-- Universal `N`-independent activity bound `|z_{N,β}(γ)| ≤ (e^{2β} - 1)^|γ|` for all `N : ℕ`,
`β ≥ 0`, and polymers `γ`. -/
theorem abs_polymerActivity4D_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (γ : Finset (Z2D4.Plaq4D L)) :
    |polymerActivity4D N β γ| ≤ (Real.exp (2 * β) - 1) ^ γ.card := by
  have hint := integrable_of_continuous_config4D (N := N) (L := L)
    (continuous_finsetProd γ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p))
  calc |polymerActivity4D N β γ|
      = ‖∫ U, (∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p)) ∂(μConfig4D N L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p)‖ ∂(μConfig4D N L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ γ.card ∂(μConfig4D N L) :=
        integral_mono hint.norm (integrable_const _) fun U => by
          rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le N hβ (plaqHol4D N U p)
    _ = (Real.exp (2 * β) - 1) ^ γ.card := by simp

/-- Exact Haar factorization of a plaquette perturbation product over its polymer components. -/
theorem integral_prod_plaqPerturb_eq_prod_activity (N : ℕ) (β : ℝ) {Γ : Finset (Finset (Z2D4.Plaq4D L))}
    (hΓ : Γ ∈ (SU2D4Coupled.PolymerBox4D L).powerset.filter (IsCompatible (@SU2D4Coupled.incompat4D L))) :
    ∫ U, (∏ p ∈ Γ.biUnion id, plaqPerturb N β (plaqHol4D N U p)) ∂(μConfig4D N L) =
      ∏ γ ∈ Γ, polymerActivity4D N β γ := by
  have hComp := (Finset.mem_filter.mp hΓ).2
  have hDisjPlaq : Set.PairwiseDisjoint (Γ : Set (Finset (Z2D4.Plaq4D L))) id := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 =>
      hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp1, p, hp2, SU2D4Coupled.plaqSharesEdge4D_refl p⟩)
  have hDisjEdge : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      Disjoint (SU2D4Coupled.plaqSetEdges γ₁) (SU2D4Coupled.plaqSetEdges γ₂) :=
    fun γ₁ h₁ γ₂ h₂ hne => Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩
      rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
      exact hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp, q, hq, ⟨e, hep, heq⟩⟩)
  simp_rw [Finset.prod_biUnion hDisjPlaq]
  exact integral_prod_of_pairwise_disjoint_linkDeps Γ SU2D4Coupled.plaqSetEdges
    (fun γ U => ∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p))
    (fun γ _ U V hUV => Finset.prod_congr rfl fun p hp =>
      congrArg (plaqPerturb N β) (plaqHol4D_eq_of_eq_on_edges fun e he =>
        hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))) hDisjEdge

lemma boltzmann4D_eq_linkPartition_mul_sum (N : ℕ) (β : ℝ) (U : Config4D N L) :
    boltzmann4D N β U = (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) *
      ∑ S ∈ (Finset.univ : Finset (Z2D4.Plaq4D L)).powerset, ∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) := by
  have hstep : ∀ p : Z2D4.Plaq4D L,
      linkWeight N β (plaqHol4D N U p) = linkPartition N β * (plaqPerturb N β (plaqHol4D N U p) + 1) :=
    fun p => by have hc0 := (linkPartition_pos N β).ne'; unfold plaqPerturb; field_simp [hc0]; ring
  rw [boltzmann4D]; simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_add]
  congr 1; exact Finset.sum_congr rfl fun S _ => by simp

/-- **Exact Non-Abelian 4D `SU(N)` Polymer Expansion:**
`(Z_{N,Λ}(β) : ℂ) = (Z₁(N, β) : ℂ)^|P| · polymerZ incompat4D (polymerActivity4DC N β) (PolymerBox4D L)`. -/
theorem partitionFn4D_eq_polymerZ (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) :
    (partitionFn4D N L β : ℂ) = ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Z2D4.Plaq4D L) *
        polymerZ (@SU2D4Coupled.incompat4D L) (polymerActivity4DC N β) (SU2D4Coupled.PolymerBox4D L) := by
  have hSum : (∑ S ∈ (Finset.univ : Finset (Z2D4.Plaq4D L)).powerset,
        ∫ U, (∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) ∂(μConfig4D N L)) =
      ∑ Γ ∈ (SU2D4Coupled.PolymerBox4D L).powerset.filter (IsCompatible (@SU2D4Coupled.incompat4D L)),
        ∏ γ ∈ Γ, polymerActivity4D N β γ := by
    refine Finset.sum_nbij' (fun S => SU2D4Coupled.components4D S) (fun Γ => Γ.biUnion id)
      (fun S _ => SU2D4Coupled.components4D_mem_valid S)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun S _ => SU2D4Coupled.biUnion_components4D S)
      (fun Γ hΓ => SU2D4Coupled.components4D_biUnion hΓ) fun S _ => ?_
    have hEq := integral_prod_plaqPerturb_eq_prod_activity N β (SU2D4Coupled.components4D_mem_valid S)
    rwa [SU2D4Coupled.biUnion_components4D] at hEq
  have hReal : partitionFn4D N L β = (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) *
      ∑ Γ ∈ (SU2D4Coupled.PolymerBox4D L).powerset.filter (IsCompatible (@SU2D4Coupled.incompat4D L)),
        ∏ γ ∈ Γ, polymerActivity4D N β γ := by
    rw [partitionFn4D]; simp_rw [boltzmann4D_eq_linkPartition_mul_sum]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Z2D4.Plaq4D L)).powerset
      (f := fun S U => ∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) fun S _ =>
      integrable_of_continuous_config4D (continuous_finsetProd _ fun p _ =>
        (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)), hSum]
  have hCast : ((∑ Γ ∈ (SU2D4Coupled.PolymerBox4D L).powerset.filter
        (IsCompatible (@SU2D4Coupled.incompat4D L)), ∏ γ ∈ Γ, polymerActivity4D N β γ : ℝ) : ℂ) =
      polymerZ (@SU2D4Coupled.incompat4D L) (polymerActivity4DC N β) (SU2D4Coupled.PolymerBox4D L) := by
    rw [polymerZ, Complex.ofReal_sum]
    refine Finset.sum_congr (by ext Γ; simp only [Finset.mem_filter]) fun Γ _ => ?_
    rw [Complex.ofReal_prod]; simp only [polymerActivity4DC]
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_pow, hCast]

/-- **`N`-Uniform and Volume-Uniform Kotecký–Preiss Convergence** for coupled 4D `SU(N)` lattice
gauge theory across all ranks `N` and all finite 4D boxes `L : Fin 4 → ℕ`, whenever
`84 * 2^20 * e * (e^{2β} - 1) ≤ 1`. -/
theorem koteckyPreissCond_suN_4d (N : ℕ) (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissCond (@SU2D4Coupled.incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (SU2D4Coupled.PolymerBox4D L) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : Z2D4.Plaq4D L,
      ∑ γ' ∈ (SU2D4Coupled.PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
        ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := (SU2D4Coupled.PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set M := Fintype.card (Z2D4.Plaq4D L)
    have hSub : P₀ ⊆ (Finset.Icc 1 M).biUnion (fun m => SU2D4Coupled.frontierClusters4D {q₀} m) :=
      fun γ' hγ' => by
        rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases SU2D4Coupled.mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
        exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
          SU2D4Coupled.mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (fun m => SU2D4Coupled.frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((SU2D4Coupled.mem_frontierClusters4D_iff.mp h1).1.symm.trans (SU2D4Coupled.mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 M,
        ∑ γ' ∈ SU2D4Coupled.frontierClusters4D {q₀} m,
          ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ) ≤ 2 * u ^ m := fun m _ => by
      calc ∑ γ' ∈ SU2D4Coupled.frontierClusters4D {q₀} m, ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ)
          ≤ ∑ _γ' ∈ SU2D4Coupled.frontierClusters4D {q₀} m, ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m :=
            Finset.sum_le_sum fun γ' hγ' => by
              rw [← (SU2D4Coupled.mem_frontierClusters4D_iff.mp hγ').1, polymerActivity4DC,
                Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Real.exp_nat_mul, mul_one]
              exact mul_le_mul_of_nonneg_right (abs_polymerActivity4D_le N hβ γ') (Real.exp_nonneg _)
        _ = ((SU2D4Coupled.frontierClusters4D {q₀} m).card : ℝ) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m :=
            mul_le_mul_of_nonneg_right (by
              have hc := SU2D4Coupled.card_frontierClusters4D_le m ({q₀} : Finset (Z2D4.Plaq4D L))
              simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc)
              (pow_nonneg (mul_nonneg he2β (Real.exp_nonneg 1)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
      by_cases hM : 1 ≤ M
      · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (SU2D4Coupled.geom_sum_range_le' hu0 hu1 M) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc ∑ γ' ∈ P₀, ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ)
        ≤ ∑ γ' ∈ (Finset.Icc 1 M).biUnion (fun m => SU2D4Coupled.frontierClusters4D {q₀} m),
            ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ γ' ∈ SU2D4Coupled.frontierClusters4D {q₀} m,
            ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ) := Finset.sum_biUnion hDisjM
      _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * u ^ m := Finset.sum_le_sum hTerm
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
  have hSubNbhd : closedNbhd (@SU2D4Coupled.incompat4D L) (SU2D4Coupled.PolymerBox4D L) γ ⊆
      γ.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ =>
        (SU2D4Coupled.PolymerBox4D L).filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', plaqSharesEdge4D p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (SU2D4Coupled.mem_PolymerBox4D.mp hγ).1
                     exact ⟨p, hp, p, hp, SU2D4Coupled.plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p
    · subst hEq; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc ∑ γ' ∈ closedNbhd (@SU2D4Coupled.incompat4D L) (SU2D4Coupled.PolymerBox4D L) γ,
          ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ)
      ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ =>
            (SU2D4Coupled.PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ =>
            (SU2D4Coupled.PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ) :=
        SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p),
          ∑ γ' ∈ (SU2D4Coupled.PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
          ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ) :=
        Finset.sum_le_sum fun p _ => SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc ∑ q₀ ∈ insert p (plaqNeighbors4D p),
                ∑ γ' ∈ (SU2D4Coupled.PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
                  ‖polymerActivity4DC N β γ'‖ * Real.exp (γ'.card : ℝ)
            ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p))))
              (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

theorem polymerZ_suN_4d_ne_zero (N : ℕ) (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1) :
    polymerZ (@SU2D4Coupled.incompat4D L) (polymerActivity4DC N β) (SU2D4Coupled.PolymerBox4D L) ≠ 0 :=
  polymerZ_ne_zero SU2D4Coupled.incompat4D_refl SU2D4Coupled.incompat4D_symm
    (koteckyPreissCond_suN_4d N L hβ hSmall)

end PolymerExpansion
end
end EverythingIsALie.LatticeGauge.SUND4Coupled
