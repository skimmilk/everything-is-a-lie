/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.PlaqLatticeComb
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unified Small-`β` Polymer Cluster Expansion Engine on Abstract `PlaqLattice`

Builds the Kotecký–Preiss polymer cluster expansion on ANY finite `PlaqLattice`
(`boxPlaqLattice L` or `torusPlaqLattice L`) and ANY compact second-countable Borel probability
space `(G, μ₀)` (`ℤ₂`, `U(1)`, or `SU(N)`):

1. `glZ_eq_polymerZ`, `koteckyPreissDecayCond_gl`, `glExpect_eq_sum_bdryClusters`:
   exact polymer partition function, volume-uniform two-weight Kotecký–Preiss decay under
   `84 * (2^20 * e^3 * ε) ≤ 1`, and boundary-cluster expansion for every continuous local
   observable `f : (ℒ.Link → G) → ℝ` (not restricted to gauge-invariant Wilson loops).
-/

open scoped Real ENNReal BigOperators

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

section Definitions

variable (ℒ : PlaqLattice) {G : Type*}

/-- Configuration space `ℒ.Link → G` on a plaquette lattice `ℒ`. -/
abbrev GLCfg (ℒ : PlaqLattice) (G : Type*) := ℒ.Link → G

/-- Normalized plaquette-perturbation Boltzmann weight `∏_p (1 + η p U)`. -/
def glWeight (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (U : GLCfg ℒ G) : ℝ :=
  ∏ p : ℒ.Plaq, (1 + η p U)

lemma continuous_glWeight [TopologicalSpace G] (η : ℒ.Plaq → GLCfg ℒ G → ℝ)
    (hCont : ∀ p, Continuous (η p)) : Continuous (glWeight ℒ η) :=
  continuous_finsetProd _ fun p _ => continuous_const.add (hCont p)

lemma glWeight_eq_sum (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (U : GLCfg ℒ G) :
    glWeight ℒ η U = ∑ S ∈ (Finset.univ : Finset ℒ.Plaq).powerset, ∏ p ∈ S, η p U := by
  unfold glWeight
  simp_rw [show ∀ p : ℒ.Plaq, 1 + η p U = η p U + 1 from fun _ => add_comm _ _]
  rw [Finset.prod_add]; exact Finset.sum_congr rfl fun _ _ => by simp

variable [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
variable (μ₀ : Measure G) [IsProbabilityMeasure μ₀]

/-- Product probability measure on `GLCfg ℒ G`. -/
def μGLCfg : Measure (GLCfg ℒ G) := Measure.pi fun _ : ℒ.Link => μ₀

instance instIsProbμGLCfg : IsProbabilityMeasure (μGLCfg ℒ μ₀) := by unfold μGLCfg; infer_instance

lemma integrable_of_continuous_glCfg {f : GLCfg ℒ G → ℝ} (hf : Continuous f) :
    Integrable f (μGLCfg ℒ μ₀) :=
  hf.integrable_of_hasCompactSupport (μ := μGLCfg ℒ μ₀) (HasCompactSupport.of_compactSpace _)

/-- Exact factorization of product-measure integrals for continuous observables on complementary link sets. -/
theorem integral_mul_of_disjoint_linkDeps_gl (S : Finset ℒ.Link)
    {f g : GLCfg ℒ G → ℝ} (hfCont : Continuous f) (hgCont : Continuous g)
    (hfDep : ∀ U V : GLCfg ℒ G, (∀ e ∈ S, U e = V e) → f U = f V)
    (hgDep : ∀ U V : GLCfg ℒ G, (∀ e, e ∉ S → U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μGLCfg ℒ μ₀) = (∫ U, f U ∂(μGLCfg ℒ μ₀)) * (∫ U, g U ∂(μGLCfg ℒ μ₀)) := by
  obtain ⟨g₀⟩ : Nonempty G := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ₀ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  let p : ℒ.Link → Prop := fun e => decide (e ∈ S) = true
  have hp_iff : ∀ e, p e ↔ e ∈ S := fun e => decide_eq_true_iff
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℒ.Link => G) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ℒ.Link => μ₀) p
  let f' : (Subtype p → G) → ℝ := fun u₁ => f (eqv.symm (u₁, fun _ => g₀))
  let g' : ({ e // ¬ p e } → G) → ℝ := fun u₂ => g (eqv.symm (fun _ => g₀, u₂))
  have hfEq : ∀ U : GLCfg ℒ G, f U = f' (eqv U).1 := fun U =>
    hfDep U _ fun e he => by simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd, (hp_iff e).mpr he]
  have hgEq : ∀ U : GLCfg ℒ G, g U = g' (eqv U).2 := fun U =>
    hgDep U _ fun e he => by simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd, mt (hp_iff e).mp he]
  have hf'Cont : Continuous f' := hfCont.comp (continuous_pi fun e => by
    change Continuous fun u₁ : Subtype p → G => if h : p e then u₁ ⟨e, h⟩ else g₀
    by_cases h : p e; (simpa [dif_pos h] using continuous_apply (⟨e, h⟩ : Subtype p)); simpa [dif_neg h] using continuous_const)
  have hg'Cont : Continuous g' := hgCont.comp (continuous_pi fun e => by
    change Continuous fun u₂ : { e // ¬ p e } → G => if h : p e then g₀ else u₂ ⟨e, h⟩
    by_cases h : p e; (simpa [dif_pos h] using continuous_const); simpa [dif_neg h] using continuous_apply (⟨e, h⟩ : { e // ¬ p e }))
  have hProd : ∫ U, f U * g U ∂(μGLCfg ℒ μ₀) =
      (∫ u₁, f' u₁ ∂(Measure.pi fun _ : Subtype p => μ₀)) * (∫ u₂, g' u₂ ∂(Measure.pi fun _ : { e // ¬ p e } => μ₀)) := by
    unfold μGLCfg; simp_rw [hfEq, hgEq]
    rw [hmp.integral_comp' (g := fun z => f' z.1 * g' z.2)]; exact MeasureTheory.integral_prod_mul f' g'
  have hF : ∫ U, f U ∂(μGLCfg ℒ μ₀) = ∫ u₁, f' u₁ ∂(Measure.pi fun _ : Subtype p => μ₀) := by
    unfold μGLCfg; simp_rw [hfEq]; rw [hmp.integral_comp' (g := fun z => f' z.1),
      integral_prod (fun z => f' z.1) ((hf'Cont.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp [integral_const, probReal_univ]
  have hG : ∫ U, g U ∂(μGLCfg ℒ μ₀) = ∫ u₂, g' u₂ ∂(Measure.pi fun _ : { e // ¬ p e } => μ₀) := by
    unfold μGLCfg; simp_rw [hgEq]; rw [hmp.integral_comp' (g := fun z => g' z.2),
      integral_prod (fun z => g' z.2) ((hg'Cont.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp [integral_const, probReal_univ]
  rw [hProd, hF, hG]

/-- Partition function `∫ ∏_p (1 + η p U) dμ`. -/
def glZ (η : ℒ.Plaq → GLCfg ℒ G → ℝ) : ℝ := ∫ U, glWeight ℒ η U ∂(μGLCfg ℒ μ₀)

/-- Normalized expectation `(∫ f U * glWeight ℒ η U) / glZ`. -/
def glExpect (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (f : GLCfg ℒ G → ℝ) : ℝ :=
  (∫ U, f U * glWeight ℒ η U ∂(μGLCfg ℒ μ₀)) / glZ ℒ μ₀ η

/-- Real polymer activity `∫ ∏_{p ∈ γ} η p U dμ`. -/
def glActivity (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (γ : Finset ℒ.Plaq) : ℝ :=
  ∫ U, (∏ p ∈ γ, η p U) ∂(μGLCfg ℒ μ₀)

/-- Complex polymer activity for `PolymerCluster.polymerZ`. -/
def glActivityC (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (γ : Finset ℒ.Plaq) : ℂ :=
  (glActivity ℒ μ₀ η γ : ℂ)

/-- Real boundary-cluster integral `∫ f(U) ∏_{q ∈ C} η q U dμ`. -/
def glClusterInt (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (f : GLCfg ℒ G → ℝ) (C : Finset ℒ.Plaq) : ℝ :=
  ∫ U, f U * (∏ q ∈ C, η q U) ∂(μGLCfg ℒ μ₀)

/-- Polymer deletion ratio `Z(Λ \ Forbidden(B, C)) / Z(Λ)`. -/
def glPolyRatio (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (B : Finset ℒ.Link) (C : Finset ℒ.Plaq) : ℂ :=
  polymerZ ℒ.incompat (glActivityC ℒ μ₀ η) (ℒ.polymers \ ℒ.forbiddenPolymers B C) /
    polymerZ ℒ.incompat (glActivityC ℒ μ₀ η) ℒ.polymers

/-- Explicit volume- and configuration-independent prefactor for boundary-condition difference bounds. -/
def bcDiffPrefactor (k : ℕ) : ℝ :=
  (4 + 48 * (k : ℝ)) * (2 : ℝ) ^ (24 * k) * Real.exp (4 * (k : ℝ))

lemma bcDiffPrefactor_nonneg (k : ℕ) : 0 ≤ bcDiffPrefactor k := by unfold bcDiffPrefactor; positivity

end Definitions

/-! ### 2. Polymer Representation, KP Decay & Boundary-Cluster Expansion -/

section ClusterEngine

variable (ℒ : PlaqLattice) {G : Type*} [TopologicalSpace G] [CompactSpace G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ₀ : Measure G) [IsProbabilityMeasure μ₀]

private lemma geom_sum_le' {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, u ^ k ≤ 1 / (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have hId : (1 - u) * ∑ k ∈ Finset.range M, u ^ k = 1 - u ^ M := by
    induction M with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀ h1u, mul_comm, hId]; linarith [pow_nonneg hu0 M]

private lemma sum_biUnion_le_nn {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hU := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ => hf a]

lemma glZ_pos (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (hCont : ∀ p, Continuous (η p))
    {ε : ℝ} (hε : ε < 1) (hBound : ∀ p U, |η p U| ≤ ε) : 0 < glZ ℒ μ₀ η := by
  have hLb : ∀ U : GLCfg ℒ G, (1 - ε) ^ Fintype.card ℒ.Plaq ≤ glWeight ℒ η U := fun U => by
    unfold glWeight; rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith) fun p _ => by have := (abs_le.mp (hBound p U)).1; linarith
  have hLe : (1 - ε) ^ Fintype.card ℒ.Plaq ≤ glZ ℒ μ₀ η := by
    rw [show (1 - ε) ^ Fintype.card ℒ.Plaq = ∫ _U : GLCfg ℒ G, (1 - ε) ^ Fintype.card ℒ.Plaq ∂(μGLCfg ℒ μ₀) by simp]
    exact integral_mono (integrable_const _) (integrable_of_continuous_glCfg ℒ μ₀ (continuous_glWeight ℒ η hCont)) hLb
  exact lt_of_lt_of_le (pow_pos (by linarith) _) hLe

lemma abs_glActivity_le (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (hCont : ∀ p, Continuous (η p))
    {ε : ℝ} (hBound : ∀ p U, |η p U| ≤ ε) (γ : Finset ℒ.Plaq) :
    |glActivity ℒ μ₀ η γ| ≤ ε ^ γ.card := by
  have hInt := integrable_of_continuous_glCfg ℒ μ₀ (continuous_finsetProd γ fun p _ => hCont p)
  calc |glActivity ℒ μ₀ η γ| = ‖∫ U, (∏ p ∈ γ, η p U) ∂(μGLCfg ℒ μ₀)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖∏ p ∈ γ, η p U‖ ∂(μGLCfg ℒ μ₀) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, ε ^ γ.card ∂(μGLCfg ℒ μ₀) := integral_mono hInt.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hBound p U
    _ = ε ^ γ.card := by simp

lemma abs_glClusterInt_le (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (hCont : ∀ p, Continuous (η p))
    {ε : ℝ} (hBound : ∀ p U, |η p U| ≤ ε) {f : GLCfg ℒ G → ℝ} (hfCont : Continuous f)
    (hf1 : ∀ U, |f U| ≤ 1) (C : Finset ℒ.Plaq) :
    |glClusterInt ℒ μ₀ η f C| ≤ ε ^ C.card := by
  have hInt := integrable_of_continuous_glCfg ℒ μ₀ (hfCont.mul (continuous_finsetProd C fun q _ => hCont q))
  calc |glClusterInt ℒ μ₀ η f C| = ‖∫ U, f U * (∏ q ∈ C, η q U) ∂(μGLCfg ℒ μ₀)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f U * (∏ q ∈ C, η q U)‖ ∂(μGLCfg ℒ μ₀) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, ε ^ C.card ∂(μGLCfg ℒ μ₀) := integral_mono hInt.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hf1 U)).trans ?_
        rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => hBound q U
    _ = ε ^ C.card := by simp

lemma integral_prod_gl_eq_prod_activity (η : ℒ.Plaq → GLCfg ℒ G → ℝ)
    (hCont : ∀ p, Continuous (η p)) (hDep : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η p U = η p V)
    {Γ : Finset (Finset ℒ.Plaq)} (hΓ : Γ ∈ ℒ.polymers.powerset.filter (IsCompatible ℒ.incompat)) :
    ∫ U, (∏ p ∈ Γ.biUnion id, η p U) ∂(μGLCfg ℒ μ₀) = ∏ γ ∈ Γ, glActivity ℒ μ₀ η γ := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp [glActivity]
  | @insert γ Γ hγΓ ih =>
    rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    have hΓ' : Γ ∈ ℒ.polymers.powerset.filter (IsCompatible ℒ.incompat) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun δ hδ => Finset.mem_powerset.mp hSub (Finset.mem_insert_of_mem hδ),
        fun δ₁ h₁ δ₂ h₂ hne => hComp δ₁ (Finset.mem_insert_of_mem h₁) δ₂ (Finset.mem_insert_of_mem h₂) hne⟩
    have hNoShare : ∀ p ∈ γ, ∀ q ∈ Γ.biUnion id, ¬ ℒ.sharesEdge p q := fun p hp q hq hSh => by
      rcases Finset.mem_biUnion.mp hq with ⟨δ, hδΓ, hqδ⟩
      exact hComp γ (Finset.mem_insert_self γ Γ) δ (Finset.mem_insert_of_mem hδΓ)
        (fun hEq => hγΓ (hEq ▸ hδΓ)) (Or.inr ⟨p, hp, q, hqδ, hSh⟩)
    have hDisjPlaq : Disjoint γ (Γ.biUnion id) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 => hNoShare p hp1 p hp2 (ℒ.sharesEdge_refl p)
    have hDisjEdge : Disjoint (ℒ.plaqSetEdges γ) (ℒ.plaqSetEdges (Γ.biUnion id)) :=
      Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
        exact hNoShare p hp q hq ⟨e, hep, heq⟩
    rw [Finset.biUnion_insert, id_eq, Finset.prod_insert hγΓ]
    simp_rw [Finset.prod_union hDisjPlaq]
    rw [integral_mul_of_disjoint_linkDeps_gl ℒ μ₀ (ℒ.plaqSetEdges γ)
      (continuous_finsetProd γ fun p _ => hCont p) (continuous_finsetProd (Γ.biUnion id) fun q _ => hCont q)
      (fun U V hUV => Finset.prod_congr rfl fun p hp => hDep p U V fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))
      (fun U V hUV => Finset.prod_congr rfl fun q hq => hDep q U V fun e he =>
        hUV e (Finset.disjoint_right.mp hDisjEdge (Finset.mem_biUnion.mpr ⟨q, hq, he⟩))), ih hΓ']; rfl

theorem glZ_eq_polymerZ (η : ℒ.Plaq → GLCfg ℒ G → ℝ)
    (hCont : ∀ p, Continuous (η p)) (hDep : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η p U = η p V) :
    (glZ ℒ μ₀ η : ℂ) = polymerZ ℒ.incompat (glActivityC ℒ μ₀ η) ℒ.polymers := by
  classical
  have hReal : glZ ℒ μ₀ η = ∑ Γ ∈ ℒ.polymers.powerset.filter (IsCompatible ℒ.incompat), ∏ γ ∈ Γ, glActivity ℒ μ₀ η γ := by
    unfold glZ; simp_rw [glWeight_eq_sum ℒ η]
    rw [MeasureTheory.integral_finsetSum _ fun S _ => integrable_of_continuous_glCfg ℒ μ₀ (continuous_finsetProd S fun p _ => hCont p)]
    refine Finset.sum_nbij' ℒ.components (fun Γ => Γ.biUnion id) (fun S _ => ℒ.components_mem_valid S)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) (fun S _ => ℒ.biUnion_components S)
      (fun Γ hΓ => ℒ.components_biUnion hΓ) fun S _ => by
        have hEq := integral_prod_gl_eq_prod_activity ℒ μ₀ η hCont hDep (ℒ.components_mem_valid S)
        rwa [ℒ.biUnion_components] at hEq
  rw [hReal, polymerZ, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun Γ _ => by rw [Complex.ofReal_prod]; rfl

theorem koteckyPreissDecayCond_gl (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (hCont : ∀ p, Continuous (η p))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hBound : ∀ p U, |η p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    KoteckyPreissDecayCond ℒ.incompat (glActivityC ℒ μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) ℒ.polymers := by
  classical
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * ε
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) hε0; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _), fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : ℒ.Plaq, ∑ γ' ∈ ℒ.polymers.filter (fun γ' => q₀ ∈ γ'),
      ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := ℒ.polymers.filter (fun γ' => q₀ ∈ γ'); set M := Fintype.card ℒ.Plaq
    have hSub : P₀ ⊆ (Finset.Icc 1 M).biUnion (fun m => frontierSets ℒ.neAdj {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases ℒ.mem_polymers_iff.mp hBox with ⟨hNe, hConn⟩
      refine Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩, ?_⟩
      unfold frontierSets; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, fun q hq => ⟨q₀, Finset.mem_singleton_self q₀, hq₀, ℒ.reachIn_neAdj_of_adjIn hq₀ (hConn q₀ hq₀ q hq)⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (fun m => frontierSets ℒ.neAdj {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => by
        simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.1.symm.trans h2.1)
    have hTerm : ∀ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierSets ℒ.neAdj {q₀} m,
        ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      calc ∑ γ' ∈ frontierSets ℒ.neAdj {q₀} m, ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ))
          ≤ ∑ _γ' ∈ frontierSets ℒ.neAdj {q₀} m, (ε * Real.exp 3) ^ m := Finset.sum_le_sum fun γ' hγ' => by
              have hCard : γ'.card = m := (Finset.mem_filter.mp hγ').2.1
              rw [← hCard, glActivityC, Complex.norm_real, Real.norm_eq_abs,
                mul_pow, ← Real.exp_nat_mul, show (γ'.card : ℝ) + 2 * (γ'.card : ℝ) = (γ'.card : ℝ) * 3 by ring]
              exact mul_le_mul_of_nonneg_right (abs_glActivity_le ℒ μ₀ η hCont hBound γ') (Real.exp_nonneg _)
        _ = ((frontierSets ℒ.neAdj {q₀} m).card : ℝ) * (ε * Real.exp 3) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * (ε * Real.exp 3) ^ m := mul_le_mul_of_nonneg_right (by
              have hc := ℒ.card_frontierSets_neAdj_le {q₀} m; simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc)
              (pow_nonneg (mul_nonneg hε0 (Real.exp_nonneg 3)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
      by_cases hM : 1 ≤ M
      · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_le' hu0 hu1 M) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc _ ≤ ∑ γ' ∈ (Finset.Icc 1 M).biUnion (fun m => frontierSets ℒ.neAdj {q₀} m),
              ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierSets ℒ.neAdj {q₀} m,
            ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) := Finset.sum_biUnion hDisjM
      _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * u ^ m := Finset.sum_le_sum hTerm
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
  have hSubNbhd : closedNbhd ℒ.incompat ℒ.polymers γ ⊆
      γ.biUnion fun p => (insert p (ℒ.neighbors p)).biUnion fun q₀ => ℒ.polymers.filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', ℒ.sharesEdge p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (ℒ.mem_polymers_iff.mp hγ).1; exact ⟨p, hp, p, hp, ℒ.sharesEdge_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p; (subst hEq; exact Finset.mem_insert_self _ _)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc _ ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (ℒ.neighbors p)).biUnion fun q₀ => ℒ.polymers.filter (fun γ' => q₀ ∈ γ')),
            ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (ℒ.neighbors p)).biUnion (fun q₀ => ℒ.polymers.filter (fun γ' => q₀ ∈ γ')),
          ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        sum_biUnion_le_nn fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (ℒ.neighbors p), ∑ γ' ∈ ℒ.polymers.filter (fun γ' => q₀ ∈ γ'),
          ‖glActivityC ℒ μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        Finset.sum_le_sum fun _ _ => sum_biUnion_le_nn fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc _ ≤ ∑ _q₀ ∈ insert p (ℒ.neighbors p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (ℒ.neighbors p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ℒ.card_neighbors_le_twenty p)))) (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure μ₀] in
lemma sum_forbidden_exp3_le_gl (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (B : Finset ℒ.Link) (C : Finset ℒ.Plaq)
    (hDecay : KoteckyPreissDecayCond ℒ.incompat (glActivityC ℒ μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) ℒ.polymers) :
    ∑ γ ∈ ℒ.forbiddenPolymers B C, ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (B.card : ℝ) + (C.card : ℝ) := by
  classical
  have hSingle : ∀ q : ℒ.Plaq, ∑ γ ∈ closedNbhd ℒ.incompat ℒ.polymers {q},
      ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun q => by
    have h := hDecay.2.2 {q} (ℒ.mem_polymers_iff.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
    simpa [show ∀ x : ℝ, x + 2 * x = 3 * x from fun _ => by ring] using h
  let touchE : ℒ.Link → Finset (Finset ℒ.Plaq) := fun e => ℒ.polymers.filter (fun γ => ∃ p ∈ γ, e ∈ ℒ.edges p)
  have hTouchE : ∀ e : ℒ.Link, ∑ γ ∈ touchE e, ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      have hSub : touchE e ⊆ closedNbhd ℒ.incompat ℒ.polymers {p₀} := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩
        exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : ℒ.forbiddenPolymers B C ⊆ B.biUnion touchE ∪ C.biUnion (fun q => closedNbhd ℒ.incompat ℒ.polymers {q}) := fun γ hγ => by
    rcases ℒ.mem_forbiddenPolymers_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, ℒ.sharesEdge_symm hSh⟩⟩⟩)
  have hnn : ∀ γ : Finset ℒ.Plaq, 0 ≤ ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) :=
    fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C.biUnion fun q => closedNbhd ℒ.incompat ℒ.polymers {q})
    (f := fun γ => ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)))
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C.biUnion (fun q => closedNbhd ℒ.incompat ℒ.polymers {q}),
      ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) := Finset.sum_nonneg fun γ _ => hnn γ
  have hB : ∑ γ ∈ B.biUnion touchE, ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (B.card : ℝ) :=
    (sum_biUnion_le_nn hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C.biUnion (fun q => closedNbhd ℒ.incompat ℒ.polymers {q}), ‖glActivityC ℒ μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (C.card : ℝ) :=
    (sum_biUnion_le_nn hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)

lemma sum_bdryClusters_exp3_le_gl (P : Finset ℒ.Plaq) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    ∑ C ∈ ℒ.bdryClusters (ℒ.plaqSetEdges P), ε ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤
      2 * (2 : ℝ) ^ (24 * P.card) := by
  classical
  set B := ℒ.plaqSetEdges P; set F := B.biUnion ℒ.incidentPlaqs; set M := Fintype.card ℒ.Plaq
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * ε; have hu0 : 0 ≤ u := mul_nonneg (by positivity) hε0
  have hSub : ℒ.bdryClusters B ⊆ (Finset.range (M + 1)).biUnion (fun m => frontierSets ℒ.neAdj F m) := fun C hC => by
    refine Finset.mem_biUnion.mpr ⟨C.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ C)), ?_⟩
    unfold frontierSets; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, rfl, fun q hq => ?_⟩
    rcases ℒ.mem_bdryClusters_iff.mp hC q hq with ⟨r, hrC, ⟨e, heB, her⟩, hrq⟩
    exact ⟨r, Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, her⟩⟩, hrC,
      ℒ.reachIn_neAdj_of_adjIn hrC hrq⟩
  have hDisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (fun m => frontierSets ℒ.neAdj F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.1.symm.trans h2.1)
  have hF : F.card ≤ 24 * P.card := by
    have h1 : F.card ≤ 6 * B.card := ℒ.card_biUnion_incidentPlaqs_le B
    have h2 : B.card ≤ 4 * P.card := ℒ.card_plaqSetEdges_le P
    omega
  calc _ ≤ ∑ C ∈ (Finset.range (M + 1)).biUnion (fun m => frontierSets ℒ.neAdj F m), ε ^ C.card * Real.exp (3 * (C.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (pow_nonneg hε0 _) (Real.exp_nonneg _)
    _ = ∑ m ∈ Finset.range (M + 1), ∑ C ∈ frontierSets ℒ.neAdj F m, ε ^ C.card * Real.exp (3 * (C.card : ℝ)) := Finset.sum_biUnion hDisj
    _ ≤ ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ F.card * u ^ m := Finset.sum_le_sum fun m _ => by
        calc ∑ C ∈ frontierSets ℒ.neAdj F m, ε ^ C.card * Real.exp (3 * (C.card : ℝ))
            = ((frontierSets ℒ.neAdj F m).card : ℝ) * (ε * Real.exp 3) ^ m := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C hC => ?_
              have hCard : C.card = m := (Finset.mem_filter.mp hC).2.1
              rw [hCard, mul_pow, ← Real.exp_nat_mul, mul_comm (m : ℝ) 3]
          _ ≤ ((2 : ℝ) ^ F.card * ((2 : ℝ) ^ 20) ^ m) * (ε * Real.exp 3) ^ m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast ℒ.card_frontierSets_neAdj_le F m)
                (pow_nonneg (mul_nonneg hε0 (Real.exp_nonneg 3)) m)
          _ = (2 : ℝ) ^ F.card * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    _ = (2 : ℝ) ^ F.card * ∑ m ∈ Finset.range (M + 1), u ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ F.card * 2 := mul_le_mul_of_nonneg_left
        ((geom_sum_le' hu0 (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)) (by positivity)
    _ ≤ 2 * (2 : ℝ) ^ (24 * P.card) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num)

theorem glExpect_eq_sum_bdryClusters (η : ℒ.Plaq → GLCfg ℒ G → ℝ)
    (hCont : ∀ p, Continuous (η p)) (hDep : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η p U = η p V)
    (B : Finset ℒ.Link) (f : GLCfg ℒ G → ℝ) (hfCont : Continuous f)
    (hfDep : ∀ U V, (∀ e ∈ B, U e = V e) → f U = f V) :
    (glExpect ℒ μ₀ η f : ℂ) =
      ∑ C₀ ∈ ℒ.bdryClusters B, (glClusterInt ℒ μ₀ η f C₀ : ℂ) * glPolyRatio ℒ μ₀ η B C₀ := by
  classical
  let validExt (C₀ : Finset ℒ.Plaq) := (ℒ.polymers \ ℒ.forbiddenPolymers B C₀).powerset.filter (IsCompatible ℒ.incompat)
  have hBdryMem : ∀ S : Finset ℒ.Plaq, ℒ.bdryComp B S ∈ ℒ.bdryClusters B := fun S =>
    ℒ.mem_bdryClusters_iff.mpr fun q hq => by
      rcases ℒ.mem_bdryComp_iff.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
      refine ⟨r, ℒ.mem_bdryComp_iff.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
      induction hrq with
      | refl => exact .refl
      | @tail a b hra hab ih =>
        exact ih.tail ⟨ℒ.mem_bdryComp_iff.mpr ⟨hab.1, r, hrS, hrB, hra⟩,
          ℒ.mem_bdryComp_iff.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩
  have hBdryDisj : ∀ {C₀ S' : Finset ℒ.Plaq}, C₀ ∈ ℒ.bdryClusters B →
      (∀ p ∈ S', ∀ e ∈ B, e ∉ ℒ.edges p) → (∀ p ∈ S', ∀ q ∈ C₀, ¬ ℒ.sharesEdge p q) →
      ℒ.bdryComp B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := fun {C₀ S'} hC₀ hNoB hNoC => by
    refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (ℒ.sharesEdge_refl p)⟩
    ext q; rw [ℒ.mem_bdryComp_iff]; constructor
    · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
      have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
      induction hrq with
      | refl => exact hrC
      | @tail a b _ hab ih =>
        exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (ℒ.sharesEdge_symm hab.2.2)
    · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
      rcases ℒ.mem_bdryClusters_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
      refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
      induction hrq with
      | refl => exact .refl
      | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩
  have hNumReal : (∫ U, f U * glWeight ℒ η U ∂(μGLCfg ℒ μ₀)) =
      ∑ C₀ ∈ ℒ.bdryClusters B, glClusterInt ℒ μ₀ η f C₀ * ∑ Γ ∈ validExt C₀, ∏ γ ∈ Γ, glActivity ℒ μ₀ η γ := by
    simp_rw [show ∀ U : GLCfg ℒ G, f U * glWeight ℒ η U = ∑ S ∈ (Finset.univ : Finset ℒ.Plaq).powerset, f U * ∏ p ∈ S, η p U from
      fun U => by rw [glWeight_eq_sum ℒ η, Finset.mul_sum]]
    rw [MeasureTheory.integral_finsetSum (f := fun S U => f U * ∏ p ∈ S, η p U) _ fun S _ =>
      integrable_of_continuous_glCfg ℒ μ₀ (hfCont.mul (continuous_finsetProd S fun p _ => hCont p))]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (s := ℒ.bdryClusters B) (t := validExt)
      (f := fun x => glClusterInt ℒ μ₀ η f x.1 * ∏ γ ∈ x.2, glActivity ℒ μ₀ η γ)]
    refine Finset.sum_nbij' (fun S => ⟨ℒ.bdryComp B S, ℒ.components (S \ ℒ.bdryComp B S)⟩)
      (fun x => x.1 ∪ x.2.biUnion id) ?_ (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
    · intro S _; rcases Finset.mem_filter.mp (ℒ.components_mem_valid (S \ ℒ.bdryComp B S)) with ⟨hSub, hComp⟩
      rw [Finset.mem_powerset] at hSub
      refine Finset.mem_sigma.mpr ⟨hBdryMem S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ =>
        Finset.mem_sdiff.mpr ⟨hSub hγ, fun hForb => ?_⟩, hComp⟩⟩
      rcases ℒ.mem_forbiddenPolymers_iff.mp hForb with ⟨_, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
      · have hpS' : p ∈ S \ ℒ.bdryComp B S := by rw [← ℒ.biUnion_components (S \ ℒ.bdryComp B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        exact (Finset.mem_sdiff.mp hpS').2 (ℒ.mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · have hpS' : p ∈ S \ ℒ.bdryComp B S := by rw [← ℒ.biUnion_components (S \ ℒ.bdryComp B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        rcases ℒ.mem_bdryComp_iff.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 (ℒ.mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB,
          hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ℒ.sharesEdge_symm hSh⟩⟩)
    · intro S _; rw [ℒ.biUnion_components]; exact Finset.union_sdiff_of_subset fun _ hx => (ℒ.mem_bdryComp_iff.mp hx).1
    · rintro ⟨C₀, Γ⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩
      rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩; rw [Finset.mem_powerset] at hSub
      have hΓValid : Γ ∈ ℒ.polymers.powerset.filter (IsCompatible ℒ.incompat) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => (Finset.mem_sdiff.mp (hSub hγ)).1, hComp⟩
      obtain ⟨hBC, hDisj⟩ := hBdryDisj (S' := Γ.biUnion id) hC₀
        (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (ℒ.mem_forbiddenPolymers_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
        (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (ℒ.mem_forbiddenPolymers_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
      refine Sigma.ext hBC (heq_of_eq ?_)
      change ℒ.components ((C₀ ∪ Γ.biUnion id) \ ℒ.bdryComp B (C₀ ∪ Γ.biUnion id)) = Γ
      rw [hBC, Finset.union_sdiff_cancel_left hDisj, ℒ.components_biUnion hΓValid]
    · intro S _; set C₀ := ℒ.bdryComp B S; set S' := S \ C₀; have hCsub : C₀ ⊆ S := fun _ hx => (ℒ.mem_bdryComp_iff.mp hx).1
      have hEdgeDisj : Disjoint (B ∪ ℒ.plaqSetEdges C₀) (ℒ.plaqSetEdges S') := Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
        · exact (Finset.mem_sdiff.mp hpS').2 (ℒ.mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
        · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases ℒ.mem_bdryComp_iff.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
          exact (Finset.mem_sdiff.mp hpS').2 (ℒ.mem_bdryComp_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
      simp_rw [show ∀ U : GLCfg ℒ G, f U * (∏ p ∈ S, η p U) = (f U * ∏ p ∈ C₀, η p U) * ∏ p ∈ S', η p U from fun U => by
        rw [← Finset.union_sdiff_of_subset hCsub, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
      rw [integral_mul_of_disjoint_linkDeps_gl ℒ μ₀ (B ∪ ℒ.plaqSetEdges C₀)
        (f := fun U => f U * ∏ p ∈ C₀, η p U) (g := fun U => ∏ p ∈ S', η p U)
        (Continuous.mul hfCont (continuous_finsetProd C₀ fun p _ => hCont p)) (continuous_finsetProd S' fun p _ => hCont p)
        (fun U V hUV => by
          rw [hfDep U V fun e he => hUV e (Finset.mem_union_left _ he)]
          exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => hDep p U V fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))
        (fun U V hUV => Finset.prod_congr rfl fun p hp => hDep p U V fun e he => hUV e (Finset.disjoint_right.mp hEdgeDisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))]
      have hAct := integral_prod_gl_eq_prod_activity ℒ μ₀ η hCont hDep (ℒ.components_mem_valid S')
      rw [ℒ.biUnion_components] at hAct; exact congrArg (_ * ·) hAct
  have hNumC : ((∫ U, f U * glWeight ℒ η U ∂(μGLCfg ℒ μ₀) : ℝ) : ℂ) =
      ∑ C₀ ∈ ℒ.bdryClusters B, (glClusterInt ℒ μ₀ η f C₀ : ℂ) *
        polymerZ ℒ.incompat (glActivityC ℒ μ₀ η) (ℒ.polymers \ ℒ.forbiddenPolymers B C₀) := by
    rw [hNumReal, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun C₀ _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_sum, polymerZ]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun Γ _ => by rw [Complex.ofReal_prod]; rfl)
  rw [glExpect, Complex.ofReal_div, hNumC, glZ_eq_polymerZ ℒ μ₀ η hCont hDep, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

end ClusterEngine

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
