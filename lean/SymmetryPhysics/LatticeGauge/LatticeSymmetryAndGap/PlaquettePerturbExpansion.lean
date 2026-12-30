/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.SUN.D4MultiPlaqExpansion

/-!
# General Plaquette-Perturbation Polymer Expansion & 3-Term Connected Factorization on `Λ_L`

Provides a unified finite-box polymer cluster expansion for ANY compact second-countable Borel
link-variable space `(G, μ₀)` (`IsProbabilityMeasure μ₀`, e.g. `ZMod 2` with uniform measure for
4D pure `ℤ₂` Wilson LGT or `AddCircle (2π)` with Haar measure for 4D compact `U(1)` Villain LGT)
and ANY continuous local plaquette perturbation `η : Plaq4D' L → (Link4D L → G) → ℝ` with uniform
bound `|η p U| ≤ ε` satisfying `84 · 2²⁰ · e³ · ε ≤ 1`:

1. **Product-Measure Factorization (`integral_mul_of_disjoint_linkDeps_gen`):** Exact factorization
   of expectations for continuous observables supported on disjoint link sets.
2. **Exact Polymer Partition Function & Two-Weight Kotecký–Preiss Decay (`ppZ_eq_polymerZ`,
   `koteckyPreissDecayCond_pp`, `sum_forbidden_exp3_le_pp`, `forbidden_ratio_le_exp_pp`):**
   Identifies `ppZ μ₀ η` with `PolymerCluster.polymerZ` on `PolymerBox4D L` and proves
   volume-uniform Kotecký–Preiss decay with `a γ = |γ|`, `b γ = 2 |γ|`, `δ = 1`.
3. **Boundary-Cluster Expansion & Exact 3-Term Connected-Correlation Factorization
   (`ppExpect_eq_sum_bdryClusters`, `ppConnCorr_three_term_decomp`):** Decomposes `ppConnCorr`
   for any two continuous local observables supported on `B₁, B₂ ⊆ Link4D L`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm bdryClusters4D
  forbiddenPolymers4D validExt4D frontierClusters4D plaqSetEdges plaqSharesEdge4D_refl
  plaqSharesEdge4D_symm components4D components4D_mem_valid biUnion_components4D
  components4D_biUnion mem_PolymerBox4D mem_bdryClusters4D_iff mem_forbiddenPolymers4D_iff
  mem_frontierClusters4D_iff card_frontierClusters4D_le geom_sum_range_le'
  sum_biUnion_le_of_nonneg)

noncomputable section

/-- Link configuration space `Link4D L → G` on a finite 4D box `L`. -/
abbrev LinkCfg (G : Type*) (L : Fin 4 → ℕ) := Link4D L → G

/-- Normalized Boltzmann weight `∏_p (1 + η p U)` on `LinkCfg G L`. -/
def ppWeight {G : Type*} {L : Fin 4 → ℕ} (η : Plaq4D' L → LinkCfg G L → ℝ) (U : LinkCfg G L) : ℝ :=
  ∏ p : Plaq4D' L, (1 + η p U)

lemma continuous_ppWeight {G : Type*} [TopologicalSpace G] {L : Fin 4 → ℕ}
    (η : Plaq4D' L → LinkCfg G L → ℝ) (hCont : ∀ p, Continuous (η p)) : Continuous (ppWeight η) :=
  continuous_finsetProd _ fun p _ => continuous_const.add (hCont p)

lemma ppWeight_eq_sum {G : Type*} {L : Fin 4 → ℕ} (η : Plaq4D' L → LinkCfg G L → ℝ) (U : LinkCfg G L) :
    ppWeight η U = ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset, ∏ p ∈ S, η p U := by
  unfold ppWeight
  simp_rw [show ∀ p : Plaq4D' L, 1 + η p U = η p U + 1 from fun _ => add_comm _ _]
  rw [Finset.prod_add]; exact Finset.sum_congr rfl fun S _ => by simp

section LinkProductMeasure

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
variable (μ₀ : Measure G) [IsProbabilityMeasure μ₀]

/-- Product probability measure on `LinkCfg G L`. -/
def μLinkCfg (L : Fin 4 → ℕ) : Measure (LinkCfg G L) :=
  Measure.pi fun _ : Link4D L => μ₀

instance instIsProbabilityμLinkCfg (L : Fin 4 → ℕ) : IsProbabilityMeasure (μLinkCfg μ₀ L) := by
  unfold μLinkCfg; infer_instance

lemma integrable_of_continuous_linkCfg {L : Fin 4 → ℕ} {f : LinkCfg G L → ℝ} (hf : Continuous f) :
    Integrable f (μLinkCfg μ₀ L) :=
  hf.integrable_of_hasCompactSupport (μ := μLinkCfg μ₀ L) (HasCompactSupport.of_compactSpace _)

/-- Exact factorization of product-measure integrals for continuous observables depending on
complementary link subsets `S` and `Sᶜ`. -/
theorem integral_mul_of_disjoint_linkDeps_gen {L : Fin 4 → ℕ} (S : Finset (Link4D L))
    {f g : LinkCfg G L → ℝ} (hfCont : Continuous f) (hgCont : Continuous g)
    (hfDep : ∀ U V : LinkCfg G L, (∀ e ∈ S, U e = V e) → f U = f V)
    (hgDep : ∀ U V : LinkCfg G L, (∀ e, e ∉ S → U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μLinkCfg μ₀ L) =
      (∫ U, f U ∂(μLinkCfg μ₀ L)) * (∫ U, g U ∂(μLinkCfg μ₀ L)) := by
  obtain ⟨g₀⟩ : Nonempty G := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ₀ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  let p : Link4D L → Prop := fun e => decide (e ∈ S) = true
  have hp_iff : ∀ e, p e ↔ e ∈ S := fun e => decide_eq_true_iff
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => G) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => μ₀) p
  let f' : (Subtype p → G) → ℝ := fun u₁ => f (eqv.symm (u₁, fun _ => g₀))
  let g' : ({ e // ¬ p e } → G) → ℝ := fun u₂ => g (eqv.symm (fun _ => g₀, u₂))
  have hfEq : ∀ U : LinkCfg G L, f U = f' (eqv U).1 := fun U =>
    hfDep U _ fun e he => by
      have hp : p e := (hp_iff e).mpr he
      change U e = eqv.symm (eqv U |>.1, fun _ => g₀) e
      simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd, hp]
  have hgEq : ∀ U : LinkCfg G L, g U = g' (eqv U).2 := fun U =>
    hgDep U _ fun e he => by
      have hnp : ¬ p e := mt (hp_iff e).mp he
      change U e = eqv.symm (fun _ => g₀, eqv U |>.2) e
      simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd, hnp]
  have hf'Cont : Continuous f' := hfCont.comp (continuous_pi fun e => by
    change Continuous fun u₁ : Subtype p → G => if h : p e then u₁ ⟨e, h⟩ else g₀
    by_cases h : p e
    · simpa [dif_pos h] using continuous_apply (⟨e, h⟩ : Subtype p)
    · simpa [dif_neg h] using continuous_const)
  have hg'Cont : Continuous g' := hgCont.comp (continuous_pi fun e => by
    change Continuous fun u₂ : { e // ¬ p e } → G => if h : p e then g₀ else u₂ ⟨e, h⟩
    by_cases h : p e
    · simpa [dif_pos h] using continuous_const
    · simpa [dif_neg h] using continuous_apply (⟨e, h⟩ : { e // ¬ p e }))
  have hProd : ∫ U, f U * g U ∂(μLinkCfg μ₀ L) =
      (∫ u₁, f' u₁ ∂(Measure.pi fun _ : Subtype p => μ₀)) *
      (∫ u₂, g' u₂ ∂(Measure.pi fun _ : { e // ¬ p e } => μ₀)) := by
    unfold μLinkCfg; simp_rw [hfEq, hgEq]
    rw [hmp.integral_comp' (g := fun z => f' z.1 * g' z.2)]
    exact MeasureTheory.integral_prod_mul f' g'
  have hF : ∫ U, f U ∂(μLinkCfg μ₀ L) = ∫ u₁, f' u₁ ∂(Measure.pi fun _ : Subtype p => μ₀) := by
    unfold μLinkCfg; simp_rw [hfEq]; rw [hmp.integral_comp' (g := fun z => f' z.1),
      integral_prod (fun z => f' z.1)
        ((hf'Cont.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp [integral_const, probReal_univ]
  have hG : ∫ U, g U ∂(μLinkCfg μ₀ L) = ∫ u₂, g' u₂ ∂(Measure.pi fun _ : { e // ¬ p e } => μ₀) := by
    unfold μLinkCfg; simp_rw [hgEq]; rw [hmp.integral_comp' (g := fun z => g' z.2),
      integral_prod (fun z => g' z.2)
        ((hg'Cont.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp [integral_const, probReal_univ]
  rw [hProd, hF, hG]

end LinkProductMeasure

section PerturbationExpansion

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
variable (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : Fin 4 → ℕ}
variable (η : Plaq4D' L → LinkCfg G L → ℝ)

/-- Partition function `∫ ∏_p (1 + η p U) dμ`. -/
def ppZ : ℝ := ∫ U, ppWeight η U ∂(μLinkCfg μ₀ L)

/-- Normalized expectation of `f` under `ppWeight η`. -/
def ppExpect (f : LinkCfg G L → ℝ) : ℝ := (∫ U, f U * ppWeight η U ∂(μLinkCfg μ₀ L)) / ppZ μ₀ η

/-- Connected two-point correlation under `ppWeight η`. -/
def ppConnCorr (f₁ f₂ : LinkCfg G L → ℝ) : ℝ :=
  ppExpect μ₀ η (fun U => f₁ U * f₂ U) - ppExpect μ₀ η f₁ * ppExpect μ₀ η f₂

/-- Real polymer activity `∫ ∏_{p ∈ γ} η p U dμ`. -/
def ppActivity (γ : Finset (Plaq4D' L)) : ℝ := ∫ U, (∏ p ∈ γ, η p U) ∂(μLinkCfg μ₀ L)

/-- Complex polymer activity for `PolymerCluster.polymerZ`. -/
def ppActivityC (γ : Finset (Plaq4D' L)) : ℂ := (ppActivity μ₀ η γ : ℂ)

/-- Real boundary-cluster integral `∫ f(U) ∏_{q ∈ C} η q U dμ`. -/
def ppClusterInt (f : LinkCfg G L → ℝ) (C : Finset (Plaq4D' L)) : ℝ :=
  ∫ U, f U * (∏ q ∈ C, η q U) ∂(μLinkCfg μ₀ L)

/-- Polymer deletion ratio `Z(Λ \ Forbidden(B, C)) / Z(Λ)`. -/
def ppPolyRatio (B : Finset (Link4D L)) (C : Finset (Plaq4D' L)) : ℂ :=
  polymerZ (@incompat4D L) (ppActivityC μ₀ η) (PolymerBox4D L \ forbiddenPolymers4D B C) /
    polymerZ (@incompat4D L) (ppActivityC μ₀ η) (PolymerBox4D L)

lemma ppZ_pos (hCont : ∀ p, Continuous (η p)) {ε : ℝ} (hε : ε < 1)
    (hBound : ∀ p U, |η p U| ≤ ε) : 0 < ppZ μ₀ η := by
  have hLb : ∀ U : LinkCfg G L, (1 - ε) ^ Fintype.card (Plaq4D' L) ≤ ppWeight η U := fun U => by
    unfold ppWeight; rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith) fun p _ => by
      have := (abs_le.mp (hBound p U)).1; linarith
  have hLe : (1 - ε) ^ Fintype.card (Plaq4D' L) ≤ ppZ μ₀ η := by
    rw [show (1 - ε) ^ Fintype.card (Plaq4D' L) =
        ∫ _U : LinkCfg G L, (1 - ε) ^ Fintype.card (Plaq4D' L) ∂(μLinkCfg μ₀ L) by simp]
    exact integral_mono (integrable_const _) (integrable_of_continuous_linkCfg μ₀ (continuous_ppWeight η hCont)) hLb
  exact lt_of_lt_of_le (pow_pos (by linarith) _) hLe

lemma abs_ppActivity_le (hCont : ∀ p, Continuous (η p)) {ε : ℝ}
    (hBound : ∀ p U, |η p U| ≤ ε) (γ : Finset (Plaq4D' L)) :
    |ppActivity μ₀ η γ| ≤ ε ^ γ.card := by
  have hInt := integrable_of_continuous_linkCfg μ₀ (continuous_finsetProd γ fun p _ => hCont p)
  calc |ppActivity μ₀ η γ|
      = ‖∫ U, (∏ p ∈ γ, η p U) ∂(μLinkCfg μ₀ L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖∏ p ∈ γ, η p U‖ ∂(μLinkCfg μ₀ L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, ε ^ γ.card ∂(μLinkCfg μ₀ L) := integral_mono hInt.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hBound p U
    _ = ε ^ γ.card := by simp

lemma abs_ppClusterInt_le (hCont : ∀ p, Continuous (η p)) {ε : ℝ}
    (hBound : ∀ p U, |η p U| ≤ ε) {f : LinkCfg G L → ℝ} (hfCont : Continuous f)
    (hf1 : ∀ U, |f U| ≤ 1) (C : Finset (Plaq4D' L)) :
    |ppClusterInt μ₀ η f C| ≤ ε ^ C.card := by
  have hInt := integrable_of_continuous_linkCfg μ₀ (hfCont.mul (continuous_finsetProd C fun q _ => hCont q))
  calc |ppClusterInt μ₀ η f C|
      = ‖∫ U, f U * (∏ q ∈ C, η q U) ∂(μLinkCfg μ₀ L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f U * (∏ q ∈ C, η q U)‖ ∂(μLinkCfg μ₀ L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, ε ^ C.card ∂(μLinkCfg μ₀ L) := integral_mono hInt.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hf1 U)).trans ?_
        rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => hBound q U
    _ = ε ^ C.card := by simp

lemma integral_prod_pp_eq_prod_activity (hCont : ∀ p, Continuous (η p))
    (hDep : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η p U = η p V)
    {Γ : Finset (Finset (Plaq4D' L))}
    (hΓ : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L))) :
    ∫ U, (∏ p ∈ Γ.biUnion id, η p U) ∂(μLinkCfg μ₀ L) = ∏ γ ∈ Γ, ppActivity μ₀ η γ := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp [ppActivity]
  | @insert γ Γ hγΓ ih =>
    rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    have hΓ' : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun δ hδ =>
        Finset.mem_powerset.mp hSub (Finset.mem_insert_of_mem hδ),
        fun δ₁ h₁ δ₂ h₂ hne => hComp δ₁ (Finset.mem_insert_of_mem h₁) δ₂ (Finset.mem_insert_of_mem h₂) hne⟩
    have hNoShare : ∀ p ∈ γ, ∀ q ∈ Γ.biUnion id, ¬ plaqSharesEdge4D p q := fun p hp q hq hSh => by
      rcases Finset.mem_biUnion.mp hq with ⟨δ, hδΓ, hqδ⟩
      exact hComp γ (Finset.mem_insert_self γ Γ) δ (Finset.mem_insert_of_mem hδΓ)
        (fun hEq => hγΓ (hEq ▸ hδΓ)) (Or.inr ⟨p, hp, q, hqδ, hSh⟩)
    have hDisjPlaq : Disjoint γ (Γ.biUnion id) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 => hNoShare p hp1 p hp2 (plaqSharesEdge4D_refl p)
    have hDisjEdge : Disjoint (plaqSetEdges γ) (plaqSetEdges (Γ.biUnion id)) :=
      Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
        exact hNoShare p hp q hq ⟨e, hep, heq⟩
    rw [Finset.biUnion_insert, id_eq, Finset.prod_insert hγΓ]
    simp_rw [Finset.prod_union hDisjPlaq]
    rw [integral_mul_of_disjoint_linkDeps_gen μ₀ (plaqSetEdges γ)
      (continuous_finsetProd γ fun p _ => hCont p) (continuous_finsetProd (Γ.biUnion id) fun q _ => hCont q)
      (fun U V hUV => Finset.prod_congr rfl fun p hp =>
        hDep p U V fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))
      (fun U V hUV => Finset.prod_congr rfl fun q hq =>
        hDep q U V fun e he => hUV e (Finset.disjoint_right.mp hDisjEdge (Finset.mem_biUnion.mpr ⟨q, hq, he⟩))),
      ih hΓ']; rfl

/-- Exact polymer partition function identity `ppZ μ₀ η = polymerZ incompat4D (ppActivityC μ₀ η) (PolymerBox4D L)`. -/
theorem ppZ_eq_polymerZ (hCont : ∀ p, Continuous (η p))
    (hDep : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η p U = η p V) :
    (ppZ μ₀ η : ℂ) = polymerZ (@incompat4D L) (ppActivityC μ₀ η) (PolymerBox4D L) := by
  classical
  have hReal : ppZ μ₀ η =
      ∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)),
        ∏ γ ∈ Γ, ppActivity μ₀ η γ := by
    unfold ppZ; simp_rw [ppWeight_eq_sum η]
    rw [MeasureTheory.integral_finsetSum _ (fun S _ =>
      integrable_of_continuous_linkCfg μ₀ (continuous_finsetProd S fun p _ => hCont p))]
    refine Finset.sum_nbij' components4D (fun Γ => Γ.biUnion id) (fun S _ => components4D_mem_valid S)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) (fun S _ => biUnion_components4D S)
      (fun Γ hΓ => components4D_biUnion hΓ) (fun S _ => by
        have hEq := integral_prod_pp_eq_prod_activity μ₀ η hCont hDep (components4D_mem_valid S)
        rwa [biUnion_components4D] at hEq)
  rw [hReal, polymerZ, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun Γ _ => by rw [Complex.ofReal_prod]; rfl

/-- **Two-Weight Volume-Uniform Kotecký–Preiss Decay Condition** for any bounded plaquette
perturbation `|η p U| ≤ ε` with `84 · 2²⁰ · e³ · ε ≤ 1`. -/
theorem koteckyPreissDecayCond_pp (hCont : ∀ p, Continuous (η p)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hBound : ∀ p U, |η p U| ≤ ε) (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    KoteckyPreissDecayCond (@incompat4D L) (ppActivityC μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L) := by
  classical
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * ε
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) hε0; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _), fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : Plaq4D' L, ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
      ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set M := Fintype.card (Plaq4D' L)
    have hSub : P₀ ⊆ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
        mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (fun m => frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m,
        ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      calc ∑ γ' ∈ frontierClusters4D {q₀} m, ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ))
          ≤ ∑ _γ' ∈ frontierClusters4D {q₀} m, (ε * Real.exp 3) ^ m := Finset.sum_le_sum fun γ' hγ' => by
              rw [← (mem_frontierClusters4D_iff.mp hγ').1, ppActivityC, Complex.norm_real, Real.norm_eq_abs,
                mul_pow, ← Real.exp_nat_mul, show (γ'.card : ℝ) + 2 * (γ'.card : ℝ) = (γ'.card : ℝ) * 3 by ring]
              exact mul_le_mul_of_nonneg_right (abs_ppActivity_le μ₀ η hCont hBound γ') (Real.exp_nonneg _)
        _ = ((frontierClusters4D {q₀} m).card : ℝ) * (ε * Real.exp 3) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * (ε * Real.exp 3) ^ m := mul_le_mul_of_nonneg_right (by
              have hc := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D' L))
              simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc) (pow_nonneg (mul_nonneg hε0 (Real.exp_nonneg 3)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
      by_cases hM : 1 ≤ M
      · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le' hu0 hu1 M) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc _ ≤ ∑ γ' ∈ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m),
              ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m,
            ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) := Finset.sum_biUnion hDisjM
      _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * u ^ m := Finset.sum_le_sum hTerm
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
  have hSubNbhd : closedNbhd (@incompat4D L) (PolymerBox4D L) γ ⊆
      γ.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ =>
        (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', plaqSharesEdge4D p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp hγ).1; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p; (subst hEq; exact Finset.mem_insert_self _ _)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc _ ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
            ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
          ‖ppActivityC μ₀ η γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc _ ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p)))) (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ₀] in
lemma sum_forbidden_exp3_le_pp (B : Finset (Link4D L)) (C : Finset (Plaq4D' L))
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (ppActivityC μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    ∑ γ ∈ forbiddenPolymers4D B C, ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤
      (B.card : ℝ) + (C.card : ℝ) := by
  classical
  have hSingle : ∀ q : Plaq4D' L, ∑ γ ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) {q},
      ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun q => by
    have h := hDecay.2.2 {q} (mem_PolymerBox4D.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
    simpa [show ∀ x : ℝ, x + 2 * x = 3 * x from fun _ => by ring] using h
  let touchE : Link4D L → Finset (Finset (Plaq4D' L)) := fun e => (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, e ∈ plaq4DEdges p)
  have hTouchE : ∀ e : Link4D L, ∑ γ ∈ touchE e, ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      have hSub : touchE e ⊆ closedNbhd (@incompat4D L) (PolymerBox4D L) {p₀} := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩
        exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymers4D B C ⊆
      B.biUnion touchE ∪ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) := fun γ hγ => by
    rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, plaqSharesEdge4D_symm hSh⟩⟩⟩)
  have hnn : ∀ γ : Finset (Plaq4D' L), 0 ≤ ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) :=
    fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE)
    (s₂ := C.biUnion fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q})
    (f := fun γ => ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)))
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}),
      ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) := Finset.sum_nonneg fun γ _ => hnn γ
  have hB : ∑ γ ∈ B.biUnion touchE, ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (B.card : ℝ) :=
    (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}),
      ‖ppActivityC μ₀ η γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (C.card : ℝ) :=
    (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ₀] in
lemma forbidden_ratio_le_exp_pp (B : Finset (Link4D L)) (C : Finset (Plaq4D' L))
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (ppActivityC μ₀ η)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    ‖ppPolyRatio μ₀ η B C‖ ≤ Real.exp ((B.card : ℝ) + (C.card : ℝ)) := by
  have hSub : forbiddenPolymers4D B C ⊆ PolymerBox4D L := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  exact (polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hDecay.toKoteckyPreissCond hSub).trans
    (Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans
      (sum_forbidden_exp3_le_pp μ₀ η B C hDecay)))

private lemma mem_valExt_pp {B : Finset (Link4D L)} {C₀ : Finset (Plaq4D' L)} {Γ : Finset (Finset (Plaq4D' L))} :
    Γ ∈ validExt4D B C₀ ↔ (∀ γ ∈ Γ, γ ∈ PolymerBox4D L ∧ γ ∉ forbiddenPolymers4D B C₀) ∧ IsCompatible (@incompat4D L) Γ := by
  classical simp [validExt4D, Finset.subset_iff]

private lemma bdryComp_mem_bClust_pp (B : Finset (Link4D L)) (S : Finset (Plaq4D' L)) :
    bdryComponent4D B S ∈ bdryClusters4D B :=
  mem_bdryClusters4D_iff.mpr fun q hq => by
    rcases mem_bdryComp'.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
    refine ⟨r, mem_bdryComp'.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      exact ih.tail ⟨mem_bdryComp'.mpr ⟨hab.1, r, hrS, hrB, hra⟩,
        mem_bdryComp'.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩

private lemma bdryComp_eq_disj_pp {B : Finset (Link4D L)} {C₀ S' : Finset (Plaq4D' L)}
    (hC₀ : C₀ ∈ bdryClusters4D B) (hNoB : ∀ p ∈ S', ∀ e ∈ B, e ∉ plaq4DEdges p)
    (hNoC : ∀ p ∈ S', ∀ q ∈ C₀, ¬ plaqSharesEdge4D p q) :
    bdryComponent4D B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := by
  refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (plaqSharesEdge4D_refl p)⟩
  ext q; rw [mem_bdryComp']; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with
    | refl => exact hrC
    | @tail a b _ hab ih =>
      exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (plaqSharesEdge4D_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

/-- Exact boundary-cluster / polymer-ratio decomposition of `ppExpect`. -/
theorem ppExpect_eq_sum_bdryClusters (hCont : ∀ p, Continuous (η p))
    (hDep : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η p U = η p V)
    (B : Finset (Link4D L)) (f : LinkCfg G L → ℝ) (hfCont : Continuous f)
    (hfDep : ∀ U V, (∀ e ∈ B, U e = V e) → f U = f V) :
    (ppExpect μ₀ η f : ℂ) =
      ∑ C₀ ∈ bdryClusters4D B, (ppClusterInt μ₀ η f C₀ : ℂ) * ppPolyRatio μ₀ η B C₀ := by
  classical
  have hNumReal : (∫ U, f U * ppWeight η U ∂(μLinkCfg μ₀ L)) =
      ∑ C₀ ∈ bdryClusters4D B, ppClusterInt μ₀ η f C₀ *
        ∑ Γ ∈ validExt4D B C₀, ∏ γ ∈ Γ, ppActivity μ₀ η γ := by
    simp_rw [show ∀ U : LinkCfg G L, f U * ppWeight η U =
      ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset, f U * ∏ p ∈ S, η p U from
      fun U => by rw [ppWeight_eq_sum η, Finset.mul_sum]]
    rw [MeasureTheory.integral_finsetSum (f := fun S U => f U * ∏ p ∈ S, η p U) _ fun S _ =>
      integrable_of_continuous_linkCfg μ₀ (hfCont.mul (continuous_finsetProd S fun p _ => hCont p))]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (s := bdryClusters4D B) (t := validExt4D B)
      (f := fun x => ppClusterInt μ₀ η f x.1 * ∏ γ ∈ x.2, ppActivity μ₀ η γ)]
    refine Finset.sum_nbij' (fun S => ⟨bdryComponent4D B S, components4D (S \ bdryComponent4D B S)⟩)
      (fun x => x.1 ∪ x.2.biUnion id) ?_ (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
    · intro S _; rcases Finset.mem_filter.mp (components4D_mem_valid (S \ bdryComponent4D B S)) with ⟨hSub, hComp⟩
      rw [Finset.mem_powerset] at hSub
      refine Finset.mem_sigma.mpr ⟨bdryComp_mem_bClust_pp B S, mem_valExt_pp.mpr ⟨fun γ hγ => ⟨hSub hγ, fun hForb => ?_⟩, hComp⟩⟩
      rcases mem_forbiddenPolymers4D_iff.mp hForb with ⟨_, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        rcases mem_bdryComp'.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB,
          hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, plaqSharesEdge4D_symm hSh⟩⟩)
    · intro S _; rw [biUnion_components4D]; exact Finset.union_sdiff_of_subset fun _ hx => (mem_bdryComp'.mp hx).1
    · rintro ⟨C₀, Γ⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩; rcases mem_valExt_pp.mp hΓ with ⟨hSub, hComp⟩
      have hΓValid : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => (hSub γ hγ).1, hComp⟩
      obtain ⟨hBC, hDisj⟩ := bdryComp_eq_disj_pp (S' := Γ.biUnion id) hC₀
        (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
        (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
      refine Sigma.ext hBC (heq_of_eq ?_)
      change components4D ((C₀ ∪ Γ.biUnion id) \ bdryComponent4D B (C₀ ∪ Γ.biUnion id)) = Γ
      rw [hBC, Finset.union_sdiff_cancel_left hDisj, components4D_biUnion hΓValid]
    · intro S _; set C₀ := bdryComponent4D B S; set S' := S \ C₀; have hCsub : C₀ ⊆ S := fun _ hx => (mem_bdryComp'.mp hx).1
      have hEdgeDisj : Disjoint (B ∪ plaqSetEdges C₀) (plaqSetEdges S') := Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
        · exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
        · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases mem_bdryComp'.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
          exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
      simp_rw [show ∀ U : LinkCfg G L, f U * (∏ p ∈ S, η p U) = (f U * ∏ p ∈ C₀, η p U) * ∏ p ∈ S', η p U from fun U => by
        rw [← Finset.union_sdiff_of_subset hCsub, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
      rw [integral_mul_of_disjoint_linkDeps_gen μ₀ (B ∪ plaqSetEdges C₀)
        (f := fun U => f U * ∏ p ∈ C₀, η p U) (g := fun U => ∏ p ∈ S', η p U)
        (Continuous.mul hfCont (continuous_finsetProd C₀ fun p _ => hCont p)) (continuous_finsetProd S' fun p _ => hCont p)
        (fun U V hUV => by
          rw [hfDep U V fun e he => hUV e (Finset.mem_union_left _ he)]
          exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp =>
            hDep p U V fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))
        (fun U V hUV => Finset.prod_congr rfl fun p hp =>
          hDep p U V fun e he => hUV e (Finset.disjoint_right.mp hEdgeDisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))]
      have hAct := integral_prod_pp_eq_prod_activity μ₀ η hCont hDep (components4D_mem_valid S')
      rw [biUnion_components4D] at hAct; exact congrArg (_ * ·) hAct
  have hNumC : ((∫ U, f U * ppWeight η U ∂(μLinkCfg μ₀ L) : ℝ) : ℂ) =
      ∑ C₀ ∈ bdryClusters4D B, (ppClusterInt μ₀ η f C₀ : ℂ) *
        polymerZ (@incompat4D L) (ppActivityC μ₀ η) (PolymerBox4D L \ forbiddenPolymers4D B C₀) := by
    rw [hNumReal, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun C₀ _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_sum, polymerZ]
    refine congrArg (_ * ·) (Finset.sum_congr (by ext Γ; simp [validExt4D]) fun Γ _ => by rw [Complex.ofReal_prod]; rfl)
  rw [ppExpect, Complex.ofReal_div, hNumC, ppZ_eq_polymerZ μ₀ η hCont hDep, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-- **Exact 3-Term Connected-Correlation Factorization** for arbitrary continuous local observables. -/
theorem ppConnCorr_three_term_decomp (hCont : ∀ p, Continuous (η p))
    (hDep : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η p U = η p V)
    (B₁ B₂ : Finset (Link4D L)) (f₁ f₂ : LinkCfg G L → ℝ)
    (hf₁Cont : Continuous f₁) (hf₂Cont : Continuous f₂)
    (hf₁Dep : ∀ U V, (∀ e ∈ B₁, U e = V e) → f₁ U = f₁ V)
    (hf₂Dep : ∀ U V, (∀ e ∈ B₂, U e = V e) → f₂ U = f₂ V) :
    let B₁₂ := B₁ ∪ B₂; let f₁₂ := fun U => f₁ U * f₂ U
    ((ppConnCorr μ₀ η f₁ f₂ : ℝ) : ℂ) =
      (∑ C ∈ (bdryClusters4D B₁₂).filter
          (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
        (ppClusterInt μ₀ η f₁₂ C : ℂ) * ppPolyRatio μ₀ η B₁₂ C) +
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
          (ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2) - ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)) -
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
          (ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)) := by
  set B₁₂ := B₁ ∪ B₂; set f₁₂ := fun U => f₁ U * f₂ U
  have hE1 := ppExpect_eq_sum_bdryClusters μ₀ η hCont hDep B₁ f₁ hf₁Cont hf₁Dep
  have hE2 := ppExpect_eq_sum_bdryClusters μ₀ η hCont hDep B₂ f₂ hf₂Cont hf₂Dep
  have hE12 := ppExpect_eq_sum_bdryClusters μ₀ η hCont hDep B₁₂ f₁₂ (hf₁Cont.mul hf₂Cont)
    (fun _ _ h => congrArg₂ (· * ·) (hf₁Dep _ _ fun e he => h e (Finset.mem_union_left _ he))
      (hf₂Dep _ _ fun e he => h e (Finset.mem_union_right _ he)))
  have hUnionEq : ∀ C ∈ bdryClusters4D B₁₂, bdryComponent4D B₁ C ∪ bdryComponent4D B₂ C = C := fun C hC => by
    ext q; simp only [Finset.mem_union, mem_bdryComp']
    refine ⟨fun h => h.elim And.left And.left, fun hq => ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, he12, her⟩, hrq⟩
    rcases Finset.mem_union.mp he12 with he1 | he2
    · exact Or.inl ⟨hq, r, hrC, ⟨e, he1, her⟩, hrq⟩
    · exact Or.inr ⟨hq, r, hrC, ⟨e, he2, her⟩, hrq⟩
  have hPairDisj : ∀ {C₁ C₂ : Finset (Plaq4D' L)}, C₁ ∈ bdryClusters4D B₁ → C₂ ∈ bdryClusters4D B₂ →
      IsDecoupledSet4D B₁ B₂ C₁ C₂ → bdryComponent4D B₁ (C₁ ∪ C₂) = C₁ ∧ bdryComponent4D B₂ (C₁ ∪ C₂) = C₂ ∧ Disjoint C₁ C₂ := by
    intro C₁ C₂ hC₁ hC₂ hDec
    have h1 := bdryComp_eq_disj_pp hC₁
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_left _ heB) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
    have h2 := bdryComp_eq_disj_pp hC₂
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)) (Finset.mem_union_left _ heB))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)))
    rw [Finset.union_comm C₂ C₁] at h2; exact ⟨h1.1, h2.1, h1.2⟩
  have hDecBij :
      (∑ C ∈ (bdryClusters4D B₁₂).filter (fun C => IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
        (ppClusterInt μ₀ η f₁₂ C : ℂ) * ppPolyRatio μ₀ η B₁₂ C) =
      ∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) * ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2) := by
    refine Finset.sum_nbij' (fun C => (bdryComponent4D B₁ C, bdryComponent4D B₂ C)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bdryComp_mem_bClust_pp B₁ C, bdryComp_mem_bClust_pp B₂ C⟩, (Finset.mem_filter.mp hC).2⟩
    · rintro ⟨C₁, C₂⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hP, hDec⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
      obtain ⟨h1, h2, _⟩ := hPairDisj hC₁ hC₂ hDec
      refine Finset.mem_filter.mpr ⟨mem_bdryClusters4D_iff.mpr fun q hq => ?_, by rw [h1, h2]; exact hDec⟩
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · rcases mem_bdryClusters4D_iff.mp hC₁ q hq1 with ⟨r, hr, ⟨e, he, her⟩, hrq⟩
        exact ⟨r, Finset.mem_union_left _ hr, ⟨e, Finset.mem_union_left _ he, her⟩,
          Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩) r q hrq⟩
      · rcases mem_bdryClusters4D_iff.mp hC₂ q hq2 with ⟨r, hr, ⟨e, he, her⟩, hrq⟩
        exact ⟨r, Finset.mem_union_right _ hr, ⟨e, Finset.mem_union_right _ he, her⟩,
          Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩) r q hrq⟩
    · intro C hC; exact hUnionEq C (Finset.mem_filter.mp hC).1
    · rintro ⟨C₁, C₂⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hP, hDec⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
      obtain ⟨h1, h2, _⟩ := hPairDisj hC₁ hC₂ hDec; exact Prod.ext h1 h2
    · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hCB, hDec⟩
      set C₁ := bdryComponent4D B₁ C; set C₂ := bdryComponent4D B₂ C; have hU := hUnionEq C hCB
      have hC12Disj : Disjoint C₁ C₂ := (hPairDisj (bdryComp_mem_bClust_pp B₁ C) (bdryComp_mem_bClust_pp B₂ C) hDec).2.2
      have hInt : ppClusterInt μ₀ η f₁₂ C = ppClusterInt μ₀ η f₁ C₁ * ppClusterInt μ₀ η f₂ C₂ := by
        unfold ppClusterInt
        simp_rw [show ∀ U : LinkCfg G L, f₁₂ U * (∏ q ∈ C, η q U) =
            (f₁ U * ∏ q ∈ C₁, η q U) * (f₂ U * ∏ q ∈ C₂, η q U) from fun U => by
          rw [← hU, Finset.prod_union hC12Disj]; dsimp only [f₁₂]; ring]
        exact integral_mul_of_disjoint_linkDeps_gen μ₀ (B₁ ∪ plaqSetEdges C₁)
          (f := fun U => f₁ U * ∏ q ∈ C₁, η q U) (g := fun U => f₂ U * ∏ q ∈ C₂, η q U)
          (Continuous.mul hf₁Cont (continuous_finsetProd C₁ fun q _ => hCont q))
          (Continuous.mul hf₂Cont (continuous_finsetProd C₂ fun q _ => hCont q))
          (fun U V hUV => by
            rw [hf₁Dep U V fun e he => hUV e (Finset.mem_union_left _ he)]
            exact congrArg (_ * ·) (Finset.prod_congr rfl fun q hq =>
              hDep q U V fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩))))
          (fun U V hUV => by
            rw [hf₂Dep U V fun e he => hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_left _ he))]
            exact congrArg (_ * ·) (Finset.prod_congr rfl fun q hq =>
              hDep q U V fun e he => hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩)))))
      rw [hInt, Complex.ofReal_mul, hU]
  have hProd : (ppExpect μ₀ η f₁ : ℂ) * (ppExpect μ₀ η f₂ : ℂ) =
      ∑ x ∈ bdryClusters4D B₁ ×ˢ bdryClusters4D B₂,
        (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) * (ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2) := by
    rw [hE1, hE2, Finset.sum_mul_sum, ← Finset.sum_product']; exact Finset.sum_congr rfl fun _ _ => by ring
  unfold ppConnCorr; rw [Complex.ofReal_sub, Complex.ofReal_mul, hE12, hProd,
    ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁₂) (fun C => IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
    ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂) (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2), hDecBij]
  have hDiff :
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) * ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2)) -
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) * (ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)) =
      ∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
          (ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2) - ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination hDiff

end PerturbationExpansion

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
