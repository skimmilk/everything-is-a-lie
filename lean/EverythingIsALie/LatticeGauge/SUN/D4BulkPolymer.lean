/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4CoupledAreaLaw
import EverythingIsALie.LatticeGauge.SU2.D4BulkExpectation

/-!
# Coupled 4D `SU(N)` Bulk Lattice Gauge Theory: Ambient `ℤ⁴` Polymers and Kotecký–Preiss Decay

Embeds coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory (for every rank `N`, in particular
every `N ≥ 2` including pure `SU(3)` Yang–Mills, the QCD gauge group) on arbitrary finite integer
boxes `[lo, lo + L] ⊂ ℤ⁴` with free boundary conditions into the ambient `ℤ⁴` polymer type
`SU2D4Bulk.PolymerSU2Z4`:
1. Configuration extension `extendBoxSUN` from finite boxes `[lo, lo + L]` to ambient `LinkZ4`,
   ambient `SU(N)` plaquette holonomies `plaqHolSUNZ4`, and generic finite-support product Haar
   reduction `integral_config4D_extendBoxSUN_eq_finsetLinkZ4` (over `ℝ` or `ℂ`).
2. Box-independent, `ℤ⁴`-translation-invariant Haar polymer activities `polymerActivitySUNZ4 N β`,
   `N`-uniform activity bound `|polymerActivitySUNZ4 N β S| ≤ (e^{2β} - 1)^|S|`, dangling-link
   single-plaquette vanishing `polymerActivitySUNZ4_singleton`, and exact partition function
   identity `partitionFn4D_eq_polymerZ_suN_z4`.
3. `N`-uniform and volume-uniform two-weight Kotecký–Preiss decay `koteckyPreissDecayCond_suN_z4`
   with weights `a(γ) = |γ|` and `b(γ) = 2|γ|` (margin `δ = 1` per plaquette) whenever
   `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox BoxSubset boxSubset_refl boxSubset_trans centeredBox_subset
   shiftSiteZ4 embedSiteZ4 embedLinkZ4 embedPlaqZ4 embedLinkZ4_eq embedPlaqZ4_fst embedPlaqZ4_snd
   embedSiteZ4_injective embedSiteZ4_stepSite embedPlaqZ4_edges plaqSharesEdge4D_iff_sharesLinkZ4
   boxPlaqsZ4 card_boxPlaqsZ4 mem_boxPlaqsZ4_iff boxPlaqsZ4_mono exists_embedLinkZ4_iff
   PolymerSU2Z4 incompatSU2Z4 incompatSU2Z4_refl incompatSU2Z4_symm
   polymersSU2In mem_polymersSU2In_iff boxPolymersSU2 mem_boxPolymersSU2_iff boxPolymersSU2_mono
   plaqSetEdgesZ4 aSU2 bSU2 plaqTouchingPolymersSU2 card_plaqTouchingPolymersSU2_of_card_le
   componentsZ4_bij reachInZ4 bdryClustersZ4 mem_bdryClustersZ4_iff
   forbiddenPolymersZ4 mem_forbiddenPolymersZ4_iff forbiddenPolymersZ4_subset)
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 unstepZ4 plaqEdgesZ4 card_plaqEdgesZ4
   incidentPlaqsZ4 card_incidentPlaqsZ4_le_six mem_incidentPlaqsZ4_of_mem_edges
   mem_edges_of_mem_incidentPlaqsZ4 sharesLinkZ4 sharesLinkZ4_refl sharesLinkZ4_symm
   plaqNeighborsZ4 mem_plaqNeighborsZ4_iff card_plaqNeighborsZ4_le_twenty
   adjInZ4 IsLinkConnectedZ4 adjInZ4_symm reach_symm
   frontierClustersZ4 mem_frontierClustersZ4_iff card_frontierClustersZ4_le
   geom_sum_Icc_le exp_one_le_four)
noncomputable section

/-! ### 1. Ambient `ℤ⁴` `SU(N)` Configurations, Plaquette Holonomies, and Haar Reduction -/

/-- Extend a finite-box `SU(N)` configuration `U : Config4D N L` to ambient `LinkZ4` by `1` outside `[lo, lo + L]`. -/
def extendBoxSUN {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D N L) (e : LinkZ4) : CompactSU N := by
  classical exact if h : ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e then U (Classical.choose h) else 1

lemma extendBoxSUN_embedLinkZ4 {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D N L) (e4 : Link4D L) :
    extendBoxSUN lo U (embedLinkZ4 lo e4) = U e4 := by
  classical
  have h : ∃ e' : Link4D L, embedLinkZ4 lo e' = embedLinkZ4 lo e4 := ⟨e4, rfl⟩
  rw [extendBoxSUN, dif_pos h, (embedLinkZ4 lo).injective (Classical.choose_spec h)]

lemma extendBoxSUN_shift {N : ℕ} {L : Fin 4 → ℕ} (lo w : SiteZ4) (U : Config4D N L) (e : LinkZ4) :
    extendBoxSUN (shiftSiteZ4 w lo) U (e.1, shiftSiteZ4 w e.2) = extendBoxSUN lo U e := by
  classical
  have hiff : (∃ e4 : Link4D L, embedLinkZ4 (shiftSiteZ4 w lo) e4 = (e.1, shiftSiteZ4 w e.2)) ↔
      (∃ e4 : Link4D L, embedLinkZ4 lo e4 = e) := by
    simp only [exists_embedLinkZ4_iff, shiftSiteZ4]
    constructor <;> (intro h; refine ⟨fun ρ => ?_, ?_⟩ <;> [have := h.1 ρ; have := h.2] <;> omega)
  by_cases h : ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e
  · rcases h with ⟨e4, rfl⟩
    have heq : ((embedLinkZ4 lo e4).1, shiftSiteZ4 w (embedLinkZ4 lo e4).2) = embedLinkZ4 (shiftSiteZ4 w lo) e4 :=
      Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, embedSiteZ4]; ring)
    rw [heq, extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]
  · rw [extendBoxSUN, dif_neg (fun h' => h (hiff.mp h')), extendBoxSUN, dif_neg h]

lemma continuous_extendBoxSUN_apply {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (e : LinkZ4) :
    Continuous (fun U : Config4D N L => extendBoxSUN lo U e) := by
  classical unfold extendBoxSUN; split_ifs; exact continuous_apply _; exact continuous_const

/-- Extend a finite-support `SU(N)` link configuration on `E ⊂ LinkZ4` by `1` outside `E`. -/
def extendByOneSUN {N : ℕ} {E : Finset LinkZ4} (u : { e : LinkZ4 // e ∈ E } → CompactSU N) (e : LinkZ4) : CompactSU N :=
  if h : e ∈ E then u ⟨e, h⟩ else 1

/-- Ordered ambient `SU(N)` plaquette holonomy on `ℤ⁴`. -/
def plaqHolSUNZ4 {N : ℕ} (U : LinkZ4 → CompactSU N) (p : PlaqZ4) : CompactSU N :=
  U (p.1.1.1, p.2) * U (p.1.1.2, stepZ4 p.2 p.1.1.1) *
    (U (p.1.1.1, stepZ4 p.2 p.1.1.2))⁻¹ * (U (p.1.1.2, p.2))⁻¹

lemma plaqHolSUNZ4_eq_of_eq_on_edges {N : ℕ} {p : PlaqZ4} {U V : LinkZ4 → CompactSU N}
    (h : ∀ e ∈ plaqEdgesZ4 p, U e = V e) : plaqHolSUNZ4 U p = plaqHolSUNZ4 V p := by
  have hm : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, stepZ4 p.2 p.1.1.1) ∈ plaqEdgesZ4 p ∧
      (p.1.1.1, stepZ4 p.2 p.1.1.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, p.2) ∈ plaqEdgesZ4 p := by simp [plaqEdgesZ4]
  simp only [plaqHolSUNZ4, h _ hm.1, h _ hm.2.1, h _ hm.2.2.1, h _ hm.2.2.2]

lemma plaqHolSUNZ4_extendBoxSUN {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D N L) (p : Z2D4.Plaq4D L) :
    plaqHolSUNZ4 (extendBoxSUN lo U) (embedPlaqZ4 lo p) = plaqHol4D N U p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have h1 : (μ, embedSiteZ4 lo v) = embedLinkZ4 lo ⟨μ, ⟨v, hμ⟩⟩ := rfl
  have h2 : (ν, stepZ4 (embedSiteZ4 lo v) μ) =
      embedLinkZ4 lo ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩ :=
    Prod.ext rfl (embedSiteZ4_stepSite lo v μ hμ).symm
  have h3 : (μ, stepZ4 (embedSiteZ4 lo v) ν) =
      embedLinkZ4 lo ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩ :=
    Prod.ext rfl (embedSiteZ4_stepSite lo v ν hν).symm
  have h4 : (ν, embedSiteZ4 lo v) = embedLinkZ4 lo ⟨ν, ⟨v, hν⟩⟩ := rfl
  simp only [plaqHolSUNZ4, plaqHol4D, SU2D4Coupled.plaqEdge1, SU2D4Coupled.plaqEdge2,
    SU2D4Coupled.plaqEdge3, SU2D4Coupled.plaqEdge4, embedPlaqZ4_fst, embedPlaqZ4_snd,
    h1, h2, h3, h4, extendBoxSUN_embedLinkZ4]

lemma continuous_plaqHolSUNZ4_extendBoxSUN {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (p : PlaqZ4) :
    Continuous (fun U : Config4D N L => plaqHolSUNZ4 (extendBoxSUN lo U) p) :=
  (((continuous_extendBoxSUN_apply lo _).mul (continuous_extendBoxSUN_apply lo _)).mul
    (continuous_extendBoxSUN_apply lo _).inv).mul (continuous_extendBoxSUN_apply lo _).inv

lemma continuous_plaqHolSUNZ4_extend {N : ℕ} {E : Finset LinkZ4} {p : PlaqZ4} (hp : plaqEdgesZ4 p ⊆ E) :
    Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => plaqHolSUNZ4 (extendByOneSUN u) p) := by
  have hc : ∀ e ∈ plaqEdgesZ4 p, Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => extendByOneSUN u e) :=
    fun e he => by
      rw [show (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => extendByOneSUN u e) = fun u => u ⟨e, hp he⟩ from
        funext fun _ => dif_pos (hp he)]
      exact continuous_apply _
  have hm : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, stepZ4 p.2 p.1.1.1) ∈ plaqEdgesZ4 p ∧
      (p.1.1.1, stepZ4 p.2 p.1.1.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, p.2) ∈ plaqEdgesZ4 p := by simp [plaqEdgesZ4]
  exact (((hc _ hm.1).mul (hc _ hm.2.1)).mul (hc _ hm.2.2.1).inv).mul (hc _ hm.2.2.2).inv

lemma integrable_of_continuous_finsetLinksSUN {N : ℕ} {E : Finset LinkZ4} {𝕜 : Type*}
    [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] {f : ({ e : LinkZ4 // e ∈ E } → CompactSU N) → 𝕜}
    (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => suNHaarMeasure N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def piCongrMeasEquivSUN {N : ℕ} {α β : Type*} (φ : α ≃ β) :
    (α → CompactSU N) ≃ᵐ (β → CompactSU N) where
  toFun u b := u (φ.symm b)
  invFun v a := v (φ a)
  left_inv u := funext fun a => by simp
  right_inv v := funext fun b => by simp
  measurable_toFun := measurable_pi_lambda _ fun b => measurable_pi_apply (φ.symm b)
  measurable_invFun := measurable_pi_lambda _ fun a => measurable_pi_apply (φ a)

private lemma measurePreserving_piCongrSUN {N : ℕ} {α β : Type*} [Fintype α] [Fintype β] (φ : α ≃ β) :
    MeasurePreserving (piCongrMeasEquivSUN (N := N) φ).symm
      (Measure.pi fun _ : β => suNHaarMeasure N) (Measure.pi fun _ : α => suNHaarMeasure N) := by
  refine ⟨(piCongrMeasEquivSUN (N := N) φ).symm.measurable, ?_⟩; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (piCongrMeasEquivSUN (N := N) φ).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (piCongrMeasEquivSUN (N := N) φ).symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun b => s (φ.symm b)) := by
    ext v; simp only [Set.mem_preimage, Set.mem_univ_pi, piCongrMeasEquivSUN]
    exact ⟨fun h b => by simpa using h (φ.symm b), fun h a => by simpa using h (φ a)⟩
  rw [hpre, Measure.pi_pi]
  exact (Fintype.prod_equiv φ (fun a => suNHaarMeasure N (s a))
    (fun b => suNHaarMeasure N (s (φ.symm b))) fun a => by simp).symm

/-- Bridge from `Config4D N L` to the ambient finite-support product Haar integral over
`E ⊆ range(embedLinkZ4 lo)`, valid over both `ℝ` and `ℂ`. -/
lemma integral_config4D_extendBoxSUN_eq_finsetLinkZ4 {N : ℕ} {L : Fin 4 → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (lo : SiteZ4) (E : Finset LinkZ4)
    (hE : ∀ e ∈ E, ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e)
    (F : (LinkZ4 → CompactSU N) → 𝕜) (hDep : ∀ U V : LinkZ4 → CompactSU N, (∀ e ∈ E, U e = V e) → F U = F V) :
    ∫ U, F (extendBoxSUN lo U) ∂(μConfig4D N L) =
      ∫ u : { e : LinkZ4 // e ∈ E } → CompactSU N, F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N) := by
  classical
  let p : Link4D L → Prop := fun l => embedLinkZ4 lo l ∈ E
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => CompactSU N) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => suNHaarMeasure N) p
  let φ : { l : Link4D L // p l } ≃ { e : LinkZ4 // e ∈ E } :=
    { toFun := fun l => ⟨embedLinkZ4 lo l.1, l.2⟩
      invFun := fun x => ⟨Classical.choose (hE x.1 x.2), by
        change embedLinkZ4 lo (Classical.choose (hE x.1 x.2)) ∈ E
        rw [Classical.choose_spec (hE x.1 x.2)]; exact x.2⟩
      left_inv := fun ⟨l, hl⟩ => Subtype.ext ((embedLinkZ4 lo).injective (Classical.choose_spec (hE (embedLinkZ4 lo l) hl)))
      right_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (hE x hx)) }
  let f₁ : ({ l : Link4D L // p l } → CompactSU N) → 𝕜 := fun u => F (extendByOneSUN (piCongrMeasEquivSUN φ u))
  have hf_eq : ∀ U : Config4D N L, F (extendBoxSUN lo U) = f₁ (eSplit U).1 := fun U =>
    hDep _ _ fun e he => by
      rcases hE e he with ⟨l, rfl⟩
      rw [extendBoxSUN_embedLinkZ4, extendByOneSUN, dif_pos he]
      change U l = (eSplit U).1 (φ.symm ⟨embedLinkZ4 lo l, he⟩)
      have hφ : φ.symm ⟨embedLinkZ4 lo l, he⟩ = ⟨l, he⟩ := φ.symm_apply_apply ⟨l, he⟩
      rw [hφ]; rfl
  have h1 : ∫ U, F (extendBoxSUN lo U) ∂(μConfig4D N L) =
      ∫ z, f₁ z.1 * (fun _ => (1 : 𝕜)) z.2 ∂((Measure.pi fun _ : { i : Link4D L // p i } => suNHaarMeasure N).prod
        (Measure.pi fun _ : { i : Link4D L // ¬ p i } => suNHaarMeasure N)) := by
    rw [← hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : 𝕜)) z.2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hf_eq U, mul_one])
  rw [h1, integral_prod_mul f₁ (fun _ => (1 : 𝕜)), integral_const]; simp only [probReal_univ, one_smul, mul_one]
  have hmp2 := measurePreserving_piCongrSUN (N := N) φ
  rw [← hmp2.integral_comp' (g := f₁)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by simp [f₁, piCongrMeasEquivSUN])

/-! ### 2. Ambient `SU(N)` Polymer Activities and `N`-Uniform Bounds -/

/-- Box-independent, `ℤ⁴`-translation-invariant ambient `SU(N)` polymer activity on `ℤ⁴`. -/
def polymerActivitySUNZ4 (N : ℕ) (β : ℝ) (S : Finset PlaqZ4) : ℝ :=
  ∫ u : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } → CompactSU N,
    (∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p)) ∂(Measure.pi fun _ => suNHaarMeasure N)

/-- Complexified ambient `SU(N)` polymer activity on `PolymerSU2Z4`. -/
def polymerActivitySUNZ4C (N : ℕ) (β : ℝ) (γ : PolymerSU2Z4) : ℂ :=
  (polymerActivitySUNZ4 N β γ.plaqs : ℂ)

/-- Universal `N`-independent ambient activity bound `|z_{N,β}(S)| ≤ (e^{2β} - 1)^|S|`. -/
theorem abs_polymerActivitySUNZ4_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (S : Finset PlaqZ4) :
    |polymerActivitySUNZ4 N β S| ≤ (Real.exp (2 * β) - 1) ^ S.card := by
  have hint := integrable_of_continuous_finsetLinksSUN (N := N) (E := plaqSetEdgesZ4 S)
    (continuous_finsetProd S fun p hp =>
      (continuous_plaqPerturb N β).comp (continuous_plaqHolSUNZ4_extend (Finset.subset_biUnion_of_mem plaqEdgesZ4 hp)))
  calc |polymerActivitySUNZ4 N β S|
      = ‖∫ u, (∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p))
          ∂(Measure.pi fun _ => suNHaarMeasure N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p)‖
          ∂(Measure.pi fun _ => suNHaarMeasure N) := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (Real.exp (2 * β) - 1) ^ S.card ∂(Measure.pi fun _ => suNHaarMeasure N) :=
        integral_mono hint.norm (integrable_const _) fun u => by
          rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le N hβ _
    _ = (Real.exp (2 * β) - 1) ^ S.card := by simp

lemma polymerActivity4D_eq_polymerActivitySUNZ4 {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (β : ℝ) (S : Finset (Z2D4.Plaq4D L)) :
    polymerActivity4D N β S = polymerActivitySUNZ4 N β (S.map (embedPlaqZ4 lo)) := by
  have hEqU : ∀ U : Config4D N L, (∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) =
      ∏ p ∈ S.map (embedPlaqZ4 lo), plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p) := fun U => by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb N β) (plaqHolSUNZ4_extendBoxSUN lo U p).symm
  unfold polymerActivity4D polymerActivitySUNZ4; simp_rw [hEqU]
  refine integral_config4D_extendBoxSUN_eq_finsetLinkZ4 lo (plaqSetEdgesZ4 (S.map (embedPlaqZ4 lo))) ?_
    (fun U => ∏ p ∈ S.map (embedPlaqZ4 lo), plaqPerturb N β (plaqHolSUNZ4 U p)) ?_
  · intro e he; rcases Finset.mem_biUnion.mp he with ⟨_, hp, hep⟩
    rcases Finset.mem_map.mp hp with ⟨p, _, rfl⟩; rw [embedPlaqZ4_edges, Finset.mem_map] at hep
    rcases hep with ⟨e4, _, rfl⟩; exact ⟨e4, rfl⟩
  · intro U V hUV; refine Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β) ?_
    exact plaqHolSUNZ4_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)

/-- Single-plaquette ambient `SU(N)` polymer activity vanishes identically by dangling-link Haar integration. -/
lemma polymerActivitySUNZ4_singleton (N : ℕ) (β : ℝ) (p : PlaqZ4) : polymerActivitySUNZ4 N β {p} = 0 := by
  let L : Fin 4 → ℕ := fun _ => 1
  have hpMem : p ∈ boxPlaqsZ4 p.2 L := mem_boxPlaqsZ4_iff.mpr ⟨fun _ => le_rfl,
    fun _ => by simp [L], by simp [L], by simp [L]⟩
  rcases Finset.mem_map.mp hpMem with ⟨p4, _, hpEq⟩
  have hMap : ({p4} : Finset (Z2D4.Plaq4D L)).map (embedPlaqZ4 p.2) = {p} := by simp [hpEq]
  rw [← hMap, ← polymerActivity4D_eq_polymerActivitySUNZ4 p.2 β {p4}, polymerActivity4D]
  exact integral_prod_plaqPerturb_eq_zero_of_dangling N β {p4} (Finset.mem_singleton_self p4)
    (by rw [SU2D4Coupled.plaq4DEdges_eq_four]; simp : SU2D4Coupled.plaqEdge1 p4 ∈ plaq4DEdges p4)
    (fun q hq _ => Finset.mem_singleton.mp hq)

/-! ### 3. `N`-Uniform Two-Weight Kotecký–Preiss Decay & Exact Partition Function Identity -/

theorem sum_plaqTouchingPolymersSUN_le (N : ℕ) (U : Finset PlaqZ4) (p₀ : PlaqZ4) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀,
        ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤
      84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set q : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1); have hq0 : 0 ≤ q := by positivity
  have hTerm : ∀ γ : PolymerSU2Z4,
      ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤
        (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ γ.plaqs.card := fun γ => by
    rw [polymerActivitySUNZ4C, Complex.norm_real, Real.norm_eq_abs, aSU2, bSU2,
      show (γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ) = (γ.plaqs.card : ℝ) * 3 by ring,
      Real.exp_nat_mul, mul_comm (Real.exp 3), mul_pow]
    exact mul_le_mul_of_nonneg_right (abs_polymerActivitySUNZ4_le N hβ γ.plaqs) (pow_nonneg (Real.exp_nonneg 3) _)
  have hGroup : ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀,
        (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ γ.plaqs.card =
      ∑ m ∈ Finset.Icc 1 U.card,
        (((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) *
          (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : PolymerSU2Z4 => γ.plaqs.card) (t := Finset.Icc 1 U.card)]
    · exact Finset.sum_congr rfl fun m _ => by
        rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2], Finset.sum_const, nsmul_eq_mul]
    · intro γ hγ
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
        Finset.card_le_card (mem_polymersSU2In_iff.mp (Finset.mem_filter.mp hγ).1)⟩
  calc _ ≤ ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀,
            (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ γ.plaqs.card := Finset.sum_le_sum fun γ _ => hTerm γ
    _ = ∑ m ∈ Finset.Icc 1 U.card,
          (((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) *
            (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ m := hGroup
    _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
        have hC : (((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤
            42 * ((2 : ℝ) ^ 20) ^ m := by exact_mod_cast card_plaqTouchingPolymersSU2_of_card_le U p₀ m
        exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq
          (by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc])
    _ = 42 * ∑ m ∈ Finset.Icc 1 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * (q ^ 1 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 1 U.card) (by norm_num)
    _ ≤ 84 * q := by rw [pow_one, mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - q)]; nlinarith

/-- **`N`-Uniform and Volume-Uniform Two-Weight Kotecký–Preiss Decay Condition** for coupled 4D
pure `SU(N)` Yang–Mills on any finite `U ⊆ PlaqZ4` (`a(γ) = |γ|`, `b(γ) = 2|γ|`, margin `δ = 1`). -/
theorem koteckyPreissDecayCond_suN_z4 (N : ℕ) (U : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissDecayCond incompatSU2Z4 (polymerActivitySUNZ4C N β) aSU2 bSU2 (polymersSU2In U) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by unfold bSU2; positivity, fun γ _ => ?_⟩
  have hSub : closedNbhd incompatSU2Z4 (polymersSU2In U) γ ⊆
      γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymersSU2 (polymersSU2In U) p₀) := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox, p₀, hp₀, q, hq, hSh⟩
    exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hBox, q, hq, hSh⟩⟩
  calc ∑ γ' ∈ closedNbhd incompatSU2Z4 (polymersSU2In U) γ,
          ‖polymerActivitySUNZ4C N β γ'‖ * Real.exp (aSU2 γ' + bSU2 γ')
      ≤ ∑ γ' ∈ γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymersSU2 (polymersSU2In U) p₀),
          ‖polymerActivitySUNZ4C N β γ'‖ * Real.exp (aSU2 γ' + bSU2 γ') :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀,
          ‖polymerActivitySUNZ4C N β γ'‖ * Real.exp (aSU2 γ' + bSU2 γ') :=
        SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) :=
        Finset.sum_le_sum fun p₀ _ => (sum_plaqTouchingPolymersSUN_le N U p₀ hβ hSmall3).trans hSmall3
    _ = aSU2 γ := by simp [aSU2]

lemma integral_prod_plaqPerturbSUN_z4 {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (β : ℝ) {Γ : Finset PolymerSU2Z4}
    (hSub : Γ ⊆ boxPolymersSU2 lo L) (hComp : IsCompatible incompatSU2Z4 Γ) :
    ∫ U, (∏ p ∈ Γ.biUnion PolymerSU2Z4.plaqs, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p)) ∂(μConfig4D N L) =
      ∏ γ ∈ Γ, polymerActivitySUNZ4 N β γ.plaqs := by
  classical
  have hDisjP : (Γ : Set PolymerSU2Z4).PairwiseDisjoint PolymerSU2Z4.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, sharesLinkZ4_refl p⟩
  let pull : Finset PlaqZ4 → Finset (Z2D4.Plaq4D L) := fun S => Finset.univ.filter (fun p => embedPlaqZ4 lo p ∈ S)
  have hPullMap : ∀ {S : Finset PlaqZ4}, S ⊆ boxPlaqsZ4 lo L → (pull S).map (embedPlaqZ4 lo) = S := fun {S} hS => by
    ext q; simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (hS hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
  have hDisjE : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      Disjoint (SU2D4Coupled.plaqSetEdges (pull γ₁.plaqs)) (SU2D4Coupled.plaqSetEdges (pull γ₂.plaqs)) :=
    fun γ₁ h₁ γ₂ h₂ hne => Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
      exact hComp γ₁ h₁ γ₂ h₂ hne ⟨embedPlaqZ4 lo p, (Finset.mem_filter.mp hp).2,
        embedPlaqZ4 lo q, (Finset.mem_filter.mp hq).2, (plaqSharesEdge4D_iff_sharesLinkZ4 lo).mp ⟨e, hep, heq⟩⟩
  simp_rw [Finset.prod_biUnion hDisjP]
  rw [integral_prod_of_pairwise_disjoint_linkDeps Γ (fun γ => SU2D4Coupled.plaqSetEdges (pull γ.plaqs))
    (fun γ U => ∏ p ∈ γ.plaqs, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p))
    (fun γ hγ U V hUV => by
      rw [← hPullMap (mem_boxPolymersSU2_iff.mp (hSub hγ)), Finset.prod_map, Finset.prod_map]
      exact Finset.prod_congr rfl fun p hp => by
        rw [plaqHolSUNZ4_extendBoxSUN, plaqHolSUNZ4_extendBoxSUN]
        exact congrArg (plaqPerturb N β) (plaqHol4D_eq_of_eq_on_edges fun e he =>
          hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))) hDisjE]
  refine Finset.prod_congr rfl fun γ hγ => ?_
  have hM := hPullMap (mem_boxPolymersSU2_iff.mp (hSub hγ))
  have hEq : (∫ U, (∏ p ∈ γ.plaqs, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p)) ∂(μConfig4D N L)) =
      polymerActivity4D N β (pull γ.plaqs) := by
    unfold polymerActivity4D
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; conv_lhs => rw [← hM]
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb N β) (plaqHolSUNZ4_extendBoxSUN lo U p)
  exact hEq.trans ((polymerActivity4D_eq_polymerActivitySUNZ4 lo β (pull γ.plaqs)).trans (congrArg _ hM))

lemma boltzmann4D_eq_sum_boxPlaqsZ4_suN (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (U : Config4D N L) :
    boltzmann4D N β U = (linkPartition N β) ^ (boxPlaqsZ4 lo L).card *
      ∑ S ∈ (boxPlaqsZ4 lo L).powerset, ∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p) := by
  rw [boltzmann4D_eq_linkPartition_mul_sum, card_boxPlaqsZ4]; congr 1
  refine Finset.sum_bij (fun S _ => S.map (embedPlaqZ4 lo))
    (fun _ _ => Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _)))
    (fun _ _ _ _ h => Finset.map_injective (embedPlaqZ4 lo) h)
    (fun SZ hSZ => ⟨Finset.univ.filter (fun p => embedPlaqZ4 lo p ∈ SZ), Finset.mem_powerset.mpr (Finset.subset_univ _), by
      ext q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
        rcases Finset.mem_map.mp (Finset.mem_powerset.mp hSZ hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩⟩)
    (fun S _ => by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb N β) (plaqHolSUNZ4_extendBoxSUN lo U p).symm)

/-- **Exact Ambient `ℤ⁴` Partition Function Identity** for coupled 4D pure `SU(N)` lattice gauge theory
on any finite shifted box `[lo, lo + L] ⊂ ℤ⁴`. -/
theorem partitionFn4D_eq_polymerZ_suN_z4 (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) :
    (SUND4Coupled.partitionFn4D N L β : ℂ) = ((linkPartition N β : ℝ) : ℂ) ^ (boxPlaqsZ4 lo L).card *
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo L) := by
  classical
  obtain ⟨toΓ, hMem, hLeft, hRight⟩ := componentsZ4_bij (boxPlaqsZ4 lo L)
  have hReal : SUND4Coupled.partitionFn4D N L β = (linkPartition N β) ^ (boxPlaqsZ4 lo L).card *
      ∑ Γ ∈ (boxPolymersSU2 lo L).powerset.filter (IsCompatible incompatSU2Z4),
        ∏ γ ∈ Γ, polymerActivitySUNZ4 N β γ.plaqs := by
    rw [SUND4Coupled.partitionFn4D]; simp_rw [boltzmann4D_eq_sum_boxPlaqsZ4_suN N lo L β]
    rw [integral_const_mul, integral_finsetSum (boxPlaqsZ4 lo L).powerset
      (f := fun S U => ∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p)) fun S _ =>
        integrable_of_continuous_config4D (continuous_finsetProd S fun p _ =>
          (continuous_plaqPerturb N β).comp (continuous_plaqHolSUNZ4_extendBoxSUN lo p))]
    refine congrArg (_ * ·) ?_
    refine Finset.sum_nbij' toΓ (fun Γ => Γ.biUnion PolymerSU2Z4.plaqs)
      (fun S hS => by simpa [boxPolymersSU2, Finset.mem_filter] using hMem S hS)
      (fun Γ hΓ => Finset.mem_powerset.mpr (Finset.biUnion_subset.mpr fun γ hγ =>
        mem_boxPolymersSU2_iff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ)))
      hLeft (fun Γ hΓ => hRight Γ (by simpa [boxPolymersSU2, Finset.mem_filter] using hΓ)) fun S hS => ?_
    have hM := hMem S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hM
    have hEq := integral_prod_plaqPerturbSUN_z4 (N := N) lo β hM.1 hM.2
    rwa [hLeft S hS] at hEq
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, polymerZ]
  exact congrArg (_ * ·) (Finset.sum_congr (by ext Γ; simp only [Finset.mem_filter]) fun Γ _ => by
    rw [Complex.ofReal_prod]; rfl)

/-! ### 4. Strong-Coupling Bulk Window and Forbidden-Polymer Deletion Bounds -/

def suNBulkDecayBase (β : ℝ) : ℝ := (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1)
def suNBulkStringTension (β : ℝ) : ℝ := -Real.log (suNBulkDecayBase β)
def InBulkWindow (β : ℝ) : Prop := 0 < β ∧ suNBulkDecayBase β < 1

lemma suNBulkStringTension_pos {β : ℝ} (hW : InBulkWindow β) : 0 < suNBulkStringTension β := by
  have hpos : 0 < suNBulkDecayBase β :=
    mul_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)])
  unfold suNBulkStringTension; linarith [Real.log_neg hpos hW.2]

lemma kp_small3_of_bulkWindow {β : ℝ} (hW : InBulkWindow β) :
    84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1 := by
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  have hExp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hq : ((2 : ℝ) ^ 25 * Real.exp 2) * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) < 1 :=
    (show suNBulkDecayBase β = ((2 : ℝ) ^ 25 * Real.exp 2) * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) by
      unfold suNBulkDecayBase; rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.exp_add]; ring) ▸ hW.2
  have h84 : (84 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 2 := by nlinarith [show (84 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 3) he2β]

theorem sum_forbiddenPolymersSUNZ4_le (N : ℕ) (U : Finset PlaqZ4) (B : Finset LinkZ4) (C₀ : Finset PlaqZ4)
    {β : ℝ} (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ∑ γ ∈ forbiddenPolymersZ4 (polymersSU2In U) B C₀,
        ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ (B.card : ℝ) + (C₀.card : ℝ) := by
  classical
  set f : PolymerSU2Z4 → ℝ := fun γ => ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ)
  have hnn : ∀ γ, 0 ≤ f γ := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  let touchE : LinkZ4 → Finset PolymerSU2Z4 := fun e => (polymersSU2In U).filter (fun γ => ∃ p ∈ γ.plaqs, e ∈ plaqEdgesZ4 p)
  have hSingle : ∀ q, ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) q, f γ ≤ 1 := fun q =>
    (sum_plaqTouchingPolymersSUN_le N U q hβ hSmall3).trans hSmall3
  have hTouchE : ∀ e, ∑ γ ∈ touchE e, f γ ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hIn, p, hpγ, hep⟩
        exact Finset.mem_filter.mpr ⟨hIn, p, hpγ, ⟨e, hep₀, hep⟩⟩) fun γ _ _ => hnn γ).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymersZ4 (polymersSU2In U) B C₀ ⊆
      B.biUnion touchE ∪ C₀.biUnion (fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q) := fun γ hγ => by
    rcases mem_forbiddenPolymersZ4_iff.mp hγ with ⟨hIn, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hIn, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hIn, p, hpγ, sharesLinkZ4_symm hSh⟩⟩)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C₀.biUnion fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q) (f := f)
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C₀.biUnion (fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q), f γ :=
    Finset.sum_nonneg fun γ _ => hnn γ
  have hB : ∑ γ ∈ B.biUnion touchE, f γ ≤ (B.card : ℝ) :=
    (SU2D4Coupled.sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C₀.biUnion (fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q), f γ ≤ (C₀.card : ℝ) :=
    (SU2D4Coupled.sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)

theorem forbidden_ratio_le_exp_suN_z4 (N : ℕ) (U : Finset PlaqZ4) (B : Finset LinkZ4) (C₀ : Finset PlaqZ4)
    {β : ℝ} (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (polymersSU2In U \ forbiddenPolymersZ4 (polymersSU2In U) B C₀) /
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (polymersSU2In U)‖ ≤ Real.exp ((B.card : ℝ) + (C₀.card : ℝ)) :=
  (polymerZ_sdiff_ratio_le incompatSU2Z4_refl incompatSU2Z4_symm (koteckyPreissDecayCond_suN_z4 N U hβ hSmall3).toKoteckyPreissCond
    (forbiddenPolymersZ4_subset (polymersSU2In U) B C₀)).trans (Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans
        (sum_forbiddenPolymersSUNZ4_le N U B C₀ hβ hSmall3)))

/-- Boundary component of a plaquette set `S ⊂ ℤ⁴` reachable from loop edge set `B`. -/
def bdryCompZ4 (B : Finset LinkZ4) (S : Finset PlaqZ4) : Finset PlaqZ4 := by
  classical exact S.filter (fun q => reachInZ4 B S q)

lemma bdryCompZ4_mem_bdryClusters {U S : Finset PlaqZ4} (B : Finset LinkZ4) (hS : S ⊆ U) :
    bdryCompZ4 B S ∈ bdryClustersZ4 U B := by
  classical
  refine mem_bdryClustersZ4_iff.mpr ⟨(by unfold bdryCompZ4; exact (Finset.filter_subset _ S).trans hS), fun q hq => ?_⟩
  have hq' : q ∈ S ∧ reachInZ4 B S q := by unfold bdryCompZ4 at hq; simpa using hq
  rcases hq'.2 with ⟨r, hrS, hrB, hrq⟩; clear hq hq'
  refine ⟨r, by unfold bdryCompZ4; exact Finset.mem_filter.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
  induction hrq with
  | refl => exact .refl
  | @tail a b hra hab ih =>
    exact ih.tail ⟨by unfold bdryCompZ4; exact Finset.mem_filter.mpr ⟨hab.1, r, hrS, hrB, hra⟩,
      by unfold bdryCompZ4; exact Finset.mem_filter.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩

lemma bdryCompZ4_union_eq {U C₀ S' : Finset PlaqZ4} {B : Finset LinkZ4}
    (hC₀ : C₀ ∈ bdryClustersZ4 U B) (hNoB : ∀ p ∈ S', ∀ e ∈ B, e ∉ plaqEdgesZ4 p)
    (hNoC : ∀ p ∈ S', ∀ q ∈ C₀, ¬ sharesLinkZ4 p q) :
    bdryCompZ4 B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := by
  classical
  refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (sharesLinkZ4_refl p)⟩
  ext q; unfold bdryCompZ4; rw [Finset.mem_filter]; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with
    | refl => exact hrC
    | @tail a b _ hab ih =>
      exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (sharesLinkZ4_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases (mem_bdryClustersZ4_iff.mp hC₀).2 q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

end
end EverythingIsALie.LatticeGauge.SUND4Bulk
