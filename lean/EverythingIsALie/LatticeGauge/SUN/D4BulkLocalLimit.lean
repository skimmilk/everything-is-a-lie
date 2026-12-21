/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4BulkLimit
import EverythingIsALie.LatticeGauge.SUN.D4CoupledGap

/-!
# Coupled 4D `SU(N)` Bulk Local-Observable Thermodynamic Limit Engine

Proves exhaustion-independent infinite-volume bulk convergence for arbitrary bounded continuous
local observables supported on any finite plaquette set `P : Finset PlaqZ4` in coupled 4D pure
`SU(N)` Yang–Mills lattice gauge theory (`N : ℕ`, in particular every `N ≥ 2` including pure
`SU(3)` Yang–Mills, the QCD gauge group) throughout the `N`- and volume-independent strong-coupling
window `0 ≤ β` with `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1` (numerically `0 ≤ β ≤ 2.8 × 10⁻¹⁰`,
covering both `SUND4Gap.InGapWindow β` and `SUND4Bulk.InBulkWindow β`):
1. General finite-box observable expectation `obsExpectBulkSUN`, ambient cluster integral
   `obsClusterIntSUNZ4`, and exact boundary-cluster / polymer-ratio representation
   `obsExpectBulkSUN_eq_polymer_sum`.
2. Geometric boundary-cluster tail bound `bdryClustersZ4_obs_tail_sum_le`.
3. Plaquette-set margin `PlaqSetHasMargin`, small-cluster stabilization
   `smallBdryClustersPlaqSet_eq`, exponential boundary-sensitivity decay
   `forbidden_ratio_diff_le_margin_plaqSet`, and nested-box comparison
   `obsExpectBulkSUN_diff_le_of_margin`.
4. Centered-cube Cauchy convergence (`tendsto_obsExpectBulkSUN_centeredBox`) and arbitrary
   `IsBoxExhaustion` independence (`tendsto_obsExpectBulkSUN_arbitrary_exhaustion`) to the unique
   bulk limit `obsExpectInfSUN`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 Filter Topology MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox BoxSubset centeredBox_subset shiftSiteZ4 embedLinkZ4 embedPlaqZ4 embedPlaqZ4_edges
   boxPlaqsZ4 boxPolymersSU2 boxPolymersSU2_mono mem_boxPlaqsZ4_iff mem_boxPolymersSU2_iff
   PolymerSU2Z4 incompatSU2Z4 incompatSU2Z4_refl incompatSU2Z4_symm polymersSU2In mem_polymersSU2In_iff
   plaqSetEdgesZ4 aSU2 bSU2 componentsZ4_bij reachInZ4 bdryClustersZ4 mem_bdryClustersZ4_iff
   forbiddenPolymersZ4 mem_forbiddenPolymersZ4_iff forbiddenPolymersZ4_subset
   plaqLowerCoord plaqUpperCoord plaqMarginBox le_plaqMarginBox_iff mem_boxPlaqsZ4_iff_margin_nonneg
   plaqMarginBox_le_add_one_of_sharesLink polyMarginBox polyDistBox
   polyDistBox_eq_zero_of_not_mem polyDistBox_tri IsBoxExhaustion)
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 plaqEdgesZ4 incidentPlaqsZ4 card_incidentPlaqsZ4_le_six
   mem_incidentPlaqsZ4_of_mem_edges sharesLinkZ4 sharesLinkZ4_refl sharesLinkZ4_symm
   adjInZ4 frontierClustersZ4 mem_frontierClustersZ4_iff card_frontierClustersZ4_le
   geom_sum_Icc_le polymerRatio_diff_le_metric)
noncomputable section

/-! ### 1. Local Plaquette-Supported Observables & Exact Polymer-Ratio Expansion -/

/-- Specification of a bounded continuous real-valued ambient observable supported on the links of
a finite plaquette set `P : Finset PlaqZ4`. -/
structure IsLocalPlaqObs (N : ℕ) (P : Finset PlaqZ4) (F : (LinkZ4 → CompactSU N) → ℝ) : Prop where
  abs_le_one : ∀ U, |F U| ≤ 1
  dep : ∀ U V, (∀ e ∈ plaqSetEdgesZ4 P, U e = V e) → F U = F V
  cont_ext : ∀ E : Finset LinkZ4, plaqSetEdgesZ4 P ⊆ E →
    Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => F (extendByOneSUN u))
  cont_box : ∀ (lo : SiteZ4) (L : Fin 4 → ℕ), Continuous (fun U : Config4D N L => F (extendBoxSUN lo U))

/-- Finite-box expectation of a local observable `F` supported on `P` in `[B.lo, B.lo + B.L]`. -/
def obsExpectBulkSUN (N : ℕ) (B : BoxZ4) (P : Finset PlaqZ4)
    (F : (LinkZ4 → CompactSU N) → ℝ) (β : ℝ) : ℝ := by
  classical exact if P ⊆ boxPlaqsZ4 B.lo B.L then
    (∫ U, F (extendBoxSUN B.lo U) * boltzmann4D N β U ∂(μConfig4D N B.L)) /
      SUND4Coupled.partitionFn4D N B.L β else 0

/-- Box-independent ambient `ℤ⁴` real boundary-cluster integral for a local observable `F`. -/
def obsClusterIntSUNZ4 (N : ℕ) (B_e : Finset LinkZ4) (F : (LinkZ4 → CompactSU N) → ℝ)
    (β : ℝ) (C₀ : Finset PlaqZ4) : ℝ :=
  ∫ u : { e : LinkZ4 // e ∈ B_e ∪ plaqSetEdgesZ4 C₀ } → CompactSU N,
    F (extendByOneSUN u) * (∏ p ∈ C₀, plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p))
    ∂(Measure.pi fun _ => suNHaarMeasure N)

/-- Complex polymer deletion ratio `Z(Λ_B \ Forbidden(B_e, C₀)) / Z(Λ_B)` on box `B`. -/
def polyRatioZ4 (N : ℕ) (B : BoxZ4) (B_e : Finset LinkZ4) (C₀ : Finset PlaqZ4) (β : ℝ) : ℂ :=
  polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β)
      (boxPolymersSU2 B.lo B.L \ forbiddenPolymersZ4 (boxPolymersSU2 B.lo B.L) B_e C₀) /
    polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 B.lo B.L)

lemma plaqSetEdgesZ4_in_box {B : BoxZ4} {S : Finset PlaqZ4} (hSub : S ⊆ boxPlaqsZ4 B.lo B.L) :
    ∀ e ∈ plaqSetEdgesZ4 S, ∃ e4 : Link4D B.L, embedLinkZ4 B.lo e4 = e := fun e he => by
  rcases Finset.mem_biUnion.mp he with ⟨pZ, hpZ, hepZ⟩; rcases Finset.mem_map.mp (hSub hpZ) with ⟨p4, _, hpEq⟩
  rw [← hpEq, embedPlaqZ4_edges, Finset.mem_map] at hepZ; rcases hepZ with ⟨e4, _, he4⟩; exact ⟨e4, he4⟩

lemma abs_obsClusterIntSUNZ4_le {N : ℕ} {P : Finset PlaqZ4} {F : (LinkZ4 → CompactSU N) → ℝ}
    (hF : IsLocalPlaqObs N P F) {β : ℝ} (hβ : 0 ≤ β) (C₀ : Finset PlaqZ4) :
    |obsClusterIntSUNZ4 N (plaqSetEdgesZ4 P) F β C₀| ≤ (Real.exp (2 * β) - 1) ^ C₀.card := by
  set E := plaqSetEdgesZ4 P ∪ plaqSetEdgesZ4 C₀
  have hint := integrable_of_continuous_finsetLinksSUN (N := N) (E := E)
    ((hF.cont_ext E Finset.subset_union_left).mul (continuous_finsetProd C₀ fun p hp =>
      (continuous_plaqPerturb N β).comp (continuous_plaqHolSUNZ4_extend
        ((Finset.subset_biUnion_of_mem plaqEdgesZ4 hp).trans Finset.subset_union_right))))
  calc |obsClusterIntSUNZ4 N (plaqSetEdgesZ4 P) F β C₀|
      = ‖∫ u, F (extendByOneSUN u) * (∏ p ∈ C₀, plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p))
          ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => suNHaarMeasure N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖F (extendByOneSUN u) * (∏ p ∈ C₀, plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p))‖
          ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => suNHaarMeasure N) := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (Real.exp (2 * β) - 1) ^ C₀.card ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => suNHaarMeasure N) :=
        integral_mono hint.norm (integrable_const _) fun u => by
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
          refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hF.abs_le_one _)).trans ?_
          rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le N hβ _
    _ = (Real.exp (2 * β) - 1) ^ C₀.card := by simp
lemma obsClusterIntSUNZ4_eq_box_integral {N : ℕ} {B : BoxZ4} {P : Finset PlaqZ4} {F : (LinkZ4 → CompactSU N) → ℝ}
    (hF : IsLocalPlaqObs N P F) (hP : P ⊆ boxPlaqsZ4 B.lo B.L) (β : ℝ) {C₀ : Finset PlaqZ4} (hC₀ : C₀ ⊆ boxPlaqsZ4 B.lo B.L) :
    ∫ U, F (extendBoxSUN B.lo U) * (∏ p ∈ C₀, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo U) p)) ∂(μConfig4D N B.L) =
      obsClusterIntSUNZ4 N (plaqSetEdgesZ4 P) F β C₀ :=
  integral_config4D_extendBoxSUN_eq_finsetLinkZ4 B.lo (plaqSetEdgesZ4 P ∪ plaqSetEdgesZ4 C₀)
    (fun e he => (Finset.mem_union.mp he).elim (plaqSetEdgesZ4_in_box hP e) (plaqSetEdgesZ4_in_box hC₀ e))
    (fun U => F U * ∏ p ∈ C₀, plaqPerturb N β (plaqHolSUNZ4 U p)) fun U V hUV => by
      rw [hF.dep U V fun e he => hUV e (Finset.mem_union_left _ he)]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β)
        (plaqHolSUNZ4_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))

private lemma integral_obs_prod_factor_suN {N : ℕ} {B : BoxZ4} {P : Finset PlaqZ4}
    {F : (LinkZ4 → CompactSU N) → ℝ} (hF : IsLocalPlaqObs N P F)
    (hP : P ⊆ boxPlaqsZ4 B.lo B.L) (β : ℝ) {S : Finset PlaqZ4} (hSU : S ⊆ boxPlaqsZ4 B.lo B.L) :
    ∫ V, F (extendBoxSUN B.lo V) * (∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p)) ∂(μConfig4D N B.L) =
      obsClusterIntSUNZ4 N (plaqSetEdgesZ4 P) F β (bdryCompZ4 (plaqSetEdgesZ4 P) S) *
        ∫ V, (∏ p ∈ S \ bdryCompZ4 (plaqSetEdgesZ4 P) S,
          plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p)) ∂(μConfig4D N B.L) := by
  classical
  set B_e := plaqSetEdgesZ4 P; set C₀ := bdryCompZ4 B_e S; set S' := S \ C₀
  have hMemBC : ∀ x, x ∈ C₀ ↔ x ∈ S ∧ reachInZ4 B_e S x := fun x => by unfold C₀ bdryCompZ4; simp
  have hSubBC : C₀ ⊆ S := fun _ hx => (hMemBC _).mp hx |>.1
  have hS'U : S' ⊆ boxPlaqsZ4 B.lo B.L := Finset.sdiff_subset.trans hSU
  have hEdgeDisj : Disjoint (B_e ∪ plaqSetEdgesZ4 C₀) (plaqSetEdgesZ4 S') := Finset.disjoint_left.mpr fun e he1 he2 => by
    rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
    · exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
    · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases (hMemBC q).mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
      exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
  let E4 : Finset (Link4D B.L) := Finset.univ.filter (fun e => embedLinkZ4 B.lo e ∈ B_e ∪ plaqSetEdgesZ4 C₀)
  simp_rw [show ∀ V : Config4D N B.L, F (extendBoxSUN B.lo V) * (∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p)) =
      (F (extendBoxSUN B.lo V) * ∏ p ∈ C₀, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p)) *
        ∏ p ∈ S', plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p) from fun V => by
    rw [← Finset.union_sdiff_of_subset hSubBC, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
  rw [integral_mul_of_disjoint_linkDeps E4
    (f := fun V => F (extendBoxSUN B.lo V) * ∏ p ∈ C₀, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p))
    (g := fun V => ∏ p ∈ S', plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p))
    (fun V₁ V₂ hUV => by
      have hExt : ∀ e ∈ B_e ∪ plaqSetEdgesZ4 C₀, extendBoxSUN B.lo V₁ e = extendBoxSUN B.lo V₂ e := fun e he => by
        rcases (Finset.mem_union.mp he).elim (plaqSetEdgesZ4_in_box hP e) (plaqSetEdgesZ4_in_box (hSubBC.trans hSU) e) with ⟨e4, rfl⟩
        rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV e4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rw [hF.dep _ _ fun e he => hExt e (Finset.mem_union_left _ he)]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β)
        (plaqHolSUNZ4_eq_of_eq_on_edges fun e he => hExt e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
    (fun V₁ V₂ hUV => Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β) (by
      rcases Finset.mem_map.mp (hS'U hp) with ⟨p4, _, rfl⟩; rw [plaqHolSUNZ4_extendBoxSUN, plaqHolSUNZ4_extendBoxSUN]
      refine plaqHol4D_eq_of_eq_on_edges fun e he => hUV e fun hMem => Finset.disjoint_left.mp hEdgeDisj
        (Finset.mem_filter.mp hMem).2 (Finset.mem_biUnion.mpr ⟨embedPlaqZ4 B.lo p4, hp, by rw [embedPlaqZ4_edges]; exact Finset.mem_map_of_mem _ he⟩)))]
  rw [obsClusterIntSUNZ4_eq_box_integral hF hP β (hSubBC.trans hSU)]

/-- **Exact Ambient `ℤ⁴` Boundary-Cluster / Polymer-Ratio Representation** for any bounded local
observable `F` supported on `P ⊆ boxPlaqsZ4 B.lo B.L`. -/
theorem obsExpectBulkSUN_eq_polymer_sum {N : ℕ} {B : BoxZ4} {P : Finset PlaqZ4}
    {F : (LinkZ4 → CompactSU N) → ℝ} (hF : IsLocalPlaqObs N P F)
    (hP : P ⊆ boxPlaqsZ4 B.lo B.L) (β : ℝ) :
    ((obsExpectBulkSUN N B P F β : ℝ) : ℂ) =
      ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqSetEdgesZ4 P),
        (obsClusterIntSUNZ4 N (plaqSetEdgesZ4 P) F β C₀ : ℂ) * polyRatioZ4 N B (plaqSetEdgesZ4 P) C₀ β := by
  classical
  set U := boxPlaqsZ4 B.lo B.L; set B_e := plaqSetEdgesZ4 P; set Λ := boxPolymersSU2 B.lo B.L
  obtain ⟨toΓ, hMemΓ, hLeftΓ, hRightΓ⟩ := componentsZ4_bij U
  have hMemBC : ∀ S x, x ∈ bdryCompZ4 B_e S ↔ x ∈ S ∧ reachInZ4 B_e S x := fun S x => by unfold bdryCompZ4; simp
  have hSubBC : ∀ S, bdryCompZ4 B_e S ⊆ S := fun S _ hx => (hMemBC S _).mp hx |>.1
  have hNumReal : (∫ V, F (extendBoxSUN B.lo V) * boltzmann4D N β V ∂(μConfig4D N B.L)) =
      (linkPartition N β) ^ U.card * ∑ C₀ ∈ bdryClustersZ4 U B_e, obsClusterIntSUNZ4 N B_e F β C₀ *
        ∑ Γ ∈ (Λ \ forbiddenPolymersZ4 Λ B_e C₀).powerset.filter (IsCompatible incompatSU2Z4),
          ∏ γ ∈ Γ, polymerActivitySUNZ4 N β γ.plaqs := by
    simp_rw [show ∀ V : Config4D N B.L, F (extendBoxSUN B.lo V) * boltzmann4D N β V = (linkPartition N β) ^ U.card *
        ∑ S ∈ U.powerset, F (extendBoxSUN B.lo V) * ∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p) from fun V => by
        rw [boltzmann4D_eq_sum_boxPlaqsZ4_suN N B.lo B.L β V, mul_left_comm, Finset.mul_sum]]
    rw [integral_const_mul, integral_finsetSum U.powerset
      (f := fun S V => F (extendBoxSUN B.lo V) * ∏ p ∈ S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN B.lo V) p))
      fun S _ => integrable_of_continuous_config4D ((hF.cont_box B.lo B.L).mul (continuous_finsetProd S fun p _ =>
        (continuous_plaqPerturb N β).comp (continuous_plaqHolSUNZ4_extendBoxSUN B.lo p)))]
    refine congrArg (_ * ·) ?_; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (s := bdryClustersZ4 U B_e)
      (t := fun C₀ => (Λ \ forbiddenPolymersZ4 Λ B_e C₀).powerset.filter (IsCompatible incompatSU2Z4))
      (f := fun x => obsClusterIntSUNZ4 N B_e F β x.1 * ∏ γ ∈ x.2, polymerActivitySUNZ4 N β γ.plaqs)]
    refine Finset.sum_nbij' (fun S => ⟨bdryCompZ4 B_e S, toΓ (S \ bdryCompZ4 B_e S)⟩)
      (fun x => x.1 ∪ x.2.biUnion PolymerSU2Z4.plaqs) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have hS' : S \ bdryCompZ4 B_e S ∈ U.powerset := Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS))
      have hM := hMemΓ _ hS'; rw [Finset.mem_filter, Finset.mem_powerset] at hM; rcases hM with ⟨hSub, hComp⟩
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨bdryCompZ4_mem_bdryClusters B_e (Finset.mem_powerset.mp hS), fun γ hγ => Finset.mem_sdiff.mpr ⟨hSub hγ, fun hForb => ?_⟩, hComp⟩
      rcases mem_forbiddenPolymersZ4_iff.mp hForb with ⟨_, p, hpγ, hTouch⟩
      have hpS' : p ∈ S \ bdryCompZ4 B_e S := by rw [← hLeftΓ _ hS']; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
      rcases hTouch with ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩
      · exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC S p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · rcases (hMemBC S q).mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC S p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, sharesLinkZ4_symm hSh⟩⟩)
    · rintro ⟨C₀, Γ⟩ hx; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
      exact Finset.mem_powerset.mpr (Finset.union_subset (mem_bdryClustersZ4_iff.mp hx.1).1
        (Finset.biUnion_subset.mpr fun γ hγ => mem_boxPolymersSU2_iff.mp (Finset.mem_sdiff.mp (hx.2.1 hγ)).1))
    · intro S hS; rw [hLeftΓ _ (Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS)))]; exact Finset.union_sdiff_of_subset (hSubBC S)
    · rintro ⟨C₀, Γ⟩ hx; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx; rcases hx with ⟨hC₀, hSub, hComp⟩
      obtain ⟨hBC, hDisj⟩ := bdryCompZ4_union_eq hC₀
        (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (mem_forbiddenPolymersZ4_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
        (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (mem_forbiddenPolymersZ4_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
      refine Sigma.ext hBC (heq_of_eq ?_)
      change toΓ ((C₀ ∪ Γ.biUnion PolymerSU2Z4.plaqs) \ bdryCompZ4 B_e (C₀ ∪ Γ.biUnion PolymerSU2Z4.plaqs)) = Γ
      rw [hBC, Finset.union_sdiff_cancel_left hDisj]
      exact (congrArg toΓ (by ext p; simp only [Finset.mem_biUnion])).trans
        (hRightΓ Γ (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨fun γ hγ => mem_polymersSU2In_iff.mpr (mem_boxPolymersSU2_iff.mp (Finset.mem_sdiff.mp (hSub hγ)).1), hComp⟩))
    · intro S hS; rw [integral_obs_prod_factor_suN hF hP β (Finset.mem_powerset.mp hS)]
      have hS' : S \ bdryCompZ4 B_e S ∈ U.powerset := Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS))
      have hMS' := hMemΓ _ hS'; rw [Finset.mem_filter, Finset.mem_powerset] at hMS'
      have hAct := integral_prod_plaqPerturbSUN_z4 (N := N) B.lo β hMS'.1 hMS'.2; rw [hLeftΓ _ hS'] at hAct
      exact congrArg (_ * ·) hAct
  have hc0ne : ((linkPartition N β : ℝ) : ℂ) ^ U.card ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (linkPartition_pos N β).ne')
  have hNumC : ((∫ V, F (extendBoxSUN B.lo V) * boltzmann4D N β V ∂(μConfig4D N B.L) : ℝ) : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ U.card * ∑ C₀ ∈ bdryClustersZ4 U B_e, (obsClusterIntSUNZ4 N B_e F β C₀ : ℂ) *
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (Λ \ forbiddenPolymersZ4 Λ B_e C₀) := by
    rw [hNumReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun C₀ _ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_sum, polymerZ]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun Γ _ => by rw [Complex.ofReal_prod]; rfl)
  rw [obsExpectBulkSUN, if_pos hP, Complex.ofReal_div, hNumC, partitionFn4D_eq_polymerZ_suN_z4 N B.lo B.L β,
    mul_div_mul_left _ _ hc0ne, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-! ### 2. Geometric Tail Bound, Plaquette-Set Margin & Boundary-Sensitivity Decay -/

/-- Geometric tail bound over boundary clusters of size `≥ d` in the Kotecký–Preiss window
`84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`. -/
theorem bdryClustersZ4_obs_tail_sum_le {N : ℕ} (B : BoxZ4) {P : Finset PlaqZ4}
    {F : (LinkZ4 → CompactSU N) → ℝ} (hF : IsLocalPlaqObs N P F) (d : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqSetEdgesZ4 P)).filter (fun C₀ => d ≤ C₀.card),
      ‖(obsClusterIntSUNZ4 N (plaqSetEdgesZ4 P) F β C₀ : ℂ) * polyRatioZ4 N B (plaqSetEdgesZ4 P) C₀ β‖ ≤
      2 * ((2 : ℝ) ^ (6 * (plaqSetEdgesZ4 P).card) * Real.exp ((plaqSetEdgesZ4 P).card : ℝ)) *
        ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ d := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set B_e := plaqSetEdgesZ4 P; set F_p := B_e.biUnion incidentPlaqsZ4; set U := boxPlaqsZ4 B.lo B.L; set M := U.card
  set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1); have hu₁0 : 0 ≤ u₁ := mul_nonneg (by positivity) he2β
  have hu₁Half : u₁ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have : u₁ ≤ (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1) := by
      simp only [u₁]; rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  have hFcard : F_p.card ≤ 6 * B_e.card :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqsZ4_le_six e)).trans (by simp; omega)
  have hSubFC : (bdryClustersZ4 U B_e).filter (fun C₀ => d ≤ C₀.card) ⊆
      (Finset.Icc d M).biUnion (fun m => frontierClustersZ4 U F_p m) := fun C₀ hC₀ => by
    rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hd⟩; rcases mem_bdryClustersZ4_iff.mp hBC with ⟨hSubU, hReach⟩
    exact Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hd, Finset.card_le_card hSubU⟩,
      mem_frontierClustersZ4_iff.mpr ⟨hSubU, rfl, fun q hq =>
        let ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩ := hReach q hq
        ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqsZ4_of_mem_edges hep⟩, hpq⟩⟩⟩
  have hDisjM : Set.PairwiseDisjoint (Finset.Icc d M : Set ℕ) (fun m => frontierClustersZ4 U F_p m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((mem_frontierClustersZ4_iff.mp h1).2.1.symm.trans (mem_frontierClustersZ4_iff.mp h2).2.1)
  calc _ ≤ ∑ C₀ ∈ (bdryClustersZ4 U B_e).filter (fun C₀ => d ≤ C₀.card),
            (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) :=
        Finset.sum_le_sum fun C₀ _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (abs_obsClusterIntSUNZ4_le hF hβ C₀)
            (forbidden_ratio_le_exp_suN_z4 N U B_e C₀ hβ hSmall3) (norm_nonneg _) (pow_nonneg he2β _)
    _ ≤ ∑ C₀ ∈ (Finset.Icc d M).biUnion (fun m => frontierClustersZ4 U F_p m),
          (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubFC fun _ _ _ => mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)
    _ = ∑ m ∈ Finset.Icc d M, ∑ C₀ ∈ frontierClustersZ4 U F_p m,
          (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) := Finset.sum_biUnion hDisjM
    _ ≤ ∑ m ∈ Finset.Icc d M, ((2 : ℝ) ^ (6 * B_e.card) * Real.exp (B_e.card : ℝ)) * u₁ ^ m := Finset.sum_le_sum fun m _ => by
        calc ∑ C₀ ∈ frontierClustersZ4 U F_p m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ))
            = ((frontierClustersZ4 U F_p m).card : ℝ) * (Real.exp (B_e.card : ℝ) * (Real.exp 1 * (Real.exp (2 * β) - 1)) ^ m) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
              rw [(mem_frontierClustersZ4_iff.mp hC₀).2.1, Real.exp_add, mul_pow, ← Real.exp_nat_mul, mul_one]; ring
          _ ≤ ((2 : ℝ) ^ (6 * B_e.card) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp (B_e.card : ℝ) * (Real.exp 1 * (Real.exp (2 * β) - 1)) ^ m) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (mul_nonneg (Real.exp_nonneg _) he2β) m))
              exact (show ((frontierClustersZ4 U F_p m).card : ℝ) ≤ (2 : ℝ) ^ F_p.card * ((2 : ℝ) ^ 20) ^ m by
                exact_mod_cast card_frontierClustersZ4_le U m F_p).trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hFcard) (by positivity))
          _ = ((2 : ℝ) ^ (6 * B_e.card) * Real.exp (B_e.card : ℝ)) * u₁ ^ m := by
              rw [show ((2 : ℝ) ^ (6 * B_e.card) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp (B_e.card : ℝ) * (Real.exp 1 * (Real.exp (2 * β) - 1)) ^ m) =
                ((2 : ℝ) ^ (6 * B_e.card) * Real.exp (B_e.card : ℝ)) * (((2 : ℝ) ^ 20) ^ m * (Real.exp 1 * (Real.exp (2 * β) - 1)) ^ m) by ring,
                ← mul_pow]; congr 2; simp only [u₁]; ring
    _ = ((2 : ℝ) ^ (6 * B_e.card) * Real.exp (B_e.card : ℝ)) * ∑ m ∈ Finset.Icc d M, u₁ ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 : ℝ) ^ (6 * B_e.card) * Real.exp (B_e.card : ℝ)) * (u₁ ^ d / (1 - u₁)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Icc_le hu₁0 (by linarith) d M) (by positivity)
    _ ≤ 2 * ((2 : ℝ) ^ (6 * B_e.card) * Real.exp (B_e.card : ℝ)) * u₁ ^ d := by
        have : u₁ ^ d / (1 - u₁) ≤ 2 * u₁ ^ d := by rw [div_le_iff₀ (by linarith : 0 < 1 - u₁)]; nlinarith [pow_nonneg hu₁0 d]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (6 * B_e.card) * Real.exp (B_e.card : ℝ) by positivity]

/-- Every plaquette in `P` sits at signed margin `≥ d` from all 8 boundary hyperplanes of `B`. -/
def PlaqSetHasMargin (B : BoxZ4) (P : Finset PlaqZ4) (d : ℕ) : Prop := ∀ p ∈ P, (d : ℤ) ≤ plaqMarginBox B.lo B.L p
lemma plaqSet_subset_boxPlaqs_of_margin {B : BoxZ4} {P : Finset PlaqZ4} {d : ℕ} (hM : PlaqSetHasMargin B P d) :
    P ⊆ boxPlaqsZ4 B.lo B.L := fun p hp => mem_boxPlaqsZ4_iff_margin_nonneg.mpr (le_trans (Nat.cast_nonneg d) (hM p hp))
lemma plaqSetHasMargin_mono {B : BoxZ4} {P : Finset PlaqZ4} {d d' : ℕ} (hd : d' ≤ d) (hM : PlaqSetHasMargin B P d) :
    PlaqSetHasMargin B P d' := fun p hp => le_trans (by exact_mod_cast hd) (hM p hp)
lemma plaqSetHasMargin_of_boxSubset {B₁ B₂ : BoxZ4} {P : Finset PlaqZ4} {d : ℕ}
    (hSub : BoxSubset B₁.lo B₁.L B₂.lo B₂.L) (hM : PlaqSetHasMargin B₁ P d) : PlaqSetHasMargin B₂ P d :=
  fun p hp => le_plaqMarginBox_iff.mpr fun ρ => by have h1 := le_plaqMarginBox_iff.mp (hM p hp) ρ; have hb := hSub ρ; exact ⟨by omega, by omega⟩

private lemma plaqMarginBox_le_of_reach_in_local (lo : SiteZ4) (L : Fin 4 → ℕ) :
    ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4}, S.card = n → p ∈ S → Relation.ReflTransGen (adjInZ4 S) p q →
      plaqMarginBox lo L p ≤ plaqMarginBox lo L q + ((n - 1 : ℕ) : ℤ) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 S) p b → b ≠ p →
        ∃ r ∈ S.erase p, sharesLinkZ4 p r ∧ Relation.ReflTransGen (adjInZ4 (S.erase p)) r b := by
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
    have := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq; have := plaqMarginBox_le_add_one_of_sharesLink lo L hpr; omega

lemma plaqMarginBox_of_mem_plaqSetEdges {B : BoxZ4} {P : Finset PlaqZ4} {d : ℕ} (hM : PlaqSetHasMargin B P d)
    {e : LinkZ4} (he : e ∈ plaqSetEdgesZ4 P) {q : PlaqZ4} (heq : e ∈ plaqEdgesZ4 q) : (d : ℤ) - 1 ≤ plaqMarginBox B.lo B.L q := by
  rcases Finset.mem_biUnion.mp he with ⟨p, hpP, hep⟩; have := hM p hpP; have := plaqMarginBox_le_add_one_of_sharesLink B.lo B.L ⟨e, hep, heq⟩; omega

lemma bdryCluster_margin_of_plaqSet_card_le {B B₂ : BoxZ4} {P : Finset PlaqZ4} {d M : ℕ} (hM : PlaqSetHasMargin B P d)
    {C₀ : Finset PlaqZ4} (hC₀ : C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 B₂.lo B₂.L) (plaqSetEdgesZ4 P)) (hCard : C₀.card ≤ M) :
    ∀ q ∈ C₀, (d : ℤ) - (M : ℤ) ≤ plaqMarginBox B.lo B.L q := fun q hq => by
  rcases (mem_bdryClustersZ4_iff.mp hC₀).2 q hq with ⟨p, hp, ⟨e, heB, hep⟩, hPath⟩
  have := plaqMarginBox_of_mem_plaqSetEdges hM heB hep; have := plaqMarginBox_le_of_reach_in_local B.lo B.L C₀.card C₀ rfl hp hPath
  have : 1 ≤ C₀.card := Finset.card_pos.mpr ⟨q, hq⟩; omega

def refBoxPlaqSet (P : Finset PlaqZ4) (M : ℕ) : BoxZ4 :=
  centeredBox ((P.sup fun p => (Finset.univ : Finset (Fin 4)).sup fun ρ => (p.2 ρ).natAbs) + 1 + M)
lemma centeredBox_plaqSetHasMargin (P : Finset PlaqZ4) (d : ℕ) : ∃ K : ℕ, ∀ n ≥ K, PlaqSetHasMargin (centeredBox n) P d := by
  let K : ℕ := (P.sup fun p => (Finset.univ : Finset (Fin 4)).sup fun ρ => (p.2 ρ).natAbs) + 1 + d
  refine ⟨K, fun n hn p hp => le_plaqMarginBox_iff.mpr fun ρ => ?_⟩
  have h1 := Finset.le_sup (f := fun r : Fin 4 => (p.2 r).natAbs) (Finset.mem_univ ρ)
  have h2 := Finset.le_sup (f := fun q : PlaqZ4 => (Finset.univ : Finset (Fin 4)).sup fun r => (q.2 r).natAbs) hp
  simp only [centeredBox, plaqLowerCoord, plaqUpperCoord]; split_ifs <;> omega
lemma refBoxPlaqSet_hasMargin (P : Finset PlaqZ4) (M : ℕ) : PlaqSetHasMargin (refBoxPlaqSet P M) P M := by
  intro p hp; refine le_plaqMarginBox_iff.mpr fun ρ => ?_
  have h1 := Finset.le_sup (f := fun r : Fin 4 => (p.2 r).natAbs) (Finset.mem_univ ρ)
  have h2 := Finset.le_sup (f := fun q : PlaqZ4 => (Finset.univ : Finset (Fin 4)).sup fun r => (q.2 r).natAbs) hp
  simp only [refBoxPlaqSet, centeredBox, plaqLowerCoord, plaqUpperCoord]; split_ifs <;> omega
def smallBdryClustersPlaqSet (P : Finset PlaqZ4) (M : ℕ) : Finset (Finset PlaqZ4) := by
  classical exact (bdryClustersZ4 (boxPlaqsZ4 (refBoxPlaqSet P M).lo (refBoxPlaqSet P M).L) (plaqSetEdgesZ4 P)).filter (fun S => S.card ≤ M)
lemma smallBdryClustersPlaqSet_eq {B : BoxZ4} {P : Finset PlaqZ4} {M : ℕ} (hM : PlaqSetHasMargin B P M) :
    (bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqSetEdgesZ4 P)).filter (fun S => S.card ≤ M) = smallBdryClustersPlaqSet P M := by
  classical ext C₀; simp only [smallBdryClustersPlaqSet, Finset.mem_filter, mem_bdryClustersZ4_iff]; constructor
  · rintro ⟨⟨hSub, hReach⟩, hCard⟩; refine ⟨⟨fun q hq => mem_boxPlaqsZ4_iff_margin_nonneg.mpr ?_, hReach⟩, hCard⟩
    have := bdryCluster_margin_of_plaqSet_card_le (refBoxPlaqSet_hasMargin P M) (mem_bdryClustersZ4_iff.mpr ⟨hSub, hReach⟩) hCard q hq; omega
  · rintro ⟨⟨hSub, hReach⟩, hCard⟩; refine ⟨⟨fun q hq => mem_boxPlaqsZ4_iff_margin_nonneg.mpr ?_, hReach⟩, hCard⟩
    have := bdryCluster_margin_of_plaqSet_card_le hM (mem_bdryClustersZ4_iff.mpr ⟨hSub, hReach⟩) hCard q hq; omega
private lemma exp_sub_one_le_mul_exp_local (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma forbidden_ratio_diff_piece1_plaqSet (N : ℕ) {B₁ B₂ : BoxZ4} {B_e : Finset LinkZ4}
    {C₀ : Finset PlaqZ4} {D : ℕ} (hSubBox : BoxSubset B₁.lo B₁.L B₂.lo B₂.L) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1)
    (hPolyMargin : ∀ γ ∈ forbiddenPolymersZ4 (boxPolymersSU2 B₂.lo B₂.L) B_e C₀,
      (D : ℤ) ≤ polyMarginBox B₁.lo B₁.L γ + (γ.plaqs.card : ℤ)) :
    let A := boxPolymersSU2 B₁.lo B₁.L; let B := boxPolymersSU2 B₂.lo B₂.L
    let TA := forbiddenPolymersZ4 A B_e C₀; let TB := forbiddenPolymersZ4 B B_e C₀
    ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TB) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B -
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B‖ ≤
      ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ)) := by
  classical
  intro A B TA TB; set E := TB \ A; set K : ℝ := (B_e.card : ℝ) + (C₀.card : ℝ)
  have hAB : A ⊆ B := boxPolymersSU2_mono hSubBox; have hTAsubA : TA ⊆ A := forbiddenPolymersZ4_subset A B_e C₀
  have hUnionT : TA ∪ E = TB := by
    ext γ; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, mem_forbiddenPolymersZ4_iff]
    exact ⟨fun h => h.elim (fun ⟨hA, hT⟩ => ⟨hAB hA, hT⟩) (fun ⟨hB, _⟩ => hB), fun ⟨hB, hT⟩ => if hA : γ ∈ A then Or.inl ⟨hA, hT⟩ else Or.inr ⟨⟨hB, hT⟩, hA⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun γ hγ => Finset.mem_sdiff.mpr ⟨(mem_forbiddenPolymersZ4_iff.mp (Finset.mem_sdiff.mp hγ).1).1, fun hTA => (Finset.mem_sdiff.mp hγ).2 (hTAsubA hTA)⟩
  have hKPB := (koteckyPreissDecayCond_suN_z4 N (boxPlaqsZ4 B₂.lo B₂.L) hβ hSmall3).toKoteckyPreissCond
  have hSumTB : ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ K := sum_forbiddenPolymersSUNZ4_le N (boxPlaqsZ4 B₂.lo B₂.L) B_e C₀ hβ hSmall3
  have hEq : B \ TB = (B \ TA) \ E := by
    rw [← hUnionT]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
  have hneBTA := polymerZ_ne_zero incompatSU2Z4_refl incompatSU2Z4_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
  set zBTB := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TB); set zBTA := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA)
  set zB := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B
  rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
    show zBTB = polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) ((B \ TA) \ E) by simp only [zBTB, hEq]]
  have hR1 := polymerZ_sdiff_ratio_le incompatSU2Z4_refl incompatSU2Z4_symm hKPB (hTAsubA.trans hAB)
  have hR2 := (polymerZ_sdiff_ratio_sub_one_le incompatSU2Z4_refl incompatSU2Z4_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans (exp_sub_one_le_mul_exp_local _)
  have hSumE : ∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) ≤ K * Real.exp (-(D : ℝ)) := by
    calc _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
          have hZero := polyDistBox_eq_zero_of_not_mem B₁.lo B₁.L (Finset.mem_sdiff.mp hγ).2; have hPM := hPolyMargin γ (Finset.mem_sdiff.mp hγ).1
          have hCardGe : D ≤ γ.plaqs.card := by unfold polyDistBox at hZero; omega
          have hExpLe : Real.exp (aSU2 γ) ≤ Real.exp (-(D : ℝ)) * Real.exp (aSU2 γ + bSU2 γ) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold bSU2
            have : (D : ℝ) ≤ (γ.plaqs.card : ℝ) := by exact_mod_cast hCardGe
            linarith
          exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
      _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ ≤ K * Real.exp (-(D : ℝ)) := by nlinarith [Real.exp_pos (-(D : ℝ))]
  have hExpTB : Real.exp (∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
      Real.exp (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) ≤ Real.exp K := by
    rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]
    exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
  have hA : (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) *
      (Real.exp (∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) * Real.exp (∑ γ ∈ E, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ))) ≤
      (K * Real.exp (-(D : ℝ))) * Real.exp K :=
    mul_le_mul hSumE hExpTB (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_nonneg _))
  exact (mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)).trans (by linarith)

/-- Exponential boundary-sensitivity decay of `polyRatioZ4` for any finite plaquette set `P` and
cluster `C₀ ∈ smallBdryClustersPlaqSet P M` at margin `M + D`. -/
theorem forbidden_ratio_diff_le_margin_plaqSet (N : ℕ) {B₁ B₂ : BoxZ4} {P : Finset PlaqZ4} {M D : ℕ}
    (hSubBox : BoxSubset B₁.lo B₁.L B₂.lo B₂.L) (hM : PlaqSetHasMargin B₁ P (M + D))
    {C₀ : Finset PlaqZ4} (hC₀ : C₀ ∈ smallBdryClustersPlaqSet P M) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ‖polyRatioZ4 N B₂ (plaqSetEdgesZ4 P) C₀ β - polyRatioZ4 N B₁ (plaqSetEdgesZ4 P) C₀ β‖ ≤
      3 * (((plaqSetEdgesZ4 P).card : ℝ) + (C₀.card : ℝ)) *
        Real.exp (((plaqSetEdgesZ4 P).card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ)) := by
  classical
  set B_e := plaqSetEdgesZ4 P; set A := boxPolymersSU2 B₁.lo B₁.L; set B := boxPolymersSU2 B₂.lo B₂.L
  set TA := forbiddenPolymersZ4 A B_e C₀; set TB := forbiddenPolymersZ4 B B_e C₀; set K : ℝ := (B_e.card : ℝ) + (C₀.card : ℝ)
  have hAB : A ⊆ B := boxPolymersSU2_mono hSubBox; have hTAsubA : TA ⊆ A := forbiddenPolymersZ4_subset A B_e C₀
  have hTATB : TA ⊆ TB := fun γ hγ => mem_forbiddenPolymersZ4_iff.mpr ⟨hAB (mem_forbiddenPolymersZ4_iff.mp hγ).1, (mem_forbiddenPolymersZ4_iff.mp hγ).2⟩
  have hDecB := koteckyPreissDecayCond_suN_z4 N (boxPlaqsZ4 B₂.lo B₂.L) hβ hSmall3
  have hSumTB : ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ K := sum_forbiddenPolymersSUNZ4_le N (boxPlaqsZ4 B₂.lo B₂.L) B_e C₀ hβ hSmall3
  have hSumTAx : ∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
      ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
  have hC₀Mem : C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 (refBoxPlaqSet P M).lo (refBoxPlaqSet P M).L) B_e ∧ C₀.card ≤ M := by simpa [smallBdryClustersPlaqSet] using hC₀
  have hPolyMargin : ∀ γ ∈ TB, (D : ℤ) ≤ polyMarginBox B₁.lo B₁.L γ + (γ.plaqs.card : ℤ) := fun γ hγ => by
    rcases (mem_forbiddenPolymersZ4_iff.mp hγ).2 with ⟨p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · have hpM : (D : ℤ) - 1 ≤ plaqMarginBox B₁.lo B₁.L p := by have := plaqMarginBox_of_mem_plaqSetEdges hM heB hep; omega
      rw [← sub_le_iff_le_add]; change _ ≤ γ.plaqs.inf' γ.nonempty (plaqMarginBox B₁.lo B₁.L); rw [Finset.le_inf'_iff]; intro r hr
      have := plaqMarginBox_le_of_reach_in_local B₁.lo B₁.L γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
      have : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty; omega
    · have hqM : (D : ℤ) ≤ plaqMarginBox B₁.lo B₁.L q := by have := bdryCluster_margin_of_plaqSet_card_le hM hC₀Mem.1 hC₀Mem.2 q hqC; omega
      have hpM : (D : ℤ) - 1 ≤ plaqMarginBox B₁.lo B₁.L p := by have := plaqMarginBox_le_add_one_of_sharesLink B₁.lo B₁.L (sharesLinkZ4_symm hSh); omega
      rw [← sub_le_iff_le_add]; change _ ≤ γ.plaqs.inf' γ.nonempty (plaqMarginBox B₁.lo B₁.L); rw [Finset.le_inf'_iff]; intro r hr
      have := plaqMarginBox_le_of_reach_in_local B₁.lo B₁.L γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
      have : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty; omega
  have hPiece1 := forbidden_ratio_diff_piece1_plaqSet N hSubBox hβ hSmall3 hPolyMargin
  have hPiece2 : ‖polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B -
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (A \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) A‖ ≤
      2 * K * Real.exp K * Real.exp (-(D : ℝ)) := by
    have hMet := polymerRatio_diff_le_metric incompatSU2Z4_refl incompatSU2Z4_symm
      (size := fun γ => γ.plaqs.card) (dist := polyDistBox B₁.lo B₁.L) (δ := 1) (by norm_num)
      hAB hTAsubA hDecB (fun γ _ => Finset.card_pos.mpr γ.nonempty) (fun γ _ => by unfold aSU2 bSU2; linarith)
      (fun γ hγ => polyDistBox_eq_zero_of_not_mem B₁.lo B₁.L (Finset.mem_sdiff.mp hγ).2) (fun γ _ γ' _ hInc => polyDistBox_tri B₁.lo B₁.L hInc)
    have hSumW : ∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) * (1 + aSU2 γ) *
        Real.exp (-(1 : ℝ) * (polyDistBox B₁.lo B₁.L γ : ℝ)) ≤ K * Real.exp (-(D : ℝ)) := by
      calc _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TA, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hPM := hPolyMargin γ (hTATB hγ); have hD : D ≤ polyDistBox B₁.lo B₁.L γ + γ.plaqs.card := by unfold polyDistBox; omega
            have h1 : (1 + aSU2 γ) * Real.exp (-(1 : ℝ) * (polyDistBox B₁.lo B₁.L γ : ℝ)) ≤ Real.exp (-(D : ℝ)) * Real.exp (bSU2 γ) := by
              have hle : aSU2 γ + -(1 : ℝ) * (polyDistBox B₁.lo B₁.L γ : ℝ) ≤ -(D : ℝ) + bSU2 γ := by
                unfold aSU2 bSU2
                have : (D : ℝ) ≤ (polyDistBox B₁.lo B₁.L γ : ℝ) + (γ.plaqs.card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (aSU2 γ)] : 1 + aSU2 γ ≤ Real.exp (aSU2 γ))
                (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) * ((1 + aSU2 γ) * Real.exp (-(1 : ℝ) * (polyDistBox B₁.lo B₁.L γ : ℝ))) := by ring
              _ ≤ ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) * (Real.exp (-(D : ℝ)) * Real.exp (bSU2 γ)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(D : ℝ)) * (‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(D : ℝ)) * ∑ γ ∈ TB, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ K * Real.exp (-(D : ℝ)) := by nlinarith [Real.exp_pos (-(D : ℝ))]
    have hK0 : 0 ≤ K := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) (Real.exp_le_exp.mpr hSumTAx)
      (Real.exp_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hK0 (Real.exp_nonneg _))))).trans_eq (by ring)
  set x := polyRatioZ4 N B₂ B_e C₀ β; set y := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (B \ TA) / polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) B
  set w := polyRatioZ4 N B₁ B_e C₀ β
  have hP1 : ‖x - y‖ ≤ K * Real.exp K * Real.exp (-(D : ℝ)) := hPiece1
  have hP2 : ‖y - w‖ ≤ 2 * K * Real.exp K * Real.exp (-(D : ℝ)) := hPiece2
  have hTri : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by rw [show x - w = (x - y) + (y - w) by ring]; exact norm_add_le _ _
  linarith

/-! ### 3. Nested-Box Comparison, Bulk Limit & Arbitrary Exhaustion Independence -/

def obsHeadConstSUN (N : ℕ) (P : Finset PlaqZ4) (F : (LinkZ4 → CompactSU N) → ℝ) (M : ℕ) (β : ℝ) : ℝ :=
  ∑ C₀ ∈ smallBdryClustersPlaqSet P M, |obsClusterIntSUNZ4 N (plaqSetEdgesZ4 P) F β C₀| *
    (3 * (((plaqSetEdgesZ4 P).card : ℝ) + (C₀.card : ℝ)) * Real.exp (((plaqSetEdgesZ4 P).card : ℝ) + (C₀.card : ℝ)))

/-- General nested-box comparison bound for `obsExpectBulkSUN` at margin `M + D`. -/
theorem obsExpectBulkSUN_diff_le_of_margin {N : ℕ} {B₁ B₂ : BoxZ4} {P : Finset PlaqZ4}
    {F : (LinkZ4 → CompactSU N) → ℝ} (hF : IsLocalPlaqObs N P F) {M D : ℕ}
    (hSubBox : BoxSubset B₁.lo B₁.L B₂.lo B₂.L) (hM : PlaqSetHasMargin B₁ P (M + D))
    {β : ℝ} (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    |obsExpectBulkSUN N B₂ P F β - obsExpectBulkSUN N B₁ P F β| ≤
      obsHeadConstSUN N P F M β * Real.exp (-(D : ℝ)) +
        4 * ((2 : ℝ) ^ (6 * (plaqSetEdgesZ4 P).card) * Real.exp ((plaqSetEdgesZ4 P).card : ℝ)) *
          ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) := by
  classical
  have hM1 : PlaqSetHasMargin B₁ P M := plaqSetHasMargin_mono (Nat.le_add_right M D) hM
  have hM2 : PlaqSetHasMargin B₂ P M := plaqSetHasMargin_of_boxSubset hSubBox hM1
  set B_e := plaqSetEdgesZ4 P
  let term (B : BoxZ4) (C₀ : Finset PlaqZ4) : ℂ := (obsClusterIntSUNZ4 N B_e F β C₀ : ℂ) * polyRatioZ4 N B B_e C₀ β
  have hSplit : ∀ (B : BoxZ4), PlaqSetHasMargin B P M →
      ((obsExpectBulkSUN N B P F β : ℝ) : ℂ) = (∑ C₀ ∈ smallBdryClustersPlaqSet P M, term B C₀) +
        ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) B_e).filter (fun S => M + 1 ≤ S.card), term B C₀ := fun B hMB => by
    rw [obsExpectBulkSUN_eq_polymer_sum hF (plaqSet_subset_boxPlaqs_of_margin hMB) β,
      ← Finset.sum_filter_add_sum_filter_not (bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) B_e) (fun S => S.card ≤ M), smallBdryClustersPlaqSet_eq hMB]
    congr 1; refine Finset.sum_congr (by ext S; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega) fun _ _ => rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hSplit B₂ hM2, hSplit B₁ hM1]
  set H₂ := ∑ C₀ ∈ smallBdryClustersPlaqSet P M, term B₂ C₀; set H₁ := ∑ C₀ ∈ smallBdryClustersPlaqSet P M, term B₁ C₀
  set T₂ := ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 B₂.lo B₂.L) B_e).filter (fun S => M + 1 ≤ S.card), term B₂ C₀
  set T₁ := ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 B₁.lo B₁.L) B_e).filter (fun S => M + 1 ≤ S.card), term B₁ C₀
  have hT₂ := (norm_sum_le _ _).trans (bdryClustersZ4_obs_tail_sum_le B₂ hF (M + 1) hβ hSmall3)
  have hT₁ := (norm_sum_le _ _).trans (bdryClustersZ4_obs_tail_sum_le B₁ hF (M + 1) hβ hSmall3)
  have hH : ‖H₂ - H₁‖ ≤ obsHeadConstSUN N P F M β * Real.exp (-(D : ℝ)) := by
    rw [show H₂ - H₁ = ∑ C₀ ∈ smallBdryClustersPlaqSet P M, (term B₂ C₀ - term B₁ C₀) by simp only [H₂, H₁, Finset.sum_sub_distrib]]
    calc _ ≤ ∑ C₀ ∈ smallBdryClustersPlaqSet P M, ‖term B₂ C₀ - term B₁ C₀‖ := norm_sum_le _ _
      _ ≤ ∑ C₀ ∈ smallBdryClustersPlaqSet P M, |obsClusterIntSUNZ4 N B_e F β C₀| *
            (3 * ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp ((B_e.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(D : ℝ))) :=
          Finset.sum_le_sum fun C₀ hC₀ => by
            simp only [term, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (forbidden_ratio_diff_le_margin_plaqSet N hSubBox hM hC₀ hβ hSmall3) (abs_nonneg _)
      _ = obsHeadConstSUN N P F M β * Real.exp (-(D : ℝ)) := by unfold obsHeadConstSUN; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [show H₂ + T₂ - (H₁ + T₁) = (H₂ - H₁) + T₂ - T₁ by ring]
  have hTri : ‖(H₂ - H₁) + T₂ - T₁‖ ≤ ‖H₂ - H₁‖ + ‖T₂‖ + ‖T₁‖ := (norm_sub_le _ _).trans (by linarith [norm_add_le (H₂ - H₁) T₂])
  linarith

private lemma exists_MD_of_eps_obs (N : ℕ) (P : Finset PlaqZ4) (F : (LinkZ4 → CompactSU N) → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ M D : ℕ, 4 * ((2 : ℝ) ^ (6 * (plaqSetEdgesZ4 P).card) * Real.exp ((plaqSetEdgesZ4 P).card : ℝ)) *
        ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ (M + 1) < ε / 2 ∧
      obsHeadConstSUN N P F M β * Real.exp (-(D : ℝ)) < ε / 2 := by
  set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
  have hu₁0 : 0 ≤ u₁ := mul_nonneg (by positivity) (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)])
  have hu₁1 : u₁ < 1 := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have : u₁ ≤ (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1) := by
      simp only [u₁]; rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  set Ctail : ℝ := 4 * ((2 : ℝ) ^ (6 * (plaqSetEdgesZ4 P).card) * Real.exp ((plaqSetEdgesZ4 P).card : ℝ))
  have hTailLim : Tendsto (fun M : ℕ => Ctail * u₁ ^ (M + 1)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hu₁0 hu₁1).comp (tendsto_add_atTop_nat 1)).const_mul Ctail
  obtain ⟨M, hM⟩ := ((tendsto_order.mp hTailLim).2 (ε / 2) (by linarith)).exists
  have hExp0 : Tendsto (fun D : ℕ => Real.exp (-(D : ℝ))) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
      (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
  obtain ⟨D, hD⟩ := ((tendsto_order.mp (by simpa only [mul_zero] using hExp0.const_mul (obsHeadConstSUN N P F M β))).2 (ε / 2) (by linarith)).exists
  exact ⟨M, D, hM, hD⟩

/-- Infinite-volume bulk expectation of a local observable `F` supported on `P` (centered-cube limit). -/
def obsExpectInfSUN (N : ℕ) (P : Finset PlaqZ4) (F : (LinkZ4 → CompactSU N) → ℝ) (β : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => obsExpectBulkSUN N (centeredBox n) P F β)
/-- **Centered-Cube Convergence** of `obsExpectBulkSUN` to `obsExpectInfSUN` for any bounded local observable `F` on `P`. -/
theorem tendsto_obsExpectBulkSUN_centeredBox {N : ℕ} {P : Finset PlaqZ4} {F : (LinkZ4 → CompactSU N) → ℝ}
    (hF : IsLocalPlaqObs N P F) {β : ℝ} (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    Tendsto (fun n : ℕ => obsExpectBulkSUN N (centeredBox n) P F β) atTop (nhds (obsExpectInfSUN N P F β)) := by
  have hCauchy : CauchySeq (fun n : ℕ => obsExpectBulkSUN N (centeredBox n) P F β) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨M, D, hTail, hHead⟩ := exists_MD_of_eps_obs N P F hβ hSmall3 hε
    obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin P (M + D); refine ⟨K, fun m hm n hn => ?_⟩
    have hStep : ∀ {u v : ℕ}, K ≤ u → u ≤ v →
        dist (obsExpectBulkSUN N (centeredBox v) P F β) (obsExpectBulkSUN N (centeredBox u) P F β) < ε := fun hu huv => by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (obsExpectBulkSUN_diff_le_of_margin hF (centeredBox_subset huv) (hK _ hu) hβ hSmall3) ((add_lt_add hHead hTail).trans_eq (add_halves ε))
    rcases le_total n m with hnm | hmn; exact hStep hn hnm; rw [dist_comm]; exact hStep hm hmn
  obtain ⟨L, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy; rwa [obsExpectInfSUN, hLim.limUnder_eq]
/-- **Arbitrary Box-Exhaustion Independence:** every `IsBoxExhaustion` sequence `(lo_k, L_k)` converges to `obsExpectInfSUN N P F β`. -/
theorem tendsto_obsExpectBulkSUN_arbitrary_exhaustion {N : ℕ} {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) {P : Finset PlaqZ4} {F : (LinkZ4 → CompactSU N) → ℝ}
    (hF : IsLocalPlaqObs N P F) {β : ℝ} (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    Tendsto (fun k : ℕ => obsExpectBulkSUN N ⟨lo k, L k⟩ P F β) atTop (nhds (obsExpectInfSUN N P F β)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, D, hTail, hHead⟩ := exists_MD_of_eps_obs N P F hβ hSmall3 (show 0 < ε / 3 by linarith)
  obtain ⟨K₁, hK₁⟩ := centeredBox_plaqSetHasMargin P (M + D)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (tendsto_obsExpectBulkSUN_centeredBox hF hβ hSmall3) (ε / 3) (by linarith)
  set K := max K₁ K₂
  have hEvM : ∀ᶠ k in atTop, PlaqSetHasMargin ⟨lo k, L k⟩ P (M + D) := (Filter.eventually_all_finset P).mpr fun p _ => by
    have hLo : ∀ ρ : Fin 4, ∀ᶠ k in atTop, lo k ρ ≤ plaqLowerCoord p ρ - ((M + D : ℕ) : ℤ) := fun ρ => (tendsto_atBot.mp (hExh.1 ρ)) _
    have hHi : ∀ ρ : Fin 4, ∀ᶠ k in atTop, plaqUpperCoord p ρ + ((M + D : ℕ) : ℤ) ≤ lo k ρ + (L k ρ : ℤ) := fun ρ => (tendsto_atTop.mp (hExh.2 ρ)) _
    filter_upwards [hLo 0, hLo 1, hLo 2, hLo 3, hHi 0, hHi 1, hHi 2, hHi 3] with k l0 l1 l2 l3 u0 u1 u2 u3
    exact le_plaqMarginBox_iff.mpr fun ρ => by fin_cases ρ <;> dsimp <;> exact ⟨by omega, by omega⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hEvM; refine ⟨K₀, fun k hk => ?_⟩
  let Kbig : ℕ := max K (Finset.univ.sup fun ρ : Fin 4 => (lo k ρ).natAbs + L k ρ)
  have hSubK : BoxSubset (lo k) (L k) (centeredBox Kbig).lo (centeredBox Kbig).L := fun ρ => by
    have hρ : (lo k ρ).natAbs + L k ρ ≤ Kbig := le_trans (Finset.le_sup (f := fun ρ : Fin 4 => (lo k ρ).natAbs + L k ρ) (Finset.mem_univ ρ)) (le_max_right _ _)
    simp only [centeredBox]; omega
  have h1 : |obsExpectBulkSUN N (centeredBox Kbig) P F β - obsExpectBulkSUN N ⟨lo k, L k⟩ P F β| < ε / 3 :=
    lt_of_le_of_lt (obsExpectBulkSUN_diff_le_of_margin hF hSubK (hK₀ k hk) hβ hSmall3) (by linarith)
  have h2 : |obsExpectBulkSUN N (centeredBox Kbig) P F β - obsExpectBulkSUN N (centeredBox K) P F β| < ε / 3 :=
    lt_of_le_of_lt (obsExpectBulkSUN_diff_le_of_margin hF (centeredBox_subset (le_max_left K _)) (hK₁ K (le_max_left _ _)) hβ hSmall3) (by linarith)
  have h3 : |obsExpectBulkSUN N (centeredBox K) P F β - obsExpectInfSUN N P F β| < ε / 3 := by simpa [Real.dist_eq] using hK₂ K (le_max_right _ _)
  rw [Real.dist_eq]
  linarith [abs_sub_le (obsExpectBulkSUN N ⟨lo k, L k⟩ P F β) (obsExpectBulkSUN N (centeredBox Kbig) P F β) (obsExpectInfSUN N P F β),
    abs_sub_le (obsExpectBulkSUN N (centeredBox Kbig) P F β) (obsExpectBulkSUN N (centeredBox K) P F β) (obsExpectInfSUN N P F β),
    abs_sub_comm (obsExpectBulkSUN N ⟨lo k, L k⟩ P F β) (obsExpectBulkSUN N (centeredBox Kbig) P F β)]

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
