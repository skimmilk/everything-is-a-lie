/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LinkPolymerEngine
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.UnitaryGaugeGeneral
import SymmetryPhysics.LatticeGauge.FradkinShenker.Z2HiggsGap

/-!
# Large-`κ` Complex Defect-Link Polymer Expansion (All `β ≥ 0`)

Constructs the deep-Higgs (large-`κ`) Fradkin–Shenker defect-link polymer expansion for the 4D
`ℤ₂` gauge–Higgs model around the ordered unitary-gauge configuration `U_e ≡ +1`, uniformly for
ALL gauge couplings `β ≥ 0` and on the explicit open complex domain
`OmegaLargeKappa := {(β, κ) ∈ ℂ × ℂ | -(1 / 12) < β.re ∧ 2^36 * Real.exp (-2 * κ.re) < 1}`:

1. **Ambient Frustrated Plaquettes (`frustPlaqsZ4`):** Proves `|frustPlaqsZ4 D| ≤ 6 |D|`, exact
   translation invariance, and exact plaquette-separated factorization across `linkAdjZ4`-separated
   defect link clusters.
2. **Uniform Complex Kotecký–Preiss Decay (`largeKappa_kpDecay_and_origin`):** Proves
   `‖zLargeKappaC p δ‖ ≤ (exp (1 - 2 * p.2.re)) ^ |δ|` on `OmegaLargeKappa`, yielding uniform
   `KoteckyPreissDecayCond` and origin-anchor sum `≤ 1 / 4`.
3. **Exact Defect-Link Polymer Representation & Boundary-Collar Comparison (`abs_log_defectZ4D_sub_polymerZR_le`):**
   Compares finite-box free-BC `defectZ4D L β κ` to the translation-invariant `linkBoxPolymers 0 L`
   polymer partition function up to a boundary-collar error `≤ 12 |β| * |boxBoundaryLinks L|`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. Open Complex Domain `OmegaLargeKappa` & Frustrated Plaquette Geometry -/

/-- Open complex large-`κ` strip containing `StripLargeKappa` for ALL `β.re > -1 / 12` and ALL
imaginary parts `β.im, κ.im ∈ ℝ`. -/
def OmegaLargeKappa : Set (ℂ × ℂ) :=
  {p | -(1 / 12 : ℝ) < p.1.re ∧ (2 : ℝ) ^ 36 * Real.exp (-2 * p.2.re) < 1}

/-- Physical real large-`κ` strip (`0 ≤ β`, `2^36 * exp (-2κ) < 1`, ALL `β ≥ 0`). -/
def StripLargeKappa : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ (2 : ℝ) ^ 36 * Real.exp (-2 * p.2) < 1}

lemma isOpen_omegaLargeKappa : IsOpen OmegaLargeKappa := by
  have h1 : IsOpen {p : ℂ × ℂ | -(1 / 12 : ℝ) < p.1.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have h2 : IsOpen {p : ℂ × ℂ | (2 : ℝ) ^ 36 * Real.exp (-2 * p.2.re) < 1} :=
    isOpen_lt (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp continuous_snd)))) continuous_const
  exact h1.inter h2

lemma stripLargeKappa_subset_omegaLargeKappa {p : ℝ × ℝ} (hp : p ∈ StripLargeKappa) :
    ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaLargeKappa := by
  rcases hp with ⟨hβ, hK⟩
  exact ⟨by simp; linarith, by simpa using hK⟩

/-- Mod-2 plaquette flux of a finite defect link set `D : Finset LinkZ4`. -/
def defectPlaqZ4 (D : Finset LinkZ4) (p : PlaqZ4) : ZMod 2 :=
  ∑ e ∈ plaqEdgesZ4 p, if e ∈ D then (1 : ZMod 2) else 0

/-- Ambient frustrated plaquettes of a finite defect link set `D : Finset LinkZ4`. -/
def frustPlaqsZ4 (D : Finset LinkZ4) : Finset PlaqZ4 :=
  (D.biUnion incidentPlaqsZ4).filter fun p => defectPlaqZ4 D p = 1

lemma card_frustPlaqsZ4_le (D : Finset LinkZ4) : (frustPlaqsZ4 D).card ≤ 6 * D.card := by
  calc (frustPlaqsZ4 D).card ≤ (D.biUnion incidentPlaqsZ4).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ ∑ e ∈ D, (incidentPlaqsZ4 e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ D, 6 := Finset.sum_le_sum fun e _ => card_incidentPlaqsZ4_le_six e
    _ = 6 * D.card := by simp [mul_comm]

lemma frustPlaqsZ4_shift (w : SiteZ4) (D : Finset LinkZ4) :
    frustPlaqsZ4 (D.map (shiftLinkZ4 w)) = (frustPlaqsZ4 D).map (shiftPlaqZ4 w) := by
  have hPlaqShift : ∀ p : PlaqZ4, defectPlaqZ4 (D.map (shiftLinkZ4 w)) (shiftPlaqZ4 w p) = defectPlaqZ4 D p := fun p => by
    unfold defectPlaqZ4
    rw [shiftPlaqZ4_edges, Finset.sum_map]
    exact Finset.sum_congr rfl fun e _ => by simp only [Finset.mem_map']
  have hIncShift : ∀ e : LinkZ4, incidentPlaqsZ4 (shiftLinkZ4 w e) = (incidentPlaqsZ4 e).map (shiftPlaqZ4 w) := fun e => by
    ext p; simp only [mem_incidentPlaqsZ4_iff, Finset.mem_map]; constructor
    · intro hp
      let nw : SiteZ4 := fun ρ => -w ρ
      have hId : shiftPlaqZ4 w (shiftPlaqZ4 nw p) = p := Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, nw])
      refine ⟨shiftPlaqZ4 nw p, ?_, hId⟩
      rw [shiftPlaqZ4_edges, Finset.mem_map]
      exact ⟨shiftLinkZ4 w e, hp, Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, nw])⟩
    · rintro ⟨q, hq, rfl⟩
      rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e, hq, rfl⟩
  ext p; simp only [frustPlaqsZ4, Finset.mem_filter, Finset.mem_map, Finset.mem_biUnion]; constructor
  · rintro ⟨⟨_, ⟨e, he, rfl⟩, hp⟩, hF⟩
    rw [hIncShift e, Finset.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨e, he, hq⟩, (hPlaqShift q).symm.trans hF⟩, rfl⟩
  · rintro ⟨q, ⟨⟨e, he, hq⟩, hF⟩, rfl⟩
    refine ⟨⟨shiftLinkZ4 w e, ⟨e, he, rfl⟩, ?_⟩, (hPlaqShift q).trans hF⟩
    rw [hIncShift e]; exact Finset.mem_map.mpr ⟨q, hq, rfl⟩

lemma card_frustPlaqsZ4_shift (w : SiteZ4) (D : Finset LinkZ4) :
    (frustPlaqsZ4 (D.map (shiftLinkZ4 w))).card = (frustPlaqsZ4 D).card := by
  rw [frustPlaqsZ4_shift, Finset.card_map]

/-! ### 2. Complex & Real Defect-Link Activities & Uniform KP Convergence -/

/-- Complex defect-link cluster activity `exp (-2 κ |δ| - 2 β |frustPlaqsZ4 δ|)`. -/
def zLargeKappaC (p : ℂ × ℂ) (δ : LinkClusterZ4) : ℂ :=
  Complex.exp (-2 * p.2 * (δ.links.card : ℂ) - 2 * p.1 * ((frustPlaqsZ4 δ.links).card : ℂ))

/-- Real defect-link cluster activity `exp (-2 κ |δ| - 2 β |frustPlaqsZ4 δ|)`. -/
def zLargeKappaR (β κ : ℝ) (δ : LinkClusterZ4) : ℝ :=
  Real.exp (-2 * κ * (δ.links.card : ℝ) - 2 * β * ((frustPlaqsZ4 δ.links).card : ℝ))

lemma zLargeKappaR_ofReal (β κ : ℝ) (δ : LinkClusterZ4) :
    (zLargeKappaR β κ δ : ℂ) = zLargeKappaC ((β : ℂ), (κ : ℂ)) δ := by
  unfold zLargeKappaR zLargeKappaC
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring

lemma zLargeKappaR_shift (β κ : ℝ) (w : SiteZ4) (δ : LinkClusterZ4) :
    zLargeKappaR β κ (shiftLinkClusterZ4 w δ) = zLargeKappaR β κ δ := by
  unfold zLargeKappaR shiftLinkClusterZ4
  simp only [Finset.card_map, card_frustPlaqsZ4_shift]

lemma norm_zLargeKappaC_le {p : ℂ × ℂ} (hp : p ∈ OmegaLargeKappa) (δ : LinkClusterZ4) :
    ‖zLargeKappaC p δ‖ ≤ (Real.exp (1 - 2 * p.2.re)) ^ δ.links.card := by
  unfold zLargeKappaC
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hRe : (-2 * p.2 * (δ.links.card : ℂ) - 2 * p.1 * ((frustPlaqsZ4 δ.links).card : ℂ)).re =
      -2 * p.2.re * (δ.links.card : ℝ) - 2 * p.1.re * ((frustPlaqsZ4 δ.links).card : ℝ) := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [hRe]
  have hF : ((frustPlaqsZ4 δ.links).card : ℝ) ≤ 6 * (δ.links.card : ℝ) := by
    exact_mod_cast card_frustPlaqsZ4_le δ.links
  have hF0 : 0 ≤ ((frustPlaqsZ4 δ.links).card : ℝ) := Nat.cast_nonneg _
  have hβ := hp.1
  nlinarith

/-- Uniform complex Kotecký–Preiss decay condition and origin-anchor bound `≤ 1 / 4` throughout
`OmegaLargeKappa`. -/
theorem largeKappa_kpDecay_and_origin {p : ℂ × ℂ} (hp : p ∈ OmegaLargeKappa) :
    (∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink (zLargeKappaC p) aLink bLink (linkClustersIn U)) ∧
    (∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖zLargeKappaC p δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4) := by
  set t : ℝ := Real.exp (1 - 2 * p.2.re)
  have htSmall : (2 : ℝ) ^ 34 * t < 1 := by
    have htEq : t = Real.exp 1 * Real.exp (-2 * p.2.re) := by
      unfold t; rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp 1 ≤ 4 := exp_one_le_four
    have hK := hp.2
    rw [htEq]
    have hPos : 0 < Real.exp (-2 * p.2.re) := Real.exp_pos _
    nlinarith
  exact link_kpDecay_and_origin (Real.exp_nonneg _) htSmall (norm_zLargeKappaC_le hp)

/-! ### 3. Defect-Link Polymer Factorization & Boundary-Collar Comparison -/

/-- Exact bijection between defect subsets `D ⊆ U` and compatible collections of link clusters
in `linkClustersIn U`, preserving `|D|` and `|frustPlaqsZ4 D|`. -/
theorem sum_subsets_eq_polymerZR_largeKappa (U : Finset LinkZ4) (β κ : ℝ) :
    (∑ D ∈ U.powerset, Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqsZ4 D).card : ℝ))) =
      polymerZR incompatLink (zLargeKappaR β κ) (linkClustersIn U) := by
  classical
  let compOf : Finset LinkZ4 → LinkZ4 → Finset LinkZ4 := fun D e =>
    D.filter (fun e' => Relation.ReflTransGen (linkAdjInZ4 D) e e')
  have hSymm : ∀ (D : Finset LinkZ4) {a b}, Relation.ReflTransGen (linkAdjInZ4 D) a b →
      Relation.ReflTransGen (linkAdjInZ4 D) b a := fun D {a b} hP => by
    induction hP with
    | refl => exact .refl
    | @tail u v _ huv ih => exact Relation.ReflTransGen.head ⟨huv.2.1, huv.1, linkAdjZ4_symm huv.2.2⟩ ih
  have hCompSpec : ∀ (D : Finset LinkZ4) (e : LinkZ4), e ∈ D →
      (compOf D e).Nonempty ∧ IsPlaqConnectedLinkZ4 (compOf D e) := fun D e he => by
    refine ⟨⟨e, Finset.mem_filter.mpr ⟨he, .refl⟩⟩, fun x hx y hy => ?_⟩
    have hSub : ∀ {a b}, a ∈ compOf D e → Relation.ReflTransGen (linkAdjInZ4 D) a b →
        Relation.ReflTransGen (linkAdjInZ4 (compOf D e)) a b := by
      intro a b ha hPath; induction hPath with
      | refl => exact .refl
      | @tail u v huv hStep ih =>
        exact ih.tail ⟨Finset.mem_filter.mpr ⟨hStep.1, (Finset.mem_filter.mp ha).2.trans huv⟩,
          Finset.mem_filter.mpr ⟨hStep.2.1, (Finset.mem_filter.mp ha).2.trans (huv.tail hStep)⟩, hStep.2.2⟩
    exact hSub hx ((hSymm D (Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2)
  let decomp : Finset LinkZ4 → Finset LinkClusterZ4 := fun D =>
    D.attach.image fun e => ⟨compOf D e.1, (hCompSpec D e.1 e.2).1, (hCompSpec D e.1 e.2).2⟩
  let recon : Finset LinkClusterZ4 → Finset LinkZ4 := fun Γ => Γ.biUnion LinkClusterZ4.links
  have hDecompComp : ∀ D : Finset LinkZ4, IsCompatible incompatLink (decomp D) :=
    fun D δ₁ h₁ δ₂ h₂ hne hInc => by
      rcases Finset.mem_image.mp h₁ with ⟨⟨e₁, _⟩, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨e₂, _⟩, _, rfl⟩
      rcases hInc with ⟨q₁, hq₁, q₂, hq₂, hAdj⟩
      have h12 : Relation.ReflTransGen (linkAdjInZ4 D) e₁ e₂ :=
        ((Finset.mem_filter.mp hq₁).2.tail ⟨(Finset.mem_filter.mp hq₁).1, (Finset.mem_filter.mp hq₂).1, hAdj⟩).trans
          (hSymm D (Finset.mem_filter.mp hq₂).2)
      apply hne; apply LinkClusterZ4.ext; ext x; simp only [compOf, Finset.mem_filter]
      exact ⟨fun ⟨hx, h1x⟩ => ⟨hx, (hSymm D h12).trans h1x⟩, fun ⟨hx, h2x⟩ => ⟨hx, h12.trans h2x⟩⟩
  have hReconDecomp : ∀ D : Finset LinkZ4, recon (decomp D) = D := fun D => by
    ext q; simp only [recon, decomp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨e, _, rfl⟩, hq⟩ => (Finset.mem_filter.mp hq).1, fun hq => ⟨_, ⟨q, hq, rfl⟩, Finset.mem_filter.mpr ⟨hq, .refl⟩⟩⟩
  unfold polymerZR
  refine Finset.sum_nbij' decomp recon ?_ ?_ ?_ ?_ ?_
  · intro D hD
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun δ hδ => ?_, hDecompComp D⟩
    rcases Finset.mem_image.mp hδ with ⟨⟨e, _⟩, _, rfl⟩
    exact mem_linkClustersIn_iff.mpr ((Finset.filter_subset _ D).trans (Finset.mem_powerset.mp hD))
  · intro Γ hΓ
    exact Finset.mem_powerset.mpr (Finset.biUnion_subset.mpr fun δ hδ =>
      mem_linkClustersIn_iff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hδ))
  · intro D _; exact hReconDecomp D
  · intro Γ hΓ
    have hComp := (Finset.mem_filter.mp hΓ).2
    have hCompEq : ∀ δ₀ ∈ Γ, ∀ e ∈ δ₀.links, compOf (Γ.biUnion LinkClusterZ4.links) e = δ₀.links := fun δ₀ hδ₀ e heδ₀ => by
      ext x; simp only [compOf, Finset.mem_filter]; constructor
      · rintro ⟨_, hPath⟩
        have hStay : ∀ {b}, Relation.ReflTransGen (linkAdjInZ4 (Γ.biUnion LinkClusterZ4.links)) e b → b ∈ δ₀.links := by
          intro b hP; induction hP with
          | refl => exact heδ₀
          | @tail u v _ huv ih =>
            rcases Finset.mem_biUnion.mp huv.2.1 with ⟨δ₁, hδ₁, hvδ₁⟩
            by_cases h01 : δ₀ = δ₁; exact h01 ▸ hvδ₁
            exact absurd ⟨u, ih, v, hvδ₁, huv.2.2⟩ (hComp δ₀ hδ₀ δ₁ hδ₁ h01)
        exact hStay hPath
      · intro hx; refine ⟨Finset.mem_biUnion.mpr ⟨δ₀, hδ₀, hx⟩, ?_⟩
        have hLift : ∀ {b}, Relation.ReflTransGen (linkAdjInZ4 δ₀.links) e b →
            Relation.ReflTransGen (linkAdjInZ4 (Γ.biUnion LinkClusterZ4.links)) e b := by
          intro b hP; induction hP with
          | refl => exact .refl
          | @tail u v _ huv ih =>
            exact ih.tail ⟨Finset.mem_biUnion.mpr ⟨δ₀, hδ₀, huv.1⟩, Finset.mem_biUnion.mpr ⟨δ₀, hδ₀, huv.2.1⟩, huv.2.2⟩
        exact hLift (δ₀.connected e heδ₀ x hx)
    ext δ; simp only [decomp, recon, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨e, he, hEq⟩
      rcases Finset.mem_biUnion.mp he with ⟨δ₀, hδ₀, heδ₀⟩
      have hδEq : δ = δ₀ := hEq ▸ LinkClusterZ4.ext (hCompEq δ₀ hδ₀ e heδ₀)
      exact hδEq ▸ hδ₀
    · intro hδ; obtain ⟨e, he⟩ := δ.nonempty
      exact ⟨e, Finset.mem_biUnion.mpr ⟨δ, hδ, he⟩, LinkClusterZ4.ext (hCompEq δ hδ e he)⟩
  · intro D _
    have hComp := hDecompComp D
    have hRecon : (decomp D).biUnion LinkClusterZ4.links = D := hReconDecomp D
    have hDisjL : Set.PairwiseDisjoint (decomp D : Set LinkClusterZ4) LinkClusterZ4.links := fun δ₁ h₁ δ₂ h₂ hne =>
      Finset.disjoint_left.mpr fun e he₁ he₂ => hComp δ₁ h₁ δ₂ h₂ hne ⟨e, he₁, e, he₂, linkAdjZ4_refl e⟩
    have hCardD : D.card = ∑ δ ∈ decomp D, δ.links.card := by
      conv_lhs => rw [← hRecon]
      exact Finset.card_biUnion hDisjL
    have hDisjF : Set.PairwiseDisjoint (decomp D : Set LinkClusterZ4) (fun δ => frustPlaqsZ4 δ.links) :=
      fun δ₁ h₁ δ₂ h₂ hne => Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₁).1 with ⟨e₁, he₁, hep₁⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₂).1 with ⟨e₂, he₂, hep₂⟩
        exact hComp δ₁ h₁ δ₂ h₂ hne ⟨e₁, he₁, e₂, he₂, Or.inr ⟨p, hep₁, mem_incidentPlaqsZ4_iff.mp hep₂⟩⟩
    have hFrustEq : frustPlaqsZ4 D = (decomp D).biUnion (fun δ => frustPlaqsZ4 δ.links) := by
      ext p; simp only [frustPlaqsZ4, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨e, heD, hep⟩, hF⟩
        rw [← hRecon, Finset.mem_biUnion] at heD; rcases heD with ⟨δ, hδ, heδ⟩
        refine ⟨δ, hδ, ⟨e, heδ, hep⟩, ?_⟩
        have hEq : defectPlaqZ4 δ.links p = defectPlaqZ4 D p := Finset.sum_congr rfl fun e' he' => by
          have hIff : e' ∈ δ.links ↔ e' ∈ D := ⟨fun h => hRecon ▸ Finset.mem_biUnion.mpr ⟨δ, hδ, h⟩, fun h => by
            rw [← hRecon, Finset.mem_biUnion] at h; rcases h with ⟨δ', hδ', he'δ'⟩
            by_cases hEq' : δ' = δ; exact hEq' ▸ he'δ'
            exact absurd ⟨e, heδ, e', he'δ', Or.inr ⟨p, hep, he'⟩⟩ (hComp δ hδ δ' hδ' (Ne.symm hEq'))⟩
          simp only [hIff]
        exact hEq.trans hF
      · rintro ⟨δ, hδ, ⟨e, heδ, hep⟩, hF⟩
        refine ⟨⟨e, hRecon ▸ Finset.mem_biUnion.mpr ⟨δ, hδ, heδ⟩, hep⟩, ?_⟩
        have hEq : defectPlaqZ4 D p = defectPlaqZ4 δ.links p := Finset.sum_congr rfl fun e' he' => by
          have hIff : e' ∈ D ↔ e' ∈ δ.links := ⟨fun h => by
            rw [← hRecon, Finset.mem_biUnion] at h; rcases h with ⟨δ', hδ', he'δ'⟩
            by_cases hEq' : δ' = δ; exact hEq' ▸ he'δ'
            exact absurd ⟨e, heδ, e', he'δ', Or.inr ⟨p, hep, he'⟩⟩ (hComp δ hδ δ' hδ' (Ne.symm hEq')),
            fun h => hRecon ▸ Finset.mem_biUnion.mpr ⟨δ, hδ, h⟩⟩
          simp only [hIff]
        exact hEq.trans hF
    have hCardF : (frustPlaqsZ4 D).card = ∑ δ ∈ decomp D, (frustPlaqsZ4 δ.links).card := by
      rw [hFrustEq, Finset.card_biUnion hDisjF]
    unfold zLargeKappaR
    rw [← Real.exp_sum]
    congr 1
    rw [hCardD, hCardF, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Boundary-collar comparison between free-BC `defectZ4D L β κ` and the translation-invariant
bulk defect-link polymer partition function on `linkBoxPolymers 0 L`. -/
theorem abs_log_defectZ4D_sub_polymerZR_le (L : Fin 4 → ℕ) (β κ : ℝ) :
    |Real.log (defectZ4D L β κ) -
      Real.log (polymerZR incompatLink (zLargeKappaR β κ) (linkBoxPolymers 0 L))| ≤
      12 * |β| * ((boxBoundaryLinks L).card : ℝ) := by
  have hBox0 : shiftedBoxLinks 0 L = boxLinks L := by
    ext e; simp only [shiftedBoxLinks, Finset.mem_map, shiftLinkZ4_apply]
    have hId : ∀ q : LinkZ4, (q.1, shiftSiteZ4 0 q.2) = q := fun q => Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4])
    simp [hId]
  change |Real.log (defectZ4D L β κ) - Real.log (polymerZR incompatLink (zLargeKappaR β κ) (linkClustersIn (shiftedBoxLinks 0 L)))| ≤ _
  rw [hBox0, ← sum_subsets_eq_polymerZR_largeKappa (boxLinks L) β κ]
  set P_ext : Finset PlaqZ4 := ((boxBoundaryLinks L).map embedLink4D).biUnion incidentPlaqsZ4
  have hPextCard : P_ext.card ≤ 6 * (boxBoundaryLinks L).card := by
    calc P_ext.card ≤ ∑ e ∈ (boxBoundaryLinks L).map embedLink4D, (incidentPlaqsZ4 e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ (boxBoundaryLinks L).map embedLink4D, 6 := Finset.sum_le_sum fun e _ => card_incidentPlaqsZ4_le_six e
      _ = 6 * (boxBoundaryLinks L).card := by rw [Finset.sum_const, Finset.card_map, smul_eq_mul, mul_comm]
  have hFrustDiff : ∀ D : Finset (Link4D L),
      (frustPlaqs4D D).card ≤ (frustPlaqsZ4 (D.map embedLink4D)).card ∧
      (frustPlaqsZ4 (D.map embedLink4D)).card ≤ (frustPlaqs4D D).card + 6 * (boxBoundaryLinks L).card := fun D => by
    have hPlaqEq : ∀ p : Z2D4.Plaq4D L, defectPlaqZ4 (D.map embedLink4D) (embedPlaq4D p) =
        plaqZ2_4D (configOfDefects4D D) p := fun p => by
      unfold defectPlaqZ4 plaqZ2_4D configOfDefects4D
      rw [embedPlaq4D_edges, Finset.sum_map]
      exact Finset.sum_congr rfl fun e _ => by simp only [Finset.mem_map']
    have hSubIn : (frustPlaqs4D D).map embedPlaq4D ⊆ frustPlaqsZ4 (D.map embedLink4D) := fun q hq => by
      rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
      have h1 : plaqZ2_4D (configOfDefects4D D) p = 1 := (Finset.mem_filter.mp hp).2
      have hEx : ∃ e ∈ plaq4DEdges p, e ∈ D := by
        by_contra hNone; push Not at hNone
        exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun e he => by simp [configOfDefects4D, hNone e he]))
      rcases hEx with ⟨e, hep, heD⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨embedLink4D e, Finset.mem_map.mpr ⟨e, heD, rfl⟩,
        mem_incidentPlaqsZ4_iff.mpr (by rw [embedPlaq4D_edges]; exact Finset.mem_map.mpr ⟨e, hep, rfl⟩)⟩,
        (hPlaqEq p).trans h1⟩
    have hSubOut : frustPlaqsZ4 (D.map embedLink4D) \ (frustPlaqs4D D).map embedPlaq4D ⊆ P_ext := fun q hq => by
      rcases Finset.mem_sdiff.mp hq with ⟨hqF, hqNot⟩
      rcases Finset.mem_filter.mp hqF with ⟨hqInc, hF1⟩
      rcases Finset.mem_biUnion.mp hqInc with ⟨_, heD, hqIncE⟩
      rcases Finset.mem_map.mp heD with ⟨e, _, rfl⟩
      have hNotBox : q ∉ boxPlaqs L := fun hqBox => by
        rcases Finset.mem_map.mp hqBox with ⟨p, _, rfl⟩
        exact hqNot (Finset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPlaqEq p).symm.trans hF1⟩, rfl⟩)
      have heBdry : e ∈ boxBoundaryLinks L := by
        by_contra hNotB
        rw [boxBoundaryLinks, Finset.mem_filter] at hNotB; push Not at hNotB
        have hInt := hNotB (Finset.mem_univ e)
        have hqInBox : q ∈ boxPlaqs L := by
          have hStep : ∀ σ : Fin 4, linkLoZ4 (embedLink4D e) σ - 1 ≤ plaqLoZ4 q σ ∧
              plaqHiZ4 q σ ≤ linkHiZ4 (embedLink4D e) σ + 1 := fun σ => by
            have heq := mem_incidentPlaqsZ4_iff.mp hqIncE
            rcases q with ⟨⟨⟨α, β⟩, hlt⟩, w⟩; have hαβ : α ≠ β := ne_of_lt hlt
            simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at heq
            rcases heq with h | h | h | h <;> rw [h] <;>
              by_cases hA : σ = α <;> by_cases hB : σ = β <;>
              simp [linkLoZ4, linkHiZ4, plaqLoZ4, plaqHiZ4, stepZ4, hA, hB, hαβ, hαβ.symm]
          have hBnd : ∀ ρ : Fin 4, 0 ≤ plaqLoZ4 q ρ ∧ plaqHiZ4 q ρ ≤ (L ρ : ℤ) := fun ρ => by
            have hS := hStep ρ; have hI := hInt ρ; have hv := (e.2.1 ρ).2
            have hEmbL : embedLink4D e = (e.1, embedSite4D e.2.1) := rfl
            rw [hEmbL] at hS
            simp only [linkLoZ4, linkHiZ4, embedSite4D] at hS
            by_cases hEq : ρ = e.1
            · subst hEq; simp only [↓reduceIte] at hS; have := hI.2.2 rfl; omega
            · simp only [if_neg hEq] at hS; omega
          rw [mem_boxPlaqs_iff]
          have h1 : ∀ ρ, 0 ≤ q.2 ρ := fun ρ => (hBnd ρ).1
          have h2 : ∀ ρ, q.2 ρ ≤ (L ρ : ℤ) := fun ρ => by
            have := (hBnd ρ).2; simp only [plaqHiZ4] at this; split_ifs at this <;> omega
          have h3 : q.2 q.1.1.1 < (L q.1.1.1 : ℤ) := by
            have := (hBnd q.1.1.1).2; simp only [plaqHiZ4, true_or, ↓reduceIte] at this; omega
          have h4 : q.2 q.1.1.2 < (L q.1.1.2 : ℤ) := by
            have := (hBnd q.1.1.2).2; simp only [plaqHiZ4, or_true, ↓reduceIte] at this; omega
          exact ⟨h1, h2, h3, h4⟩
        exact hNotBox hqInBox
      exact Finset.mem_biUnion.mpr ⟨embedLink4D e, Finset.mem_map.mpr ⟨e, heBdry, rfl⟩, hqIncE⟩
    refine ⟨by simpa only [Finset.card_map] using Finset.card_le_card hSubIn, ?_⟩
    have hUnion : (frustPlaqs4D D).map embedPlaq4D ∪ (frustPlaqsZ4 (D.map embedLink4D) \ (frustPlaqs4D D).map embedPlaq4D) =
        frustPlaqsZ4 (D.map embedLink4D) := Finset.union_sdiff_of_subset hSubIn
    calc (frustPlaqsZ4 (D.map embedLink4D)).card
        ≤ ((frustPlaqs4D D).map embedPlaq4D).card + (frustPlaqsZ4 (D.map embedLink4D) \ (frustPlaqs4D D).map embedPlaq4D).card := by
          conv_lhs => rw [← hUnion]
          exact Finset.card_union_le _ _
      _ ≤ (frustPlaqs4D D).card + P_ext.card := by rw [Finset.card_map]; exact Nat.add_le_add_left (Finset.card_le_card hSubOut) _
      _ ≤ (frustPlaqs4D D).card + 6 * (boxBoundaryLinks L).card := Nat.add_le_add_left hPextCard _
  set Z_poly : ℝ := ∑ D ∈ (boxLinks L).powerset, Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqsZ4 D).card : ℝ))
  have hZpolyEq : Z_poly = ∑ D : Finset (Link4D L),
      Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqsZ4 (D.map embedLink4D)).card : ℝ)) := by
    refine (Finset.sum_nbij' (fun D : Finset (Link4D L) => D.map embedLink4D)
      (fun T : Finset LinkZ4 => Finset.univ.filter fun e : Link4D L => embedLink4D e ∈ T) ?_ ?_ ?_ ?_ ?_).symm
    · intro D _; exact Finset.mem_powerset.mpr fun e he => by
        rcases Finset.mem_map.mp he with ⟨e₀, _, rfl⟩; exact Finset.mem_map.mpr ⟨e₀, Finset.mem_univ _, rfl⟩
    · intro _ _; exact Finset.mem_univ _
    · intro D _; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map']
    · intro T hT; ext e; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨e₀, he₀, hEq⟩ => hEq ▸ he₀, fun he => by
        rcases Finset.mem_map.mp (Finset.mem_powerset.mp hT he) with ⟨e₀, _, rfl⟩; exact ⟨e₀, he, rfl⟩⟩
    · intro D _; rw [Finset.card_map]
  set C : ℝ := 12 * |β| * ((boxBoundaryLinks L).card : ℝ)
  have hZpos1 : 0 < defectZ4D L β κ := defectZ4D_pos L β κ
  have hZpos2 : 0 < Z_poly := by
    rw [hZpolyEq]; exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨∅, Finset.mem_univ _⟩
  have hEach : ∀ D : Finset (Link4D L),
      Real.exp (-C) * Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqsZ4 (D.map embedLink4D)).card : ℝ)) ≤
        defectWeight4D β κ D ∧
      defectWeight4D β κ D ≤
        Real.exp C * Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqsZ4 (D.map embedLink4D)).card : ℝ)) := fun D => by
    have ⟨hLo, hHi⟩ := hFrustDiff D
    have hDiffR : 0 ≤ ((frustPlaqsZ4 (D.map embedLink4D)).card : ℝ) - ((frustPlaqs4D D).card : ℝ) ∧
        ((frustPlaqsZ4 (D.map embedLink4D)).card : ℝ) - ((frustPlaqs4D D).card : ℝ) ≤ 6 * ((boxBoundaryLinks L).card : ℝ) :=
      ⟨sub_nonneg.mpr (by exact_mod_cast hLo), by
        have hC : ((frustPlaqsZ4 (D.map embedLink4D)).card : ℝ) ≤
            (((frustPlaqs4D D).card + 6 * (boxBoundaryLinks L).card : ℕ) : ℝ) := by exact_mod_cast hHi
        push_cast at hC; linarith⟩
    have hAbs : |2 * β * (((frustPlaqsZ4 (D.map embedLink4D)).card : ℝ) - ((frustPlaqs4D D).card : ℝ))| ≤ C := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hDiffR.1]
      have hB : 0 ≤ |β| := abs_nonneg β; simp only [C]; nlinarith
    unfold defectWeight4D; rw [← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hAbs).1]),
           Real.exp_le_exp.mpr (by linarith [(abs_le.mp hAbs).2])⟩
  have hUp : defectZ4D L β κ ≤ Real.exp C * Z_poly := by
    rw [defectZ4D, hZpolyEq, Finset.mul_sum]; exact Finset.sum_le_sum fun D _ => (hEach D).2
  have hLo : Real.exp (-C) * Z_poly ≤ defectZ4D L β κ := by
    rw [defectZ4D, hZpolyEq, Finset.mul_sum]; exact Finset.sum_le_sum fun D _ => (hEach D).1
  rw [abs_le]; constructor
  · have h := Real.log_le_log (mul_pos (Real.exp_pos _) hZpos2) hLo
    rw [Real.log_mul (Real.exp_pos _).ne' hZpos2.ne', Real.log_exp] at h; linarith
  · have h := Real.log_le_log hZpos1 hUp
    rw [Real.log_mul (Real.exp_pos _).ne' hZpos2.ne', Real.log_exp] at h; linarith

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
