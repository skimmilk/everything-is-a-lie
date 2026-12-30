/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.PolydiscAnalyticity
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.UnitaryGaugeGeneral
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerFreeEnergyDensity
import SymmetryPhysics.LatticeGauge.FradkinShenker.Z2PhaseGap

/-!
# Small-`β` Complex Plaquette-Cluster Polymer Expansion (All `κ ≥ 0`)

Constructs the small-`β` Osterwalder–Seiler / Fradkin–Shenker polymer expansion for the 4D `ℤ₂`
gauge–Higgs lattice model around the exact independent link product measure (`β = 0`), uniformly
for ALL Higgs couplings `κ ≥ 0` and on the explicit open complex domain
`OmegaSmallBeta := {(β, κ) ∈ ℂ × ℂ | |β.im| < 1 / 4 ∧ |κ.im| < 1 / 4 ∧ 2^36 * ‖ctanh β‖ < 1}`:

1. **Complex Hyperbolic Bounds on `|z.im| < 1 / 4`:** Proves `0 < (Complex.cosh z).re`,
   `Complex.cosh z ∈ Complex.slitPlane`, and `‖ctanh z‖ ≤ 1` for ALL `z.re ∈ ℝ`.
2. **Exact Finite-Box Character Polymer Factorization (`partitionFnProca4D_eq_smallBeta_polymerZR`):**
   Decomposes every plaquette subset into link-connected `PlaqClusterZ4` components to show
   `Z_Proca(L, β, κ) = (2 cosh κ)^|E| (cosh β)^|P| * polymerZR incompatPlaq zSmallBetaR (boxPolymers 0 L)`.
3. **Uniform Complex Kotecký–Preiss Decay (`smallBeta_kpDecay_and_origin`):** Proves
   `KoteckyPreissDecayCond` with `a(γ) = |γ|`, `b(γ) = 2 |γ|` and origin-anchor sum `≤ 1 / 4`
   everywhere on `OmegaSmallBeta`.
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
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

noncomputable section

/-! ### 1. Complex Hyperbolic Bounds on the Strip `|z.im| < 1 / 4` -/

/-- Complex hyperbolic tangent `sinh z / cosh z`. -/
def ctanh (z : ℂ) : ℂ := Complex.sinh z / Complex.cosh z

lemma ctanh_ofReal (x : ℝ) : ctanh (x : ℂ) = (Real.tanh x : ℂ) := by
  unfold ctanh
  rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_div, Real.tanh_eq_sinh_div_cosh]

private lemma complex_cosh_re_im (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
    (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  rw [Complex.cosh]
  simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.exp_re, Complex.exp_im, Complex.neg_re, Complex.neg_im,
    Real.cos_neg, Real.sin_neg, Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

private lemma complex_sinh_re_im (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  rw [Complex.sinh]
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.exp_re, Complex.exp_im, Complex.neg_re, Complex.neg_im,
    Real.cos_neg, Real.sin_neg, Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

lemma cos_pos_of_abs_lt_quarter {y : ℝ} (hy : |y| < 1 / 4) : 0 < Real.cos y := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩

lemma cosh_re_pos_of_im_lt_quarter {z : ℂ} (hz : |z.im| < 1 / 4) : 0 < (Complex.cosh z).re := by
  rw [(complex_cosh_re_im z).1]
  exact mul_pos (Real.cosh_pos z.re) (cos_pos_of_abs_lt_quarter hz)

lemma cosh_mem_slitPlane_of_im_lt_quarter {z : ℂ} (hz : |z.im| < 1 / 4) :
    Complex.cosh z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (cosh_re_pos_of_im_lt_quarter hz))

lemma cosh_ne_zero_of_im_lt_quarter {z : ℂ} (hz : |z.im| < 1 / 4) : Complex.cosh z ≠ 0 :=
  Complex.slitPlane_ne_zero (cosh_mem_slitPlane_of_im_lt_quarter hz)

lemma two_mul_cosh_mem_slitPlane_of_im_lt_quarter {z : ℂ} (hz : |z.im| < 1 / 4) :
    (2 : ℂ) * Complex.cosh z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have h := cosh_re_pos_of_im_lt_quarter hz
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  linarith

/-- On the entire horizontal strip `|z.im| < 1 / 4` (for ALL `z.re ∈ ℝ`), `‖ctanh z‖ ≤ 1`. -/
lemma norm_ctanh_le_one_of_im_lt_quarter {z : ℂ} (hz : |z.im| < 1 / 4) : ‖ctanh z‖ ≤ 1 := by
  unfold ctanh
  rw [norm_div, div_le_one (norm_pos_iff.mpr (cosh_ne_zero_of_im_lt_quarter hz))]
  have hSq : ‖Complex.sinh z‖ ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      (complex_sinh_re_im z).1, (complex_sinh_re_im z).2,
      (complex_cosh_re_im z).1, (complex_cosh_re_im z).2]
    have hId1 : (Real.cosh z.re) ^ 2 = (Real.sinh z.re) ^ 2 + 1 := by
      have := Real.cosh_sq_sub_sinh_sq z.re; linarith
    have hId2 : (Real.cos z.im) ^ 2 = 1 - (Real.sin z.im) ^ 2 := by
      have := Real.sin_sq_add_cos_sq z.im; linarith
    have hSin : (Real.sin z.im) ^ 2 ≤ 1 / 16 := by
      have h1 : |Real.sin z.im| ≤ 1 / 4 := (Real.abs_sin_le_abs).trans hz.le
      have h2 : |Real.sin z.im| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2; norm_num at h2; exact h2
    nlinarith
  nlinarith [norm_nonneg (Complex.sinh z), norm_nonneg (Complex.cosh z)]

lemma differentiable_complex_sinh : Differentiable ℂ Complex.sinh := fun z => by
  change DifferentiableAt ℂ (fun w : ℂ => (Complex.exp w - Complex.exp (-w)) / 2) z
  exact ((Complex.differentiable_exp z).sub ((Complex.differentiable_exp (-z)).comp z differentiableAt_id.neg)).div_const 2

lemma differentiable_complex_cosh : Differentiable ℂ Complex.cosh := fun z => by
  change DifferentiableAt ℂ (fun w : ℂ => (Complex.exp w + Complex.exp (-w)) / 2) z
  exact ((Complex.differentiable_exp z).add ((Complex.differentiable_exp (-z)).comp z differentiableAt_id.neg)).div_const 2

lemma differentiableAt_ctanh_of_im_lt_quarter {z : ℂ} (hz : |z.im| < 1 / 4) :
    DifferentiableAt ℂ ctanh z :=
  (differentiable_complex_sinh z).div (differentiable_complex_cosh z) (cosh_ne_zero_of_im_lt_quarter hz)

/-- Open complex small-`β` strip containing `StripSmallBeta` for ALL `κ.re ∈ ℝ`. -/
def OmegaSmallBeta : Set (ℂ × ℂ) :=
  {p | |p.1.im| < 1 / 4 ∧ |p.2.im| < 1 / 4 ∧ (2 : ℝ) ^ 36 * ‖ctanh p.1‖ < 1}

/-- Physical real small-`β` strip (`0 ≤ β`, `2^36 tanh β < 1`, ALL `κ ≥ 0`). -/
def StripSmallBeta : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ (2 : ℝ) ^ 36 * Real.tanh p.1 < 1 ∧ 0 ≤ p.2}

lemma isOpen_omegaSmallBeta : IsOpen OmegaSmallBeta := by
  have h1 : IsOpen {p : ℂ × ℂ | |p.1.im| < 1 / 4} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const
  have h2 : IsOpen {p : ℂ × ℂ | |p.2.im| < 1 / 4} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const
  have h12 : IsOpen {p : ℂ × ℂ | |p.1.im| < 1 / 4 ∧ |p.2.im| < 1 / 4} := h1.inter h2
  have hCont : ContinuousOn (fun p : ℂ × ℂ => (2 : ℝ) ^ 36 * ‖ctanh p.1‖)
      {p : ℂ × ℂ | |p.1.im| < 1 / 4 ∧ |p.2.im| < 1 / 4} := fun p hp =>
    (continuousAt_const.mul ((differentiableAt_ctanh_of_im_lt_quarter hp.1).continuousAt.comp
      continuous_fst.continuousAt).norm).continuousWithinAt
  have h3 := hCont.isOpen_inter_preimage h12 (isOpen_Iio (a := (1 : ℝ)))
  have hEq : OmegaSmallBeta = {p : ℂ × ℂ | |p.1.im| < 1 / 4 ∧ |p.2.im| < 1 / 4} ∩
      (fun p : ℂ × ℂ => (2 : ℝ) ^ 36 * ‖ctanh p.1‖) ⁻¹' Iio 1 := by
    ext p; simp only [OmegaSmallBeta, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [hEq]; exact h3

lemma stripSmallBeta_subset_omegaSmallBeta {p : ℝ × ℝ} (hp : p ∈ StripSmallBeta) :
    ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaSmallBeta := by
  rcases hp with ⟨hβ, hSmall, _⟩
  refine ⟨by simp, by simp, ?_⟩
  rw [ctanh_ofReal, Complex.norm_real, Real.norm_of_nonneg (tanh_nonneg hβ)]
  exact hSmall

/-! ### 2. Plaquette-Cluster Polymer System & Exact Finite-Box Factorization -/

/-- Complex polymer activity of a link-connected plaquette cluster `γ : PlaqClusterZ4`. -/
def zSmallBetaC (p : ℂ × ℂ) (γ : PlaqClusterZ4) : ℂ :=
  (ctanh p.1) ^ γ.plaqs.card * (ctanh p.2) ^ (boundaryLinksZ4 γ.plaqs).card

/-- Real polymer activity of `γ : PlaqClusterZ4`. -/
def zSmallBetaR (β κ : ℝ) (γ : PlaqClusterZ4) : ℝ :=
  (Real.tanh β) ^ γ.plaqs.card * (Real.tanh κ) ^ (boundaryLinksZ4 γ.plaqs).card

lemma zSmallBetaR_ofReal (β κ : ℝ) (γ : PlaqClusterZ4) :
    (zSmallBetaR β κ γ : ℂ) = zSmallBetaC ((β : ℂ), (κ : ℂ)) γ := by
  unfold zSmallBetaR zSmallBetaC
  simp only [ctanh_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Plaquette-cluster incompatibility relation (shared link). -/
def incompatPlaq (γ₁ γ₂ : PlaqClusterZ4) : Prop :=
  ∃ p ∈ γ₁.plaqs, ∃ q ∈ γ₂.plaqs, sharesLinkZ4 p q

instance instDecidableRelIncompatPlaq : DecidableRel incompatPlaq := fun _ _ => by
  unfold incompatPlaq; infer_instance

lemma incompatPlaq_refl (γ : PlaqClusterZ4) : incompatPlaq γ γ :=
  let ⟨p, hp⟩ := γ.nonempty; ⟨p, hp, p, hp, sharesLinkZ4_refl p⟩

lemma incompatPlaq_symm (γ₁ γ₂ : PlaqClusterZ4) (h : incompatPlaq γ₁ γ₂) : incompatPlaq γ₂ γ₁ :=
  let ⟨p, hp, q, hq, hs⟩ := h; ⟨q, hq, p, hp, sharesLinkZ4_symm hs⟩

private lemma card_boundaryLinksZ4_shift (w : SiteZ4) (S : Finset PlaqZ4) :
    (boundaryLinksZ4 (S.map (shiftPlaqZ4 w))).card = (boundaryLinksZ4 S).card := by
  have hEdgeIff : ∀ (e' : LinkZ4) (q : PlaqZ4),
      shiftLinkZ4 w e' ∈ plaqEdgesZ4 (shiftPlaqZ4 w q) ↔ e' ∈ plaqEdgesZ4 q := fun e' q => by
    rw [shiftPlaqZ4_edges, Finset.mem_map]
    exact ⟨fun ⟨l, hl, hEq⟩ => (shiftLinkZ4 w).injective hEq ▸ hl, fun h => ⟨e', h, rfl⟩⟩
  have hBdryEq : ∀ e' : LinkZ4, boundaryZ4 (S.map (shiftPlaqZ4 w)) (shiftLinkZ4 w e') = boundaryZ4 S e' := fun e' => by
    rw [boundaryZ4, boundaryZ4, Finset.sum_map]
    exact Finset.sum_congr rfl fun q _ => by simp only [hEdgeIff e' q]
  have hMap : boundaryLinksZ4 (S.map (shiftPlaqZ4 w)) = (boundaryLinksZ4 S).map (shiftLinkZ4 w) := by
    ext e
    simp only [boundaryLinksZ4, Finset.mem_filter, Finset.mem_map, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, he⟩, hB⟩
      rw [shiftPlaqZ4_edges, Finset.mem_map] at he
      rcases he with ⟨e', he', rfl⟩
      exact ⟨e', ⟨⟨p, hp, he'⟩, (hBdryEq e').symm.trans hB⟩, rfl⟩
    · rintro ⟨e', ⟨⟨p, hp, he'⟩, hB⟩, rfl⟩
      refine ⟨⟨shiftPlaqZ4 w p, ⟨p, hp, rfl⟩, ?_⟩, (hBdryEq e').trans hB⟩
      rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e', he', rfl⟩
  rw [hMap, Finset.card_map]

/-- 4D `ℤ₂` gauge–Higgs small-`β` plaquette-cluster polymer system as a `PlaqPolymerSystem4D`. -/
def ghSmallBetaSystem (β κ : ℝ) : PlaqPolymerSystem4D where
  P := PlaqClusterZ4
  decEq := inferInstance
  plaqs := PlaqClusterZ4.plaqs
  plaqs_inj := fun _ _ h => PlaqClusterZ4.ext h
  nonempty := PlaqClusterZ4.nonempty
  connected := PlaqClusterZ4.connected
  shift := shiftClusterZ4
  plaqs_shift := fun _ _ => rfl
  polymersIn := clustersIn
  mem_polymersIn_iff := mem_clustersIn_iff
  zR := zSmallBetaR β κ
  zR_shift := fun w γ => by
    unfold zSmallBetaR shiftClusterZ4
    simp only [Finset.card_map, card_boundaryLinksZ4_shift]

abbrev anchorPlaq (γ : PlaqClusterZ4) : SiteZ4 := (ghSmallBetaSystem 0 0).anchor γ
abbrev aPlaq (γ : PlaqClusterZ4) : ℝ := (ghSmallBetaSystem 0 0).a γ
abbrev bPlaq (γ : PlaqClusterZ4) : ℝ := (ghSmallBetaSystem 0 0).b γ

/-- Exact bijection between subsets of a finite plaquette set `U` and compatible sets of
link-connected clusters in `clustersIn U`, preserving cardinality and boundary-link count. -/
theorem sum_subsets_eq_polymerZR_smallBeta (U : Finset PlaqZ4) (β κ : ℝ) :
    (∑ S ∈ U.powerset, (Real.tanh β) ^ S.card * (Real.tanh κ) ^ (boundaryLinksZ4 S).card) =
      polymerZR (ghSmallBetaSystem β κ).incompat (ghSmallBetaSystem β κ).zR (clustersIn U) := by
  classical
  let compOf : Finset PlaqZ4 → PlaqZ4 → Finset PlaqZ4 := fun S p =>
    S.filter (fun q => Relation.ReflTransGen (adjInZ4 S) p q)
  have hSymm : ∀ (S : Finset PlaqZ4) {a b}, Relation.ReflTransGen (adjInZ4 S) a b →
      Relation.ReflTransGen (adjInZ4 S) b a := fun S {a b} hP => by
    induction hP with
    | refl => exact .refl
    | @tail u v _ huv ih => exact Relation.ReflTransGen.head ⟨huv.2.1, huv.1, sharesLinkZ4_symm huv.2.2⟩ ih
  have hCompSpec : ∀ (S : Finset PlaqZ4) (p : PlaqZ4), p ∈ S →
      (compOf S p).Nonempty ∧ IsLinkConnectedZ4 (compOf S p) := fun S p hp => by
    have hpMem : p ∈ compOf S p := Finset.mem_filter.mpr ⟨hp, .refl⟩
    refine ⟨⟨p, hpMem⟩, fun x hx y hy => ?_⟩
    have hSub : ∀ {a b}, a ∈ compOf S p → Relation.ReflTransGen (adjInZ4 S) a b →
        Relation.ReflTransGen (adjInZ4 (compOf S p)) a b := by
      intro a b ha hPath
      induction hPath with
      | refl => exact .refl
      | @tail u v huv hStep ih =>
        have huC : u ∈ compOf S p := Finset.mem_filter.mpr ⟨hStep.1, (Finset.mem_filter.mp ha).2.trans huv⟩
        have hvC : v ∈ compOf S p := Finset.mem_filter.mpr ⟨hStep.2.1, (Finset.mem_filter.mp ha).2.trans (huv.tail hStep)⟩
        exact ih.tail ⟨huC, hvC, hStep.2.2⟩
    exact hSub hx ((hSymm S (Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2)
  let decomp : Finset PlaqZ4 → Finset PlaqClusterZ4 := fun S =>
    S.attach.image fun p => ⟨compOf S p.1, (hCompSpec S p.1 p.2).1, (hCompSpec S p.1 p.2).2⟩
  let recon : Finset PlaqClusterZ4 → Finset PlaqZ4 := fun Γ => Γ.biUnion PlaqClusterZ4.plaqs
  have hDecompComp : ∀ S : Finset PlaqZ4, IsCompatible (ghSmallBetaSystem β κ).incompat (decomp S) :=
    fun S γ₁ h₁ γ₂ h₂ hne hInc => by
      rcases Finset.mem_image.mp h₁ with ⟨⟨p₁, _⟩, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨p₂, _⟩, _, rfl⟩
      rcases hInc with ⟨q₁, hq₁, q₂, hq₂, hSh⟩
      have h12 : Relation.ReflTransGen (adjInZ4 S) p₁ p₂ :=
        ((Finset.mem_filter.mp hq₁).2.tail ⟨(Finset.mem_filter.mp hq₁).1, (Finset.mem_filter.mp hq₂).1, hSh⟩).trans
          (hSymm S (Finset.mem_filter.mp hq₂).2)
      apply hne; apply PlaqClusterZ4.ext; ext x
      simp only [compOf, Finset.mem_filter]
      exact ⟨fun ⟨hx, h1x⟩ => ⟨hx, (hSymm S h12).trans h1x⟩, fun ⟨hx, h2x⟩ => ⟨hx, h12.trans h2x⟩⟩
  have hReconDecomp : ∀ S : Finset PlaqZ4, recon (decomp S) = S := fun S => by
    ext q; simp only [recon, decomp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hq⟩ => (Finset.mem_filter.mp hq).1, fun hq => ⟨_, ⟨q, hq, rfl⟩, Finset.mem_filter.mpr ⟨hq, .refl⟩⟩⟩
  unfold polymerZR
  refine Finset.sum_nbij' decomp recon ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hSU : S ⊆ U := Finset.mem_powerset.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, hDecompComp S⟩
    rcases Finset.mem_image.mp hγ with ⟨⟨p, _⟩, _, rfl⟩
    exact mem_clustersIn_iff.mpr ((Finset.filter_subset _ S).trans hSU)
  · intro Γ hΓ
    exact Finset.mem_powerset.mpr (Finset.biUnion_subset.mpr fun γ hγ =>
      mem_clustersIn_iff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ))
  · intro S _; exact hReconDecomp S
  · intro Γ hΓ
    have hComp := (Finset.mem_filter.mp hΓ).2
    have hCompEq : ∀ γ₀ ∈ Γ, ∀ p ∈ γ₀.plaqs, compOf (Γ.biUnion PlaqClusterZ4.plaqs) p = γ₀.plaqs := fun γ₀ hγ₀ p hpγ₀ => by
      ext x; simp only [compOf, Finset.mem_filter]; constructor
      · rintro ⟨_, hPath⟩
        have hStay : ∀ {b}, Relation.ReflTransGen (adjInZ4 (Γ.biUnion PlaqClusterZ4.plaqs)) p b → b ∈ γ₀.plaqs := by
          intro b hP; induction hP with
          | refl => exact hpγ₀
          | @tail u v _ huv ih =>
            rcases Finset.mem_biUnion.mp huv.2.1 with ⟨γ₁, hγ₁, hvγ₁⟩
            by_cases h01 : γ₀ = γ₁; exact h01 ▸ hvγ₁
            exact absurd ⟨u, ih, v, hvγ₁, huv.2.2⟩ (hComp γ₀ hγ₀ γ₁ hγ₁ h01)
        exact hStay hPath
      · intro hx; refine ⟨Finset.mem_biUnion.mpr ⟨γ₀, hγ₀, hx⟩, ?_⟩
        have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 γ₀.plaqs) p b →
            Relation.ReflTransGen (adjInZ4 (Γ.biUnion PlaqClusterZ4.plaqs)) p b := by
          intro b hP; induction hP with
          | refl => exact .refl
          | @tail u v _ huv ih =>
            exact ih.tail ⟨Finset.mem_biUnion.mpr ⟨γ₀, hγ₀, huv.1⟩, Finset.mem_biUnion.mpr ⟨γ₀, hγ₀, huv.2.1⟩, huv.2.2⟩
        exact hLift (γ₀.connected p hpγ₀ x hx)
    ext γ; simp only [decomp, recon, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hp, hEq⟩
      rcases Finset.mem_biUnion.mp hp with ⟨γ₀, hγ₀, hpγ₀⟩
      have hγEq : γ = γ₀ := hEq ▸ PlaqClusterZ4.ext (hCompEq γ₀ hγ₀ p hpγ₀)
      exact hγEq ▸ hγ₀
    · intro hγ; obtain ⟨p, hp⟩ := γ.nonempty
      exact ⟨p, Finset.mem_biUnion.mpr ⟨γ, hγ, hp⟩, PlaqClusterZ4.ext (hCompEq γ hγ p hp)⟩
  · intro S _
    have hComp := hDecompComp S
    have hRecon : (decomp S).biUnion PlaqClusterZ4.plaqs = S := hReconDecomp S
    have hDisjP : Set.PairwiseDisjoint (decomp S : Set PlaqClusterZ4) PlaqClusterZ4.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
      Finset.disjoint_left.mpr fun p hp₁ hp₂ => hComp γ₁ h₁ γ₂ h₂ hne ⟨p, hp₁, p, hp₂, sharesLinkZ4_refl p⟩
    have hCardS : S.card = ∑ γ ∈ decomp S, γ.plaqs.card := by
      conv_lhs => rw [← hRecon]
      exact Finset.card_biUnion hDisjP
    have hDisjB : Set.PairwiseDisjoint (decomp S : Set PlaqClusterZ4) (fun γ => boundaryLinksZ4 γ.plaqs) :=
      fun γ₁ h₁ γ₂ h₂ hne => Finset.disjoint_left.mpr fun e he₁ he₂ => by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he₁).1 with ⟨p₁, hp₁, hep₁⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he₂).1 with ⟨p₂, hp₂, hep₂⟩
        exact hComp γ₁ h₁ γ₂ h₂ hne ⟨p₁, hp₁, p₂, hp₂, e, hep₁, hep₂⟩
    have hBdryEq : boundaryLinksZ4 S = (decomp S).biUnion (fun γ => boundaryLinksZ4 γ.plaqs) := by
      ext e; simp only [boundaryLinksZ4, Finset.mem_filter, Finset.mem_biUnion]
      have hBdrySum : boundaryZ4 S e = ∑ γ ∈ decomp S, boundaryZ4 γ.plaqs e := by
        conv_lhs => rw [← hRecon]
        rw [boundaryZ4, Finset.sum_biUnion hDisjP]; rfl
      constructor
      · rintro ⟨⟨p, hpS, hep⟩, hBe⟩
        rw [← hRecon, Finset.mem_biUnion] at hpS; rcases hpS with ⟨γ, hγ, hpγ⟩
        refine ⟨γ, hγ, ⟨p, hpγ, hep⟩, ?_⟩
        have hOther : ∀ γ' ∈ decomp S, γ' ≠ γ → boundaryZ4 γ'.plaqs e = 0 := fun γ' hγ' hne =>
          Finset.sum_eq_zero fun q hq => by
            have hNot : e ∉ plaqEdgesZ4 q := fun heq => hComp γ hγ γ' hγ' hne.symm ⟨p, hpγ, q, hq, e, hep, heq⟩
            simp [hNot]
        rwa [hBdrySum, Finset.sum_eq_single γ hOther (fun h => absurd hγ h)] at hBe
      · rintro ⟨γ, hγ, ⟨p, hpγ, hep⟩, hBγ⟩
        refine ⟨⟨p, hRecon ▸ Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩, hep⟩, ?_⟩
        have hOther : ∀ γ' ∈ decomp S, γ' ≠ γ → boundaryZ4 γ'.plaqs e = 0 := fun γ' hγ' hne =>
          Finset.sum_eq_zero fun q hq => by
            have hNot : e ∉ plaqEdgesZ4 q := fun heq => hComp γ hγ γ' hγ' hne.symm ⟨p, hpγ, q, hq, e, hep, heq⟩
            simp [hNot]
        rwa [hBdrySum, Finset.sum_eq_single γ hOther (fun h => absurd hγ h)]
    have hCardB : (boundaryLinksZ4 S).card = ∑ γ ∈ decomp S, (boundaryLinksZ4 γ.plaqs).card := by
      rw [hBdryEq, Finset.card_biUnion hDisjB]
    change (Real.tanh β) ^ S.card * (Real.tanh κ) ^ (boundaryLinksZ4 S).card =
      ∏ γ ∈ decomp S, ((Real.tanh β) ^ γ.plaqs.card * (Real.tanh κ) ^ (boundaryLinksZ4 γ.plaqs).card)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hCardS, hCardB]

private lemma boundaryZ4_map_embedLink4D {L : Fin 4 → ℕ} (S : Finset (Z2D4.Plaq4D L)) (e : Link4D L) :
    boundaryZ4 (S.map embedPlaq4D) (embedLink4D e) = boundary4D S e := by
  rw [boundaryZ4, boundary4D, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hIff : embedLink4D e ∈ plaqEdgesZ4 (embedPlaq4D p) ↔ e ∈ plaq4DEdges p := by
    rw [embedPlaq4D_edges, Finset.mem_map]
    exact ⟨fun ⟨l, hl, hEq⟩ => embedLink4D.injective hEq ▸ hl, fun h => ⟨e, h, rfl⟩⟩
  simp only [hIff]

/-- **Exact Finite-Box Small-`β` Polymer Factorization of `partitionFnProca4D`.** -/
theorem partitionFnProca4D_eq_smallBeta_polymerZR (L : Fin 4 → ℕ) (β κ : ℝ) :
    partitionFnProca4D L β κ =
      (2 * Real.cosh κ) ^ Fintype.card (Link4D L) * (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) *
        polymerZR (ghSmallBetaSystem β κ).incompat (ghSmallBetaSystem β κ).zR
          ((ghSmallBetaSystem β κ).boxPolymers 0 L) := by
  rw [partitionFnProca4D_character_expansion]
  have hCardCfg : (Fintype.card (Z2Config4D L) : ℝ) = (2 : ℝ) ^ Fintype.card (Link4D L) := by
    simp [Z2Config4D, Fintype.card_pi, ZMod.card]
  have hHT : htZGH4D L β κ =
      polymerZR (ghSmallBetaSystem β κ).incompat (ghSmallBetaSystem β κ).zR
        ((ghSmallBetaSystem β κ).boxPolymers 0 L) := by
    have hBox0 : shiftedBoxPlaqs 0 L = boxPlaqs L := by
      ext p; simp only [shiftedBoxPlaqs, Finset.mem_map, shiftPlaqZ4_apply]
      have hId : ∀ q : PlaqZ4, (q.1, shiftSiteZ4 0 q.2) = q := fun q => Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4])
      simp [hId]
    change htZGH4D L β κ = polymerZR (ghSmallBetaSystem β κ).incompat (ghSmallBetaSystem β κ).zR
      (clustersIn (shiftedBoxPlaqs 0 L))
    rw [hBox0, ← sum_subsets_eq_polymerZR_smallBeta (boxPlaqs L) β κ]
    unfold htZGH4D htWeightGH4D
    refine Finset.sum_nbij' (fun S : Finset (Z2D4.Plaq4D L) => S.map embedPlaq4D)
      (fun T : Finset PlaqZ4 => Finset.univ.filter fun p : Z2D4.Plaq4D L => embedPlaq4D p ∈ T) ?_ ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_powerset.mpr fun q hq => by
        rcases Finset.mem_map.mp hq with ⟨p, _, rfl⟩; exact Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩
    · intro _ _; exact Finset.mem_univ _
    · intro S _; ext p; simp
    · intro T hT; ext q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
        rcases Finset.mem_map.mp (Finset.mem_powerset.mp hT hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
    · intro S _
      have hSD : symmDiff (∅ : Finset (Z2D4.Plaq4D L)) S = S := by simp
      have hBdry : boundaryLinksZ4 (S.map embedPlaq4D) = (boundaryLinks4D S).map embedLink4D := by
        ext e; simp only [boundaryLinksZ4, boundaryLinks4D, Finset.mem_filter, Finset.mem_map, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, ⟨p, hp, rfl⟩, he⟩, hB⟩
          have he' : e ∈ (plaq4DEdges p).map embedLink4D := by rwa [← embedPlaq4D_edges]
          rcases Finset.mem_map.mp he' with ⟨e₀, he₀, rfl⟩
          exact ⟨e₀, (boundaryZ4_map_embedLink4D S e₀).symm.trans hB, rfl⟩
        · rintro ⟨e₀, hB0, rfl⟩
          have hEx : ∃ p ∈ S, e₀ ∈ plaq4DEdges p := by
            by_contra hNone; push Not at hNone
            exact one_ne_zero (hB0.symm.trans (Finset.sum_eq_zero fun p hp => by simp [hNone p hp]))
          rcases hEx with ⟨p, hp, hep⟩
          refine ⟨⟨embedPlaq4D p, ⟨p, hp, rfl⟩, by rw [embedPlaq4D_edges]; exact Finset.mem_map.mpr ⟨e₀, hep, rfl⟩⟩, ?_⟩
          exact (boundaryZ4_map_embedLink4D S e₀).trans hB0
      rw [hSD, Finset.card_map, hBdry, Finset.card_map]
  rw [hCardCfg, hHT, mul_pow]; ring

/-! ### 3. Uniform Complex Kotecký–Preiss Decay on `OmegaSmallBeta` -/

/-- Uniform complex Kotecký–Preiss decay condition and origin-anchor bound `≤ 1 / 4` throughout
`OmegaSmallBeta`. -/
theorem smallBeta_kpDecay_and_origin {p : ℂ × ℂ} (hp : p ∈ OmegaSmallBeta) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond incompatPlaq (zSmallBetaC p) aPlaq bPlaq (clustersIn U)) ∧
    (∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq anchorPlaq (clustersIn U) 0,
      ‖zSmallBetaC p γ‖ * Real.exp (aPlaq γ + bPlaq γ) ≤ 1 / 4) := by
  classical
  set t : ℝ := ‖ctanh p.1‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have hKappa1 : ‖ctanh p.2‖ ≤ 1 := norm_ctanh_le_one_of_im_lt_quarter hp.2.1
  have hAct : ∀ γ : PlaqClusterZ4, ‖zSmallBetaC p γ‖ ≤ t ^ γ.plaqs.card := fun γ => by
    unfold zSmallBetaC; rw [norm_mul, norm_pow, norm_pow]
    have hKpow : ‖ctanh p.2‖ ^ (boundaryLinksZ4 γ.plaqs).card ≤ 1 := pow_le_one₀ (norm_nonneg _) hKappa1
    have hTpow : 0 ≤ t ^ γ.plaqs.card := pow_nonneg ht0 _; nlinarith
  set q : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * t
  have hq0 : 0 ≤ q := by positivity
  have hqSmall : q < 1 / 1024 := by
    have h1 : q ≤ (2 : ℝ) ^ 20 * 64 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp_three_le_64' (by positivity)) ht0
    have h2 : (2 : ℝ) ^ 36 * t < 1 := hp.2.2; linarith
  have hPlaq : ∀ (U : Finset PlaqZ4) (p₀ : PlaqZ4),
      ∑ γ ∈ (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r),
        ‖zSmallBetaC p γ‖ * Real.exp (aPlaq γ + bPlaq γ) ≤ 1 / 24 := fun U p₀ => by
    set T := (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r)
    have hCard : ∀ m : ℕ, (T.filter (fun γ => γ.plaqs.card = m)).card ≤ 42 * (2 ^ 20) ^ m := fun m => by
      let R := insert p₀ (plaqNeighborsZ4 p₀)
      have hRcard : R.card ≤ 21 := (Finset.card_insert_le p₀ _).trans (by have := card_plaqNeighborsZ4_le_twenty p₀; omega)
      have hMaps : ∀ γ ∈ T.filter (fun γ => γ.plaqs.card = m), γ.plaqs ∈ R.biUnion (fun r => frontierClustersZ4 U {r} m) := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hT, hC⟩; rcases Finset.mem_filter.mp hT with ⟨hIn, r, hrγ, hSh⟩
        exact Finset.mem_biUnion.mpr ⟨r,
          if hrp : r = p₀ then hrp ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem (mem_plaqNeighborsZ4_iff.mpr ⟨hrp, hSh⟩),
          mem_frontierClustersZ4_iff.mpr ⟨mem_clustersIn_iff.mp hIn, hC, fun x hx => ⟨r, hrγ, Finset.mem_singleton_self r, γ.connected r hrγ x hx⟩⟩⟩
      calc (T.filter (fun γ => γ.plaqs.card = m)).card ≤ (R.biUnion (fun r => frontierClustersZ4 U {r} m)).card :=
            Finset.card_le_card_of_injOn PlaqClusterZ4.plaqs hMaps (fun _ _ _ _ h => PlaqClusterZ4.ext h)
        _ ≤ ∑ r ∈ R, (frontierClustersZ4 U {r} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun r _ => by simpa using card_frontierClustersZ4_le U m {r}
        _ ≤ 21 * (2 * (2 ^ 20) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
        _ = 42 * (2 ^ 20) ^ m := by ring
    have hTerm : ∀ γ : PlaqClusterZ4, ‖zSmallBetaC p γ‖ * Real.exp (aPlaq γ + bPlaq γ) ≤ (Real.exp 3 * t) ^ γ.plaqs.card := fun γ => by
      change ‖zSmallBetaC p γ‖ * Real.exp ((γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ)) ≤ _
      rw [show (γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ) = (γ.plaqs.card : ℝ) * 3 by ring,
        Real.exp_nat_mul, mul_comm (Real.exp 3), mul_pow]
      exact mul_le_mul_of_nonneg_right (hAct γ) (pow_nonneg (Real.exp_nonneg 3) _)
    calc _ ≤ ∑ γ ∈ T, (Real.exp 3 * t) ^ γ.plaqs.card := Finset.sum_le_sum fun γ _ => hTerm γ
      _ = ∑ m ∈ Finset.Icc 1 U.card, ((T.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 3 * t) ^ m := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : PlaqClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 U.card)]
            · exact Finset.sum_congr rfl fun m _ => by
                rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2], Finset.sum_const, nsmul_eq_mul]
            · intro γ hγ
              exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
                Finset.card_le_card (mem_clustersIn_iff.mp (Finset.mem_filter.mp hγ).1)⟩
      _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
            have hC : ((T.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by exact_mod_cast hCard m
            exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq
              (by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc])
      _ = 42 * ∑ m ∈ Finset.Icc 1 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 42 * (q ^ 1 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 1 U.card) (by norm_num)
      _ ≤ 1 / 24 := by rw [pow_one, mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - q)]; linarith
  refine ⟨fun U => ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by change 0 ≤ 2 * _; positivity, fun γ _ => ?_⟩, fun U => ?_⟩
  · have hSub : closedNbhd incompatPlaq (clustersIn U) γ ⊆
        γ.plaqs.biUnion (fun p₀ => (clustersIn U).filter (fun γ' => ∃ r ∈ γ'.plaqs, sharesLinkZ4 p₀ r)) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hIn, p₀, hp₀, r, hr, hSh⟩
      exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hIn, r, hr, hSh⟩⟩
    calc _ ≤ ∑ γ' ∈ γ.plaqs.biUnion _, ‖zSmallBetaC p γ'‖ * Real.exp (aPlaq γ' + bPlaq γ') :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ (clustersIn U).filter (fun γ' => ∃ r ∈ γ'.plaqs, sharesLinkZ4 p₀ r),
            ‖zSmallBetaC p γ'‖ * Real.exp (aPlaq γ' + bPlaq γ') :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => (hPlaq U p₀).trans (by norm_num)
      _ = aPlaq γ := by simp [aPlaq, PlaqPolymerSystem4D.a]; rfl
  · have hSub : lexEq anchorPlaq (clustersIn U) 0 ⊆
        originPlaqsZ4.biUnion (fun p₀ => (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r)) := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hIn, hAnc⟩
      obtain ⟨p₀, hp₀, hp₀Eq⟩ := (ghSmallBetaSystem 0 0).exists_plaq_base_eq_anchor γ
      change p₀.2 = anchorPlaq γ at hp₀Eq; rw [hAnc] at hp₀Eq
      exact Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_image.mpr ⟨p₀.1, Finset.mem_univ _, Prod.ext rfl hp₀Eq.symm⟩,
        Finset.mem_filter.mpr ⟨hIn, p₀, hp₀, sharesLinkZ4_refl p₀⟩⟩
    calc _ ≤ ∑ γ ∈ originPlaqsZ4.biUnion _, ‖zSmallBetaC p γ‖ * Real.exp (aPlaq γ + bPlaq γ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ p₀ ∈ originPlaqsZ4, ∑ γ ∈ (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r),
            ‖zSmallBetaC p γ‖ * Real.exp (aPlaq γ + bPlaq γ) :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _p₀ ∈ originPlaqsZ4, (1 / 24 : ℝ) := Finset.sum_le_sum fun p₀ _ => hPlaq U p₀
      _ = 1 / 4 := by rw [Finset.sum_const, card_originPlaqsZ4, nsmul_eq_mul]; norm_num

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
