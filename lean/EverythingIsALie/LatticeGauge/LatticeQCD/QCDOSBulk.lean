/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.GrassmannOS
import EverythingIsALie.LatticeGauge.LatticeQCD.QCDCorrelations
import EverythingIsALie.LatticeGauge.SUN.D4LocalLinkObs

/-!
# Infinite-Volume Bulk Expectations for Coupled 4D Dynamical-Quark Lattice QCD

Establishes the infinite-volume bulk-limit foundations for 4D `SU(N)` Wilson-fermion Lattice QCD:

1. **Exact Identification of Coupled and OS Boltzmann Weights (`boltzmann4D_eq_wilsonBoltzmannSUN_4D`,
   `qcdPartitionFnCoupled_eq_qcdPartitionFn`):**
   Matches the `β / N`-normalized plaquette Boltzmann weight used in the cluster expansion to the
   OS weight `wilsonBoltzmannSUN_4D N (β / N)`.
2. **Infinite-Volume Bulk Coupled 4D QCD Expectations (`qcdBulkExpect`):**
   Proves exhaustion-independent bulk convergence, `ℤ⁴`-translation invariance, and uniform norm
   bounds for all `F : LocalLinkObs N` throughout `InCoupledQCDWindow N Nf β κ`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.Z2D4Thermo EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.LatticeGauge.Grassmann EverythingIsALie.Lie MeasureTheory Filter Topology
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Exact Identification of `boltzmann4D` and `wilsonBoltzmannSUN_4D` -/

private def plaqEquiv4D (L : Fin 4 → ℕ) : Z2D4.Plaq4D L ≃ EverythingIsALie.LatticeGauge.Plaq4D L where
  toFun p := ⟨⟨(p.1, p.2.1), p.2.2.2.1⟩, ⟨p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩⟩
  invFun p := ⟨p.1.1.1, p.1.1.2, ⟨p.2.1, p.1.2, p.2.2.1, p.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma stepSite_eq_step4D {L : Fin 4 → ℕ} (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) :
    stepSite v μ h = step4D v μ h :=
  funext fun ρ => by by_cases hρ : ρ = μ <;> simp [stepSite, step4D, hρ]

lemma boltzmann4D_eq_wilsonBoltzmannSUN_4D (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) (U : Config4D N L) :
    boltzmann4D N β U = wilsonBoltzmannSUN_4D N (β / (N : ℝ)) U := by
  unfold boltzmann4D wilsonBoltzmannSUN_4D wilsonActionSUN_4D linkWeight
  rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; congr 1
  refine Fintype.sum_equiv (plaqEquiv4D L) _ _ fun p => ?_
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  simp only [plaqHol4D, plaqSUN_4D, plaqEquiv4D, Equiv.coe_fn_mk,
    SU2D4Coupled.plaqEdge1, SU2D4Coupled.plaqEdge2, SU2D4Coupled.plaqEdge3, SU2D4Coupled.plaqEdge4,
    mkLink4D, stepSite_eq_step4D]

lemma qcdPartitionFnCoupled_eq_qcdPartitionFn (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (NfPairs : ℕ) :
    qcdPartitionFnCoupled N L β κ (2 * NfPairs) = qcdPartitionFn N L (β / (N : ℝ)) κ NfPairs := by
  unfold qcdPartitionFnCoupled qcdPartitionFn qcdBoltzmannWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) = _
  rw [boltzmann4D_eq_wilsonBoltzmannSUN_4D, pow_mul]

/-! ### 2. Infinite-Volume Bulk Coupled 4D QCD Expectation for `LocalLinkObs N` -/

section QCDBulk

/-- Finite-volume coupled 4D dynamical-quark QCD expectation of `F : LocalLinkObs N` on `B : BoxZ4`. -/
def qcdExpectBox (N Nf : ℕ) (B : BoxZ4) (β κ : ℝ) (F : LocalLinkObs N) : ℂ :=
  (∫ U : Config4D N B.L, F.1 (extendBoxSUN B.lo U) * (((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)) ∂(μConfig4D N B.L)) /
    (qcdPartitionFnCoupled N B.L β κ Nf : ℂ)

/-- Infinite-volume bulk coupled 4D QCD expectation of `F : LocalLinkObs N` (centered-cube limit). -/
def qcdBulkExpect (N Nf : ℕ) (β κ : ℝ) (F : LocalLinkObs N) : ℂ :=
  limUnder atTop (fun n : ℕ => qcdExpectBox N Nf (centeredBox n) β κ F)

/-- Real-valued finite-volume coupled 4D QCD expectation on `B : BoxZ4`. -/
def qcdExpectBoxReal (N Nf : ℕ) (B : BoxZ4) (β κ : ℝ) (f : (LinkZ4 → CompactSU N) → ℝ) : ℝ :=
  (∫ U : Config4D N B.L, f (extendBoxSUN B.lo U) * (boltzmann4D N β U * (wilsonDirac U κ).det.re ^ Nf) ∂(μConfig4D N B.L)) /
    qcdPartitionFnCoupled N B.L β κ Nf

lemma qcdExpectBox_re_im (N Nf : ℕ) (B : BoxZ4) (β κ : ℝ) (F : LocalLinkObs N) :
    (qcdExpectBox N Nf B β κ F).re = qcdExpectBoxReal N Nf B β κ (fun U => (F.1 U).re) ∧
    (qcdExpectBox N Nf B β κ F).im = qcdExpectBoxReal N Nf B β κ (fun U => (F.1 U).im) := by
  have hwt : Continuous (fun U : Config4D N B.L => boltzmann4D N β U * (wilsonDirac U κ).det.re ^ Nf) :=
    (continuous_finsetProd _ fun p _ => (continuous_linkWeight N β).comp (continuous_plaqHol4D N p)).mul ((Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow Nf)
  have hint : Integrable (fun U : Config4D N B.L => F.1 (extendBoxSUN B.lo U) * ((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)) (μConfig4D N B.L) :=
    integrable_of_continuous_config4D ((F.cont_box B.lo B.L).mul (Complex.continuous_ofReal.comp hwt))
  unfold qcdExpectBox qcdExpectBoxReal; rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
  exact ⟨congrArg (· / _) ((Complex.reCLM.integral_comp_comm hint).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]))),
    congrArg (· / _) ((Complex.imCLM.integral_comp_comm hint).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])))⟩

/-- Exact finite-volume `ℤ⁴`-translation invariance of `qcdExpectBox`. -/
theorem qcdExpectBox_translate (N Nf : ℕ) (B : BoxZ4) (w : SiteZ4) (β κ : ℝ) (F : LocalLinkObs N) :
    qcdExpectBox N Nf (shiftBoxZ4 w B) β κ (shiftLocalLinkObs w F) = qcdExpectBox N Nf B β κ F := by
  unfold qcdExpectBox shiftBoxZ4; dsimp only
  simp_rw [shiftLocalLinkObs_apply, show ∀ U : Config4D N B.L, (fun e => extendBoxSUN (SU2D4Bulk.shiftSiteZ4 w B.lo) U (shiftLinkZ4 w e)) = extendBoxSUN B.lo U from fun U => funext fun e => extendBoxSUN_shift B.lo w U e]

private lemma integral_mul_sum_compatible_eq_sum_touch_box {N : ℕ} {B : BoxZ4}
    (Λ : Finset LinkClusterZ4) (hΛ : Λ ⊆ boxLinkPolymers B.lo B.L)
    (ψ : LinkClusterZ4 → (LinkZ4 → CompactSU N) → ℝ)
    (hloc : ∀ F U V, (∀ e ∈ F.1, U e = V e) → ψ F U = ψ F V)
    (hcont : ∀ F, Continuous (fun U : Config4D N B.L => ψ F (extendBoxSUN B.lo U)))
    (S : Finset LinkZ4) (f : (LinkZ4 → CompactSU N) → ℝ)
    (hf_cont : Continuous (fun U : Config4D N B.L => f (extendBoxSUN B.lo U)))
    (hf_dep : ∀ U V : LinkZ4 → CompactSU N, (∀ e ∈ S, U e = V e) → f U = f V) :
    let zR : LinkClusterZ4 → ℝ := fun F => ∫ u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N, ψ F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N)
    let touchS := touchVerts Λ (linkVertsZ4 S)
    let forb (ΓS : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    (∫ U : Config4D N B.L, ∑ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat),
        f (extendBoxSUN B.lo U) * ∏ F ∈ Γ, ψ F (extendBoxSUN B.lo U) ∂(μConfig4D N B.L)) =
      ∑ ΓS ∈ touchS.powerset.filter (IsCompatible vertIncompat),
        (∫ U : Config4D N B.L, f (extendBoxSUN B.lo U) * ∏ F ∈ ΓS, ψ F (extendBoxSUN B.lo U) ∂(μConfig4D N B.L)) *
          polymerZR vertIncompat zR (Λ \ forb ΓS) := by
  intro zR touchS forb
  rw [integral_finsetSum (f := fun Γ U => f (extendBoxSUN B.lo U) * ∏ F ∈ Γ, ψ F (extendBoxSUN B.lo U)) _
    fun Γ _ => integrable_of_continuous_config4D (hf_cont.mul (continuous_finsetProd Γ fun F _ => hcont F))]
  have hmaps : ∀ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat), Γ.filter (fun F => F ∈ touchS) ∈ touchS.powerset.filter (IsCompatible vertIncompat) :=
    fun Γ hΓ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun F hF => (Finset.mem_filter.mp hF).2, isCompatible_subset (Finset.filter_subset _ _) (Finset.mem_filter.mp hΓ).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun ΓS hΓS => ?_
  have hΓSsub : ΓS ⊆ Λ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓS).1).trans (touchVerts_subset Λ _)
  have hΓScomp : IsCompatible vertIncompat ΓS := (Finset.mem_filter.mp hΓS).2
  rw [polymerZR, Finset.mul_sum]; refine Finset.sum_bij (fun Γ _ => Γ \ ΓS) ?_ ?_ ?_ ?_
  · intro Γ hΓ; have ⟨hΓmem, hfilt⟩ := Finset.mem_filter.mp hΓ; have hΓsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓmem).1
    have hΓcomp := (Finset.mem_filter.mp hΓmem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun G hG => Finset.mem_sdiff.mpr ⟨hΓsub (Finset.mem_sdiff.mp hG).1, fun hForb => ?_⟩, isCompatible_subset Finset.sdiff_subset hΓcomp⟩
    rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hForb).2 with ⟨v, hvG, hvU⟩; rcases Finset.mem_union.mp hvU with hvS | hvΓS
    · exact (Finset.mem_sdiff.mp hG).2 (hfilt ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hG).1, Finset.mem_filter.mpr ⟨hΓsub (Finset.mem_sdiff.mp hG).1, Finset.not_disjoint_iff.mpr ⟨v, hvG, hvS⟩⟩⟩)
    · rcases Finset.mem_biUnion.mp hvΓS with ⟨F, hF, hvF⟩; exact hΓcomp G (Finset.mem_sdiff.mp hG).1 F (Finset.mem_filter.mp (hfilt.symm ▸ hF)).1 (fun hEq => (Finset.mem_sdiff.mp hG).2 (hEq ▸ hF)) (Finset.not_disjoint_iff.mpr ⟨v, hvG, hvF⟩)
  · intro Γ₁ h₁ Γ₂ h₂ hEq
    have h1s : ΓS ⊆ Γ₁ := (Finset.mem_filter.mp h₁).2 ▸ Finset.filter_subset _ _
    have h2s : ΓS ⊆ Γ₂ := (Finset.mem_filter.mp h₂).2 ▸ Finset.filter_subset _ _
    rw [← Finset.union_sdiff_of_subset h1s, ← Finset.union_sdiff_of_subset h2s, hEq]
  · intro Γout hOut; have hOutSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hOut).1; have hOutComp := (Finset.mem_filter.mp hOut).2
    have hDisjOut : ∀ G ∈ Γout, Disjoint (linkVertsZ4 G.1) (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1) := fun G hG => by
      by_contra h; exact (Finset.mem_sdiff.mp (hOutSub hG)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hOutSub hG)).1, h⟩)
    have hDisj : Disjoint ΓS Γout := Finset.disjoint_left.mpr fun F hF hOutF => by
      obtain ⟨e, he⟩ := F.2.1; have hv : e.2 ∈ linkVertsZ4 F.1 := Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩
      exact Finset.disjoint_left.mp (hDisjOut F hOutF) hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF, hv⟩))
    refine ⟨ΓS ∪ Γout, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hΓSsub (hOutSub.trans Finset.sdiff_subset)), fun F₁ h₁ F₂ h₂ hne => ?_⟩, ?_⟩, Finset.union_sdiff_cancel_left hDisj⟩
    · rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp h₂ with h₂ | h₂
      · exact hΓScomp F₁ h₁ F₂ h₂ hne
      · exact fun hInc => let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hInc; Finset.disjoint_left.mp (hDisjOut F₂ h₂) hv₂ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₁, h₁, hv₁⟩))
      · exact fun hInc => let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hInc; Finset.disjoint_left.mp (hDisjOut F₁ h₁) hv₁ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₂, h₂, hv₂⟩))
      · exact hOutComp F₁ h₁ F₂ h₂ hne
    · ext F; simp only [Finset.mem_filter, Finset.mem_union]; constructor
      · rintro ⟨hF | hF, ht⟩; exact hF; exact absurd (Finset.mem_filter.mp ht).2 (not_not.mpr (Finset.disjoint_of_subset_right Finset.subset_union_left (hDisjOut F hF)))
      · intro hF; exact ⟨Or.inl hF, Finset.mem_powerset.mp (Finset.mem_filter.mp hΓS).1 hF⟩
  · intro Γ hΓ; have ⟨hΓmem, hfilt⟩ := Finset.mem_filter.mp hΓ; have hΓsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓmem).1
    have hΓcomp := (Finset.mem_filter.mp hΓmem).2; have hsub : ΓS ⊆ Γ := hfilt ▸ Finset.filter_subset _ _; set Γout := Γ \ ΓS
    simp_rw [show ∀ U : Config4D N B.L, f (extendBoxSUN B.lo U) * (∏ F ∈ Γ, ψ F (extendBoxSUN B.lo U)) =
      (f (extendBoxSUN B.lo U) * ∏ F ∈ ΓS, ψ F (extendBoxSUN B.lo U)) * ∏ F ∈ Γout, ψ F (extendBoxSUN B.lo U) from fun U => by
        rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
    let E_in : Finset (Link4D B.L) := Finset.univ.filter (fun l : Link4D B.L => embedLinkZ4 B.lo l ∈ S ∪ ΓS.biUnion Subtype.val)
    rw [integral_mul_of_disjoint_linkDeps E_in
      (fun U V hUV => congrArg₂ (· * ·)
        (hf_dep _ _ fun e he => by
          by_cases hbox : ∃ l : Link4D B.L, embedLinkZ4 B.lo l = e
          · rcases hbox with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_union_left _ he⟩)
          · rw [extendBoxSUN, extendBoxSUN, dif_neg hbox, dif_neg hbox])
        (Finset.prod_congr rfl fun F hF => hloc F _ _ fun e he => by
          rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓSsub hF)) he) with ⟨l, rfl⟩
          rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF, he⟩)⟩)))
      (fun U V hUV => Finset.prod_congr rfl fun G hG => hloc G _ _ fun e he => by
        rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_sdiff.mp hG).1)) he) with ⟨l, rfl⟩
        rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; refine hUV l fun hl => ?_; rcases Finset.mem_union.mp (Finset.mem_filter.mp hl).2 with hS | hU
        · exact (Finset.mem_sdiff.mp hG).2 (hfilt ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hG).1, Finset.mem_filter.mpr ⟨hΓsub (Finset.mem_sdiff.mp hG).1, Finset.not_disjoint_iff.mpr ⟨(embedLinkZ4 B.lo l).2, Finset.mem_biUnion.mpr ⟨_, he, by simp [linkEndsZ4]⟩, Finset.mem_biUnion.mpr ⟨_, hS, by simp [linkEndsZ4]⟩⟩⟩⟩)
        · rcases Finset.mem_biUnion.mp hU with ⟨F, hF, heF⟩; exact hΓcomp G (Finset.mem_sdiff.mp hG).1 F (hsub hF) (fun hEq => (Finset.mem_sdiff.mp hG).2 (hEq ▸ hF)) (Finset.not_disjoint_iff.mpr ⟨(embedLinkZ4 B.lo l).2, Finset.mem_biUnion.mpr ⟨_, he, by simp [linkEndsZ4]⟩, Finset.mem_biUnion.mpr ⟨_, heF, by simp [linkEndsZ4]⟩⟩))]
    refine congrArg (_ * ·) ?_; let E4 : LinkClusterZ4 → Finset (Link4D B.L) := fun F => Finset.univ.filter (fun l : Link4D B.L => embedLinkZ4 B.lo l ∈ F.1)
    rw [integral_prod_of_pairwise_disjoint_linkDeps Γout E4 (fun F U => ψ F (extendBoxSUN B.lo U))
      (fun F hF U V hUV => hloc F _ _ fun e he => by rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_sdiff.mp hF).1)) he) with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, he⟩))
      (fun F₁ h₁ F₂ h₂ hne => Finset.disjoint_left.mpr fun l hl₁ hl₂ => Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F₁ (Finset.mem_sdiff.mp h₁).1 F₂ (Finset.mem_sdiff.mp h₂).1 hne)) (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2)]
    exact Finset.prod_congr rfl fun F hF => integral_config4D_extendBoxSUN_eq_finsetLinkZ4 B.lo F.1 (fun e he => mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_sdiff.mp hF).1)) he)) (ψ F) (fun _ _ hUV => hloc F _ _ hUV)

private lemma qcdExpectBoxReal_eq_sum_touch {N Nf : ℕ} {B : BoxZ4} {β κ : ℝ}
    (hW : InCoupledQCDWindow N Nf β κ) (S : Finset LinkZ4) (f : (LinkZ4 → CompactSU N) → ℝ)
    (hf_cont : Continuous (fun U : Config4D N B.L => f (extendBoxSUN B.lo U)))
    (hf_dep : ∀ U V : LinkZ4 → CompactSU N, (∀ e ∈ S, U e = V e) → f U = f V) :
    let Λ := boxLinkPolymers B.lo B.L; let touchS := touchVerts Λ (linkVertsZ4 S)
    let forb (ΓS : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    qcdExpectBoxReal N Nf B β κ f = ∑ ΓS ∈ touchS.powerset.filter (IsCompatible vertIncompat),
      (∫ U : Config4D N B.L, f (extendBoxSUN B.lo U) * (∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B.lo U)) ∂(μConfig4D N B.L)) *
        (polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ forb ΓS) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ) := by
  intro Λ touchS forb; have hZpos := linkPartition_pos N β
  have hfac : ∀ U : Config4D N B.L, f (extendBoxSUN B.lo U) * (boltzmann4D N β U * (wilsonDirac U κ).det.re ^ Nf) =
      (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D B.L) *
        ∑ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat), f (extendBoxSUN B.lo U) * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B.lo U) := fun U => by
    have hP : boltzmann4D N β U = (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D B.L) * ∏ p : Z2D4.Plaq4D B.L, (linkWeight N β (plaqHol4D N U p) / linkPartition N β) := by
      unfold boltzmann4D; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_div_cancel₀ _ (pow_ne_zero _ hZpos.ne')]
    rw [hP, mul_assoc, qcd_integrand_eq_sum_compatible B.lo β hW.2.2.1 U, mul_left_comm, Finset.mul_sum]
  unfold qcdExpectBoxReal; rw [qcdPartitionFnCoupled_eq_polymerZR N Nf B.L B.lo β hW.2.2.1]; simp_rw [hfac]; rw [integral_const_mul, mul_div_mul_left _ _ (pow_ne_zero _ hZpos.ne')]
  rw [integral_mul_sum_compatible_eq_sum_touch_box Λ Finset.Subset.rfl (qcdClusterIntegrand N Nf β κ) (fun _ _ _ hUV => qcdClusterIntegrand_eq_of_eq_on hUV) (fun F => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) B.lo β hW.2.2.1 F) S f hf_cont hf_dep, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _

private lemma qcd_lin_exp_bound (S : Finset LinkZ4) (ΓS : Finset LinkClusterZ4) :
    2 * (S.card : ℝ) + ∑ F ∈ ΓS, 2 * (F.1.card : ℝ) ≤ 2 * ((S.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) := by
  set x : ℝ := ∑ F ∈ ΓS, (F.1.card : ℝ); have hx0 : 0 ≤ x := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h1x : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [show (∑ F ∈ ΓS, 2 * (F.1.card : ℝ)) = 2 * x from (Finset.mul_sum _ _ _).symm]; nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

private lemma qcd_3exp_eq (ΓS : Finset LinkClusterZ4) :
    Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓS, 2 * (F.1.card : ℝ)) = Real.exp (∑ F ∈ ΓS, (3 : ℝ) * (F.1.card : ℝ)) := by
  rw [← Real.exp_add, ← Finset.sum_add_distrib]; exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)

private lemma qcd_touch_dist_le_sum {Λ : Finset LinkClusterZ4} {S : Finset LinkZ4} {ΓS : Finset LinkClusterZ4}
    (hΓ : ΓS ⊆ touchVerts Λ (linkVertsZ4 S)) {z : SiteZ4} (hzU : z ∈ linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1) :
    ∃ u ∈ linkVertsZ4 S, siteL1Dist u z ≤ ∑ F ∈ ΓS, F.1.card := by
  rcases Finset.mem_union.mp hzU with hz | hz; exact ⟨z, hz, by simp [siteL1Dist]⟩
  rcases Finset.mem_biUnion.mp hz with ⟨F, hF, hzF⟩; rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (hΓ hF)).2 with ⟨u, huF, huS⟩
  exact ⟨u, huS, (siteL1Dist_le_card_of_vertConnected huF hzF).trans (Finset.single_le_sum (f := fun F : LinkClusterZ4 => F.1.card) (fun _ _ => Nat.zero_le _) hF)⟩

private lemma qcd_sum_touch_a_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (U S : Finset LinkZ4) (ΓS : Finset LinkClusterZ4) :
    ∑ G ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1), |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) ≤
      2 * (S.card : ℝ) + ∑ F ∈ ΓS, 2 * (F.1.card : ℝ) :=
  (Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bQCD; linarith [Nat.cast_nonneg (α := ℝ) G.1.card])) (abs_nonneg _)).trans (sum_forb_qcdActivity_le hW U S ΓS)

private lemma qcd_nested_rat_diff_p1 {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (U₁ U₂ S : Finset LinkZ4) (hSub : U₁ ⊆ U₂) (d : ℕ) (hd : ∀ e ∈ U₂ \ U₁, ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v)
    (ΓS : Finset LinkClusterZ4) (hΓsub1 : ΓS ⊆ touchVerts (linkPolymersIn U₁) (linkVertsZ4 S)) (hlt : ∑ F ∈ ΓS, F.1.card < d) :
    let Λ₁ := linkPolymersIn U₁; let Λ₂ := linkPolymersIn U₂; let zR := qcdPolymerActivity N Nf β κ
    let T₁ := touchVerts Λ₁ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    let T₂ := touchVerts Λ₂ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    |polymerZR vertIncompat zR (Λ₂ \ T₂) / polymerZR vertIncompat zR Λ₂ - polymerZR vertIncompat zR (Λ₂ \ T₁) / polymerZR vertIncompat zR Λ₂| ≤
      2 * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * Real.exp (∑ F ∈ ΓS, (3 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  intro Λ₁ Λ₂ zR T₁ T₂; set zC : LinkClusterZ4 → ℂ := fun F => (zR F : ℂ); set Tout := T₂ \ T₁
  have hΛsub : Λ₁ ⊆ Λ₂ := fun F hF => mem_linkPolymersIn_iff.mpr ((mem_linkPolymersIn_iff.mp hF).trans hSub)
  have hKP2 := (koteckyPreissDecayCond_qcd_4d hW U₂).toKoteckyPreissCond
  have hT1sub2 : T₁ ⊆ T₂ := fun G hG => Finset.mem_filter.mpr ⟨hΛsub (Finset.mem_filter.mp hG).1, (Finset.mem_filter.mp hG).2⟩
  have hT1subΛ2 : T₁ ⊆ Λ₂ := (touchVerts_subset Λ₁ _).trans hΛsub
  have hToutSub : Tout ⊆ Λ₂ \ T₁ := fun G hG => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hG).1).1, (Finset.mem_sdiff.mp hG).2⟩
  have hEqT2 : Λ₂ \ T₂ = (Λ₂ \ T₁) \ Tout := Finset.ext fun G => by
    simp only [Tout, Finset.mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (hT1sub2 h)⟩, fun ⟨h, _⟩ => h2 h⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h3 ⟨h, h2⟩⟩⟩
  have hNorm_eq : ∀ W : Finset LinkClusterZ4, ∑ G ∈ W, ‖zC G‖ * Real.exp (aQCD G) = ∑ G ∈ W, |zR G| * Real.exp (aQCD G) := fun W => Finset.sum_congr rfl fun G _ => by simp only [zC, Complex.norm_real, Real.norm_eq_abs]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, polymerZR_ofReal, polymerZR_ofReal, polymerZR_ofReal]
  have hne1 : polymerZ vertIncompat zC (Λ₂ \ T₁) ≠ 0 := polymerZ_ne_zero vertIncompat_refl (fun _ _ => vertIncompat_symm) (hKP2.mono (A := Λ₂ \ T₁) Finset.sdiff_subset)
  have hne0 : polymerZ vertIncompat zC Λ₂ ≠ 0 := polymerZ_ne_zero vertIncompat_refl (fun _ _ => vertIncompat_symm) hKP2
  rw [show polymerZ vertIncompat zC (Λ₂ \ T₂) / polymerZ vertIncompat zC Λ₂ - polymerZ vertIncompat zC (Λ₂ \ T₁) / polymerZ vertIncompat zC Λ₂ =
      (polymerZ vertIncompat zC (Λ₂ \ T₁) / polymerZ vertIncompat zC Λ₂) * (polymerZ vertIncompat zC ((Λ₂ \ T₁) \ Tout) / polymerZ vertIncompat zC (Λ₂ \ T₁) - 1) from by rw [hEqT2]; field_simp [hne1, hne0], norm_mul]
  have hR1 := polymerZ_sdiff_ratio_le vertIncompat_refl (fun _ _ => vertIncompat_symm) hKP2 hT1subΛ2
  have hR2 := (polymerZ_sdiff_ratio_sub_one_le vertIncompat_refl (fun _ _ => vertIncompat_symm) (hKP2.mono (A := Λ₂ \ T₁) Finset.sdiff_subset) hToutSub).trans (exp_sub_one_le_mul_exp_real _)
  rw [hNorm_eq] at hR1 hR2
  have hExpProd : Real.exp (∑ G ∈ T₁, |zR G| * Real.exp (aQCD G)) * Real.exp (∑ G ∈ Tout, |zR G| * Real.exp (aQCD G)) ≤ Real.exp (2 * (S.card : ℝ)) * Real.exp (∑ F ∈ ΓS, 2 * (F.1.card : ℝ)) := by
    rw [← Real.exp_add, ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hT1sub2, ← Real.exp_add]; exact Real.exp_le_exp.mpr (qcd_sum_touch_a_le hW U₂ S ΓS)
  have hSumOut : ∑ G ∈ Tout, |zR G| * Real.exp (aQCD G) ≤ 2 * ((S.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
    calc ∑ G ∈ Tout, |zR G| * Real.exp (aQCD G) ≤ ∑ G ∈ Tout, Real.exp (-(d : ℝ)) * (|zR G| * Real.exp (aQCD G + bQCD G)) := Finset.sum_le_sum fun G hG => by
          have hG2 := (Finset.mem_sdiff.mp hG).1; have hnot1 : G ∉ Λ₁ := fun h1 => (Finset.mem_sdiff.mp hG).2 (Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp hG2).2⟩)
          obtain ⟨e, heG, heU1⟩ := Finset.not_subset.mp (fun hs => hnot1 (mem_linkPolymersIn_iff.mpr hs))
          rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hG2).2 with ⟨z, hzG, hzU⟩; rcases qcd_touch_dist_le_sum hΓsub1 hzU with ⟨u, huS, h1⟩
          have h2 : siteL1Dist z e.2 ≤ G.1.card := siteL1Dist_le_card_of_vertConnected hzG (Finset.mem_biUnion.mpr ⟨e, heG, by simp [linkEndsZ4]⟩)
          have h3 := siteL1Dist_tri u z e.2; have h5 := hd e (Finset.mem_sdiff.mpr ⟨mem_linkPolymersIn_iff.mp (Finset.mem_filter.mp hG2).1 heG, heU1⟩) u huS e.2 (by simp [linkEndsZ4])
          have hdG : (d : ℝ) ≤ (G.1.card : ℝ) := by exact_mod_cast (by omega : d ≤ G.1.card)
          exact (mul_le_mul_of_nonneg_left (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by unfold bQCD; linarith) : Real.exp (aQCD G) ≤ Real.exp (-(d : ℝ)) * Real.exp (aQCD G + bQCD G)) (abs_nonneg _)).trans_eq (by ring)
      _ ≤ Real.exp (-(d : ℝ)) * ∑ G ∈ T₂, |zR G| * Real.exp (aQCD G + bQCD G) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity) (Real.exp_nonneg _)
      _ ≤ Real.exp (-(d : ℝ)) * (2 * ((S.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ))) := mul_le_mul_of_nonneg_left ((sum_forb_qcdActivity_le hW U₂ S ΓS).trans (qcd_lin_exp_bound S ΓS)) (Real.exp_nonneg _)
      _ = _ := by ring
  exact ((by linarith [mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)] : _ ≤ (∑ G ∈ Tout, |zR G| * Real.exp (aQCD G)) * (Real.exp (∑ G ∈ T₁, |zR G| * Real.exp (aQCD G)) * Real.exp (∑ G ∈ Tout, |zR G| * Real.exp (aQCD G)))).trans
    (mul_le_mul hSumOut hExpProd (by positivity) (by positivity))).trans_eq (by
      calc _ = 2 * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * (Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓS, 2 * (F.1.card : ℝ))) * Real.exp (-(d : ℝ)) := by ring
        _ = _ := by rw [qcd_3exp_eq])

private lemma qcd_prod_weight_mul_exp (Γ : Finset LinkClusterZ4) (k : ℝ) :
    (∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * Real.exp (∑ F ∈ Γ, k * (F.1.card : ℝ)) =
      ∏ F ∈ Γ, (Real.exp (1 + k) / (2 : ℝ) ^ 32) ^ F.1.card := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun F _ => by rw [mul_comm k, Real.exp_nat_mul, ← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]

private def qcdDistOut (U₁ U₂ : Finset LinkZ4) (hUdiff : (U₂ \ U₁).Nonempty) (G : LinkClusterZ4) : ℕ :=
  let hVout : (linkVertsZ4 (U₂ \ U₁)).Nonempty := let ⟨e, he⟩ := hUdiff; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩
  let hG : (linkVertsZ4 G.1).Nonempty := let ⟨e, he⟩ := G.2.1; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩
  (linkVertsZ4 G.1 ×ˢ linkVertsZ4 (U₂ \ U₁)).inf' (hG.product hVout) (fun q => siteL1Dist q.1 q.2)

private lemma qcdDistOut_props (U₁ U₂ : Finset LinkZ4) (hUdiff : (U₂ \ U₁).Nonempty) :
    (∀ G ∈ linkPolymersIn U₂ \ linkPolymersIn U₁, qcdDistOut U₁ U₂ hUdiff G = 0) ∧
    (∀ G₁ G₂ : LinkClusterZ4, vertIncompat G₁ G₂ → qcdDistOut U₁ U₂ hUdiff G₁ ≤ qcdDistOut U₁ U₂ hUdiff G₂ + G₂.1.card) := by
  have hVout : (linkVertsZ4 (U₂ \ U₁)).Nonempty := let ⟨e, he⟩ := hUdiff; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩
  have hVertNe : ∀ G : LinkClusterZ4, (linkVertsZ4 G.1).Nonempty := fun G => let ⟨e, he⟩ := G.2.1; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩
  refine ⟨fun G hG => ?_, fun G₁ G₂ hInc => ?_⟩
  · obtain ⟨e, heG, he1⟩ := Finset.not_subset.mp (fun hs => (Finset.mem_sdiff.mp hG).2 (mem_linkPolymersIn_iff.mpr hs))
    exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (f := fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) (b := (e.2, e.2))
      (Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨e, heG, by simp [linkEndsZ4]⟩, Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨mem_linkPolymersIn_iff.mp (Finset.mem_sdiff.mp hG).1 heG, he1⟩, by simp [linkEndsZ4]⟩⟩)).trans_eq (by simp [siteL1Dist]))
  · rcases Finset.not_disjoint_iff.mp hInc with ⟨v, hv₁, hv₂⟩
    rcases Finset.exists_mem_eq_inf' ((hVertNe G₂).product hVout) (fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) with ⟨⟨w, u⟩, hwu, hEq⟩
    rcases Finset.mem_product.mp hwu with ⟨hw₂, huO⟩; have hEq' : qcdDistOut U₁ U₂ hUdiff G₂ = siteL1Dist w u := hEq
    have hle1 : qcdDistOut U₁ U₂ hUdiff G₁ ≤ siteL1Dist v u := Finset.inf'_le (f := fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) (b := (v, u)) (Finset.mem_product.mpr ⟨hv₁, huO⟩)
    have hle2 := siteL1Dist_tri v w u; have hle3 : siteL1Dist v w ≤ G₂.1.card := siteL1Dist_le_card_of_vertConnected hv₂ hw₂; omega

private lemma qcdDistOut_sum_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (U₁ U₂ S : Finset LinkZ4) (hSub : U₁ ⊆ U₂) (hUdiff : (U₂ \ U₁).Nonempty) (d : ℕ)
    (hd : ∀ e ∈ U₂ \ U₁, ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v)
    (ΓS : Finset LinkClusterZ4) (hΓsub1 : ΓS ⊆ touchVerts (linkPolymersIn U₁) (linkVertsZ4 S))
    (hlt : ∑ F ∈ ΓS, F.1.card < d) :
    let V := linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1
    ∑ G ∈ touchVerts (linkPolymersIn U₁) V, ‖(qcdPolymerActivity N Nf β κ G : ℂ)‖ * Real.exp (aQCD G) * (1 + aQCD G) * Real.exp (-(1 : ℝ) * (qcdDistOut U₁ U₂ hUdiff G : ℝ)) ≤
      2 * ((S.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  intro V
  have hΛsub : linkPolymersIn U₁ ⊆ linkPolymersIn U₂ := fun F hF => mem_linkPolymersIn_iff.mpr ((mem_linkPolymersIn_iff.mp hF).trans hSub)
  have hT1sub2 : touchVerts (linkPolymersIn U₁) V ⊆ touchVerts (linkPolymersIn U₂) V :=
    fun G hG => Finset.mem_filter.mpr ⟨hΛsub (Finset.mem_filter.mp hG).1, (Finset.mem_filter.mp hG).2⟩
  have hVout : (linkVertsZ4 (U₂ \ U₁)).Nonempty := let ⟨e, he⟩ := hUdiff; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩
  have hVertNe : ∀ G : LinkClusterZ4, (linkVertsZ4 G.1).Nonempty := fun G => let ⟨e, he⟩ := G.2.1; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩
  calc _ ≤ ∑ G ∈ touchVerts (linkPolymersIn U₁) V, Real.exp (-(d : ℝ)) * (|qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G + bQCD G)) := Finset.sum_le_sum fun G hG => by
        rcases Finset.exists_mem_eq_inf' ((hVertNe G).product hVout) (fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) with ⟨⟨w, v⟩, hwv, hEq⟩
        rcases Finset.mem_product.mp hwv with ⟨hwG, hvO⟩; have hEq' : qcdDistOut U₁ U₂ hUdiff G = siteL1Dist w v := hEq
        rcases Finset.mem_biUnion.mp hvO with ⟨e, heO, hve⟩
        rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (hT1sub2 hG)).2 with ⟨z, hzG, hzU⟩
        rcases qcd_touch_dist_le_sum hΓsub1 hzU with ⟨u, huS, h1'⟩
        have h2' : siteL1Dist z w ≤ G.1.card := siteL1Dist_le_card_of_vertConnected hzG hwG
        have h3' := siteL1Dist_tri u z v; have h4' := siteL1Dist_tri z w v; have h5' := hd e heO u huS v hve
        have hdG : (d : ℝ) ≤ (G.1.card : ℝ) + (qcdDistOut U₁ U₂ hUdiff G : ℝ) := by exact_mod_cast (by omega : d ≤ G.1.card + qcdDistOut U₁ U₂ hUdiff G)
        have h1 : (1 + aQCD G) * Real.exp (-(1 : ℝ) * (qcdDistOut U₁ U₂ hUdiff G : ℝ)) ≤ Real.exp (-(d : ℝ)) * Real.exp (bQCD G) := by
          have hle : aQCD G + -(1 : ℝ) * (qcdDistOut U₁ U₂ hUdiff G : ℝ) ≤ -(d : ℝ) + bQCD G := by unfold aQCD bQCD; linarith
          exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (aQCD G)]) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
        calc ‖(qcdPolymerActivity N Nf β κ G : ℂ)‖ * Real.exp (aQCD G) * (1 + aQCD G) * Real.exp (-(1 : ℝ) * (qcdDistOut U₁ U₂ hUdiff G : ℝ))
            = |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) * ((1 + aQCD G) * Real.exp (-(1 : ℝ) * (qcdDistOut U₁ U₂ hUdiff G : ℝ))) := by simp only [Complex.norm_real, Real.norm_eq_abs]; ring
          _ ≤ |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) * (Real.exp (-(d : ℝ)) * Real.exp (bQCD G)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (-(d : ℝ)) * ∑ G ∈ touchVerts (linkPolymersIn U₂) V, |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G + bQCD G) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hT1sub2 fun _ _ _ => by positivity) (Real.exp_nonneg _)
    _ ≤ Real.exp (-(d : ℝ)) * (2 * ((S.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ))) := mul_le_mul_of_nonneg_left ((sum_forb_qcdActivity_le hW U₂ S ΓS).trans (qcd_lin_exp_bound S ΓS)) (Real.exp_nonneg _)
    _ = _ := by ring

private lemma qcd_nested_rat_diff_p2 {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (U₁ U₂ S : Finset LinkZ4) (hSub : U₁ ⊆ U₂) (hUdiff : (U₂ \ U₁).Nonempty) (d : ℕ) (hd : ∀ e ∈ U₂ \ U₁, ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v)
    (ΓS : Finset LinkClusterZ4) (hΓsub1 : ΓS ⊆ touchVerts (linkPolymersIn U₁) (linkVertsZ4 S)) (hlt : ∑ F ∈ ΓS, F.1.card < d) :
    let Λ₁ := linkPolymersIn U₁; let Λ₂ := linkPolymersIn U₂; let zR := qcdPolymerActivity N Nf β κ
    let T₁ := touchVerts Λ₁ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    |polymerZR vertIncompat zR (Λ₂ \ T₁) / polymerZR vertIncompat zR Λ₂ - polymerZR vertIncompat zR (Λ₁ \ T₁) / polymerZR vertIncompat zR Λ₁| ≤
      4 * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * Real.exp (∑ F ∈ ΓS, (3 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  dsimp only; let V := linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1
  have hΛsub : linkPolymersIn U₁ ⊆ linkPolymersIn U₂ := fun F hF => mem_linkPolymersIn_iff.mpr ((mem_linkPolymersIn_iff.mp hF).trans hSub)
  have hT1sub2 : touchVerts (linkPolymersIn U₁) V ⊆ touchVerts (linkPolymersIn U₂) V := fun G hG => Finset.mem_filter.mpr ⟨hΛsub (Finset.mem_filter.mp hG).1, (Finset.mem_filter.mp hG).2⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, polymerZR_ofReal, polymerZR_ofReal, polymerZR_ofReal, polymerZR_ofReal]
  have ⟨hDist0, hDistTri⟩ := qcdDistOut_props U₁ U₂ hUdiff
  have hM := polymerRatio_diff_le_metric vertIncompat_refl (fun _ _ => vertIncompat_symm) (size := fun G => G.1.card) (dist := qcdDistOut U₁ U₂ hUdiff) (δ := 1) (by norm_num) (T := touchVerts (linkPolymersIn U₁) V) hΛsub (touchVerts_subset _ _) (koteckyPreissDecayCond_qcd_4d hW U₂) (fun G _ => Finset.card_pos.mpr G.2.1) (fun G _ => by unfold aQCD bQCD; linarith) hDist0 (fun _ _ _ _ hInc => hDistTri _ _ hInc)
  have hExpT1 : Real.exp (∑ G ∈ touchVerts (linkPolymersIn U₁) V, ‖(qcdPolymerActivity N Nf β κ G : ℂ)‖ * Real.exp (aQCD G)) ≤ Real.exp (2 * (S.card : ℝ)) * Real.exp (∑ F ∈ ΓS, 2 * (F.1.card : ℝ)) := by
    simp_rw [show ∀ G : LinkClusterZ4, ‖(qcdPolymerActivity N Nf β κ G : ℂ)‖ * Real.exp (aQCD G) = |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) from fun G => by simp only [Complex.norm_real, Real.norm_eq_abs]]
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg hT1sub2 fun _ _ _ => by positivity).trans (qcd_sum_touch_a_le hW U₂ S ΓS))
  exact (hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left (qcdDistOut_sum_le hW U₁ U₂ S hSub hUdiff d hd ΓS hΓsub1 hlt) zero_le_two) hExpT1 (Real.exp_nonneg _) (by positivity))).trans_eq (by
    calc _ = 4 * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * (Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓS, 2 * (F.1.card : ℝ))) * Real.exp (-(d : ℝ)) := by ring
      _ = _ := by rw [qcd_3exp_eq])

private lemma qcd_nested_rat_diff_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (U₁ U₂ S : Finset LinkZ4) (hSub : U₁ ⊆ U₂) (d : ℕ) (hd : ∀ e ∈ U₂ \ U₁, ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v)
    (ΓS : Finset LinkClusterZ4) (hΓsub1 : ΓS ⊆ touchVerts (linkPolymersIn U₁) (linkVertsZ4 S)) (hlt : ∑ F ∈ ΓS, F.1.card < d) :
    let Λ₁ := linkPolymersIn U₁; let Λ₂ := linkPolymersIn U₂; let zR := qcdPolymerActivity N Nf β κ
    let T₁ := touchVerts Λ₁ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1); let T₂ := touchVerts Λ₂ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    |polymerZR vertIncompat zR (Λ₂ \ T₂) / polymerZR vertIncompat zR Λ₂ - polymerZR vertIncompat zR (Λ₁ \ T₁) / polymerZR vertIncompat zR Λ₁| ≤
      6 * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * Real.exp (∑ F ∈ ΓS, (3 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  intro Λ₁ Λ₂ zR T₁ T₂
  by_cases hUdiff : (U₂ \ U₁).Nonempty
  · have hP1 := qcd_nested_rat_diff_p1 hW U₁ U₂ S hSub d hd ΓS hΓsub1 hlt; have hP2 := qcd_nested_rat_diff_p2 hW U₁ U₂ S hSub hUdiff d hd ΓS hΓsub1 hlt
    have htri := abs_add_le (polymerZR vertIncompat zR (Λ₂ \ T₂) / polymerZR vertIncompat zR Λ₂ - polymerZR vertIncompat zR (Λ₂ \ T₁) / polymerZR vertIncompat zR Λ₂)
      (polymerZR vertIncompat zR (Λ₂ \ T₁) / polymerZR vertIncompat zR Λ₂ - polymerZR vertIncompat zR (Λ₁ \ T₁) / polymerZR vertIncompat zR Λ₁)
    simp only [sub_add_sub_cancel] at htri; linarith
  · have hEqU : U₂ = U₁ := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hUdiff)) hSub
    have hEqΛ : Λ₂ = Λ₁ := by simp only [Λ₁, Λ₂, hEqU];
    have hEqT : T₂ = T₁ := by simp only [T₁, T₂, hEqΛ]
    rw [hEqΛ, hEqT, sub_self, abs_zero]; positivity

private lemma abs_qcd_ibox_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (B : BoxZ4) (f : (LinkZ4 → CompactSU N) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous (fun U : Config4D N B.L => f (extendBoxSUN B.lo U))) (hf_bdd : ∀ U, |f U| ≤ M) (ΓS : Finset LinkClusterZ4) :
    |∫ U : Config4D N B.L, f (extendBoxSUN B.lo U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B.lo U) ∂(μConfig4D N B.L)| ≤
      M * ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := by
  have hc := hf_cont.mul (continuous_finsetProd ΓS fun F _ => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) B.lo β hW.2.2.1 F)
  calc _ = ‖_‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f (extendBoxSUN B.lo U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B.lo U)‖ ∂(μConfig4D N B.L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, M * ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card ∂(μConfig4D N B.L) := integral_mono (integrable_of_continuous_config4D hc).norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]; exact mul_le_mul (hf_bdd _) (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun F _ => abs_qcdClusterIntegrand_le hW F _) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private lemma qcd_box_tail_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (B : BoxZ4) (S : Finset LinkZ4) (f : (LinkZ4 → CompactSU N) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous (fun U : Config4D N B.L => f (extendBoxSUN B.lo U))) (hf_bdd : ∀ U, |f U| ≤ M) (d : ℕ) :
    let Λ := linkPolymersIn (boxLinksZ4 B.lo B.L); let zR := qcdPolymerActivity N Nf β κ
    let comp := (touchVerts Λ (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)
    let forb (ΓS : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    |∑ ΓS ∈ comp.filter (fun Γ => d ≤ ∑ F ∈ Γ, F.1.card), (∫ U : Config4D N B.L, f (extendBoxSUN B.lo U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B.lo U) ∂(μConfig4D N B.L)) *
        (polymerZR vertIncompat zR (Λ \ forb ΓS) / polymerZR vertIncompat zR Λ)| ≤ M * Real.exp (4 * (S.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  dsimp only
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun ΓS => (M * Real.exp (2 * (S.card : ℝ)) * Real.exp (-(d : ℝ))) * ∏ F ∈ ΓS, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card) fun ΓS hΓ => ?_).trans ?_)
  · have hR := qcdRatio_forb_bounds hW (boxLinksZ4 B.lo B.L) S ΓS; dsimp only at hR; rw [abs_mul, abs_of_pos hR.1]
    have hd1 : (1 : ℝ) ≤ Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) := by
      rw [← Real.exp_add]; have hd' : (d : ℝ) ≤ ∑ F ∈ ΓS, (F.1.card : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hΓ).2
      exact Real.one_le_exp (by linarith)
    have hnn : 0 ≤ M * ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg hM (Finset.prod_nonneg fun _ _ => by positivity)
    refine ((mul_le_mul (abs_qcd_ibox_le hW B f hM hf_cont hf_bdd ΓS) hR.2 hR.1.le hnn).trans (le_mul_of_one_le_right (mul_nonneg hnn (Real.exp_nonneg _)) hd1)).trans_eq ?_
    have hpw := qcd_prod_weight_mul_exp ΓS 3; rw [show (1 : ℝ) + 3 = 4 by norm_num] at hpw; rw [Real.exp_add]
    calc _ = (M * Real.exp (2 * (S.card : ℝ)) * Real.exp (-(d : ℝ))) * ((∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * (Real.exp (∑ F ∈ ΓS, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓS, 2 * (F.1.card : ℝ)))) := by ring
      _ = _ := by rw [qcd_3exp_eq, hpw]
  · rw [← Finset.mul_sum]
    have hsub1 : ((touchVerts (linkPolymersIn (boxLinksZ4 B.lo B.L)) (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)).filter (fun Γ => d ≤ ∑ F ∈ Γ, F.1.card) ⊆ (touchVerts (linkPolymersIn (boxLinksZ4 B.lo B.L)) (linkVertsZ4 S)).powerset := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hS := (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity).trans (sum_powerset_touchVerts_le (boxLinksZ4 B.lo B.L) S (c := 4) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by
      calc _ = M * (Real.exp (2 * (S.card : ℝ)) * Real.exp (2 * (S.card : ℝ))) * Real.exp (-(d : ℝ)) := by ring
        _ = _ := by rw [← Real.exp_add, show 2 * (S.card : ℝ) + 2 * (S.card : ℝ) = 4 * (S.card : ℝ) by ring])

private lemma qcd_small_comp_eq (U₁ U₂ S : Finset LinkZ4) (hSub : U₁ ⊆ U₂) (d : ℕ)
    (hd : ∀ e ∈ U₂ \ U₁, ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v) :
    ((touchVerts (linkPolymersIn U₂) (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)).filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card) =
    ((touchVerts (linkPolymersIn U₁) (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)).filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card) := by
  have hΛsub : linkPolymersIn U₁ ⊆ linkPolymersIn U₂ := fun F hF => mem_linkPolymersIn_iff.mpr ((mem_linkPolymersIn_iff.mp hF).trans hSub)
  ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset]; constructor
  · rintro ⟨⟨hsub, hcomp⟩, hlt⟩; refine ⟨⟨fun F hF => ?_, hcomp⟩, hlt⟩
    have h2 := Finset.mem_filter.mp (hsub hF); refine Finset.mem_filter.mpr ⟨mem_linkPolymersIn_iff.mpr fun e he => ?_, h2.2⟩
    by_contra he1; rcases Finset.not_disjoint_iff.mp h2.2 with ⟨u, huF, huS⟩
    have hle1 : siteL1Dist u e.2 ≤ F.1.card := siteL1Dist_le_card_of_vertConnected huF (Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩)
    have hle2 : F.1.card ≤ ∑ G ∈ Γ, G.1.card := Finset.single_le_sum (f := fun G : LinkClusterZ4 => G.1.card) (fun _ _ => Nat.zero_le _) hF
    have hge := hd e (Finset.mem_sdiff.mpr ⟨mem_linkPolymersIn_iff.mp h2.1 he, he1⟩) u huS e.2 (by simp [linkEndsZ4]); omega
  · rintro ⟨⟨hsub, hcomp⟩, hlt⟩; refine ⟨⟨fun F hF => ?_, hcomp⟩, hlt⟩
    have h1 := Finset.mem_filter.mp (hsub hF); exact Finset.mem_filter.mpr ⟨hΛsub h1.1, h1.2⟩

private lemma qcd_small_ibox_eq {N Nf : ℕ} {β κ : ℝ} (B₁ B₂ : BoxZ4) (S : Finset LinkZ4) (f : (LinkZ4 → CompactSU N) → ℝ)
    (hf_dep : ∀ U V, (∀ e ∈ S, U e = V e) → f U = f V) (hSub : boxLinksZ4 B₁.lo B₁.L ⊆ boxLinksZ4 B₂.lo B₂.L) (hS1 : S ⊆ boxLinksZ4 B₁.lo B₁.L)
    (ΓS : Finset LinkClusterZ4) (hΓS : ΓS ⊆ touchVerts (linkPolymersIn (boxLinksZ4 B₁.lo B₁.L)) (linkVertsZ4 S)) :
    (∫ U : Config4D N B₂.L, f (extendBoxSUN B₂.lo U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B₂.lo U) ∂(μConfig4D N B₂.L)) =
    ∫ U : Config4D N B₁.L, f (extendBoxSUN B₁.lo U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B₁.lo U) ∂(μConfig4D N B₁.L) := by
  let E : Finset LinkZ4 := S ∪ ΓS.biUnion Subtype.val
  have hE1 : ∀ e ∈ E, ∃ l : Link4D B₁.L, embedLinkZ4 B₁.lo l = e := fun e he => mem_boxLinksZ4_iff.mp (by
    rcases Finset.mem_union.mp he with heS | heΓ; exact hS1 heS
    rcases Finset.mem_biUnion.mp heΓ with ⟨F, hF, heF⟩; exact mem_linkPolymersIn_iff.mp (Finset.mem_filter.mp (hΓS hF)).1 heF)
  have hE2 : ∀ e ∈ E, ∃ l : Link4D B₂.L, embedLinkZ4 B₂.lo l = e := fun e he => mem_boxLinksZ4_iff.mp (hSub (mem_boxLinksZ4_iff.mpr (hE1 e he)))
  have hdep : ∀ U V : LinkZ4 → CompactSU N, (∀ e ∈ E, U e = V e) → f U * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F U = f V * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F V := fun U V hUV =>
    congrArg₂ (· * ·) (hf_dep U V fun e he => hUV e (Finset.mem_union_left _ he)) (Finset.prod_congr rfl fun F hF => qcdClusterIntegrand_eq_of_eq_on fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF, he⟩)))
  exact (integral_config4D_extendBoxSUN_eq_finsetLinkZ4 B₂.lo E hE2 _ hdep).trans (integral_config4D_extendBoxSUN_eq_finsetLinkZ4 B₁.lo E hE1 _ hdep).symm

private lemma mem_comp_filter_subset {Λ : Finset LinkClusterZ4} {V : Finset SiteZ4} {p : Finset LinkClusterZ4 → Prop} [DecidablePred p]
    {Γ : Finset LinkClusterZ4} (h : Γ ∈ ((touchVerts Λ V).powerset.filter (IsCompatible vertIncompat)).filter p) : Γ ⊆ touchVerts Λ V ∧ p Γ :=
  ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩

private lemma qcd_box_small_diff_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (B₁ B₂ : BoxZ4) (S : Finset LinkZ4) (f : (LinkZ4 → CompactSU N) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf_cont1 : Continuous (fun U : Config4D N B₁.L => f (extendBoxSUN B₁.lo U))) (hf_bdd : ∀ U, |f U| ≤ M)
    (hSub : boxLinksZ4 B₁.lo B₁.L ⊆ boxLinksZ4 B₂.lo B₂.L) (d : ℕ) (hd : ∀ e ∈ boxLinksZ4 B₂.lo B₂.L \ boxLinksZ4 B₁.lo B₁.L, ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v) :
    let Λ₁ := linkPolymersIn (boxLinksZ4 B₁.lo B₁.L); let Λ₂ := linkPolymersIn (boxLinksZ4 B₂.lo B₂.L); let zR := qcdPolymerActivity N Nf β κ
    let comp₁ := (touchVerts Λ₁ (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)
    let forb (Λ : Finset LinkClusterZ4) (ΓS : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)
    |∑ ΓS ∈ comp₁.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card), (∫ U : Config4D N B₁.L, f (extendBoxSUN B₁.lo U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B₁.lo U) ∂(μConfig4D N B₁.L)) *
        (polymerZR vertIncompat zR (Λ₂ \ forb Λ₂ ΓS) / polymerZR vertIncompat zR Λ₂ - polymerZR vertIncompat zR (Λ₁ \ forb Λ₁ ΓS) / polymerZR vertIncompat zR Λ₁)| ≤
      6 * M * ((S.card : ℝ) + 1) * Real.exp (4 * (S.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  dsimp only
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun ΓS => (6 * M * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * Real.exp (-(d : ℝ))) * ∏ F ∈ ΓS, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card) fun ΓS hΓ => ?_).trans ?_)
  · rw [abs_mul]; have hnn : 0 ≤ M * ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg hM (Finset.prod_nonneg fun _ _ => by positivity)
    have ⟨hΓsub, hΓlt⟩ := mem_comp_filter_subset hΓ
    have hRD := qcd_nested_rat_diff_le hW (boxLinksZ4 B₁.lo B₁.L) (boxLinksZ4 B₂.lo B₂.L) S hSub d hd ΓS hΓsub (Nat.lt_of_not_le hΓlt)
    refine (mul_le_mul (abs_qcd_ibox_le hW B₁ f hM hf_cont1 hf_bdd ΓS) hRD (abs_nonneg _) hnn).trans_eq ?_
    have hpw := qcd_prod_weight_mul_exp ΓS 3; rw [show (1 : ℝ) + 3 = 4 by norm_num] at hpw
    calc _ = (6 * M * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * Real.exp (-(d : ℝ))) * ((∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * Real.exp (∑ F ∈ ΓS, (3 : ℝ) * (F.1.card : ℝ))) := by ring
      _ = _ := by rw [hpw]
  · rw [← Finset.mul_sum]
    have hsub2 : ((touchVerts (linkPolymersIn (boxLinksZ4 B₁.lo B₁.L)) (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)).filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card) ⊆ (touchVerts (linkPolymersIn (boxLinksZ4 B₁.lo B₁.L)) (linkVertsZ4 S)).powerset := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hS := (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity).trans (sum_powerset_touchVerts_le (boxLinksZ4 B₁.lo B₁.L) S (c := 4) (by norm_num))
    have hc_nn : 0 ≤ 6 * M * ((S.card : ℝ) + 1) * Real.exp (2 * (S.card : ℝ)) * Real.exp (-(d : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) (by linarith [Nat.cast_nonneg (α := ℝ) S.card])) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left hS hc_nn).trans_eq (by
      calc _ = 6 * M * ((S.card : ℝ) + 1) * (Real.exp (2 * (S.card : ℝ)) * Real.exp (2 * (S.card : ℝ))) * Real.exp (-(d : ℝ)) := by ring
        _ = _ := by rw [← Real.exp_add, show 2 * (S.card : ℝ) + 2 * (S.card : ℝ) = 4 * (S.card : ℝ) by ring])

/-- Exponential bulk stabilization bound between nested boxes `B₁ ⊆ B₂` with `ℓ¹`-margin `2 d` around `S`. -/
theorem abs_qcdExpectBoxReal_sub_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (B₁ B₂ : BoxZ4) (S : Finset LinkZ4) (f : (LinkZ4 → CompactSU N) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf_cont1 : Continuous (fun U : Config4D N B₁.L => f (extendBoxSUN B₁.lo U))) (hf_cont2 : Continuous (fun U : Config4D N B₂.L => f (extendBoxSUN B₂.lo U)))
    (hf_bdd : ∀ U, |f U| ≤ M) (hf_dep : ∀ U V, (∀ e ∈ S, U e = V e) → f U = f V) (hSub : boxLinksZ4 B₁.lo B₁.L ⊆ boxLinksZ4 B₂.lo B₂.L) (hS1 : S ⊆ boxLinksZ4 B₁.lo B₁.L)
    (d : ℕ) (hd : ∀ e ∈ boxLinksZ4 B₂.lo B₂.L \ boxLinksZ4 B₁.lo B₁.L, ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v) :
    |qcdExpectBoxReal N Nf B₂ β κ f - qcdExpectBoxReal N Nf B₁ β κ f| ≤ 8 * M * ((S.card : ℝ) + 1) * Real.exp (4 * (S.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  rw [qcdExpectBoxReal_eq_sum_touch hW S f hf_cont2 hf_dep, qcdExpectBoxReal_eq_sum_touch hW S f hf_cont1 hf_dep]
  have hL1 := qcd_box_tail_le hW B₁ S f hM hf_cont1 hf_bdd d; have hL2 := qcd_box_tail_le hW B₂ S f hM hf_cont2 hf_bdd d
  have hSm := qcd_box_small_diff_le hW B₁ B₂ S f hM hf_cont1 hf_bdd hSub d hd; dsimp only [boxLinkPolymers] at hL1 hL2 hSm ⊢
  set c₁ := (touchVerts (linkPolymersIn (boxLinksZ4 B₁.lo B₁.L)) (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)
  set c₂ := (touchVerts (linkPolymersIn (boxLinksZ4 B₂.lo B₂.L)) (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat)
  rw [← Finset.sum_filter_add_sum_filter_not c₂ (fun Γ => d ≤ ∑ F ∈ Γ, F.1.card), ← Finset.sum_filter_add_sum_filter_not c₁ (fun Γ => d ≤ ∑ F ∈ Γ, F.1.card),
    show c₂.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card) = c₁.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card) from qcd_small_comp_eq (boxLinksZ4 B₁.lo B₁.L) (boxLinksZ4 B₂.lo B₂.L) S hSub d hd]
  let ratB (B : BoxZ4) (ΓS : Finset LinkClusterZ4) : ℝ := polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (linkPolymersIn (boxLinksZ4 B.lo B.L) \ touchVerts (linkPolymersIn (boxLinksZ4 B.lo B.L)) (linkVertsZ4 S ∪ ΓS.biUnion fun F => linkVertsZ4 F.1)) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (linkPolymersIn (boxLinksZ4 B.lo B.L))
  let ibox (B : BoxZ4) (ΓS : Finset LinkClusterZ4) : ℝ := ∫ U : Config4D N B.L, f (extendBoxSUN B.lo U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN B.lo U) ∂(μConfig4D N B.L)
  have hsm : (∑ ΓS ∈ c₁.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card), ibox B₂ ΓS * ratB B₂ ΓS) - (∑ ΓS ∈ c₁.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card), ibox B₁ ΓS * ratB B₁ ΓS) =
      ∑ ΓS ∈ c₁.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card), ibox B₁ ΓS * (ratB B₂ ΓS - ratB B₁ ΓS) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ΓS hΓ => ?_
    rw [show ibox B₂ ΓS = ibox B₁ ΓS from qcd_small_ibox_eq B₁ B₂ S f hf_dep hSub hS1 ΓS (mem_comp_filter_subset hΓ).1]; ring
  change |(∑ ΓS ∈ c₂.filter (fun Γ => d ≤ ∑ F ∈ Γ, F.1.card), ibox B₂ ΓS * ratB B₂ ΓS) + (∑ ΓS ∈ c₁.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card), ibox B₂ ΓS * ratB B₂ ΓS) -
      ((∑ ΓS ∈ c₁.filter (fun Γ => d ≤ ∑ F ∈ Γ, F.1.card), ibox B₁ ΓS * ratB B₁ ΓS) + (∑ ΓS ∈ c₁.filter (fun Γ => ¬ d ≤ ∑ F ∈ Γ, F.1.card), ibox B₁ ΓS * ratB B₁ ΓS))| ≤ _
  have hEq : ∀ a b c d' : ℝ, (a + b) - (c + d') = (b - d') + a - c := fun _ _ _ _ => by ring
  rw [hEq, hsm]
  have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := fun x y z => (abs_sub (x + y) z).trans (add_le_add (abs_add_le x y) le_rfl)
  have hS1' : M * Real.exp (4 * (S.card : ℝ)) * Real.exp (-(d : ℝ)) ≤ M * ((S.card : ℝ) + 1) * Real.exp (4 * (S.card : ℝ)) * Real.exp (-(d : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM (by linarith [Nat.cast_nonneg (α := ℝ) S.card])) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  exact (htri _ _ _).trans (by change _ ≤ _ at hSm hL2 hL1; linarith)

private lemma eventually_box_has_margin_links {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L) (S : Finset LinkZ4) (d : ℕ) :
    ∀ᶠ k in atTop, S ⊆ boxLinksZ4 (lo k) (L k) ∧ ∀ e : LinkZ4, e ∉ boxLinksZ4 (lo k) (L k) → ∀ u ∈ linkVertsZ4 S, ∀ v ∈ linkEndsZ4 e, 2 * d ≤ siteL1Dist u v := by
  have hAllLo : ∀ᶠ k in atTop, ∀ u ∈ linkVertsZ4 S, ∀ ρ : Fin 4, lo k ρ ≤ u ρ - (2 * d + 2 : ℤ) :=
    (Filter.eventually_all_finset (linkVertsZ4 S)).mpr fun u _ => Filter.eventually_all.mpr fun ρ => (tendsto_atBot.mp (hExh.1 ρ)) _
  have hAllHi : ∀ᶠ k in atTop, ∀ u ∈ linkVertsZ4 S, ∀ ρ : Fin 4, u ρ + (2 * d + 2 : ℤ) ≤ lo k ρ + (L k ρ : ℤ) :=
    (Filter.eventually_all_finset (linkVertsZ4 S)).mpr fun u _ => Filter.eventually_all.mpr fun ρ => (tendsto_atTop.mp (hExh.2 ρ)) _
  filter_upwards [hAllLo, hAllHi] with k hkLo hkHi
  refine ⟨fun e he => mem_boxLinksZ4_iff.mpr ((exists_embedLinkZ4_iff (lo k) e).mpr ?_), fun e he u hu v hv => ?_⟩
  · have hu : e.2 ∈ linkVertsZ4 S := Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩
    exact ⟨fun ρ => ⟨by have := hkLo e.2 hu ρ; omega, by have := hkHi e.2 hu ρ; omega⟩, by have := hkHi e.2 hu e.1; omega⟩
  · by_contra hlt; apply he; refine mem_boxLinksZ4_iff.mpr ((exists_embedLinkZ4_iff (lo k) e).mpr ?_)
    have hve : siteL1Dist v e.2 ≤ 1 := by
      simp only [linkEndsZ4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl; simp [siteL1Dist]
      unfold siteL1Dist; rw [Finset.sum_eq_single e.1 (fun ρ _ hne => by simp [stepZ4, hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp [stepZ4]
    have hud : siteL1Dist u e.2 ≤ 2 * d := by have := siteL1Dist_tri u v e.2; omega
    have hcoord : ∀ ρ : Fin 4, (u ρ - e.2 ρ).natAbs ≤ 2 * d := fun ρ => (Finset.single_le_sum (f := fun μ : Fin 4 => (u μ - e.2 μ).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)).trans hud
    exact ⟨fun ρ => ⟨by have := hkLo u hu ρ; have := hcoord ρ; omega, by have := hkHi u hu ρ; have := hcoord ρ; omega⟩, by have := hkHi u hu e.1; have := hcoord e.1; omega⟩

private lemma tendsto_qcdExpectBoxReal_arbitrary_exhaustion {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (F : LocalLinkObs N) (part : ℂ → ℝ) (hContP : Continuous part) (hNormP : ∀ z, |part z| ≤ ‖z‖) :
    ∃ Lval : ℝ, ∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      Tendsto (fun k : ℕ => qcdExpectBoxReal N Nf ⟨lo k, L k⟩ β κ (fun U => part (F.1 U))) atTop (nhds Lval) := by
  let f : (LinkZ4 → CompactSU N) → ℝ := fun U => part (F.1 U)
  set S := F.supp; set C := 8 * F.bound * ((S.card : ℝ) + 1) * Real.exp (4 * (S.card : ℝ))
  have hf_dep : ∀ U V, (∀ e ∈ S, U e = V e) → f U = f V := fun U V hUV => congrArg part (F.supportedOn_supp U V hUV)
  have hf_bdd : ∀ U, |f U| ≤ F.bound := fun U => (hNormP _).trans (F.norm_le_bound U)
  have hex_d : ∀ ε > 0, ∃ d : ℕ, C * Real.exp (-(d : ℝ)) < ε / 2 := fun ε hε => by
    have ht : Tendsto (fun d : ℕ => C * Real.exp (-(d : ℝ))) atTop (nhds (C * 0)) := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at ht; exact ((tendsto_order.mp ht).2 (ε / 2) (half_pos hε)).exists
  have hCauchy : CauchySeq (fun n : ℕ => qcdExpectBoxReal N Nf (centeredBox n) β κ f) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨d, hd⟩ := hex_d ε hε
    rcases Filter.eventually_atTop.mp (eventually_box_has_margin_links centeredBox_isBoxExhaustion S d) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have hSub : ∀ a b : ℕ, a ≤ b → boxLinksZ4 (centeredBox a).lo (centeredBox a).L ⊆ boxLinksZ4 (centeredBox b).lo (centeredBox b).L := fun a b hab e he =>
      mem_boxLinksZ4_iff.mpr ((exists_embedLinkZ4_iff _ e).mpr (by have h1 := (exists_embedLinkZ4_iff _ e).mp (mem_boxLinksZ4_iff.mp he); simp only [centeredBox] at h1 ⊢; exact ⟨fun ρ => ⟨by have := (h1.1 ρ).1; omega, by have := (h1.1 ρ).2; omega⟩, by have := h1.2; omega⟩))
    let k := max m n
    have h1 := abs_qcdExpectBoxReal_sub_le hW (centeredBox m) (centeredBox k) S f F.bound_pos.le (hContP.comp (F.cont_box _ _)) (hContP.comp (F.cont_box _ _)) hf_bdd hf_dep (hSub m k (le_max_left m n)) (hN₀ m hm).1 d fun e he => (hN₀ m hm).2 e (Finset.mem_sdiff.mp he).2
    have h2 := abs_qcdExpectBoxReal_sub_le hW (centeredBox n) (centeredBox k) S f F.bound_pos.le (hContP.comp (F.cont_box _ _)) (hContP.comp (F.cont_box _ _)) hf_bdd hf_dep (hSub n k (le_max_right m n)) (hN₀ n hn).1 d fun e he => (hN₀ n hn).2 e (Finset.mem_sdiff.mp he).2
    rw [Real.dist_eq]; have htri := abs_add_le (qcdExpectBoxReal N Nf (centeredBox m) β κ f - qcdExpectBoxReal N Nf (centeredBox k) β κ f) (qcdExpectBoxReal N Nf (centeredBox k) β κ f - qcdExpectBoxReal N Nf (centeredBox n) β κ f)
    rw [abs_sub_comm (qcdExpectBoxReal N Nf (centeredBox k) β κ f)] at h1; simp only [sub_add_sub_cancel] at htri; linarith
  obtain ⟨Lval, hLval⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨Lval, fun {lo} {L} hExh => ?_⟩; rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨d, hd⟩ := hex_d ε hε
  rcases Filter.eventually_atTop.mp (eventually_box_has_margin_links hExh S d) with ⟨K₁, hK₁⟩
  rcases Metric.tendsto_atTop.mp hLval (ε / 2) (half_pos hε) with ⟨K₂, hK₂⟩
  refine ⟨K₁, fun k hk => ?_⟩
  rcases Filter.eventually_atTop.mp (eventually_box_has_margin_links centeredBox_isBoxExhaustion (boxLinksZ4 (lo k) (L k)) 0) with ⟨K₃, hK₃⟩
  let m := max K₂ K₃
  have h1 := abs_qcdExpectBoxReal_sub_le hW ⟨lo k, L k⟩ (centeredBox m) S f F.bound_pos.le (hContP.comp (F.cont_box _ _)) (hContP.comp (F.cont_box _ _)) hf_bdd hf_dep (hK₃ m (le_max_right _ _)).1 (hK₁ k hk).1 d fun e he => (hK₁ k hk).2 e (Finset.mem_sdiff.mp he).2
  have h2 := hK₂ m (le_max_left _ _); rw [Real.dist_eq] at h2 ⊢
  have htri := abs_add_le (qcdExpectBoxReal N Nf ⟨lo k, L k⟩ β κ f - qcdExpectBoxReal N Nf (centeredBox m) β κ f) (qcdExpectBoxReal N Nf (centeredBox m) β κ f - Lval)
  rw [abs_sub_comm (qcdExpectBoxReal N Nf (centeredBox m) β κ f)] at h1; simp only [sub_add_sub_cancel] at htri; linarith

/-- **Exhaustion-Independent Infinite-Volume Bulk Convergence for Coupled 4D Dynamical-Quark QCD.** -/
theorem tendsto_qcdExpectBox_arbitrary_exhaustion (N Nf : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (F : LocalLinkObs N) {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) :
    Tendsto (fun k : ℕ => qcdExpectBox N Nf ⟨lo k, L k⟩ β κ F) atTop (nhds (qcdBulkExpect N Nf β κ F)) := by
  obtain ⟨Lre, hLre⟩ := tendsto_qcdExpectBoxReal_arbitrary_exhaustion hW F Complex.re Complex.continuous_re Complex.abs_re_le_norm
  obtain ⟨Lim, hLim⟩ := tendsto_qcdExpectBoxReal_arbitrary_exhaustion hW F Complex.im Complex.continuous_im Complex.abs_im_le_norm
  let Lval : ℂ := (Lre : ℂ) + (Lim : ℂ) * Complex.I
  have hTend : ∀ {lo' : ℕ → SiteZ4} {L' : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo' L' → Tendsto (fun k => qcdExpectBox N Nf ⟨lo' k, L' k⟩ β κ F) atTop (nhds Lval) := fun {lo'} {L'} hE => by
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hLre hE)).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hLim hE)).mul_const Complex.I)).congr fun k => ?_
    dsimp only [Function.comp_apply]; obtain ⟨hr, hi⟩ := qcdExpectBox_re_im N Nf ⟨lo' k, L' k⟩ β κ F; rw [← hr, ← hi, Complex.re_add_im]
  rw [show qcdBulkExpect N Nf β κ F = Lval from (hTend centeredBox_isBoxExhaustion).limUnder_eq]; exact hTend hExh

/-- **Exact Infinite-Volume `ℤ⁴`-Translation Invariance of `qcdBulkExpect`.** -/
theorem qcdBulkExpect_translate (N Nf : ℕ) (w : SiteZ4) (F : LocalLinkObs N) {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) :
    qcdBulkExpect N Nf β κ (shiftLocalLinkObs w F) = qcdBulkExpect N Nf β κ F := by
  have hExhSh : IsBoxExhaustion (fun n => Z2D4Bulk.shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun μ => by rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]; refine ⟨(w μ - b).toNat, fun n hn => ?_⟩; simp only [Z2D4Bulk.shiftSiteZ4, centeredBox]; omega,
     fun μ => by rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]; refine ⟨(b - w μ).toNat, fun n hn => ?_⟩; simp only [Z2D4Bulk.shiftSiteZ4, centeredBox]; omega⟩
  have hSh := tendsto_qcdExpectBox_arbitrary_exhaustion N Nf hExhSh (shiftLocalLinkObs w F) hW
  rw [show (fun n => qcdExpectBox N Nf ⟨Z2D4Bulk.shiftSiteZ4 w (centeredBox n).lo, (centeredBox n).L⟩ β κ (shiftLocalLinkObs w F)) =
      fun n => qcdExpectBox N Nf (centeredBox n) β κ F from funext fun n => qcdExpectBox_translate N Nf (centeredBox n) w β κ F] at hSh
  exact tendsto_nhds_unique hSh (tendsto_qcdExpectBox_arbitrary_exhaustion N Nf centeredBox_isBoxExhaustion F hW)

/-- Uniform norm bound on `qcdExpectBox` and `qcdBulkExpect` for even `N_f = 2 * NfPairs`. -/
theorem norm_qcdExpectBox_le_of_le (N NfPairs : ℕ) (B : BoxZ4) {β κ : ℝ} (hκ : |κ| < 1 / 8) (F : LocalLinkObs N) {M : ℝ} (hF : ∀ U, ‖F.1 U‖ ≤ M) :
    ‖qcdExpectBox N (2 * NfPairs) B β κ F‖ ≤ M := by
  have hZpos : 0 < qcdPartitionFnCoupled N B.L β κ (2 * NfPairs) := by rw [qcdPartitionFnCoupled_eq_qcdPartitionFn]; exact qcdPartitionFn_pos N B.L (β / (N : ℝ)) hκ NfPairs
  have hwt_pos : ∀ U : Config4D N B.L, 0 ≤ boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) := fun U =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hwt_cont : Continuous (fun U : Config4D N B.L => boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs)) :=
    (continuous_finsetProd _ fun p _ => (continuous_linkWeight N β).comp (continuous_plaqHol4D N p)).mul ((Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow _)
  unfold qcdExpectBox; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos, div_le_iff₀ hZpos]
  calc ‖∫ U, F.1 (extendBoxSUN B.lo U) * ((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) ∂(μConfig4D N B.L)‖
      ≤ ∫ U, ‖F.1 (extendBoxSUN B.lo U) * ((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ)‖ ∂(μConfig4D N B.L) := norm_integral_le_integral_norm _
    _ ≤ ∫ U, M * (boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs)) ∂(μConfig4D N B.L) :=
        integral_mono (integrable_of_continuous_config4D ((F.cont_box B.lo B.L).mul (Complex.continuous_ofReal.comp hwt_cont))).norm (integrable_of_continuous_config4D (continuous_const.mul hwt_cont)) fun U => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt_pos U)]; exact mul_le_mul_of_nonneg_right (hF _) (hwt_pos U)
    _ = M * qcdPartitionFnCoupled N B.L β κ (2 * NfPairs) := by rw [integral_const_mul]; rfl

theorem norm_qcdBulkExpect_le_of_le (N NfPairs : ℕ) {β κ : ℝ} (hW : InCoupledQCDWindow N (2 * NfPairs) β κ) (F : LocalLinkObs N) {M : ℝ} (hF : ∀ U, ‖F.1 U‖ ≤ M) :
    ‖qcdBulkExpect N (2 * NfPairs) β κ F‖ ≤ M :=
  le_of_tendsto (tendsto_qcdExpectBox_arbitrary_exhaustion N (2 * NfPairs) centeredBox_isBoxExhaustion F hW).norm
    (Filter.Eventually.of_forall fun n => norm_qcdExpectBox_le_of_le N NfPairs (centeredBox n) (by linarith [hW.2.2.1]) F hF)

end QCDBulk

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
