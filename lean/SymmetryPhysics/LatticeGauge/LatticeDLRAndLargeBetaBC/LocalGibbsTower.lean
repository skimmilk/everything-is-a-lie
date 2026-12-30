/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.LocalGibbsBCAndDLR

/-!
# DLR Specification Predicate & All-`β` Finite-Volume Tower Property for Local Gibbs Kernels

Establishes the finite-volume Dobrushin–Lanford–Ruelle (DLR) specification consistency at
**arbitrary coupling** (assuming only continuity and strict positivity `0 < 1 + φ x` of the
plaquette Boltzmann weight — NO small-`β` hypothesis):

1. `IsDLRGibbsMeasure`: a Borel measure `μ` on `LinkZ4 → G` satisfies the DLR equations for
   `(μ₀, φ)` if `∫ ω, F.fn ω ∂μ = ∫ ω, localGibbsKernel μ₀ φ lo L F ω ∂μ` for **every** finite
   4D box `[lo, lo + L]` and **every** bounded continuous local link observable
   `F : LocalLinkObsG G`.
2. `continuous_localGibbsKernel_of_pos` & `localGibbsKernelObs`: at arbitrary coupling
   (`Continuous φ` and `∀ x, 0 < 1 + φ x`), `localGibbsKernel μ₀ φ lo L F` is continuous,
   bounded by `F.bound`, and depends only on `(F.supp \ box) ∪ ∂box`.
3. `localBoxExpectFree_localGibbsKernel_eq`: exact all-`β` finite-volume tower identity showing
   that for every subbox `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]`,
   `localBoxExpectFree μ₀ φ g₀ lo₂ L₂ (localGibbsKernelObs ... lo₁ L₁ F) =
     localBoxExpectFree μ₀ φ g₀ lo₂ L₂ F`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 embedSite4D)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SU2D4Coupled (plaq4DEdges_eq_four plaqEdge1 plaqEdge2 plaqEdge3 plaqEdge4)

noncomputable section

/-- A Borel measure `μ` on `LinkZ4 → G` satisfies the Dobrushin–Lanford–Ruelle (DLR) equations
for `(μ₀, φ)` if for **every** finite 4D box `[lo, lo + L]` and **every** bounded continuous
local link observable `F : LocalLinkObsG G`,
`∫ ω, F.fn ω ∂μ = ∫ ω, localGibbsKernel μ₀ φ lo L F ω ∂μ`. -/
def IsDLRGibbsMeasure {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (φ : G × G × G × G → ℝ) (μ : Measure (LinkZ4 → G)) : Prop :=
  ∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG G),
    ∫ ω, F.fn ω ∂μ = ∫ ω, localGibbsKernel μ₀ φ lo L F ω ∂μ

lemma eps_lt_one_of_small {ε : ℝ} (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    ε < 1 := by
  have : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * Real.exp 3 := by
    nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith

section TowerAndKernel

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
  (φ : G × G × G × G → ℝ) (g₀ : G)

omit [SecondCountableTopology G] [BorelSpace G] in
include μ₀ in
lemma exists_pos_lower_bound_one_add_phi (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ 1 + φ x := by
  obtain ⟨g₀⟩ : Nonempty G := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ₀ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  have hNe : (Set.univ : Set (G × G × G × G)).Nonempty := ⟨(g₀, g₀, g₀, g₀), trivial⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn hNe (continuous_const.add hφ).continuousOn
  exact ⟨1 + φ x₀, hφPos x₀, fun x => hx₀ (Set.mem_univ x)⟩

lemma glZ_pos_of_pos {ℒ : PlaqLattice} {η : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hC : ∀ p, Continuous (η p)) {c : ℝ} (hc : 0 < c) (hLB : ∀ p U, c ≤ 1 + η p U) :
    0 < glZ ℒ μ₀ η := by
  have hLb : ∀ U : GLCfg ℒ G, c ^ Fintype.card ℒ.Plaq ≤ glWeight ℒ η U := fun U => by
    unfold glWeight; rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hc.le) fun p _ => hLB p U
  have hLe : c ^ Fintype.card ℒ.Plaq ≤ glZ ℒ μ₀ η := by
    rw [show c ^ Fintype.card ℒ.Plaq = ∫ _U : GLCfg ℒ G, c ^ Fintype.card ℒ.Plaq ∂(μGLCfg ℒ μ₀) by simp]
    exact integral_mono (integrable_const _) (integrable_of_continuous_glCfg ℒ μ₀ (continuous_glWeight ℒ η hC)) hLb
  exact lt_of_lt_of_le (pow_pos hc _) hLe

lemma abs_glExpect_le_of_pos {ℒ : PlaqLattice} {η : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hC : ∀ p, Continuous (η p)) {c : ℝ} (hc : 0 < c) (hLB : ∀ p U, c ≤ 1 + η p U)
    {f : GLCfg ℒ G → ℝ} (hfC : Continuous f) {M : ℝ} (hfM : ∀ U, |f U| ≤ M) :
    |glExpect ℒ μ₀ η f| ≤ M := by
  have hZ : 0 < glZ ℒ μ₀ η := glZ_pos_of_pos μ₀ hC hc hLB
  have hW : ∀ U, 0 ≤ glWeight ℒ η U := fun U =>
    Finset.prod_nonneg fun p _ => le_trans hc.le (hLB p U)
  have hIntW : Integrable (glWeight ℒ η) (μGLCfg ℒ μ₀) :=
    integrable_of_continuous_glCfg ℒ μ₀ (continuous_glWeight ℒ η hC)
  have hIntFW : Integrable (fun U => f U * glWeight ℒ η U) (μGLCfg ℒ μ₀) :=
    integrable_of_continuous_glCfg ℒ μ₀ (hfC.mul (continuous_glWeight ℒ η hC))
  unfold glExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∫ U, f U * glWeight ℒ η U ∂(μGLCfg ℒ μ₀)|
      = ‖∫ U, f U * glWeight ℒ η U ∂(μGLCfg ℒ μ₀)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f U * glWeight ℒ η U‖ ∂(μGLCfg ℒ μ₀) := norm_integral_le_integral_norm _
    _ ≤ ∫ U, M * glWeight ℒ η U ∂(μGLCfg ℒ μ₀) :=
        integral_mono hIntFW.norm (hIntW.const_mul M) fun U => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW U)]
          exact mul_le_mul_of_nonneg_right (hfM U) (hW U)
    _ = M * glZ ℒ μ₀ η := integral_const_mul M _

/-- Continuity of `localGibbsKernel` at arbitrary coupling (`Continuous φ` and `∀ x, 0 < 1 + φ x`). -/
theorem continuous_localGibbsKernel_of_pos (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG G) :
    Continuous (localGibbsKernel μ₀ φ lo L F) := by
  obtain ⟨c, hc, hLB⟩ := exists_pos_lower_bound_one_add_phi μ₀ φ hφ hφPos
  let pinMap : (LinkZ4 → G) × LinkCfg G L → LinkCfg G L :=
    fun p => pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L p.1) p.2
  have hPinCont : Continuous pinMap := continuous_pi fun e => by
    change Continuous fun p : (LinkZ4 → G) × LinkCfg G L =>
      if e ∈ boxBoundaryLinks L then p.1 (shiftedEmbedLink4D lo e) else p.2 e
    by_cases he : e ∈ boxBoundaryLinks L
    · simp only [if_pos he]; exact (continuous_apply (shiftedEmbedLink4D lo e)).comp continuous_fst
    · simp only [if_neg he]; exact (continuous_apply e).comp continuous_snd
  let extMap : (LinkZ4 → G) × LinkCfg G L → (LinkZ4 → G) :=
    fun p => extendBoxG lo (pinMap p) p.1
  have hExtCont : Continuous extMap := continuous_pi fun x => by
    classical
    change Continuous fun p : (LinkZ4 → G) × LinkCfg G L =>
      if h : ∃ e : Link4D L, shiftedEmbedLink4D lo e = x then pinMap p (Classical.choose h) else p.1 x
    by_cases h : ∃ e : Link4D L, shiftedEmbedLink4D lo e = x
    · simp only [dif_pos h]; exact (continuous_apply (Classical.choose h)).comp hPinCont
    · simp only [dif_neg h]; exact (continuous_apply x).comp continuous_fst
  let W : (LinkZ4 → G) × LinkCfg G L → ℝ :=
    fun p => glWeight (boxPlaqLattice L)
      (pinPerturb (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L p.1) (boxPlaqPerturbOf φ)) p.2
  have hWCont : Continuous W :=
    continuous_finsetProd _ fun q _ => continuous_const.add
      ((continuous_boxPlaqPerturbOf hφ q).comp hPinCont)
  let H : (LinkZ4 → G) × LinkCfg G L → ℝ := fun p => F.fn (extMap p) * W p
  have hHCont : Continuous H := (F.cont.comp hExtCont).mul hWCont
  have hContInt : ∀ {K : (LinkZ4 → G) × GLCfg (boxPlaqLattice L) G → ℝ}, Continuous K →
      Continuous (fun ω : LinkZ4 → G => ∫ U : GLCfg (boxPlaqLattice L) G, K (ω, U) ∂(μGLCfg (boxPlaqLattice L) μ₀)) := fun {K} hK => by
    obtain ⟨C, hC⟩ := (isCompact_range hK.norm).bddAbove
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => C)
      (fun ω => (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun ω => Filter.Eventually.of_forall fun U => hC ⟨(ω, U), rfl⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U => hK.comp (continuous_id.prodMk continuous_const))
  have hDenPos : ∀ ω : LinkZ4 → G, 0 < ∫ U : GLCfg (boxPlaqLattice L) G, W (ω, U) ∂(μGLCfg (boxPlaqLattice L) μ₀) := fun ω =>
    glZ_pos_of_pos μ₀ (continuous_pinPerturb _ _ (continuous_boxPlaqPerturbOf hφ)) hc
      (fun p U => by unfold pinPerturb boxPlaqPerturbOf; exact hLB _)
  exact (hContInt hHCont).div (hContInt hWCont) fun ω => (hDenPos ω).ne'

/-- Package `localGibbsKernel μ₀ φ lo L F` as a `LocalLinkObsG G` depending only on
`(F.supp \ box) ∪ ∂box`, with bound `F.bound`, valid at arbitrary coupling (`0 < 1 + φ x`). -/
def localGibbsKernelObs (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG G) : LocalLinkObsG G where
  fn := localGibbsKernel μ₀ φ lo L F
  supp := (F.supp \ Finset.univ.map (shiftedEmbedLink4D lo)) ∪
    (boxBoundaryLinks L).map (shiftedEmbedLink4D lo)
  bound := F.bound
  bound_nonneg := F.bound_nonneg
  abs_le_bound ω := by
    obtain ⟨c, hc, hLB⟩ := exists_pos_lower_bound_one_add_phi μ₀ φ hφ hφPos
    unfold localGibbsKernel localBoxExpectBC
    exact abs_glExpect_le_of_pos μ₀
      (continuous_pinPerturb _ _ (continuous_boxPlaqPerturbOf hφ)) hc
      (fun p U => by unfold pinPerturb boxPlaqPerturbOf; exact hLB _)
      (F.cont.comp ((continuous_extendBoxG lo ω).comp (continuous_pinLinks _ _)))
      (fun _ => F.abs_le_bound _)
  dep ω₁ ω₂ hEq := by
    have hBdry : ∀ e ∈ boxBoundaryLinks L, restrictBoxG lo L ω₁ e = restrictBoxG lo L ω₂ e :=
      fun e he => hEq _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e, he, rfl⟩))
    have hPin : ∀ U, pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L ω₁) U =
        pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L ω₂) U := fun U =>
      funext fun e => by
        unfold pinLinks; split_ifs with he
        · exact hBdry e he
        · rfl
    have hPert : pinPerturb (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L ω₁) (boxPlaqPerturbOf φ) =
        pinPerturb (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L ω₂) (boxPlaqPerturbOf φ) :=
      funext fun p => funext fun U => congrArg (boxPlaqPerturbOf φ p) (hPin U)
    have hFn : (fun U => F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L ω₁) U) ω₁)) =
        fun U => F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L ω₂) U) ω₂) :=
      funext fun U => F.dep _ _ fun x hx => by
        classical
        unfold extendBoxG; split_ifs with h
        · exact congrFun (hPin U) (Classical.choose h)
        · refine hEq x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, fun hIn => ?_⟩))
          rcases Finset.mem_map.mp hIn with ⟨e, _, rfl⟩
          exact h ⟨e, rfl⟩
    unfold localGibbsKernel localBoxExpectBC
    rw [hPert, hFn]
  cont := continuous_localGibbsKernel_of_pos μ₀ φ hφ hφPos lo L F

private def embSubSite {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (v : Site4D L₁) : Site4D L₂ := fun ρ =>
  ⟨(lo₁ ρ - lo₂ ρ + (v ρ).val).toNat, by have := h12 ρ; have := (v ρ).isLt; omega⟩

private def embSubLink {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂) :
    Link4D L₁ ↪ Link4D L₂ where
  toFun e := ⟨e.1, ⟨embSubSite h12 e.2.1, by
    have := h12 e.1; have := e.2.2; dsimp only [embSubSite]; omega⟩⟩
  inj' := fun ⟨μ₁, ⟨v₁, hv₁⟩⟩ ⟨μ₂, ⟨v₂, hv₂⟩⟩ hEq => by
    have hμ : μ₁ = μ₂ := congrArg Sigma.fst hEq; subst hμ
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (by
      have hρ := congrArg (fun x : Link4D L₂ => (x.2.1 ρ).val) hEq
      dsimp only [embSubSite] at hρ; have := h12 ρ; omega)
    subst hv; rfl

private lemma embSubLink_apply {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (e : Link4D L₁) :
    embSubLink h12 e = ⟨e.1, ⟨embSubSite h12 e.2.1, by
      have := h12 e.1; have := e.2.2; dsimp only [embSubSite]; omega⟩⟩ := rfl

private lemma shiftedEmbedLink4D_embSubLink {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (e : Link4D L₁) :
    shiftedEmbedLink4D lo₂ (embSubLink h12 e) = shiftedEmbedLink4D lo₁ e := by
  apply Prod.ext; · rfl
  funext ρ
  simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D]
  change ((embSubSite h12 e.2.1 ρ).val : ℤ) + lo₂ ρ = ((e.2.1 ρ).val : ℤ) + lo₁ ρ
  dsimp only [embSubSite]; have := h12 ρ; omega

private def embSubPlaq {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂) :
    Plaq4D' L₁ ↪ Plaq4D' L₂ where
  toFun p := ⟨p.1, p.2.1, ⟨embSubSite h12 p.2.2.1, p.2.2.2.1,
    by have := h12 p.1; have := p.2.2.2.2.1; dsimp only [embSubSite]; omega,
    by have := h12 p.2.1; have := p.2.2.2.2.2; dsimp only [embSubSite]; omega⟩⟩
  inj' := fun ⟨μ₁, ν₁, ⟨v₁, hlt₁, hμ₁, hν₁⟩⟩ ⟨μ₂, ν₂, ⟨v₂, hlt₂, hμ₂, hν₂⟩⟩ hEq => by
    have hμ : μ₁ = μ₂ := congrArg Sigma.fst hEq; subst hμ
    have hν : ν₁ = ν₂ := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj hEq).2); subst hν
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (by
      have hρ := congrArg (fun x : Plaq4D' L₂ => (x.2.2.1 ρ).val) hEq
      dsimp only [embSubSite] at hρ; have := h12 ρ; omega)
    subst hv; rfl

private lemma embSubPlaq_apply {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (p : Plaq4D' L₁) :
    embSubPlaq h12 p = ⟨p.1, p.2.1, ⟨embSubSite h12 p.2.2.1, p.2.2.2.1,
      by have := h12 p.1; have := p.2.2.2.2.1; dsimp only [embSubSite]; omega,
      by have := h12 p.2.1; have := p.2.2.2.2.2; dsimp only [embSubSite]; omega⟩⟩ := rfl

private lemma embSubSite_stepSite {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (v : Site4D L₁) (μ : Fin 4) (hμ : (v μ).val < L₁ μ) :
    embSubSite h12 (stepSite v μ hμ) =
      stepSite (embSubSite h12 v) μ (by have := h12 μ; dsimp only [embSubSite]; omega) := by
  funext ρ; apply Fin.ext; dsimp only [embSubSite, stepSite]
  by_cases h : ρ = μ
  · subst h; simp only [Function.update_self]; have := h12 ρ; omega
  · simp only [Function.update_of_ne h]; rfl

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma boxPlaqPerturbOf_embSubPlaq {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (p : Plaq4D' L₁) (U : LinkCfg G L₂) :
    boxPlaqPerturbOf φ (embSubPlaq h12 p) U = boxPlaqPerturbOf φ p (U ∘ embSubLink h12) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hLinkEq : ∀ {a b : Link4D L₂}, a.1 = b.1 → a.2.1 = b.2.1 → a = b := by
    intro ⟨m1, ⟨u1, _⟩⟩ ⟨m2, ⟨u2, _⟩⟩ h1 h2; dsimp only at h1 h2; subst h1; subst h2; rfl
  unfold boxPlaqPerturbOf
  have h1 : plaqEdge1 (embSubPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubLink h12 (plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubPlaq_apply, embSubLink_apply]; rfl
  have h2 : plaqEdge2 (embSubPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubLink h12 (plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubPlaq_apply, embSubLink_apply]
    exact hLinkEq rfl (embSubSite_stepSite h12 v μ hμ).symm
  have h3 : plaqEdge3 (embSubPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubLink h12 (plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubPlaq_apply, embSubLink_apply]
    exact hLinkEq rfl (embSubSite_stepSite h12 v ν hν).symm
  have h4 : plaqEdge4 (embSubPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubLink h12 (plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubPlaq_apply, embSubLink_apply]; rfl
  rw [h1, h2, h3, h4]; rfl

private lemma mem_subPlaqs_of_interior_edge {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) {q : Plaq4D' L₂} {e₁ : Link4D L₁}
    (heInt : e₁ ∉ boxBoundaryLinks L₁) (hq : embSubLink h12 e₁ ∈ plaq4DEdges q) :
    q ∈ Finset.univ.map (embSubPlaq h12) := by
  have hNotB : ∀ ρ : Fin 4, 1 ≤ (e₁.2.1 ρ).val ∧ (e₁.2.1 ρ).val < L₁ ρ ∧
      (ρ = e₁.1 → (e₁.2.1 ρ).val + 1 < L₁ ρ) := fun ρ => by
    have hMem : ¬ (∃ σ : Fin 4, (e₁.2.1 σ).val = 0 ∨ (e₁.2.1 σ).val = L₁ σ ∨
        (σ = e₁.1 ∧ (e₁.2.1 σ).val + 1 = L₁ σ)) := fun h => heInt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at hMem
    have hρ := hMem ρ; have hlt := (e₁.2.1 ρ).isLt; have he1 := e₁.2.2
    refine ⟨by omega, by omega, fun hEq => by subst hEq; omega⟩
  rcases q with ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩
  rw [plaq4DEdges_eq_four] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  have hMake : (∀ ρ : Fin 4, lo₁ ρ - lo₂ ρ ≤ ((w ρ).val : ℤ) ∧
      ((w ρ).val : ℤ) ≤ lo₁ ρ - lo₂ ρ + (L₁ ρ : ℤ)) →
      ((w μ).val : ℤ) < lo₁ μ - lo₂ μ + (L₁ μ : ℤ) →
      ((w ν).val : ℤ) < lo₁ ν - lo₂ ν + (L₁ ν : ℤ) →
      (⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩ : Plaq4D' L₂) ∈ Finset.univ.map (embSubPlaq h12) := fun hW hWμ hWν => by
    let v₁ : Site4D L₁ := fun ρ => ⟨(((w ρ).val : ℤ) - (lo₁ ρ - lo₂ ρ)).toNat, by have := hW ρ; omega⟩
    have hvμ : (v₁ μ).val < L₁ μ := by dsimp only [v₁]; have := hW μ; omega
    have hvν : (v₁ ν).val < L₁ ν := by dsimp only [v₁]; have := hW ν; omega
    refine Finset.mem_map.mpr ⟨⟨μ, ν, ⟨v₁, hlt, hvμ, hvν⟩⟩, Finset.mem_univ _, ?_⟩
    rw [embSubPlaq_apply]
    have hSite : embSubSite h12 v₁ = w := funext fun ρ => Fin.ext (by
      dsimp only [embSubSite, v₁]; have := hW ρ; omega)
    congr 2; exact Subtype.ext hSite
  have hLinkSite : ∀ {τ : Fin 4} {v : Site4D L₂} {hv : (v τ).val < L₂ τ},
      embSubLink h12 e₁ = ⟨τ, ⟨v, hv⟩⟩ →
      ∀ ρ : Fin 4, ((v ρ).val : ℤ) = lo₁ ρ - lo₂ ρ + ((e₁.2.1 ρ).val : ℤ) := fun hEq ρ => by
    rw [embSubLink_apply] at hEq
    have hρ := congrArg (fun x : Link4D L₂ => (x.2.1 ρ).val) hEq
    dsimp only [embSubSite] at hρ; have := h12 ρ; omega
  rcases hq with hEq | hEq | hEq | hEq
  · have hC := hLinkSite hEq
    exact hMake (fun ρ => by have := hC ρ; have := hNotB ρ; omega)
      (by have := hC μ; have := hNotB μ; omega) (by have := hC ν; have := hNotB ν; omega)
  · have hC := hLinkSite hEq
    have hW : ∀ ρ : Fin 4, ((w ρ).val : ℤ) =
        lo₁ ρ - lo₂ ρ + ((e₁.2.1 ρ).val : ℤ) - if ρ = μ then 1 else 0 := fun ρ => by
      have hρ := hC ρ; dsimp only [stepSite] at hρ
      by_cases h : ρ = μ
      · subst h; simp only [Function.update_self, ↓reduceIte] at hρ ⊢; omega
      · simp only [Function.update_of_ne h, if_neg h] at hρ ⊢; omega
    exact hMake (fun ρ => by have := hW ρ; have := hNotB ρ; split_ifs at * <;> omega)
      (by have := hW μ; have := hNotB μ; simp only [↓reduceIte] at *; omega)
      (by have := hW ν; have := hNotB ν; simp only [if_neg (ne_of_gt hlt)] at *; omega)
  · have hC := hLinkSite hEq
    have hW : ∀ ρ : Fin 4, ((w ρ).val : ℤ) =
        lo₁ ρ - lo₂ ρ + ((e₁.2.1 ρ).val : ℤ) - if ρ = ν then 1 else 0 := fun ρ => by
      have hρ := hC ρ; dsimp only [stepSite] at hρ
      by_cases h : ρ = ν
      · subst h; simp only [Function.update_self, ↓reduceIte] at hρ ⊢; omega
      · simp only [Function.update_of_ne h, if_neg h] at hρ ⊢; omega
    exact hMake (fun ρ => by have := hW ρ; have := hNotB ρ; split_ifs at * <;> omega)
      (by have := hW μ; have := hNotB μ; simp only [if_neg (ne_of_lt hlt)] at *; omega)
      (by have := hW ν; have := hNotB ν; simp only [↓reduceIte] at *; omega)
  · have hC := hLinkSite hEq
    exact hMake (fun ρ => by have := hC ρ; have := hNotB ρ; omega)
      (by have := hC μ; have := hNotB μ; omega) (by have := hC ν; have := hNotB ν; omega)

/-- **Exact All-`β` Finite-Volume Tower Identity:** For any subbox `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]`
and any continuous positive Boltzmann weight (`∀ x, 0 < 1 + φ x`), integrating the finite-box Gibbs
kernel `localGibbsKernel μ₀ φ lo₁ L₁ F` against the free-BC Gibbs measure on `[lo₂, lo₂ + L₂]`
reproduces the free-BC expectation of `F` on `[lo₂, lo₂ + L₂]`. -/
theorem localBoxExpectFree_localGibbsKernel_eq (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x)
    {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (F : LocalLinkObsG G) :
    localBoxExpectFree μ₀ φ g₀ lo₂ L₂ (localGibbsKernelObs μ₀ φ hφ hφPos lo₁ L₁ F) =
      localBoxExpectFree μ₀ φ g₀ lo₂ L₂ F := by
  classical
  obtain ⟨c, hc, hLB⟩ := exists_pos_lower_bound_one_add_phi μ₀ φ hφ hφPos
  let subPlaqs : Finset (Plaq4D' L₂) := Finset.univ.map (embSubPlaq h12)
  let I₁ : Finset (Link4D L₁) := Finset.univ.filter fun e => e ∉ boxBoundaryLinks L₁
  let I₁' : Finset (Link4D L₂) := I₁.map (embSubLink h12)
  let pr : Link4D L₂ → Prop := fun e => decide (e ∈ I₁') = true
  have hpr : ∀ e, pr e ↔ e ∈ I₁' := fun e => decide_eq_true_iff
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L₂ => G) pr
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L₂ => μ₀) pr
  let μIn : Measure ({e : Link4D L₂ // pr e} → G) := Measure.pi fun _ => μ₀
  let μOut : Measure ({e : Link4D L₂ // ¬ pr e} → G) := Measure.pi fun _ => μ₀
  let merge : ({e : Link4D L₂ // pr e} → G) × ({e : Link4D L₂ // ¬ pr e} → G) → LinkCfg G L₂ :=
    fun z e => if h : pr e then z.1 ⟨e, h⟩ else z.2 ⟨e, h⟩
  have hEqvSymm : ∀ z, eqv.symm z = merge z := fun _ => rfl
  let W_in : LinkCfg G L₂ → ℝ := fun U => ∏ q ∈ subPlaqs, (1 + boxPlaqPerturbOf φ q U)
  let W_out : LinkCfg G L₂ → ℝ := fun U => ∏ q ∈ Finset.univ \ subPlaqs, (1 + boxPlaqPerturbOf φ q U)
  have hWfac : ∀ U : LinkCfg G L₂,
      glWeight (boxPlaqLattice L₂) (boxPlaqPerturbOf φ) U = W_in U * W_out U := fun U => by
    unfold glWeight W_in W_out
    have hU := Finset.prod_sdiff (Finset.subset_univ subPlaqs) (f := fun q : Plaq4D' L₂ => 1 + boxPlaqPerturbOf φ q U)
    rw [mul_comm]; exact hU.symm
  have hWinEq : ∀ U : LinkCfg G L₂,
      W_in U = glWeight (boxPlaqLattice L₁) (boxPlaqPerturbOf φ) (U ∘ embSubLink h12) := fun U => by
    unfold W_in glWeight; rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun q _ => congrArg (1 + ·) (boxPlaqPerturbOf_embSubPlaq φ h12 q U)
  have hWoutDep : ∀ U V : LinkCfg G L₂, (∀ e, ¬ pr e → U e = V e) → W_out U = W_out V := fun U V hUV =>
    Finset.prod_congr rfl fun q hq => congrArg (1 + ·) (boxPlaqPerturbOf_dep φ q U V fun e he => by
      refine hUV e fun hprE => ?_
      rcases Finset.mem_map.mp ((hpr e).mp hprE) with ⟨e₁, he₁, rfl⟩
      exact (Finset.mem_sdiff.mp hq).2 (mem_subPlaqs_of_interior_edge h12 (Finset.mem_filter.mp he₁).2 he))
  have hContMerge : Continuous merge := continuous_pi fun e => by
    dsimp only [merge]
    by_cases h : pr e
    · simp only [dif_pos h]; exact (continuous_apply (⟨e, h⟩ : {e : Link4D L₂ // pr e})).comp continuous_fst
    · simp only [dif_neg h]; exact (continuous_apply (⟨e, h⟩ : {e : Link4D L₂ // ¬ pr e})).comp continuous_snd
  let intEquiv : {e : Link4D L₁ // e ∉ boxBoundaryLinks L₁} ≃ {e : Link4D L₂ // pr e} :=
    { toFun := fun x => ⟨embSubLink h12 x.1, (hpr _).mpr
        (Finset.mem_map.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)⟩
      invFun := fun y =>
        let hEx := Finset.mem_map.mp ((hpr y.1).mp y.2)
        ⟨Classical.choose hEx, (Finset.mem_filter.mp (Classical.choose_spec hEx).1).2⟩
      left_inv := fun x => Subtype.ext ((embSubLink h12).injective (Classical.choose_spec
        (Finset.mem_map.mp ((hpr (embSubLink h12 x.1)).mp ((hpr _).mpr
          (Finset.mem_map.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩))))).2)
      right_inv := fun y => Subtype.ext (Classical.choose_spec (Finset.mem_map.mp ((hpr y.1).mp y.2))).2 }
  let measIntEquiv : ({e : Link4D L₁ // e ∉ boxBoundaryLinks L₁} → G) ≃ᵐ ({e : Link4D L₂ // pr e} → G) :=
    MeasurableEquiv.piCongrLeft (fun _ => G) intEquiv
  have hmpInt : MeasurePreserving measIntEquiv (Measure.pi fun _ => μ₀) μIn :=
    measurePreserving_piCongrLeft (fun _ => μ₀) intEquiv
  have hFiber : ∀ (vOut : {e : Link4D L₂ // ¬ pr e} → G),
      ∫ vIn : {e : Link4D L₂ // pr e} → G,
        localGibbsKernel μ₀ φ lo₁ L₁ F (extendBoxG lo₂ (merge (vIn, vOut)) (fun _ => g₀)) *
          W_in (merge (vIn, vOut)) ∂μIn =
      ∫ vIn : {e : Link4D L₂ // pr e} → G,
        F.fn (extendBoxG lo₂ (merge (vIn, vOut)) (fun _ => g₀)) *
          W_in (merge (vIn, vOut)) ∂μIn := fun vOut => by
    let U₀ : LinkCfg G L₂ := merge (fun _ => g₀, vOut)
    let ω₀ : LinkZ4 → G := extendBoxG lo₂ U₀ (fun _ => g₀)
    have hMergeNotPr : ∀ (vIn : {e : Link4D L₂ // pr e} → G) (e : Link4D L₂) (hn : ¬ pr e),
        merge (vIn, vOut) e = U₀ e := fun vIn e hn => by
      dsimp only [merge, U₀]; rw [dif_neg hn, dif_neg hn]
    have hKconst : ∀ vIn : {e : Link4D L₂ // pr e} → G,
        localGibbsKernel μ₀ φ lo₁ L₁ F (extendBoxG lo₂ (merge (vIn, vOut)) (fun _ => g₀)) =
        localGibbsKernel μ₀ φ lo₁ L₁ F ω₀ := fun vIn =>
      (localGibbsKernelObs μ₀ φ hφ hφPos lo₁ L₁ F).dep _ _ fun x hx => by
        rcases Finset.mem_union.mp hx with hxOut | hxB
        · by_cases hEx : ∃ e : Link4D L₂, shiftedEmbedLink4D lo₂ e = x
          · rcases hEx with ⟨e₂, rfl⟩
            unfold ω₀
            rw [extendBoxG_apply_emb, extendBoxG_apply_emb]
            refine hMergeNotPr vIn e₂ fun hprC => ?_
            rcases Finset.mem_map.mp ((hpr _).mp hprC) with ⟨e₁, _, rfl⟩
            exact (Finset.mem_sdiff.mp hxOut).2 (Finset.mem_map.mpr ⟨e₁, Finset.mem_univ _, (shiftedEmbedLink4D_embSubLink h12 e₁).symm⟩)
          · unfold ω₀ extendBoxG; rw [dif_neg hEx, dif_neg hEx]
        · rcases Finset.mem_map.mp hxB with ⟨e₁, he₁B, rfl⟩
          unfold ω₀
          rw [← shiftedEmbedLink4D_embSubLink h12 e₁, extendBoxG_apply_emb, extendBoxG_apply_emb]
          refine hMergeNotPr vIn (embSubLink h12 e₁) fun hprE => ?_
          rcases Finset.mem_map.mp ((hpr _).mp hprE) with ⟨e₁', he₁', hEq⟩
          exact (Finset.mem_filter.mp he₁').2 ((embSubLink h12).injective hEq ▸ he₁B)
    have hCompEq : ∀ V : {e : Link4D L₁ // e ∉ boxBoundaryLinks L₁} → G,
        (fun e₁ : Link4D L₁ => if h : e₁ ∈ boxBoundaryLinks L₁ then restrictBoxG lo₁ L₁ ω₀ e₁ else V ⟨e₁, h⟩) =
        (merge (measIntEquiv V, vOut)) ∘ embSubLink h12 := fun V => funext fun e₁ => by
      dsimp only [Function.comp_apply]
      by_cases he₁ : e₁ ∈ boxBoundaryLinks L₁
      · rw [dif_pos he₁]
        have hn : ¬ pr (embSubLink h12 e₁) := fun hprE => by
          rcases Finset.mem_map.mp ((hpr _).mp hprE) with ⟨e₁', he₁', hEq⟩
          exact (Finset.mem_filter.mp he₁').2 ((embSubLink h12).injective hEq ▸ he₁)
        rw [hMergeNotPr (measIntEquiv V) (embSubLink h12 e₁) hn]
        unfold restrictBoxG ω₀; rw [← shiftedEmbedLink4D_embSubLink h12 e₁, extendBoxG_apply_emb]
      · rw [dif_neg he₁]
        have hp : pr (embSubLink h12 e₁) := (hpr _).mpr
          (Finset.mem_map.mpr ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩, rfl⟩)
        dsimp only [merge]; rw [dif_pos hp]
        change V ⟨e₁, he₁⟩ = Equiv.piCongrLeft (fun _ => G) intEquiv V (intEquiv ⟨e₁, he₁⟩)
        rw [Equiv.piCongrLeft_apply_apply]
    have hExtEq : ∀ V : {e : Link4D L₁ // e ∉ boxBoundaryLinks L₁} → G,
        extendBoxG lo₁ (fun e₁ => if h : e₁ ∈ boxBoundaryLinks L₁ then restrictBoxG lo₁ L₁ ω₀ e₁ else V ⟨e₁, h⟩) ω₀ =
        extendBoxG lo₂ (merge (measIntEquiv V, vOut)) (fun _ => g₀) := fun V => funext fun x => by
      by_cases h1 : ∃ e₁ : Link4D L₁, shiftedEmbedLink4D lo₁ e₁ = x
      · rcases h1 with ⟨e₁, rfl⟩
        rw [extendBoxG_apply_emb, ← shiftedEmbedLink4D_embSubLink h12 e₁, extendBoxG_apply_emb]
        exact congrFun (hCompEq V) e₁
      · by_cases h2 : ∃ e₂ : Link4D L₂, shiftedEmbedLink4D lo₂ e₂ = x
        · rcases h2 with ⟨e₂, rfl⟩
          have hLhs2 : extendBoxG lo₁ (fun e₁ => if h : e₁ ∈ boxBoundaryLinks L₁ then restrictBoxG lo₁ L₁ ω₀ e₁ else V ⟨e₁, h⟩) ω₀
              (shiftedEmbedLink4D lo₂ e₂) = U₀ e₂ := by
            unfold extendBoxG; rw [dif_neg h1]; unfold ω₀; exact extendBoxG_apply_emb lo₂ U₀ (fun _ => g₀) e₂
          rw [hLhs2, extendBoxG_apply_emb]
          refine (hMergeNotPr (measIntEquiv V) e₂ fun hprC => ?_).symm
          rcases Finset.mem_map.mp ((hpr _).mp hprC) with ⟨e₁, _, rfl⟩
          exact h1 ⟨e₁, (shiftedEmbedLink4D_embSubLink h12 e₁).symm⟩
        · unfold ω₀ extendBoxG; rw [dif_neg h1, dif_neg h2, dif_neg h2]
    have hZeq : glZ (boxPlaqLattice L₁) μ₀
        (pinPerturb (ℒ := boxPlaqLattice L₁) (boxBoundaryLinks L₁) (restrictBoxG lo₁ L₁ ω₀) (boxPlaqPerturbOf φ)) =
        ∫ vIn : {e : Link4D L₂ // pr e} → G, W_in (merge (vIn, vOut)) ∂μIn := by
      have hStep1 := integral_pinLinks_eq_interior_integral (ℒ := boxPlaqLattice L₁) μ₀
        (boxBoundaryLinks L₁) (restrictBoxG lo₁ L₁ ω₀)
        (F := glWeight (boxPlaqLattice L₁) (boxPlaqPerturbOf φ))
        (continuous_glWeight (boxPlaqLattice L₁) _ (continuous_boxPlaqPerturbOf hφ))
      refine hStep1.trans ?_
      rw [← hmpInt.integral_comp' (g := fun vIn => W_in (merge (vIn, vOut)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
      exact (congrArg (glWeight (boxPlaqLattice L₁) (boxPlaqPerturbOf φ)) (hCompEq V)).trans (hWinEq _).symm
    have hNumeq : (∫ U₁ : LinkCfg G L₁,
        F.fn (extendBoxG lo₁ (pinLinks (ℒ := boxPlaqLattice L₁) (boxBoundaryLinks L₁) (restrictBoxG lo₁ L₁ ω₀) U₁) ω₀) *
          glWeight (boxPlaqLattice L₁)
            (pinPerturb (ℒ := boxPlaqLattice L₁) (boxBoundaryLinks L₁) (restrictBoxG lo₁ L₁ ω₀) (boxPlaqPerturbOf φ)) U₁
        ∂(μGLCfg (boxPlaqLattice L₁) μ₀)) =
        ∫ vIn : {e : Link4D L₂ // pr e} → G,
          F.fn (extendBoxG lo₂ (merge (vIn, vOut)) (fun _ => g₀)) * W_in (merge (vIn, vOut)) ∂μIn := by
      have hStep1 := integral_pinLinks_eq_interior_integral (ℒ := boxPlaqLattice L₁) μ₀
        (boxBoundaryLinks L₁) (restrictBoxG lo₁ L₁ ω₀)
        (F := fun W : LinkCfg G L₁ => F.fn (extendBoxG lo₁ W ω₀) *
          glWeight (boxPlaqLattice L₁) (boxPlaqPerturbOf φ) W)
        ((F.cont.comp (continuous_extendBoxG lo₁ ω₀)).mul
          (continuous_glWeight (boxPlaqLattice L₁) _ (continuous_boxPlaqPerturbOf hφ)))
      refine hStep1.trans ?_
      rw [← hmpInt.integral_comp' (g := fun vIn =>
        F.fn (extendBoxG lo₂ (merge (vIn, vOut)) (fun _ => g₀)) * W_in (merge (vIn, vOut)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
      exact congrArg₂ (· * ·) (congrArg F.fn (hExtEq V))
        ((congrArg (glWeight (boxPlaqLattice L₁) (boxPlaqPerturbOf φ)) (hCompEq V)).trans (hWinEq _).symm)
    have hZpos : 0 < ∫ vIn : {e : Link4D L₂ // pr e} → G, W_in (merge (vIn, vOut)) ∂μIn := by
      rw [← hZeq]
      exact glZ_pos_of_pos μ₀ (continuous_pinPerturb _ _ (continuous_boxPlaqPerturbOf hφ)) hc
        (fun p U => by unfold pinPerturb boxPlaqPerturbOf; exact hLB _)
    calc ∫ vIn, localGibbsKernel μ₀ φ lo₁ L₁ F (extendBoxG lo₂ (merge (vIn, vOut)) (fun _ => g₀)) *
            W_in (merge (vIn, vOut)) ∂μIn
        = ∫ vIn, localGibbsKernel μ₀ φ lo₁ L₁ F ω₀ * W_in (merge (vIn, vOut)) ∂μIn :=
          integral_congr_ae (Filter.Eventually.of_forall fun vIn => congrArg (· * _) (hKconst vIn))
      _ = localGibbsKernel μ₀ φ lo₁ L₁ F ω₀ * ∫ vIn, W_in (merge (vIn, vOut)) ∂μIn :=
          integral_const_mul _ _
      _ = _ := by
          unfold localGibbsKernel localBoxExpectBC glExpect
          have hDiv := congrArg₂ (· / ·) hNumeq hZeq
          exact (congrArg (· * _) hDiv).trans (div_mul_cancel₀ _ hZpos.ne')
  unfold localBoxExpectFree glExpect
  refine congrArg (· / glZ (boxPlaqLattice L₂) μ₀ (boxPlaqPerturbOf φ)) ?_
  have hSplitInt : ∀ (H : GLCfg (boxPlaqLattice L₂) G → ℝ), Continuous H →
      ∫ U : GLCfg (boxPlaqLattice L₂) G, H U * glWeight (boxPlaqLattice L₂) (boxPlaqPerturbOf φ) U ∂(μGLCfg (boxPlaqLattice L₂) μ₀) =
      ∫ vOut : {e : Link4D L₂ // ¬ pr e} → G,
        W_out (merge (fun _ => g₀, vOut)) *
          (∫ vIn : {e : Link4D L₂ // pr e} → G, H (merge (vIn, vOut)) * W_in (merge (vIn, vOut)) ∂μIn)
        ∂μOut := fun H hH => by
    have hLhs : (∫ U : GLCfg (boxPlaqLattice L₂) G, H U * glWeight (boxPlaqLattice L₂) (boxPlaqPerturbOf φ) U ∂(μGLCfg (boxPlaqLattice L₂) μ₀)) =
        ∫ z : ({e // pr e} → G) × ({e // ¬ pr e} → G),
          H (merge z) * glWeight (boxPlaqLattice L₂) (boxPlaqPerturbOf φ) (merge z) ∂(μIn.prod μOut) := by
      unfold μGLCfg
      rw [← hmp.integral_comp' (g := fun z => H (merge z) * glWeight (boxPlaqLattice L₂) (boxPlaqPerturbOf φ) (merge z))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      have hId : merge (eqv U) = U := by rw [← hEqvSymm]; exact eqv.symm_apply_apply U
      exact congrArg (fun V : GLCfg (boxPlaqLattice L₂) G =>
        H V * glWeight (boxPlaqLattice L₂) (boxPlaqPerturbOf φ) V) hId.symm
    have hIntZ : Integrable (fun z : ({e // pr e} → G) × ({e // ¬ pr e} → G) =>
        H (merge z) * glWeight (boxPlaqLattice L₂) (boxPlaqPerturbOf φ) (merge z)) (μIn.prod μOut) :=
      ((hH.comp hContMerge).mul ((continuous_glWeight (boxPlaqLattice L₂) _
        (continuous_boxPlaqPerturbOf hφ)).comp hContMerge)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hLhs, MeasureTheory.integral_prod_symm _ hIntZ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun vOut => ?_)
    have hWoutEq : ∀ vIn, W_out (merge (vIn, vOut)) = W_out (merge (fun _ => g₀, vOut)) := fun vIn =>
      hWoutDep _ _ fun e hn => by dsimp only [merge]; rw [dif_neg hn, dif_neg hn]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun vIn => ?_)).trans (integral_const_mul _ _)
    rw [hWfac, hWoutEq vIn]; ring
  exact (hSplitInt _ ((localGibbsKernelObs μ₀ φ hφ hφPos lo₁ L₁ F).cont.comp (continuous_extendBoxG lo₂ _))).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun vOut => congrArg (_ * ·) (hFiber vOut))).trans
      (hSplitInt _ (F.cont.comp (continuous_extendBoxG lo₂ _))).symm)

end TowerAndKernel

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
