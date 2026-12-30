/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.TorusPlaqLatticeBC

/-!
# Universal Small-`β` Free-BC Infinite-Volume Limit & Subbox Comparison for Local Link Observables

Given ANY compact second-countable Borel probability space `(G, μ₀)` and ANY continuous 4-link
plaquette perturbation `φ : G × G × G × G → ℝ` obeying `|φ x| ≤ ε` with
`84 * (2 ^ 20 * e ^ 3 * ε) ≤ 1`:

1. `boxPlaqPerturbOf φ` & `torusPlaqPerturbOf φ`: induced local plaquette perturbations on finite
   boxes `Λ_L` and periodic 4-tori `T⁴(L)` with automatic continuity, locality, box-to-torus
   matching, subbox matching, and `T⁴(L)` translation covariance.
2. `LocalLinkObsG G`: bounded continuous local link observables on ambient `LinkZ4 → G` (covering
   both gauge-invariant Wilson loops and arbitrary non-gauge-invariant local link functions).
3. `localBoxExpectFree_subbox_diff_le`, `localBoxExpectFree_diff_le_of_margin`, and
   `tendsto_localBoxExpectFree_arbitrary_exhaustion`: subbox-vs-superbox exponential comparison
   and exhaustion-independent convergence to `localInfExpect μ₀ φ g₀ F` for EVERY
   `F : LocalLinkObsG G`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 embedSite4D)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)
open SU2D4Coupled (plaq4DEdges_eq_four plaqEdge1 plaqEdge2 plaqEdge3 plaqEdge4)

noncomputable section

/-! ### 1. Universal 4-Link Plaquette Perturbations & Local Link Observables -/

/-- Box plaquette perturbation induced by a 4-link function `φ : G × G × G × G → ℝ`. -/
def boxPlaqPerturbOf {G : Type*} (φ : G × G × G × G → ℝ) {L : Fin 4 → ℕ}
    (p : Plaq4D' L) (U : LinkCfg G L) : ℝ :=
  φ (U (plaqEdge1 p), U (plaqEdge2 p), U (plaqEdge3 p), U (plaqEdge4 p))

/-- Torus plaquette perturbation induced by a 4-link function `φ : G × G × G × G → ℝ`. -/
def torusPlaqPerturbOf {G : Type*} (φ : G × G × G × G → ℝ) {L : ℕ}
    (p : TorusPlaq4D L) (U : TorusLink4D L → G) : ℝ :=
  φ (U (torusPlaqEdge1 p), U (torusPlaqEdge2 p), U (torusPlaqEdge3 p), U (torusPlaqEdge4 p))

lemma continuous_boxPlaqPerturbOf {G : Type*} [TopologicalSpace G] {φ : G × G × G × G → ℝ}
    (hφ : Continuous φ) {L : Fin 4 → ℕ} (p : Plaq4D' L) :
    Continuous (boxPlaqPerturbOf φ (L := L) p) :=
  hφ.comp ((continuous_apply _).prodMk ((continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))))

lemma continuous_torusPlaqPerturbOf {G : Type*} [TopologicalSpace G] {φ : G × G × G × G → ℝ}
    (hφ : Continuous φ) {L : ℕ} (p : TorusPlaq4D L) :
    Continuous (torusPlaqPerturbOf φ (L := L) p) :=
  hφ.comp ((continuous_apply _).prodMk ((continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))))

lemma boxPlaqPerturbOf_dep {G : Type*} (φ : G × G × G × G → ℝ) {L : Fin 4 → ℕ}
    (p : Plaq4D' L) (U V : LinkCfg G L) (h : ∀ e ∈ plaq4DEdges p, U e = V e) :
    boxPlaqPerturbOf φ p U = boxPlaqPerturbOf φ p V := by
  unfold boxPlaqPerturbOf
  have hm : ∀ e ∈ ({plaqEdge1 p, plaqEdge2 p, plaqEdge3 p, plaqEdge4 p} : Finset _), U e = V e :=
    fun e he => h e (by rwa [plaq4DEdges_eq_four])
  rw [hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp)]

lemma torusPlaqPerturbOf_dep {G : Type*} (φ : G × G × G × G → ℝ) {L : ℕ}
    (p : TorusPlaq4D L) (U V : TorusLink4D L → G) (h : ∀ e ∈ torusPlaqEdges p, U e = V e) :
    torusPlaqPerturbOf φ p U = torusPlaqPerturbOf φ p V := by
  unfold torusPlaqPerturbOf
  rw [h _ (by simp [torusPlaqEdges]), h _ (by simp [torusPlaqEdges]),
      h _ (by simp [torusPlaqEdges]), h _ (by simp [torusPlaqEdges])]

lemma torusPlaqPerturbOf_embBox {G : Type*} (φ : G × G × G × G → ℝ) {L : ℕ} [NeZero L]
    (hL : 4 ≤ L) (p : Plaq4D' (torusInnerBoxL L)) (U : TorusLink4D L → G) :
    torusPlaqPerturbOf φ (embBoxPlaqTorus L hL p) U =
      boxPlaqPerturbOf φ p (U ∘ embBoxLinkTorus L hL) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  unfold torusPlaqPerturbOf boxPlaqPerturbOf
  have h2 : torusPlaqEdge2 (embBoxPlaqTorus L hL ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embBoxLinkTorus L hL (plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) :=
    Prod.ext rfl (embBoxSiteTorus_stepSite v μ hμ).symm
  have h3 : torusPlaqEdge3 (embBoxPlaqTorus L hL ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embBoxLinkTorus L hL (plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) :=
    Prod.ext rfl (embBoxSiteTorus_stepSite v ν hν).symm
  rw [h2, h3]; rfl

lemma torusPlaqPerturbOf_shift {G : Type*} (φ : G × G × G × G → ℝ) {L : ℕ}
    (a : TorusSite4D L) (p : TorusPlaq4D L) (U : TorusLink4D L → G) :
    torusPlaqPerturbOf φ p (U ∘ torusShiftLinkEquiv L a) =
      torusPlaqPerturbOf φ (torusShiftPlaqEquiv L a p) U := by
  unfold torusPlaqPerturbOf
  have hStep : ∀ (v : TorusSite4D L) (μ : Fin 4),
      (fun ρ => torusStep L v μ ρ + a ρ) = torusStep L (fun ρ => v ρ + a ρ) μ := fun v μ =>
    funext fun ρ => by dsimp only [torusStep]; split_ifs <;> ring
  have h1 : torusShiftLinkEquiv L a (torusPlaqEdge1 p) = torusPlaqEdge1 (torusShiftPlaqEquiv L a p) := rfl
  have h2 : torusShiftLinkEquiv L a (torusPlaqEdge2 p) = torusPlaqEdge2 (torusShiftPlaqEquiv L a p) :=
    Prod.ext rfl (hStep p.2 p.1.1.1)
  have h3 : torusShiftLinkEquiv L a (torusPlaqEdge3 p) = torusPlaqEdge3 (torusShiftPlaqEquiv L a p) :=
    Prod.ext rfl (hStep p.2 p.1.1.2)
  have h4 : torusShiftLinkEquiv L a (torusPlaqEdge4 p) = torusPlaqEdge4 (torusShiftPlaqEquiv L a p) := rfl
  dsimp only [Function.comp_apply]
  rw [h1, h2, h3, h4]

/-- A bounded continuous local link observable on ambient `LinkZ4 → G` (covering both
gauge-invariant Wilson loops and arbitrary non-gauge-invariant local link functions). -/
structure LocalLinkObsG (G : Type*) [TopologicalSpace G] where
  fn : (LinkZ4 → G) → ℝ
  supp : Finset LinkZ4
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le_bound : ∀ ω, |fn ω| ≤ bound
  dep : ∀ ω₁ ω₂, (∀ e ∈ supp, ω₁ e = ω₂ e) → fn ω₁ = fn ω₂
  cont : Continuous fn

/-- Extend a finite-box configuration `U : Link4D L → G` by an exterior configuration `ω_ext`. -/
def extendBoxG {G : Type*} (lo : SiteZ4) {L : Fin 4 → ℕ}
    (U : LinkCfg G L) (ω_ext : LinkZ4 → G) : LinkZ4 → G := by
  classical
  exact fun x => if h : ∃ e : Link4D L, shiftedEmbedLink4D lo e = x then U (Classical.choose h) else ω_ext x

/-- Restrict an ambient configuration `ω : LinkZ4 → G` to `Link4D L`. -/
def restrictBoxG {G : Type*} (lo : SiteZ4) (L : Fin 4 → ℕ) (ω : LinkZ4 → G) : LinkCfg G L :=
  fun e => ω (shiftedEmbedLink4D lo e)

/-- Pull back a torus configuration `U : TorusLink4D L → G` to `LinkZ4 → G` via `ℤ ↦ ZMod L`. -/
def pullbackTorusG {G : Type*} (L : ℕ) (U : TorusLink4D L → G) : LinkZ4 → G :=
  fun x => U (x.1, fun ρ => (x.2 ρ : ZMod L))

lemma extendBoxG_apply_emb {G : Type*} (lo : SiteZ4) {L : Fin 4 → ℕ}
    (U : LinkCfg G L) (ω_ext : LinkZ4 → G) (e : Link4D L) :
    extendBoxG lo U ω_ext (shiftedEmbedLink4D lo e) = U e := by
  classical
  unfold extendBoxG
  rw [dif_pos ⟨e, rfl⟩]
  congr 1
  exact (shiftedEmbedLink4D lo).injective
    (Classical.choose_spec (⟨e, rfl⟩ : ∃ e' : Link4D L, shiftedEmbedLink4D lo e' = shiftedEmbedLink4D lo e))

lemma continuous_extendBoxG {G : Type*} [TopologicalSpace G] (lo : SiteZ4) {L : Fin 4 → ℕ}
    (ω_ext : LinkZ4 → G) : Continuous (fun U : LinkCfg G L => extendBoxG lo U ω_ext) :=
  continuous_pi fun _ => by
    classical unfold extendBoxG; split_ifs
    · exact continuous_apply _
    · exact continuous_const

lemma continuous_pullbackTorusG {G : Type*} [TopologicalSpace G] (L : ℕ) :
    Continuous (pullbackTorusG (G := G) L) :=
  continuous_pi fun _ => continuous_apply _

lemma bcDiffPrefactor_mono {m n : ℕ} (h : m ≤ n) : bcDiffPrefactor m ≤ bcDiffPrefactor n := by
  unfold bcDiffPrefactor
  have hm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  have h1 : (4 : ℝ) + 48 * (m : ℝ) ≤ 4 + 48 * (n : ℝ) := by linarith
  have h2 : Real.exp (4 * (m : ℝ)) ≤ Real.exp (4 * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (2 : ℝ) ^ (24 * m) ≤ (2 : ℝ) ^ (24 * n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul (mul_le_mul h1 h3 (by positivity) (by positivity)) h2 (Real.exp_nonneg _) (by positivity)

lemma liftLinkOfMargin {lo : SiteZ4} {L : Fin 4 → ℕ} {E : Finset LinkZ4} {d : ℕ}
    (hM : BoxLinkMargin lo L E d) {x : LinkZ4} (hx : x ∈ E) :
    ∃ e : Link4D L, shiftedEmbedLink4D lo e = x := by
  rcases x with ⟨μ, w⟩
  have hxB : ∀ ρ : Fin 4, lo ρ ≤ w ρ ∧ w ρ + 1 ≤ lo ρ + (L ρ : ℤ) := fun ρ => by
    have := hM (μ, w) hx ρ; dsimp only at this; omega
  let v : Site4D L := fun ρ => ⟨(w ρ - lo ρ).toNat, by have := hxB ρ; omega⟩
  refine ⟨⟨μ, ⟨v, by have := hxB μ; dsimp only [v]; omega⟩⟩, Prod.ext rfl (funext fun ρ => ?_)⟩
  simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, v]
  have := hxB ρ; omega

/-! ### 2. Finite-Box (Free & Fixed-BC), Gibbs Kernel, Periodic-Torus & Infinite-Volume Expectations -/

section Expectations

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
  (φ : G × G × G × G → ℝ) (g₀ : G)

/-- Free-BC finite-box expectation of `F : LocalLinkObsG G` on `[lo, lo + L]`. -/
def localBoxExpectFree (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG G) : ℝ :=
  glExpect (boxPlaqLattice L) μ₀ (boxPlaqPerturbOf φ) (fun U => F.fn (extendBoxG lo U (fun _ => g₀)))

/-- Fixed-BC finite-box expectation of `F : LocalLinkObsG G` on `[lo, lo + L]` with boundary links
`E_bdry` clamped to `U_bdry` (and exterior links set to `ω_ext`). -/
def localBoxExpectBC (lo : SiteZ4) (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L))
    (U_bdry : LinkCfg G L) (ω_ext : LinkZ4 → G) (F : LocalLinkObsG G) : ℝ :=
  glExpect (boxPlaqLattice L) μ₀ (pinPerturb (ℒ := boxPlaqLattice L) E_bdry U_bdry (boxPlaqPerturbOf φ))
    (fun U => F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext))

/-- Finite-box Gibbs specification kernel `γ_{[lo, lo + L]}(F | ω)` conditioning on all links on
and outside the geometric boundary `∂[lo, lo + L]` matching `ω`. -/
def localGibbsKernel (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG G) (ω : LinkZ4 → G) : ℝ :=
  localBoxExpectBC μ₀ φ lo L (boxBoundaryLinks L) (restrictBoxG lo L ω) ω F

/-- Periodic 4-torus `T⁴(L)` expectation of `F : LocalLinkObsG G`. -/
def localTorusExpect (L : ℕ) [NeZero L] (F : LocalLinkObsG G) : ℝ :=
  glExpect (torusPlaqLattice L) μ₀ (torusPlaqPerturbOf φ) (fun U => F.fn (pullbackTorusG L U))

/-- Infinite-volume expectation of `F : LocalLinkObsG G` (centered-cube limit). -/
def localInfExpect (F : LocalLinkObsG G) : ℝ :=
  limUnder atTop (fun n : ℕ => localBoxExpectFree μ₀ φ g₀ (centeredBox n).lo (centeredBox n).L F)

/-! ### 3. Subbox-vs-Superbox Exponential Comparison & Exhaustion-Independent Convergence -/

private def embSubBoxSite {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (v : Site4D L₁) : Site4D L₂ := fun ρ =>
  ⟨(lo₁ ρ - lo₂ ρ + (v ρ).val).toNat, by have := h12 ρ; have := (v ρ).isLt; omega⟩

private def embSubBoxLink {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂) :
    Link4D L₁ ↪ Link4D L₂ where
  toFun e := ⟨e.1, ⟨embSubBoxSite h12 e.2.1, by
    have := h12 e.1; have := e.2.2; dsimp only [embSubBoxSite]; omega⟩⟩
  inj' := fun ⟨μ₁, ⟨v₁, hv₁⟩⟩ ⟨μ₂, ⟨v₂, hv₂⟩⟩ hEq => by
    have hμ : μ₁ = μ₂ := congrArg Sigma.fst hEq; subst hμ
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (by
      have hρ := congrArg (fun x : Link4D L₂ => (x.2.1 ρ).val) hEq
      dsimp only [embSubBoxSite] at hρ; have := h12 ρ; omega)
    subst hv; rfl

private lemma shiftedEmbedLink4D_embSubBoxLink {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (e : Link4D L₁) :
    shiftedEmbedLink4D lo₂ (embSubBoxLink h12 e) = shiftedEmbedLink4D lo₁ e := by
  apply Prod.ext; (rfl)
  funext ρ
  simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D]
  change ((embSubBoxSite h12 e.2.1 ρ).val : ℤ) + lo₂ ρ = ((e.2.1 ρ).val : ℤ) + lo₁ ρ
  dsimp only [embSubBoxSite]; have := h12 ρ; omega

private def embSubBoxPlaq {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂) :
    Plaq4D' L₁ ↪ Plaq4D' L₂ where
  toFun p := ⟨p.1, p.2.1, ⟨embSubBoxSite h12 p.2.2.1, p.2.2.2.1,
    by have := h12 p.1; have := p.2.2.2.2.1; dsimp only [embSubBoxSite]; omega,
    by have := h12 p.2.1; have := p.2.2.2.2.2; dsimp only [embSubBoxSite]; omega⟩⟩
  inj' := fun ⟨μ₁, ν₁, ⟨v₁, hlt₁, hμ₁, hν₁⟩⟩ ⟨μ₂, ν₂, ⟨v₂, hlt₂, hμ₂, hν₂⟩⟩ hEq => by
    have hμ : μ₁ = μ₂ := congrArg Sigma.fst hEq; subst hμ
    have hν : ν₁ = ν₂ := by
      have h' := eq_of_heq (Sigma.mk.inj hEq).2; exact congrArg Sigma.fst h'
    subst hν
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (by
      have hρ := congrArg (fun x : Plaq4D' L₂ => (x.2.2.1 ρ).val) hEq
      dsimp only [embSubBoxSite] at hρ; have := h12 ρ; omega)
    subst hv; rfl

private lemma embSubBoxSite_stepSite {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (v : Site4D L₁) (μ : Fin 4) (hμ : (v μ).val < L₁ μ) :
    embSubBoxSite h12 (stepSite v μ hμ) =
      stepSite (embSubBoxSite h12 v) μ (by have := h12 μ; dsimp only [embSubBoxSite]; omega) := by
  funext ρ; apply Fin.ext; dsimp only [embSubBoxSite, stepSite]
  by_cases h : ρ = μ
  · subst h; simp only [Function.update_self]; have := h12 ρ; omega
  · simp only [Function.update_of_ne h]; rfl

private lemma embSubBoxLink_eq_of_eq {L : Fin 4 → ℕ} {e₁ e₂ : Link4D L}
    (h1 : e₁.1 = e₂.1) (h2 : e₁.2.1 = e₂.2.1) : e₁ = e₂ := by
  rcases e₁ with ⟨μ₁, ⟨v₁, hv₁⟩⟩; rcases e₂ with ⟨μ₂, ⟨v₂, hv₂⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private lemma embSubBoxLink_apply {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (e : Link4D L₁) :
    embSubBoxLink h12 e = ⟨e.1, ⟨embSubBoxSite h12 e.2.1, by
      have := h12 e.1; have := e.2.2; dsimp only [embSubBoxSite]; omega⟩⟩ := rfl

private lemma embSubBoxPlaq_apply {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (p : Plaq4D' L₁) :
    embSubBoxPlaq h12 p = ⟨p.1, p.2.1, ⟨embSubBoxSite h12 p.2.2.1, p.2.2.2.1,
      by have := h12 p.1; have := p.2.2.2.2.1; dsimp only [embSubBoxSite]; omega,
      by have := h12 p.2.1; have := p.2.2.2.2.2; dsimp only [embSubBoxSite]; omega⟩⟩ := rfl

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma boxPlaqPerturbOf_embSubBox {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (p : Plaq4D' L₁) (U : LinkCfg G L₂) :
    boxPlaqPerturbOf φ (embSubBoxPlaq h12 p) U =
      boxPlaqPerturbOf φ p (U ∘ embSubBoxLink h12) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  unfold boxPlaqPerturbOf
  have h1 : plaqEdge1 (embSubBoxPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubBoxLink h12 (plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubBoxPlaq_apply, embSubBoxLink_apply]; rfl
  have h2 : plaqEdge2 (embSubBoxPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubBoxLink h12 (plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubBoxPlaq_apply, embSubBoxLink_apply]
    exact embSubBoxLink_eq_of_eq rfl (embSubBoxSite_stepSite h12 v μ hμ).symm
  have h3 : plaqEdge3 (embSubBoxPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubBoxLink h12 (plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubBoxPlaq_apply, embSubBoxLink_apply]
    exact embSubBoxLink_eq_of_eq rfl (embSubBoxSite_stepSite h12 v ν hν).symm
  have h4 : plaqEdge4 (embSubBoxPlaq h12 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embSubBoxLink h12 (plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    rw [embSubBoxPlaq_apply, embSubBoxLink_apply]; rfl
  rw [h1, h2, h3, h4]; rfl

omit [CompactSpace G] [BorelSpace G] in
private lemma glExpect_subBox_cut_eq {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (f₁ : LinkCfg G L₁ → ℝ) :
    let subPlaqs : Finset (Plaq4D' L₂) := Finset.univ.map (embSubBoxPlaq h12)
    let η_cut : Plaq4D' L₂ → LinkCfg G L₂ → ℝ :=
      fun p U => if p ∈ subPlaqs then boxPlaqPerturbOf φ p U else 0
    glExpect (boxPlaqLattice L₂) μ₀ η_cut (fun U => f₁ (U ∘ embSubBoxLink h12)) =
      glExpect (boxPlaqLattice L₁) μ₀ (boxPlaqPerturbOf φ) f₁ := by
  intro subPlaqs η_cut
  let ℒ₂ := boxPlaqLattice L₂; let ℒ₁ := boxPlaqLattice L₁
  have hW : ∀ U : LinkCfg G L₂, glWeight ℒ₂ η_cut U = glWeight ℒ₁ (boxPlaqPerturbOf φ) (U ∘ embSubBoxLink h12) := fun U => by
    unfold glWeight; change (∏ p : Plaq4D' L₂, (1 + η_cut p U)) = _
    have hP : (∏ p : Plaq4D' L₂, (1 + η_cut p U)) = ∏ p ∈ subPlaqs, (1 + boxPlaqPerturbOf φ p U) := by
      rw [← Finset.prod_subset (Finset.subset_univ subPlaqs) (fun p _ hp => by simp [η_cut, hp])]
      exact Finset.prod_congr rfl fun p hp => by simp [η_cut, hp]
    rw [hP, Finset.prod_map]
    exact Finset.prod_congr rfl fun q _ => congrArg (1 + ·) (boxPlaqPerturbOf_embSubBox φ h12 q U)
  have hMarg : ∀ g : LinkCfg G L₁ → ℝ,
      ∫ U : LinkCfg G L₂, g (U ∘ embSubBoxLink h12) ∂(μGLCfg ℒ₂ μ₀) =
      ∫ V : LinkCfg G L₁, g V ∂(μGLCfg ℒ₁ μ₀) := fun g => by
    let S : Finset (Link4D L₂) := Finset.univ.map (embSubBoxLink h12)
    let pr : Link4D L₂ → Prop := fun e => decide (e ∈ S) = true
    have hpr : ∀ e, pr e ↔ e ∈ S := fun e => decide_eq_true_iff
    let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L₂ => G) pr
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L₂ => μ₀) pr
    let linkEqv : Link4D L₁ ≃ {e : Link4D L₂ // pr e} :=
      { toFun := fun e => ⟨embSubBoxLink h12 e, (hpr _).mpr (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩)⟩
        invFun := fun x => Classical.choose (Finset.mem_map.mp ((hpr x.1).mp x.2))
        left_inv := fun e => (embSubBoxLink h12).injective
          (Classical.choose_spec (Finset.mem_map.mp ((hpr (embSubBoxLink h12 e)).mp
            ((hpr _).mpr (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩))))).2
        right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_map.mp ((hpr x.1).mp x.2))).2 }
    let gSub : ({e : Link4D L₂ // pr e} → G) → ℝ := fun W => g (W ∘ linkEqv)
    have hProdInt : ∫ z : ({e // pr e} → G) × ({e // ¬ pr e} → G), gSub z.1
        ∂((Measure.pi fun _ : {e // pr e} => μ₀).prod (Measure.pi fun _ : {e // ¬ pr e} => μ₀)) =
        ∫ W : {e // pr e} → G, gSub W ∂(Measure.pi fun _ => μ₀) := by
      have hM := MeasureTheory.integral_prod_mul (μ := Measure.pi fun _ : {e // pr e} => μ₀)
        (ν := Measure.pi fun _ : {e // ¬ pr e} => μ₀) (f := gSub) (g := fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul] at hM; exact hM
    let eqv2 : ({e : Link4D L₂ // pr e} → G) ≃ᵐ LinkCfg G L₁ :=
      MeasurableEquiv.piCongrLeft (fun _ => G) linkEqv.symm
    have hmp2 : MeasurePreserving eqv2 (Measure.pi fun _ => μ₀) (Measure.pi fun _ => μ₀) :=
      measurePreserving_piCongrLeft (fun _ => μ₀) linkEqv.symm
    have hLhs : ∫ U : LinkCfg G L₂, g (U ∘ embSubBoxLink h12) ∂(μGLCfg ℒ₂ μ₀) =
        ∫ W : {e // pr e} → G, gSub W ∂(Measure.pi fun _ => μ₀) := by
      unfold μGLCfg; rw [← hProdInt, ← hmp.integral_comp' (g := fun z => gSub z.1)]; rfl
    rw [hLhs]; change (∫ W : {e // pr e} → G, gSub W ∂(Measure.pi fun _ => μ₀)) =
      ∫ V : LinkCfg G L₁, g V ∂(Measure.pi fun _ => μ₀)
    rw [← hmp2.integral_comp' (g := g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only [gSub, eqv2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]; congr 1; funext e; simp
  unfold glExpect glZ
  have hNum : (∫ U : LinkCfg G L₂, f₁ (U ∘ embSubBoxLink h12) * glWeight ℒ₂ η_cut U ∂(μGLCfg ℒ₂ μ₀)) =
      ∫ V : LinkCfg G L₁, f₁ V * glWeight ℒ₁ (boxPlaqPerturbOf φ) V ∂(μGLCfg ℒ₁ μ₀) := by
    have hF : (fun U : LinkCfg G L₂ => f₁ (U ∘ embSubBoxLink h12) * glWeight ℒ₂ η_cut U) =
        fun U => f₁ (U ∘ embSubBoxLink h12) * glWeight ℒ₁ (boxPlaqPerturbOf φ) (U ∘ embSubBoxLink h12) :=
      funext fun U => congrArg (_ * ·) (hW U)
    rw [hF]; exact hMarg (fun V => f₁ V * glWeight ℒ₁ (boxPlaqPerturbOf φ) V)
  have hDen : (∫ U : LinkCfg G L₂, glWeight ℒ₂ η_cut U ∂(μGLCfg ℒ₂ μ₀)) =
      ∫ V : LinkCfg G L₁, glWeight ℒ₁ (boxPlaqPerturbOf φ) V ∂(μGLCfg ℒ₁ μ₀) := by
    have hF : (fun U : LinkCfg G L₂ => glWeight ℒ₂ η_cut U) =
        fun U => glWeight ℒ₁ (boxPlaqPerturbOf φ) (U ∘ embSubBoxLink h12) := funext hW
    rw [hF]; exact hMarg (fun V => glWeight ℒ₁ (boxPlaqPerturbOf φ) V)
  exact congrArg₂ (· / ·) hNum hDen

/-- Subbox-vs-superbox exponential free-BC comparison for any `F : LocalLinkObsG G`. -/
theorem localBoxExpectFree_subbox_diff_le (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (F : LocalLinkObsG G) {d : ℕ} (hM : BoxLinkMargin lo₁ L₁ F.supp d) :
    |localBoxExpectFree μ₀ φ g₀ lo₂ L₂ F - localBoxExpectFree μ₀ φ g₀ lo₁ L₁ F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) := by
  classical
  let subPlaqs : Finset (Plaq4D' L₂) := Finset.univ.map (embSubBoxPlaq h12)
  let outPlaqs : Finset (Plaq4D' L₂) := Finset.univ \ subPlaqs
  let η_cut : Plaq4D' L₂ → LinkCfg G L₂ → ℝ := fun p U => if p ∈ subPlaqs then boxPlaqPerturbOf φ p U else 0
  have hFmatch : ∀ U : LinkCfg G L₂,
      F.fn (extendBoxG lo₂ U (fun _ => g₀)) = F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀)) := fun U =>
    F.dep _ _ fun x hx => by
      obtain ⟨e, rfl⟩ := liftLinkOfMargin hM hx
      rw [extendBoxG_apply_emb, ← shiftedEmbedLink4D_embSubBoxLink h12 e, extendBoxG_apply_emb]; rfl
  have hEq2 : localBoxExpectFree μ₀ φ g₀ lo₂ L₂ F =
      glExpect (boxPlaqLattice L₂) μ₀ (boxPlaqPerturbOf φ)
        (fun U => F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀))) :=
    congrArg (glExpect (boxPlaqLattice L₂) μ₀ (boxPlaqPerturbOf φ)) (funext hFmatch)
  have hEq1 : localBoxExpectFree μ₀ φ g₀ lo₁ L₁ F =
      glExpect (boxPlaqLattice L₂) μ₀ η_cut
        (fun U => F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀))) :=
    (glExpect_subBox_cut_eq μ₀ φ h12 (fun V => F.fn (extendBoxG lo₁ V (fun _ => g₀)))).symm
  rw [hEq2, hEq1]
  obtain ⟨hInt₁, _, hBcard₁, hCoord₁⟩ := coverPlaqs4D_margin_of_boxLinkMargin hM
  set B₁ : Finset (Link4D L₁) := Finset.univ.filter fun e => shiftedEmbedLink4D lo₁ e ∈ F.supp
  let P₁ : Finset (Plaq4D' L₁) := coverPlaqs4D B₁ hInt₁
  let P₂ : Finset (Plaq4D' L₂) := P₁.map (embSubBoxPlaq h12)
  have hP₂card : P₂.card ≤ F.supp.card := by
    rw [Finset.card_map]; exact (card_coverPlaqs4D_le B₁ hInt₁).trans_eq hBcard₁
  have hContCut : ∀ p, Continuous (η_cut p) := fun p => by
    dsimp only [η_cut]; split_ifs
    · exact continuous_boxPlaqPerturbOf hφ p
    · exact continuous_const
  have hDepCut : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η_cut p U = η_cut p V := fun p U V hUV => by
    dsimp only [η_cut]; split_ifs
    · exact boxPlaqPerturbOf_dep φ p U V hUV
    · rfl
  have hBCut : ∀ p U, |η_cut p U| ≤ ε := fun p U => by
    dsimp only [η_cut]; split_ifs
    · exact hφB _
    · simpa using hε0
  have hAgree : ∀ p, p ∉ outPlaqs → ∀ U, boxPlaqPerturbOf φ p U = η_cut p U := fun p hp U => by
    have hMem : p ∈ subPlaqs := by by_contra hN; exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hN⟩)
    dsimp only [η_cut]; rw [if_pos hMem]
  have hfCont : Continuous (fun U : LinkCfg G L₂ => F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀))) :=
    F.cont.comp ((continuous_extendBoxG lo₁ _).comp (continuous_pi fun e => continuous_apply (embSubBoxLink h12 e)))
  have hfDep : ∀ U V : LinkCfg G L₂, (∀ e ∈ (boxPlaqLattice L₂).plaqSetEdges P₂, U e = V e) →
      F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀)) =
      F.fn (extendBoxG lo₁ (V ∘ embSubBoxLink h12) (fun _ => g₀)) := fun U V hUV =>
    F.dep _ _ fun x hx => by
      obtain ⟨e, rfl⟩ := liftLinkOfMargin hM hx
      rw [extendBoxG_apply_emb, extendBoxG_apply_emb]; dsimp only [Function.comp_apply]
      have heB₁ : e ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rcases Finset.mem_biUnion.mp (subset_plaqSetEdges_coverPlaqs4D B₁ hInt₁ heB₁) with ⟨p₁, hp₁, hep₁⟩
      have hEdges : embSubBoxLink h12 e ∈ plaq4DEdges (embSubBoxPlaq h12 p₁) := by
        rcases p₁ with ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩
        rw [plaq4DEdges_eq_four] at hep₁ ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hep₁ ⊢
        rcases hep₁ with rfl | rfl | rfl | rfl
        · left; rw [embSubBoxPlaq_apply, embSubBoxLink_apply]; rfl
        · right; left; rw [embSubBoxPlaq_apply, embSubBoxLink_apply]; exact embSubBoxLink_eq_of_eq rfl (embSubBoxSite_stepSite h12 w μ hμ)
        · right; right; left; rw [embSubBoxPlaq_apply, embSubBoxLink_apply]; exact embSubBoxLink_eq_of_eq rfl (embSubBoxSite_stepSite h12 w ν hν)
        · right; right; right; rw [embSubBoxPlaq_apply, embSubBoxLink_apply]; rfl
      exact hUV (embSubBoxLink h12 e) (Finset.mem_biUnion.mpr ⟨embSubBoxPlaq h12 p₁, Finset.mem_map.mpr ⟨p₁, hp₁, rfl⟩, hEdges⟩)
  by_cases hOut : outPlaqs.Nonempty
  · by_cases hP₂ : P₂.Nonempty
    · have hBase := glExpect_diff_le_of_agree_outside_bounded (boxPlaqLattice L₂) μ₀
        (continuous_boxPlaqPerturbOf hφ) hContCut (boxPlaqPerturbOf_dep φ) hDepCut
        hε0 (fun _ _ => hφB _) hBCut hSmall hAgree hfCont F.bound_nonneg (fun _ => F.abs_le_bound _) hfDep
      have hdLe : d ≤ (boxPlaqLattice L₂).plaqSetDist P₂ outPlaqs := by
        obtain ⟨p₂, hp₂, q₂, hq₂, hEq⟩ := (boxPlaqLattice L₂).exists_mem_eq_plaqSetDist hP₂ hOut
        rcases Finset.mem_map.mp hp₂ with ⟨p₁, hp₁, rfl⟩
        rw [← hEq]
        have hOutCoord : ∃ ρ : Fin 4, ((q₂.2.2.1 ρ).val : ℤ) < lo₁ ρ - lo₂ ρ ∨
            lo₁ ρ - lo₂ ρ + (L₁ ρ : ℤ) ≤ ((q₂.2.2.1 ρ).val : ℤ) + 1 := by
          by_contra hAll; push Not at hAll
          rcases q₂ with ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩
          let v₁ : Site4D L₁ := fun ρ => ⟨((w ρ).val - (lo₁ ρ - lo₂ ρ)).toNat, by have := hAll ρ; dsimp only at this; omega⟩
          have hvμ : (v₁ μ).val < L₁ μ := by have := hAll μ; dsimp only [v₁] at *; omega
          have hvν : (v₁ ν).val < L₁ ν := by have := hAll ν; dsimp only [v₁] at *; omega
          let p₁' : Plaq4D' L₁ := ⟨μ, ν, ⟨v₁, hlt, hvμ, hvν⟩⟩
          have hEmbEq : embSubBoxPlaq h12 p₁' = ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩ := by
            rw [embSubBoxPlaq_apply]; dsimp only [p₁']
            have hSite : embSubBoxSite h12 v₁ = w := funext fun ρ => Fin.ext (by
              dsimp only [embSubBoxSite, v₁]; have := hAll ρ; dsimp only at this; omega)
            congr 2; exact Subtype.ext hSite
          exact (Finset.mem_sdiff.mp hq₂).2 (Finset.mem_map.mpr ⟨p₁', Finset.mem_univ _, hEmbEq⟩)
        rcases Finset.mem_image.mp hp₁ with ⟨⟨e₁, he₁⟩, _, rfl⟩
        obtain ⟨ρ, hqOut⟩ := hOutCoord
        have hce := hCoord₁ e₁ he₁ ρ
        have hBase1 : (coverPlaq4D e₁ (hInt₁ e₁ he₁)).2.2.1 = e₁.2.1 := coverPlaq4D_base e₁ _
        have hVal : ((embSubBoxPlaq h12 (coverPlaq4D e₁ (hInt₁ e₁ he₁))).2.2.1 ρ).val =
            (lo₁ ρ - lo₂ ρ + ((e₁.2.1 ρ).val : ℤ)).toNat := by
          rw [embSubBoxPlaq_apply]; dsimp only [embSubBoxSite]; rw [hBase1]
        have hSup : natDist ((embSubBoxPlaq h12 (coverPlaq4D e₁ (hInt₁ e₁ he₁))).2.2.1 ρ).val (q₂.2.2.1 ρ).val ≤
            plaqDist4D (embSubBoxPlaq h12 (coverPlaq4D e₁ (hInt₁ e₁ he₁))) q₂ :=
          Finset.le_sup (f := fun σ => natDist ((embSubBoxPlaq h12 (coverPlaq4D e₁ (hInt₁ e₁ he₁))).2.2.1 σ).val (q₂.2.2.1 σ).val) (Finset.mem_univ ρ)
        rw [hVal] at hSup
        have h12ρ := h12 ρ; unfold natDist at hSup
        change d ≤ plaqDist4D (embSubBoxPlaq h12 (coverPlaq4D e₁ (hInt₁ e₁ he₁))) q₂
        rcases hqOut with hqLo | hqHi <;> omega
      have hExpLe : Real.exp (-((boxPlaqLattice L₂).plaqSetDist P₂ outPlaqs : ℝ)) ≤ Real.exp (-(d : ℝ)) :=
        Real.exp_le_exp.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hdLe))
      exact hBase.trans (mul_le_mul (mul_le_mul_of_nonneg_left (bcDiffPrefactor_mono hP₂card) F.bound_nonneg)
        hExpLe (Real.exp_nonneg _) (mul_nonneg F.bound_nonneg (bcDiffPrefactor_nonneg _)))
    · have hPE : P₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₂
      have hεLt1 : ε < 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * Real.exp 3 := by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith
      have hfConst : ∀ U : LinkCfg G L₂,
          F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀)) =
          F.fn (extendBoxG lo₁ ((fun _ => g₀) ∘ embSubBoxLink h12) (fun _ => g₀)) := fun U =>
        hfDep U _ fun e he => by rcases Finset.mem_biUnion.mp he with ⟨p, hp, _⟩; exact (Finset.notMem_empty p (hPE ▸ hp)).elim
      have hE : ∀ η' : Plaq4D' L₂ → LinkCfg G L₂ → ℝ, (∀ p, Continuous (η' p)) → (∀ p U, |η' p U| ≤ ε) →
          glExpect (boxPlaqLattice L₂) μ₀ η' (fun U => F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀))) =
          F.fn (extendBoxG lo₁ ((fun _ => g₀) ∘ embSubBoxLink h12) (fun _ => g₀)) := fun η' hC' hB' => by
        unfold glExpect
        have hInt : (∫ U : LinkCfg G L₂, F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀)) * glWeight (boxPlaqLattice L₂) η' U ∂(μGLCfg (boxPlaqLattice L₂) μ₀)) =
            ∫ U : LinkCfg G L₂, F.fn (extendBoxG lo₁ ((fun _ => g₀) ∘ embSubBoxLink h12) (fun _ => g₀)) * glWeight (boxPlaqLattice L₂) η' U ∂(μGLCfg (boxPlaqLattice L₂) μ₀) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg (· * _) (hfConst U))
        change (∫ U : LinkCfg G L₂, F.fn (extendBoxG lo₁ (U ∘ embSubBoxLink h12) (fun _ => g₀)) * glWeight (boxPlaqLattice L₂) η' U ∂(μGLCfg (boxPlaqLattice L₂) μ₀)) /
          glZ (boxPlaqLattice L₂) μ₀ η' = _
        rw [hInt]
        have hCM : (∫ U : LinkCfg G L₂, F.fn (extendBoxG lo₁ ((fun _ => g₀) ∘ embSubBoxLink h12) (fun _ => g₀)) * glWeight (boxPlaqLattice L₂) η' U ∂(μGLCfg (boxPlaqLattice L₂) μ₀)) =
            F.fn (extendBoxG lo₁ ((fun _ => g₀) ∘ embSubBoxLink h12) (fun _ => g₀)) * glZ (boxPlaqLattice L₂) μ₀ η' :=
          integral_const_mul _ _
        rw [hCM]
        exact mul_div_cancel_right₀ _ (glZ_pos (boxPlaqLattice L₂) μ₀ η' hC' hεLt1 hB').ne'
      rw [hE _ (continuous_boxPlaqPerturbOf hφ) (fun _ _ => hφB _), hE _ hContCut hBCut, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg F.bound_nonneg (bcDiffPrefactor_nonneg _)) (Real.exp_nonneg _)
  · have hOutE : outPlaqs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hOut
    have hEq : boxPlaqPerturbOf φ (L := L₂) = η_cut := funext fun p => funext fun U =>
      hAgree p (by rw [hOutE]; exact Finset.notMem_empty p) U
    rw [hEq, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg F.bound_nonneg (bcDiffPrefactor_nonneg _)) (Real.exp_nonneg _)

/-- Two-box free-BC comparison: any two boxes having margin `≥ d` around `F.supp` differ by
`≤ 2 * F.bound * bcDiffPrefactor F.supp.card * exp (-d)`. -/
theorem localBoxExpectFree_diff_le_of_margin (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (F : LocalLinkObsG G) {d : ℕ}
    (hM₁ : BoxLinkMargin lo₁ L₁ F.supp d) (hM₂ : BoxLinkMargin lo₂ L₂ F.supp d) :
    |localBoxExpectFree μ₀ φ g₀ lo₁ L₁ F - localBoxExpectFree μ₀ φ g₀ lo₂ L₂ F| ≤
      2 * F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) := by
  let lo₃ : SiteZ4 := fun ρ => min (lo₁ ρ) (lo₂ ρ)
  let L₃ : Fin 4 → ℕ := fun ρ => (max (lo₁ ρ + (L₁ ρ : ℤ)) (lo₂ ρ + (L₂ ρ : ℤ)) - lo₃ ρ).toNat
  have h13 : BoxLe lo₁ L₁ lo₃ L₃ := fun ρ => by dsimp only [lo₃, L₃]; omega
  have h23 : BoxLe lo₂ L₂ lo₃ L₃ := fun ρ => by dsimp only [lo₃, L₃]; omega
  have hb1 := localBoxExpectFree_subbox_diff_le μ₀ φ g₀ hφ hε0 hφB hSmall h13 F hM₁
  have hb2 := localBoxExpectFree_subbox_diff_le μ₀ φ g₀ hφ hε0 hφB hSmall h23 F hM₂
  have hTri := abs_sub_le (localBoxExpectFree μ₀ φ g₀ lo₁ L₁ F) (localBoxExpectFree μ₀ φ g₀ lo₃ L₃ F)
    (localBoxExpectFree μ₀ φ g₀ lo₂ L₂ F)
  rw [abs_sub_comm (localBoxExpectFree μ₀ φ g₀ lo₃ L₃ F) (localBoxExpectFree μ₀ φ g₀ lo₁ L₁ F)] at hb1; linarith

/-- **Exhaustion-Independent Infinite-Volume Convergence for ALL `F : LocalLinkObsG G`.** -/
theorem tendsto_localBoxExpectFree_arbitrary_exhaustion (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L) (F : LocalLinkObsG G) :
    Tendsto (fun k : ℕ => localBoxExpectFree μ₀ φ g₀ (lo k) (L k) F) atTop (𝓝 (localInfExpect μ₀ φ g₀ F)) := by
  have hCentExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun ρ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp only [centeredBox]; omega⟩,
     fun ρ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp only [centeredBox]; omega⟩⟩
  have hCauchy : CauchySeq (fun n : ℕ => localBoxExpectFree μ₀ φ g₀ (centeredBox n).lo (centeredBox n).L F) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hZ : Tendsto (fun d : ℕ => 2 * F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ => -(d : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * F.bound * bcDiffPrefactor F.supp.card)
    obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hZ.eventually (gt_mem_nhds hδ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hCentExh F.supp d)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (localBoxExpectFree_diff_le_of_margin μ₀ φ g₀ hφ hε0 hφB hSmall F (hN m hm) (hN n hn)).trans_lt (hd d le_rfl)
  obtain ⟨val, hVal⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hInfEq : localInfExpect μ₀ φ g₀ F = val := hVal.limUnder_eq
  rw [hInfEq, Metric.tendsto_atTop]
  intro δ hδ
  have hZ : Tendsto (fun d : ℕ => 2 * F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => -(d : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * F.bound * bcDiffPrefactor F.supp.card)
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hZ.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hExh F.supp d)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hCentExh F.supp d)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hVal (δ / 2) (half_pos hδ)
  refine ⟨K₁, fun k hk => ?_⟩
  let m := max N₁ N₂
  have h1 := (localBoxExpectFree_diff_le_of_margin μ₀ φ g₀ hφ hε0 hφB hSmall F
    (hK₁ k hk) (hN₁ m (le_max_left _ _))).trans_lt (hd d le_rfl)
  have h2 := hN₂ m (le_max_right _ _)
  rw [Real.dist_eq] at h2 ⊢
  calc |localBoxExpectFree μ₀ φ g₀ (lo k) (L k) F - val|
      ≤ |localBoxExpectFree μ₀ φ g₀ (lo k) (L k) F - localBoxExpectFree μ₀ φ g₀ (centeredBox m).lo (centeredBox m).L F| +
        |localBoxExpectFree μ₀ φ g₀ (centeredBox m).lo (centeredBox m).L F - val| := abs_sub_le _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

end Expectations

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
