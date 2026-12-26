/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismCutSpace

/-!
# Boundary Diffeomorphism of the Cut-and-Paste Bordism Manifold

Constructs the `C^∞` boundary diffeomorphism
`cutBdyDiffeo : ((P ∪_N Q) ⊕ (Q ∪_N R)) ⊕ (P ∪_N R) ≃ₘ^∞ ∂(CutSpace cP cQ cR)`
identifying the three closed boundary components of `CutSpace cP cQ cR` with the three glued
closed manifolds `P ∪_N Q`, `Q ∪_N R`, and `P ∪_N R`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

section CutBdy

variable {d : ℕ} {N P Q R : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space N]
  [TopologicalSpace P] [T2Space P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
  [TopologicalSpace Q] [T2Space Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
  [TopologicalSpace R] [T2Space R] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) R] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ R]

/-! ### 1. Boundary Characterization Helpers -/

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space N] in
lemma cutCore_ext {p q : CutCore d N} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

omit [IsManifold (𝓡 d) ∞ N] [T2Space N] in
lemma mem_boundary_cutArm_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    {c : BoundaryCollar (𝓡 d) ∞ N M} {hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M} (a : CutArm c hM) :
    a ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutArm c hM) ↔ a.2.1 = 0 ∨ a.2.1 = 1 := by
  change ((𝓡 (d + 1)).prod (𝓡∂ 1)).IsBoundaryPoint a ↔ _
  rw [isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ a) (mem_chart_source _ a)]
  have hzero : ((chartAt (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) a a).2 = 0) ↔
      (chartAt (EuclideanHalfSpace 1) a.2 a.2).1 0 = 0 :=
    ⟨fun h ↦ by rw [show chartAt (EuclideanHalfSpace 1) a.2 a.2 = (chartAt (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) a a).2 from rfl, h]; rfl,
     fun h ↦ Subtype.ext (by ext i; rw [Subsingleton.elim i 0]; exact h)⟩
  rw [hzero]; by_cases h1 : a.2.1 < 1
  · rw [Icc_chartedSpaceChartAt_of_le_top h1]; change a.2.1 - 0 = 0 ↔ _; simp [h1.ne]
  · have heq : a.2.1 = 1 := le_antisymm a.2.2.2 (not_lt.mp h1)
    rw [Icc_chartedSpaceChartAt_of_top_le (le_of_eq heq.symm)]; change 1 - a.2.1 = 0 ↔ _; simp [heq]

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space N] in
lemma not_mem_range_bdy_of_not_target {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) {p : M} (hp : p ∉ c.target) : p ∉ Set.range c.bdy :=
  fun ⟨x, hx⟩ ↦ hp (hx ▸ c.bdy_mem_target x)

lemma filletX_lt_of_lt {lam : ℝ} (h : lam < tjL + 1) : filletX lam < 2 * tjL + 1 := by
  by_cases h1 : tjL ≤ lam
  · rw [filletX_of_ge h1]; linarith
  · by_contra hge; push Not at hge
    have heq := fillet_curve_eq lam
    rw [expNegInvGlue.zero_of_nonpos (by linarith [tjL_pos]), zero_add] at heq
    have hy : filletY lam = tjL := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hl | hg
      · linarith [filletY_ge_tjL lam]
      · unfold tjC0 at heq; linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL - filletY lam < tjL by linarith)]
    linarith [filletX_sub_filletY lam]

lemma filletY_lt_of_gt {lam : ℝ} (h : -tjL - 1 < lam) : filletY lam < 2 * tjL + 1 :=
  filletX_lt_of_lt (by linarith)

lemma tjBdy_side_bounds {w : TJunction2D} (hw : w ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D) (hy : w.1.2 ≠ 0) :
    (w.1.1 < 0 → tjL ≤ -w.1.1 ∧ tjL ≤ w.1.2 ∧ -w.1.1 - w.1.2 ∈ Ioo (-tjL - 1) (tjL + 1) ∧
      expNegInvGlue (2 * tjL + w.1.1) + expNegInvGlue (2 * tjL - w.1.2) = tjC0) ∧
    (0 ≤ w.1.1 → tjL ≤ w.1.1 ∧ tjL ≤ w.1.2 ∧ w.1.2 - w.1.1 ∈ Ioo (-tjL - 1) (tjL + 1) ∧
      expNegInvGlue (2 * tjL - w.1.1) + expNegInvGlue (2 * tjL - w.1.2) = tjC0) := by
  rcases (TJunction2D.mem_boundary_iff w).mp hw with hbot | ⟨hx0, heq⟩ | ⟨hx0, heq⟩
  · exact absurd hbot hy
  · have hle1 : expNegInvGlue (2 * tjL - w.1.1) ≤ expNegInvGlue tjL := by unfold tjC0 at heq; linarith [expNegInvGlue.nonneg (2 * tjL - w.1.2)]
    have hle2 : expNegInvGlue (2 * tjL - w.1.2) ≤ expNegInvGlue tjL := by unfold tjC0 at heq; linarith [expNegInvGlue.nonneg (2 * tjL - w.1.1)]
    have hxL : tjL ≤ w.1.1 := by by_contra h; push Not at h; linarith [expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (show tjL < 2 * tjL - w.1.1 by linarith)]
    have hyL : tjL ≤ w.1.2 := by by_contra h; push Not at h; linarith [expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (show tjL < 2 * tjL - w.1.2 by linarith)]
    exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hx0), fun _ ↦ ⟨hxL, hyL, ⟨by linarith [w.2.1.2], by linarith [w.2.2.1.2]⟩, heq⟩⟩
  · have hle1 : expNegInvGlue (2 * tjL + w.1.1) ≤ expNegInvGlue tjL := by unfold tjC0 at heq; linarith [expNegInvGlue.nonneg (2 * tjL - w.1.2)]
    have hle2 : expNegInvGlue (2 * tjL - w.1.2) ≤ expNegInvGlue tjL := by unfold tjC0 at heq; linarith [expNegInvGlue.nonneg (2 * tjL + w.1.1)]
    have hxL : tjL ≤ -w.1.1 := by by_contra h; push Not at h; linarith [expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (show tjL < 2 * tjL + w.1.1 by linarith)]
    have hyL : tjL ≤ w.1.2 := by by_contra h; push Not at h; linarith [expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (show tjL < 2 * tjL - w.1.2 by linarith)]
    exact ⟨fun _ ↦ ⟨hxL, hyL, ⟨by linarith [w.2.2.1.2], by linarith [w.2.1.1]⟩, heq⟩, fun hge ↦ by linarith [tjL_pos]⟩

private lemma fillet_mem_tjBdy_left {lam : ℝ} (hlam : lam ∈ Ioo (-tjL - 1) (tjL + 1)) :
    ∃ ht : (-filletX lam, filletY lam) ∈ tjSet,
      (⟨(-filletX lam, filletY lam), ht⟩ : TJunction2D) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D := by
  have hxL := filletX_ge_tjL lam; have hyL := filletY_ge_tjL lam
  have heq : expNegInvGlue (2 * tjL + -filletX lam) + expNegInvGlue (2 * tjL - filletY lam) = tjC0 := by
    rw [show 2 * tjL + -filletX lam = 2 * tjL - filletX lam by ring]; exact fillet_curve_eq lam
  exact ⟨⟨⟨by linarith [filletX_lt_of_lt hlam.2], by linarith [tjL_pos]⟩,
    ⟨by linarith [tjL_pos], filletY_lt_of_gt hlam.1⟩, fun h ↦ by linarith [tjL_pos], fun _ ↦ heq.ge⟩,
    (TJunction2D.mem_boundary_iff _).mpr (Or.inr (Or.inr ⟨by linarith [tjL_pos], heq⟩))⟩

private lemma fillet_mem_tjBdy_right {lam : ℝ} (hlam : lam ∈ Ioo (-tjL - 1) (tjL + 1)) :
    ∃ ht : (filletX lam, filletY lam) ∈ tjSet,
      (⟨(filletX lam, filletY lam), ht⟩ : TJunction2D) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D := by
  have hxL := filletX_ge_tjL lam; have hyL := filletY_ge_tjL lam
  exact ⟨⟨⟨by linarith [tjL_pos], filletX_lt_of_lt hlam.2⟩,
    ⟨by linarith [tjL_pos], filletY_lt_of_gt hlam.1⟩, fun _ ↦ (fillet_curve_eq lam).ge, fun h ↦ by linarith [tjL_pos]⟩,
    (TJunction2D.mem_boundary_iff _).mpr (Or.inr (Or.inl ⟨by linarith [tjL_pos], fillet_curve_eq lam⟩))⟩

private lemma bot_mem_tjBdy {lam : ℝ} (hlam : lam ∈ Ioo (-doubleL - 1) (doubleL + 1)) :
    ∃ ht : (-lam, (0 : ℝ)) ∈ tjSet,
      (⟨(-lam, 0), ht⟩ : TJunction2D) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D :=
  ⟨tjSet_mem_of_bot ⟨by linarith [hlam.2, two_mul_tjL], by linarith [hlam.1, two_mul_tjL]⟩ le_rfl tjL_pos.le,
    (TJunction2D.mem_boundary_iff _).mpr (Or.inl rfl)⟩

/-! ### 2. Unified Boundary Embedding Helper `SideBdySpec` -/

structure SideBdySpec {M₁ M₂ : Type}
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    (c₁ : BoundaryCollar (𝓡 d) ∞ N M₁) (c₂ : BoundaryCollar (𝓡 d) ∞ N M₂)
    {A : Fin 3 → Type} [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    [∀ i, ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) (A i)]
    [∀ i, IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (A i)]
    (D : StarGluingData ((𝓡 (d + 1)).prod (𝓡∂ 1)) (CutCore d N) A) where
  γ : ℝ → ℝ × ℝ
  hγ_cd : ContDiffOn ℝ ∞ γ (Ioo 0 2)
  hγ_mem : ∀ u ∈ Ioo 0 2, ∃ ht : γ u ∈ tjSet, (⟨γ u, ht⟩ : TJunction2D) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D
  toArm₁ : complOpen c₁ → D.Space
  toArm₂ : complOpen c₂ → D.Space
  toArm₁_bdy : ∀ p, toArm₁ p ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary D.Space
  toArm₂_bdy : ∀ q, toArm₂ q ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary D.Space
  toArm₁_cd : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ toArm₁
  toArm₂_cd : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ toArm₂
  agree₁ : ∀ (p : complOpen c₁) (hp : p.1 ∈ c₁.target), 1 / 2 ≤ (c₁.symmVal ⟨p.1, hp⟩).2.1 0 →
    let q := c₁.symmVal ⟨p.1, hp⟩
    have hu : 1 - q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [c₁.symmVal_mem_collar ⟨p.1, hp⟩], by linarith [q.2.2]⟩
    D.ιCore ⟨q.1, ⟨γ (1 - q.2.1 0), (hγ_mem _ hu).1⟩⟩ = toArm₁ p
  agree₂ : ∀ (q : complOpen c₂) (hq : q.1 ∈ c₂.target), 1 / 2 ≤ (c₂.symmVal ⟨q.1, hq⟩).2.1 0 →
    let r := c₂.symmVal ⟨q.1, hq⟩
    have hu : 1 + r.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [r.2.2], by linarith [c₂.symmVal_mem_collar ⟨q.1, hq⟩]⟩
    D.ιCore ⟨r.1, ⟨γ (1 + r.2.1 0), (hγ_mem _ hu).1⟩⟩ = toArm₂ q

namespace SideBdySpec

variable {M₁ M₂ : Type}
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
  [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
  {c₁ : BoundaryCollar (𝓡 d) ∞ N M₁} {c₂ : BoundaryCollar (𝓡 d) ∞ N M₂}
  {h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₁} {h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₂}
  {A : Fin 3 → Type} [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
  [∀ i, ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) (A i)]
  [∀ i, IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (A i)]
  {D : StarGluingData ((𝓡 (d + 1)).prod (𝓡∂ 1)) (CutCore d N) A}

def toLeft (S : SideBdySpec c₁ c₂ D) (p : M₁) : D.Space :=
  if hp : p ∈ c₁.target then
    let q := c₁.symmVal ⟨p, hp⟩
    D.ιCore ⟨q.1, ⟨S.γ (1 - q.2.1 0), (S.hγ_mem _ ⟨by linarith [c₁.symmVal_mem_collar ⟨p, hp⟩], by linarith [q.2.2]⟩).1⟩⟩
  else S.toArm₁ ⟨p, not_mem_range_bdy_of_not_target c₁ hp⟩

def toRight (S : SideBdySpec c₁ c₂ D) (q : M₂) : D.Space :=
  if hq : q ∈ c₂.target then
    let r := c₂.symmVal ⟨q, hq⟩
    D.ιCore ⟨r.1, ⟨S.γ (1 + r.2.1 0), (S.hγ_mem _ ⟨by linarith [r.2.2], by linarith [c₂.symmVal_mem_collar ⟨q, hq⟩]⟩).1⟩⟩
  else S.toArm₂ ⟨q, not_mem_range_bdy_of_not_target c₂ hq⟩

def toCut (S : SideBdySpec c₁ c₂ D) : (fullGluingData c₁ c₂ h₁ h₂).GluedManifold → D.Space :=
  (fullGluingData c₁ c₂ h₁ h₂).liftMap S.toLeft S.toRight fun x ↦ by
    change S.toLeft (c₁.bdy x) = S.toRight (c₂.bdy x)
    unfold toLeft toRight; rw [dif_pos (c₁.bdy_mem_target x), dif_pos (c₂.bdy_mem_target x)]
    have h1' : c₁.symmVal ⟨c₁.bdy x, c₁.bdy_mem_target x⟩ = (x, 0) := c₁.symmVal_bdy x
    have h2' : c₂.symmVal ⟨c₂.bdy x, c₂.bdy_mem_target x⟩ = (x, 0) := c₂.symmVal_bdy x
    have hs1 : (c₁.symmVal ⟨c₁.bdy x, c₁.bdy_mem_target x⟩).2.1 0 = 0 := by rw [h1']; rfl
    have hs2 : (c₂.symmVal ⟨c₂.bdy x, c₂.bdy_mem_target x⟩).2.1 0 = 0 := by rw [h2']; rfl
    refine congrArg D.ιCore (cutCore_ext (by rw [congrArg Prod.fst h1', congrArg Prod.fst h2']) (Subtype.ext ?_))
    change S.γ (1 - (c₁.symmVal ⟨c₁.bdy x, c₁.bdy_mem_target x⟩).2.1 0) = S.γ (1 + (c₂.symmVal ⟨c₂.bdy x, c₂.bdy_mem_target x⟩).2.1 0)
    rw [hs1, hs2, sub_zero, add_zero]

lemma toCut_mem_bdy (S : SideBdySpec c₁ c₂ D) (z : (fullGluingData c₁ c₂ h₁ h₂).GluedManifold) :
    S.toCut (h₁ := h₁) (h₂ := h₂) z ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary D.Space := by
  refine Quotient.inductionOn' z fun | .inl p => ?_ | .inr q => ?_
  · change S.toLeft p ∈ _; unfold toLeft; split_ifs with hp
    · rw [D.boundary_eq]
      let q := c₁.symmVal ⟨p, hp⟩
      have hu : 1 - q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [c₁.symmVal_mem_collar ⟨p, hp⟩], by linarith [q.2.2]⟩
      let pt : CutCore d N := ⟨q.1, ⟨S.γ (1 - q.2.1 0), (S.hγ_mem _ hu).1⟩⟩
      exact Or.inl ⟨pt, (CutCore.mem_boundary_iff (d := d) (N := N) pt).mpr (S.hγ_mem _ hu).2, rfl⟩
    · exact S.toArm₁_bdy _
  · change S.toRight q ∈ _; unfold toRight; split_ifs with hq
    · rw [D.boundary_eq]
      let r := c₂.symmVal ⟨q, hq⟩
      have hu : 1 + r.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [r.2.2], by linarith [c₂.symmVal_mem_collar ⟨q, hq⟩]⟩
      let pt : CutCore d N := ⟨r.1, ⟨S.γ (1 + r.2.1 0), (S.hγ_mem _ hu).1⟩⟩
      exact Or.inl ⟨pt, (CutCore.mem_boundary_iff (d := d) (N := N) pt).mpr (S.hγ_mem _ hu).2, rfl⟩
    · exact S.toArm₂_bdy _

lemma toCut_seam (S : SideBdySpec c₁ c₂ D) (x₀ : N) (p : seamOpen N) :
    S.toCut (h₁ := h₁) (h₂ := h₂) ((fullGluingData c₁ c₂ h₁ h₂).seamInvFun x₀ p.1) =
      D.ιCore ⟨p.1.1, ⟨S.γ (p.1.2.1 0), (S.hγ_mem _ p.2).1⟩⟩ := by
  rcases p with ⟨⟨x, t⟩, ht⟩; by_cases hle : t.1 0 ≤ 1
  · obtain ⟨hcol, hEq⟩ := (fullGluingData c₁ c₂ h₁ h₂).seamInvFun_of_le (p := (x, t)) x₀ ht.1 hle
    rw [hEq]; change S.toLeft (c₁.val ⟨(x, mkHalfClamped (1 - t.1 0)), hcol⟩) = _; unfold toLeft; rw [dif_pos (c₁.val_mem_target _)]
    have hv := c₁.symmVal_val ⟨(x, mkHalfClamped (1 - t.1 0)), hcol⟩
    refine congrArg D.ιCore (cutCore_ext (congrArg Prod.fst hv) (Subtype.ext ?_))
    change S.γ (1 - (c₁.symmVal ⟨c₁.val ⟨(x, mkHalfClamped (1 - t.1 0)), hcol⟩, _⟩).2.1 0) = S.γ (t.1 0)
    rw [hv, mkHalfClamped_val_zero, max_eq_left (by linarith)]; ring_nf
  · obtain ⟨hcol, hEq⟩ := (fullGluingData c₁ c₂ h₁ h₂).seamInvFun_of_gt (p := (x, t)) x₀ (lt_of_not_ge hle) ht.2
    rw [hEq]; change S.toRight (c₂.val ⟨(x, mkHalfClamped (t.1 0 - 1)), hcol⟩) = _; unfold toRight; rw [dif_pos (c₂.val_mem_target _)]
    have hv := c₂.symmVal_val ⟨(x, mkHalfClamped (t.1 0 - 1)), hcol⟩
    refine congrArg D.ιCore (cutCore_ext (congrArg Prod.fst hv) (Subtype.ext ?_))
    change S.γ (1 + (c₂.symmVal ⟨c₂.val ⟨(x, mkHalfClamped (t.1 0 - 1)), hcol⟩, _⟩).2.1 0) = S.γ (t.1 0)
    rw [hv, mkHalfClamped_val_zero, max_eq_left (by linarith)]; ring_nf

lemma toCut_far₁ (S : SideBdySpec c₁ c₂ D) (p : complOpen c₁) (hf : p.1 ∈ collarFarOpen c₁) :
    S.toCut (h₁ := h₁) (h₂ := h₂) ((fullGluingData c₁ c₂ h₁ h₂).ι₁ p.1) = S.toArm₁ p := by
  change S.toLeft p.1 = _; unfold toLeft; split_ifs with hp
  · exact S.agree₁ p hp (le_of_not_ge fun hle ↦ hf ⟨⟨c₁.symmVal ⟨p.1, hp⟩, c₁.symmVal_mem_collar ⟨p.1, hp⟩⟩, hle, c₁.val_symmVal ⟨p.1, hp⟩⟩)
  · rfl

lemma toCut_far₂ (S : SideBdySpec c₁ c₂ D) (q : complOpen c₂) (hf : q.1 ∈ collarFarOpen c₂) :
    S.toCut (h₁ := h₁) (h₂ := h₂) ((fullGluingData c₁ c₂ h₁ h₂).ι₂ q.1) = S.toArm₂ q := by
  change S.toRight q.1 = _; unfold toRight; split_ifs with hq
  · exact S.agree₂ q hq (le_of_not_ge fun hle ↦ hf ⟨⟨c₂.symmVal ⟨q.1, hq⟩, c₂.symmVal_mem_collar ⟨q.1, hq⟩⟩, hle, c₂.val_symmVal ⟨q.1, hq⟩⟩)
  · rfl

private lemma contMDiffAt_toCut_side {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (S : SideBdySpec c₁ c₂ D) (c : BoundaryCollar (𝓡 d) ∞ N M)
    {U_side : Opens (fullGluingData c₁ c₂ h₁ h₂).GluedManifold} {ι : M → (fullGluingData c₁ c₂ h₁ h₂).GluedManifold}
    (e : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (complOpen c) U_side ∞)
    (he : ∀ x : complOpen c, (e x).1 = ι x.1)
    (toArm : complOpen c → D.Space) (htoArm : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ toArm)
    (hFar : ∀ x : complOpen c, x.1 ∈ collarFarOpen c → S.toCut (h₁ := h₁) (h₂ := h₂) (ι x.1) = toArm x)
    {p : M} (hp : p ∉ Set.range c.bdy) (hf : p ∈ collarFarOpen c) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (S.toCut (h₁ := h₁) (h₂ := h₂)) (ι p) := by
  let W : Opens (fullGluingData c₁ c₂ h₁ h₂).GluedManifold :=
    ⟨Subtype.val '' (e '' {x : complOpen c | x.1 ∈ collarFarOpen c}),
      U_side.isOpen.isOpenMap_subtype_val _ (e.toHomeomorph.isOpenMap _ ((collarFarOpen c).isOpen.preimage continuous_subtype_val))⟩
  have hmemW : ι p ∈ W := ⟨e ⟨p, hp⟩, ⟨⟨p, hp⟩, hf, rfl⟩, he ⟨p, hp⟩⟩
  have hinc : ∀ w : W, w.1 ∈ U_side := fun ⟨_, u, _, hu⟩ ↦ hu ▸ u.2
  have htoM : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun w : W ↦ e.symm ⟨w.1, hinc w⟩) :=
    e.symm.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr contMDiff_subtype_val)
  exact (contMDiffAt_subtype_iff (U := W) (f := S.toCut (h₁ := h₁) (h₂ := h₂)) (x := ⟨ι p, hmemW⟩)).mp
    ((htoArm.comp htoM).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨_, _, ⟨x, hxf, rfl⟩, hEq⟩ ↦ by
      have hval : (e x).1 = ι x.1 := he x
      have hsub : e.symm ⟨(e x).1, hinc ⟨(e x).1, e x, ⟨x, hxf, rfl⟩, rfl⟩⟩ = x := by
        have : (⟨(e x).1, hinc ⟨(e x).1, e x, ⟨x, hxf, rfl⟩, rfl⟩⟩ : U_side) = e x := Subtype.ext rfl
        rw [this, e.symm_apply_apply]
      cases hEq; change S.toCut (e x).1 = toArm (e.symm ⟨(e x).1, _⟩); rw [hsub, hval]; exact hFar x hxf))

lemma contMDiff_toCut (S : SideBdySpec c₁ c₂ D) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (S.toCut (h₁ := h₁) (h₂ := h₂)) := fun z ↦ by
  let G := fullGluingData c₁ c₂ h₁ h₂
  by_cases hz : z ∈ G.U_seam
  · let x₀ := (G.nonempty_N_of_mem_U_seam hz).some
    have hγ : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : seamOpen N ↦ S.γ (p.1.2.1 0)) := fun p ↦
      (S.hγ_cd.contDiffAt (isOpen_Ioo.mem_nhds p.2)).contMDiffAt.comp p (contMDiff_halfCoord.comp (contMDiff_snd.comp contMDiff_subtype_val)).contMDiffAt
    have hCore : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (fun p : seamOpen N ↦ D.ιCore ⟨p.1.1, ⟨S.γ (p.1.2.1 0), (S.hγ_mem _ p.2).1⟩⟩) :=
      D.contMDiff_ιCore.comp (CutCore.contMDiff_ofProd.comp ((contMDiff_fst.comp contMDiff_subtype_val).prodMk (fun p ↦ TJunction2D.contMDiffAt_iff_val.mpr (hγ p))))
    exact (contMDiffAt_subtype_iff (U := gluedSeamOpen G) (f := S.toCut) (x := ⟨z, hz⟩)).mp
      ((hCore.comp (seamDiffeo G x₀).contMDiff).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [Function.comp_apply]; rw [← S.toCut_seam x₀]; exact congrArg S.toCut (congrArg Subtype.val ((seamDiffeo G x₀).symm_apply_apply w).symm)))
  · rcases (G.mem_U_seam_or_U₁_or_U₂ z).resolve_left hz with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact S.contMDiffAt_toCut_side c₁ G.openEmbedLeftDiffeo (fun _ ↦ rfl) S.toArm₁ S.toArm₁_cd S.toCut_far₁ hp
        (fun ⟨r, _, hr⟩ ↦ hz (Or.inl ⟨p, hr ▸ c₁.val_mem_target r, rfl⟩))
    · exact S.contMDiffAt_toCut_side c₂ G.openEmbedRightDiffeo (fun _ ↦ rfl) S.toArm₂ S.toArm₂_cd S.toCut_far₂ hq
        (fun ⟨r, _, hr⟩ ↦ hz (Or.inr ⟨q, hr ▸ c₂.val_mem_target r, rfl⟩))

end SideBdySpec

/-! ### 3. The Three Boundary Components and `cutBdyDiffeo` -/

section Triad

variable (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q) (cR : BoundaryCollar (𝓡 d) ∞ N R)
  (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
  (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
  (hR : Set.range cR.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary R)

omit [IsManifold (𝓡 d) ∞ N] [T2Space N] in
private lemma contMDiff_armSlice {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) (t : Icc (0 : ℝ) 1) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (fun p : complOpen c ↦ ((⟨p⟩, t) : CutArm c hM)) :=
  (EmptyBdyClosed.contMDiff_to_iff.mpr contMDiff_id).prodMk contMDiff_const

def bdySpecPQ : SideBdySpec cP cQ (cutStarData cP cQ cR hP hQ hR) where
  γ u := (-filletX (sideKappaInv u), filletY (sideKappaInv u))
  hγ_cd := (contDiff_filletX.neg.comp_contDiffOn contDiffOn_sideKappaInv).prodMk (contDiff_filletY.comp_contDiffOn contDiffOn_sideKappaInv)
  hγ_mem _ hu := fillet_mem_tjBdy_left (sideKappaInv_mapsTo hu)
  toArm₁ p := (cutStarData cP cQ cR hP hQ hR).ιArm 0 (⟨p⟩, ⊤)
  toArm₂ q := (cutStarData cP cQ cR hP hQ hR).ιArm 2 (⟨q⟩, ⊥)
  toArm₁_bdy p := (cutStarData cP cQ cR hP hQ hR).boundary_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨0, (⟨p⟩, ⊤), (mem_boundary_cutArm_iff (c := cP) (hM := hP) (⟨p⟩, ⊤)).mpr (Or.inr rfl), rfl⟩)
  toArm₂_bdy q := (cutStarData cP cQ cR hP hQ hR).boundary_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨2, (⟨q⟩, ⊥), (mem_boundary_cutArm_iff (c := cQ) (hM := hQ) (⟨q⟩, ⊥)).mpr (Or.inl rfl), rfl⟩)
  toArm₁_cd := ((cutStarData cP cQ cR hP hQ hR).contMDiff_ιArm 0).comp (contMDiff_armSlice cP hP ⊤)
  toArm₂_cd := ((cutStarData cP cQ cR hP hQ hR).contMDiff_ιArm 2).comp (contMDiff_armSlice cQ hQ ⊥)
  agree₁ p hp hge := by
    let D := cutStarData cP cQ cR hP hQ hR; let a : D.O 0 := ⟨(⟨p⟩, ⊤), hp⟩
    refine (D.ιArm_eq_ιCore 0 a).symm ▸ congrArg D.ιCore (cutCore_ext rfl (Subtype.ext ?_))
    have hlam : sideKappaInv (1 - (cP.symmVal ⟨p.1, hp⟩).2.1 0) = (cP.symmVal ⟨p.1, hp⟩).2.1 0 + tjL := by
      rw [show 1 - (cP.symmVal ⟨p.1, hp⟩).2.1 0 = sideKappa ((cP.symmVal ⟨p.1, hp⟩).2.1 0 + tjL) by rw [sideKappa_of_ge (by linarith)]; ring, sideKappaInv_sideKappa]
    change (-filletX _, filletY _) = (-2 * tjL - (cP.symmVal ⟨p.1, hp⟩).2.1 0, tjL * 1)
    rw [hlam, filletX_of_ge (by linarith [tjL_pos]), filletY, filletX_of_le (by linarith [tjL_pos])]; exact Prod.ext (by ring) (by ring)
  agree₂ q hq hge := by
    let D := cutStarData cP cQ cR hP hQ hR; let a : D.O 2 := ⟨(⟨q⟩, ⊥), hq⟩
    refine (D.ιArm_eq_ιCore 2 a).symm ▸ congrArg D.ιCore (cutCore_ext rfl (Subtype.ext ?_))
    have hlam : sideKappaInv (1 + (cQ.symmVal ⟨q.1, hq⟩).2.1 0) = -((cQ.symmVal ⟨q.1, hq⟩).2.1 0 + tjL) := by
      rw [show 1 + (cQ.symmVal ⟨q.1, hq⟩).2.1 0 = sideKappa (-((cQ.symmVal ⟨q.1, hq⟩).2.1 0 + tjL)) by rw [sideKappa_of_le (by linarith)]; ring, sideKappaInv_sideKappa]
    change (-filletX _, filletY _) = ((2 * 0 - 1) * tjL, 2 * tjL + (cQ.symmVal ⟨q.1, hq⟩).2.1 0)
    rw [hlam, filletX_of_le (by linarith [tjL_pos]), filletY, neg_neg, filletX_of_ge (by linarith [tjL_pos])]; exact Prod.ext (by ring) (by ring)

def bdySpecQR : SideBdySpec cQ cR (cutStarData cP cQ cR hP hQ hR) where
  γ u := (filletX (-sideKappaInv u), filletY (-sideKappaInv u))
  hγ_cd := (contDiff_filletX.comp_contDiffOn contDiffOn_sideKappaInv.neg).prodMk (contDiff_filletY.comp_contDiffOn contDiffOn_sideKappaInv.neg)
  hγ_mem _ hu := fillet_mem_tjBdy_right ⟨by linarith [(sideKappaInv_mapsTo hu).2], by linarith [(sideKappaInv_mapsTo hu).1]⟩
  toArm₁ q := (cutStarData cP cQ cR hP hQ hR).ιArm 2 (⟨q⟩, ⊤)
  toArm₂ r := (cutStarData cP cQ cR hP hQ hR).ιArm 1 (⟨r⟩, ⊤)
  toArm₁_bdy q := (cutStarData cP cQ cR hP hQ hR).boundary_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨2, (⟨q⟩, ⊤), (mem_boundary_cutArm_iff (c := cQ) (hM := hQ) (⟨q⟩, ⊤)).mpr (Or.inr rfl), rfl⟩)
  toArm₂_bdy r := (cutStarData cP cQ cR hP hQ hR).boundary_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨1, (⟨r⟩, ⊤), (mem_boundary_cutArm_iff (c := cR) (hM := hR) (⟨r⟩, ⊤)).mpr (Or.inr rfl), rfl⟩)
  toArm₁_cd := ((cutStarData cP cQ cR hP hQ hR).contMDiff_ιArm 2).comp (contMDiff_armSlice cQ hQ ⊤)
  toArm₂_cd := ((cutStarData cP cQ cR hP hQ hR).contMDiff_ιArm 1).comp (contMDiff_armSlice cR hR ⊤)
  agree₁ q hq hge := by
    let D := cutStarData cP cQ cR hP hQ hR; let a : D.O 2 := ⟨(⟨q⟩, ⊤), hq⟩
    refine (D.ιArm_eq_ιCore 2 a).symm ▸ congrArg D.ιCore (cutCore_ext rfl (Subtype.ext ?_))
    have hlam : sideKappaInv (1 - (cQ.symmVal ⟨q.1, hq⟩).2.1 0) = (cQ.symmVal ⟨q.1, hq⟩).2.1 0 + tjL := by
      rw [show 1 - (cQ.symmVal ⟨q.1, hq⟩).2.1 0 = sideKappa ((cQ.symmVal ⟨q.1, hq⟩).2.1 0 + tjL) by rw [sideKappa_of_ge (by linarith)]; ring, sideKappaInv_sideKappa]
    change (filletX _, filletY _) = ((2 * 1 - 1) * tjL, 2 * tjL + (cQ.symmVal ⟨q.1, hq⟩).2.1 0)
    rw [hlam, filletX_of_le (by linarith [tjL_pos]), filletY, neg_neg, filletX_of_ge (by linarith [tjL_pos])]; exact Prod.ext (by ring) (by ring)
  agree₂ r hr hge := by
    let D := cutStarData cP cQ cR hP hQ hR; let a : D.O 1 := ⟨(⟨r⟩, ⊤), hr⟩
    refine (D.ιArm_eq_ιCore 1 a).symm ▸ congrArg D.ιCore (cutCore_ext rfl (Subtype.ext ?_))
    have hlam : sideKappaInv (1 + (cR.symmVal ⟨r.1, hr⟩).2.1 0) = -((cR.symmVal ⟨r.1, hr⟩).2.1 0 + tjL) := by
      rw [show 1 + (cR.symmVal ⟨r.1, hr⟩).2.1 0 = sideKappa (-((cR.symmVal ⟨r.1, hr⟩).2.1 0 + tjL)) by rw [sideKappa_of_le (by linarith)]; ring, sideKappaInv_sideKappa]
    change (filletX _, filletY _) = (2 * tjL + (cR.symmVal ⟨r.1, hr⟩).2.1 0, tjL * 1)
    rw [hlam, neg_neg, filletX_of_ge (by linarith [tjL_pos]), filletY, filletX_of_le (by linarith [tjL_pos])]; exact Prod.ext (by ring) (by ring)

def bdySpecPR : SideBdySpec cP cR (cutStarData cP cQ cR hP hQ hR) where
  γ u := (-doubleKappaInv u, 0)
  hγ_cd := contDiffOn_doubleKappaInv.neg.prodMk contDiffOn_const
  hγ_mem _ hu := bot_mem_tjBdy (doubleKappaInv_mapsTo hu)
  toArm₁ p := (cutStarData cP cQ cR hP hQ hR).ιArm 0 (⟨p⟩, ⊥)
  toArm₂ r := (cutStarData cP cQ cR hP hQ hR).ιArm 1 (⟨r⟩, ⊥)
  toArm₁_bdy p := (cutStarData cP cQ cR hP hQ hR).boundary_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨0, (⟨p⟩, ⊥), (mem_boundary_cutArm_iff (c := cP) (hM := hP) (⟨p⟩, ⊥)).mpr (Or.inl rfl), rfl⟩)
  toArm₂_bdy r := (cutStarData cP cQ cR hP hQ hR).boundary_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨1, (⟨r⟩, ⊥), (mem_boundary_cutArm_iff (c := cR) (hM := hR) (⟨r⟩, ⊥)).mpr (Or.inl rfl), rfl⟩)
  toArm₁_cd := ((cutStarData cP cQ cR hP hQ hR).contMDiff_ιArm 0).comp (contMDiff_armSlice cP hP ⊥)
  toArm₂_cd := ((cutStarData cP cQ cR hP hQ hR).contMDiff_ιArm 1).comp (contMDiff_armSlice cR hR ⊥)
  agree₁ p hp hge := by
    let D := cutStarData cP cQ cR hP hQ hR; let a : D.O 0 := ⟨(⟨p⟩, ⊥), hp⟩
    refine (D.ιArm_eq_ιCore 0 a).symm ▸ congrArg D.ιCore (cutCore_ext rfl (Subtype.ext ?_))
    have hlam : doubleKappaInv (1 - (cP.symmVal ⟨p.1, hp⟩).2.1 0) = (cP.symmVal ⟨p.1, hp⟩).2.1 0 + doubleL := by
      rw [show 1 - (cP.symmVal ⟨p.1, hp⟩).2.1 0 = doubleKappa ((cP.symmVal ⟨p.1, hp⟩).2.1 0 + doubleL) by rw [doubleKappa_of_ge (by linarith)]; ring, doubleKappaInv_doubleKappa]
    change (-doubleKappaInv _, 0) = (-2 * tjL - (cP.symmVal ⟨p.1, hp⟩).2.1 0, tjL * 0)
    rw [hlam, ← two_mul_tjL]; exact Prod.ext (by ring) (by ring)
  agree₂ r hr hge := by
    let D := cutStarData cP cQ cR hP hQ hR; let a : D.O 1 := ⟨(⟨r⟩, ⊥), hr⟩
    refine (D.ιArm_eq_ιCore 1 a).symm ▸ congrArg D.ιCore (cutCore_ext rfl (Subtype.ext ?_))
    have hlam : doubleKappaInv (1 + (cR.symmVal ⟨r.1, hr⟩).2.1 0) = -((cR.symmVal ⟨r.1, hr⟩).2.1 0 + doubleL) := by
      rw [show 1 + (cR.symmVal ⟨r.1, hr⟩).2.1 0 = doubleKappa (-((cR.symmVal ⟨r.1, hr⟩).2.1 0 + doubleL)) by rw [doubleKappa_of_le (by linarith)]; ring, doubleKappaInv_doubleKappa]
    change (-doubleKappaInv _, 0) = (2 * tjL + (cR.symmVal ⟨r.1, hr⟩).2.1 0, tjL * 0)
    rw [hlam, ← two_mul_tjL]; exact Prod.ext (by ring) (by ring)

abbrev CutBdySum :=
  (EmptyBdyClosed d (fullGluingData cP cQ hP hQ).GluedManifold (boundary_fullGluingData cP cQ hP hQ) ⊕
   EmptyBdyClosed d (fullGluingData cQ cR hQ hR).GluedManifold (boundary_fullGluingData cQ cR hQ hR)) ⊕
  EmptyBdyClosed d (fullGluingData cP cR hP hR).GluedManifold (boundary_fullGluingData cP cR hP hR)

def cutToBdy :
    CutBdySum cP cQ cR hP hQ hR → ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)
  | .inl (.inl z) => ⟨(bdySpecPQ cP cQ cR hP hQ hR).toCut z.val, (bdySpecPQ cP cQ cR hP hQ hR).toCut_mem_bdy z.val⟩
  | .inl (.inr z) => ⟨(bdySpecQR cP cQ cR hP hQ hR).toCut z.val, (bdySpecQR cP cQ cR hP hQ hR).toCut_mem_bdy z.val⟩
  | .inr z => ⟨(bdySpecPR cP cQ cR hP hQ hR).toCut z.val, (bdySpecPR cP cQ cR hP hQ hR).toCut_mem_bdy z.val⟩

def cutFromBdy (w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)) :
    CutBdySum cP cQ cR hP hQ hR :=
  let D := cutStarData cP cQ cR hP hQ hR
  let DPQ := fullGluingData cP cQ hP hQ; let DQR := fullGluingData cQ cR hQ hR; let DPR := fullGluingData cP cR hP hR
  if hc : w.1 ∈ D.coreOpen then
    let p := D.openEmbedCoreDiffeo.symm ⟨w.1, hc⟩
    if p.snd.1.2 = 0 then .inr ⟨DPR.seamInvFun p.fst (p.fst, mkHalfClamped (doubleKappa (-p.snd.1.1)))⟩
    else if p.snd.1.1 < 0 then .inl (.inl ⟨DPQ.seamInvFun p.fst (p.fst, mkHalfClamped (sideKappa (-p.snd.1.1 - p.snd.1.2)))⟩)
    else .inl (.inr ⟨DQR.seamInvFun p.fst (p.fst, mkHalfClamped (sideKappa (p.snd.1.2 - p.snd.1.1)))⟩)
  else if h0 : w.1 ∈ D.armOpen 0 then
    let a := (D.openEmbedArmDiffeo 0).symm ⟨w.1, h0⟩
    if a.2.1 = 0 then .inr ⟨DPR.ι₁ a.1.val.1⟩ else .inl (.inl ⟨DPQ.ι₁ a.1.val.1⟩)
  else if h1 : w.1 ∈ D.armOpen 1 then
    let a := (D.openEmbedArmDiffeo 1).symm ⟨w.1, h1⟩
    if a.2.1 = 0 then .inr ⟨DPR.ι₂ a.1.val.1⟩ else .inl (.inr ⟨DQR.ι₂ a.1.val.1⟩)
  else
    have h2 : w.1 ∈ D.armOpen 2 := by
      refine Quotient.inductionOn' w.1 (fun | .inr c => fun hc' _ _ ↦ absurd ⟨c, rfl⟩ hc' | .inl ⟨i, a⟩ => fun _ h0' h1' ↦ ?_) hc h0 h1
      match i with
      | 0 => exact absurd ⟨a, rfl⟩ h0'
      | 1 => exact absurd ⟨a, rfl⟩ h1'
      | 2 => exact ⟨a, rfl⟩
    let a := (D.openEmbedArmDiffeo 2).symm ⟨w.1, h2⟩
    if a.2.1 = 0 then .inl (.inl ⟨DPQ.ι₂ a.1.val.1⟩) else .inl (.inr ⟨DQR.ι₁ a.1.val.1⟩)

private lemma cutFromBdy_ιCore {p : CutCore d N} (hb : (cutStarData cP cQ cR hP hQ hR).ιCore p ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)) :
    let DPQ := fullGluingData cP cQ hP hQ; let DQR := fullGluingData cQ cR hQ hR; let DPR := fullGluingData cP cR hP hR
    cutFromBdy cP cQ cR hP hQ hR ⟨(cutStarData cP cQ cR hP hQ hR).ιCore p, hb⟩ =
      if p.snd.1.2 = 0 then .inr ⟨DPR.seamInvFun p.fst (p.fst, mkHalfClamped (doubleKappa (-p.snd.1.1)))⟩
      else if p.snd.1.1 < 0 then .inl (.inl ⟨DPQ.seamInvFun p.fst (p.fst, mkHalfClamped (sideKappa (-p.snd.1.1 - p.snd.1.2)))⟩)
      else .inl (.inr ⟨DQR.seamInvFun p.fst (p.fst, mkHalfClamped (sideKappa (p.snd.1.2 - p.snd.1.1)))⟩) := by
  let D := cutStarData cP cQ cR hP hQ hR; unfold cutFromBdy; rw [dif_pos ⟨p, rfl⟩]
  have hs : D.openEmbedCoreDiffeo.symm ⟨D.ιCore p, p, rfl⟩ = p := D.openEmbedCoreDiffeo.symm_apply_apply p
  rw [hs]

private lemma cutFromBdy_ιArm0 {a : CutArm cP hP} (hnt : a.1.val.1 ∉ cP.target)
    (hb : (cutStarData cP cQ cR hP hQ hR).ιArm 0 a ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)) :
    cutFromBdy cP cQ cR hP hQ hR ⟨(cutStarData cP cQ cR hP hQ hR).ιArm 0 a, hb⟩ =
      if a.2.1 = 0 then .inr ⟨(fullGluingData cP cR hP hR).ι₁ a.1.val.1⟩ else .inl (.inl ⟨(fullGluingData cP cQ hP hQ).ι₁ a.1.val.1⟩) := by
  let D := cutStarData cP cQ cR hP hQ hR; unfold cutFromBdy
  rw [dif_neg fun ⟨c, hc⟩ ↦ hnt ((D.ιArm_eq_ιCore_iff 0 a c).mp hc.symm).1, dif_pos ⟨a, rfl⟩]
  have hs : (D.openEmbedArmDiffeo 0).symm ⟨D.ιArm 0 a, a, rfl⟩ = a := (D.openEmbedArmDiffeo 0).symm_apply_apply a
  rw [hs]

private lemma cutFromBdy_ιArm1 {a : CutArm cR hR} (hnt : a.1.val.1 ∉ cR.target)
    (hb : (cutStarData cP cQ cR hP hQ hR).ιArm 1 a ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)) :
    cutFromBdy cP cQ cR hP hQ hR ⟨(cutStarData cP cQ cR hP hQ hR).ιArm 1 a, hb⟩ =
      if a.2.1 = 0 then .inr ⟨(fullGluingData cP cR hP hR).ι₂ a.1.val.1⟩ else .inl (.inr ⟨(fullGluingData cQ cR hQ hR).ι₂ a.1.val.1⟩) := by
  let D := cutStarData cP cQ cR hP hQ hR; unfold cutFromBdy
  rw [dif_neg fun ⟨c, hc⟩ ↦ hnt ((D.ιArm_eq_ιCore_iff 1 a c).mp hc.symm).1,
    dif_neg fun ⟨b, hb'⟩ ↦ D.ιArm_ne_ιArm (i := 0) (j := 1) (by decide) b a hb', dif_pos ⟨a, rfl⟩]
  have hs : (D.openEmbedArmDiffeo 1).symm ⟨D.ιArm 1 a, a, rfl⟩ = a := (D.openEmbedArmDiffeo 1).symm_apply_apply a
  rw [hs]

private lemma cutFromBdy_ιArm2 {a : CutArm cQ hQ} (hnt : a.1.val.1 ∉ cQ.target)
    (hb : (cutStarData cP cQ cR hP hQ hR).ιArm 2 a ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)) :
    cutFromBdy cP cQ cR hP hQ hR ⟨(cutStarData cP cQ cR hP hQ hR).ιArm 2 a, hb⟩ =
      if a.2.1 = 0 then .inl (.inl ⟨(fullGluingData cP cQ hP hQ).ι₂ a.1.val.1⟩) else .inl (.inr ⟨(fullGluingData cQ cR hQ hR).ι₁ a.1.val.1⟩) := by
  let D := cutStarData cP cQ cR hP hQ hR; unfold cutFromBdy
  rw [dif_neg fun ⟨c, hc⟩ ↦ hnt ((D.ιArm_eq_ιCore_iff 2 a c).mp hc.symm).1,
    dif_neg fun ⟨b, hb'⟩ ↦ D.ιArm_ne_ιArm (i := 0) (j := 2) (by decide) b a hb',
    dif_neg fun ⟨b, hb'⟩ ↦ D.ιArm_ne_ιArm (i := 1) (j := 2) (by decide) b a hb']
  have hs : (D.openEmbedArmDiffeo 2).symm ⟨D.ιArm 2 a, a, rfl⟩ = a := (D.openEmbedArmDiffeo 2).symm_apply_apply a
  dsimp only; rw [hs]

omit [CompactSpace N] [T2Space N] in
private lemma seamInvFun_seamDiffeo {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    {c₁ : BoundaryCollar (𝓡 d) ∞ N M₁} {c₂ : BoundaryCollar (𝓡 d) ∞ N M₂}
    {h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₁} {h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₂}
    {z : (fullGluingData c₁ c₂ h₁ h₂).GluedManifold} (hz : z ∈ (fullGluingData c₁ c₂ h₁ h₂).U_seam) (x₀ : N) :
    let q := (seamDiffeo (fullGluingData c₁ c₂ h₁ h₂) x₀ ⟨z, hz⟩).1
    (fullGluingData c₁ c₂ h₁ h₂).seamInvFun q.1 (q.1, mkHalfClamped (q.2.1 0)) = z := by
  let G := fullGluingData c₁ c₂ h₁ h₂; let q := seamDiffeo G x₀ ⟨z, hz⟩
  change G.seamInvFun q.1.1 (q.1.1, mkHalfClamped (q.1.2.1 0)) = z
  rw [seamInvFun_indep G q.1.1 x₀ q.1.1 (by rw [mkHalfClamped_val_zero, max_eq_left q.2.1.le]; exact q.2)]
  rw [show (q.1.1, mkHalfClamped (q.1.2.1 0)) = q.1 from Prod.ext rfl (mkHalfClamped_eq_of_eq (t := q.1.2) rfl)]
  exact congrArg Subtype.val ((seamDiffeo G x₀).symm_apply_apply ⟨z, hz⟩)

lemma cutFromBdy_toCut : LeftInverse (cutFromBdy cP cQ cR hP hQ hR) (cutToBdy cP cQ cR hP hQ hR) := by
  let D := cutStarData cP cQ cR hP hQ hR
  let DPQ := fullGluingData cP cQ hP hQ; let DQR := fullGluingData cQ cR hQ hR; let DPR := fullGluingData cP cR hP hR
  rintro ((z | z) | z)
  · rcases z with ⟨z⟩
    by_cases hz : z ∈ DPQ.U_seam
    · let x₀ := (DPQ.nonempty_N_of_mem_U_seam hz).some; let q := seamDiffeo DPQ x₀ ⟨z, hz⟩
      let pt : CutCore d N := ⟨q.1.1, ⟨(-filletX (sideKappaInv (q.1.2.1 0)), filletY (sideKappaInv (q.1.2.1 0))), ((bdySpecPQ cP cQ cR hP hQ hR).hγ_mem _ q.2).1⟩⟩
      have hEq : (bdySpecPQ cP cQ cR hP hQ hR).toCut (h₁ := hP) (h₂ := hQ) z = D.ιCore pt := by
        have h1 := (bdySpecPQ cP cQ cR hP hQ hR).toCut_seam (h₁ := hP) (h₂ := hQ) x₀ q
        exact (congrArg _ (congrArg Subtype.val ((seamDiffeo DPQ x₀).symm_apply_apply ⟨z, hz⟩).symm)).trans h1
      have hsub : cutToBdy cP cQ cR hP hQ hR (.inl (.inl ⟨z⟩)) = ⟨D.ιCore pt, hEq ▸ (bdySpecPQ cP cQ cR hP hQ hR).toCut_mem_bdy z⟩ := Subtype.ext hEq
      rw [hsub, cutFromBdy_ιCore]; dsimp only [pt]
      rw [if_neg (by linarith [filletY_ge_tjL (sideKappaInv (q.1.2.1 0)), tjL_pos]), if_pos (by linarith [filletX_ge_tjL (sideKappaInv (q.1.2.1 0)), tjL_pos])]
      congr 2; apply EmptyBdyClosed.ext
      rw [show -(-filletX (sideKappaInv (q.1.2.1 0))) - filletY (sideKappaInv (q.1.2.1 0)) = sideKappaInv (q.1.2.1 0) by
        linarith [filletX_sub_filletY (sideKappaInv (q.1.2.1 0))], sideKappa_sideKappaInv q.2]; exact seamInvFun_seamDiffeo hz x₀
    · rcases (DPQ.mem_U_seam_or_U₁_or_U₂ z).resolve_left hz with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
      · have hp : p ∉ cP.target := fun h ↦ hz (Or.inl ⟨p, h, rfl⟩)
        have hEq : (bdySpecPQ cP cQ cR hP hQ hR).toCut (DPQ.ι₁ p) = D.ιArm 0 (⟨⟨p, not_mem_range_bdy_of_not_target cP hp⟩⟩, ⊤) := by
          change SideBdySpec.toLeft _ p = _; unfold SideBdySpec.toLeft; rw [dif_neg hp]; rfl
        rw [show cutToBdy cP cQ cR hP hQ hR (.inl (.inl ⟨DPQ.ι₁ p⟩)) = ⟨D.ιArm 0 _, hEq ▸ (bdySpecPQ cP cQ cR hP hQ hR).toCut_mem_bdy _⟩ from Subtype.ext hEq, cutFromBdy_ιArm0 (hnt := hp)]; dsimp only; rw [if_neg (show (⊤ : Icc (0 : ℝ) 1).1 ≠ 0 from one_ne_zero)]
      · have hq : q ∉ cQ.target := fun h ↦ hz (Or.inr ⟨q, h, rfl⟩)
        have hEq : (bdySpecPQ cP cQ cR hP hQ hR).toCut (DPQ.ι₂ q) = D.ιArm 2 (⟨⟨q, not_mem_range_bdy_of_not_target cQ hq⟩⟩, ⊥) := by
          change SideBdySpec.toRight _ q = _; unfold SideBdySpec.toRight; rw [dif_neg hq]; rfl
        rw [show cutToBdy cP cQ cR hP hQ hR (.inl (.inl ⟨DPQ.ι₂ q⟩)) = ⟨D.ιArm 2 _, hEq ▸ (bdySpecPQ cP cQ cR hP hQ hR).toCut_mem_bdy _⟩ from Subtype.ext hEq, cutFromBdy_ιArm2 (hnt := hq)]; dsimp only; rw [if_pos (show (⊥ : Icc (0 : ℝ) 1).1 = 0 from rfl)]
  · rcases z with ⟨z⟩
    by_cases hz : z ∈ DQR.U_seam
    · let x₀ := (DQR.nonempty_N_of_mem_U_seam hz).some; let q := seamDiffeo DQR x₀ ⟨z, hz⟩
      let pt : CutCore d N := ⟨q.1.1, ⟨(filletX (-sideKappaInv (q.1.2.1 0)), filletY (-sideKappaInv (q.1.2.1 0))), ((bdySpecQR cP cQ cR hP hQ hR).hγ_mem _ q.2).1⟩⟩
      have hEq : (bdySpecQR cP cQ cR hP hQ hR).toCut (h₁ := hQ) (h₂ := hR) z = D.ιCore pt := by
        have h1 := (bdySpecQR cP cQ cR hP hQ hR).toCut_seam (h₁ := hQ) (h₂ := hR) x₀ q
        exact (congrArg _ (congrArg Subtype.val ((seamDiffeo DQR x₀).symm_apply_apply ⟨z, hz⟩).symm)).trans h1
      have hsub : cutToBdy cP cQ cR hP hQ hR (.inl (.inr ⟨z⟩)) = ⟨D.ιCore pt, hEq ▸ (bdySpecQR cP cQ cR hP hQ hR).toCut_mem_bdy z⟩ := Subtype.ext hEq
      rw [hsub, cutFromBdy_ιCore]; dsimp only [pt]
      rw [if_neg (by linarith [filletY_ge_tjL (-sideKappaInv (q.1.2.1 0)), tjL_pos]), if_neg (by linarith [filletX_ge_tjL (-sideKappaInv (q.1.2.1 0)), tjL_pos])]
      congr 2; apply EmptyBdyClosed.ext
      rw [show filletY (-sideKappaInv (q.1.2.1 0)) - filletX (-sideKappaInv (q.1.2.1 0)) = sideKappaInv (q.1.2.1 0) by
        linarith [filletX_sub_filletY (-sideKappaInv (q.1.2.1 0))], sideKappa_sideKappaInv q.2]; exact seamInvFun_seamDiffeo hz x₀
    · rcases (DQR.mem_U_seam_or_U₁_or_U₂ z).resolve_left hz with ⟨q, _, rfl⟩ | ⟨r, _, rfl⟩
      · have hq : q ∉ cQ.target := fun h ↦ hz (Or.inl ⟨q, h, rfl⟩)
        have hEq : (bdySpecQR cP cQ cR hP hQ hR).toCut (DQR.ι₁ q) = D.ιArm 2 (⟨⟨q, not_mem_range_bdy_of_not_target cQ hq⟩⟩, ⊤) := by
          change SideBdySpec.toLeft _ q = _; unfold SideBdySpec.toLeft; rw [dif_neg hq]; rfl
        rw [show cutToBdy cP cQ cR hP hQ hR (.inl (.inr ⟨DQR.ι₁ q⟩)) = ⟨D.ιArm 2 _, hEq ▸ (bdySpecQR cP cQ cR hP hQ hR).toCut_mem_bdy _⟩ from Subtype.ext hEq, cutFromBdy_ιArm2 (hnt := hq)]; dsimp only; rw [if_neg (show (⊤ : Icc (0 : ℝ) 1).1 ≠ 0 from one_ne_zero)]
      · have hr : r ∉ cR.target := fun h ↦ hz (Or.inr ⟨r, h, rfl⟩)
        have hEq : (bdySpecQR cP cQ cR hP hQ hR).toCut (DQR.ι₂ r) = D.ιArm 1 (⟨⟨r, not_mem_range_bdy_of_not_target cR hr⟩⟩, ⊤) := by
          change SideBdySpec.toRight _ r = _; unfold SideBdySpec.toRight; rw [dif_neg hr]; rfl
        rw [show cutToBdy cP cQ cR hP hQ hR (.inl (.inr ⟨DQR.ι₂ r⟩)) = ⟨D.ιArm 1 _, hEq ▸ (bdySpecQR cP cQ cR hP hQ hR).toCut_mem_bdy _⟩ from Subtype.ext hEq, cutFromBdy_ιArm1 (hnt := hr)]; dsimp only; rw [if_neg (show (⊤ : Icc (0 : ℝ) 1).1 ≠ 0 from one_ne_zero)]
  · rcases z with ⟨z⟩
    by_cases hz : z ∈ DPR.U_seam
    · let x₀ := (DPR.nonempty_N_of_mem_U_seam hz).some; let q := seamDiffeo DPR x₀ ⟨z, hz⟩
      let pt : CutCore d N := ⟨q.1.1, ⟨(-doubleKappaInv (q.1.2.1 0), 0), ((bdySpecPR cP cQ cR hP hQ hR).hγ_mem _ q.2).1⟩⟩
      have hEq : (bdySpecPR cP cQ cR hP hQ hR).toCut (h₁ := hP) (h₂ := hR) z = D.ιCore pt := by
        have h1 := (bdySpecPR cP cQ cR hP hQ hR).toCut_seam (h₁ := hP) (h₂ := hR) x₀ q
        exact (congrArg _ (congrArg Subtype.val ((seamDiffeo DPR x₀).symm_apply_apply ⟨z, hz⟩).symm)).trans h1
      have hsub : cutToBdy cP cQ cR hP hQ hR (.inr ⟨z⟩) = ⟨D.ιCore pt, hEq ▸ (bdySpecPR cP cQ cR hP hQ hR).toCut_mem_bdy z⟩ := Subtype.ext hEq
      rw [hsub, cutFromBdy_ιCore]; dsimp only [pt]; rw [if_pos rfl]
      congr 1; apply EmptyBdyClosed.ext; rw [neg_neg, doubleKappa_doubleKappaInv q.2]; exact seamInvFun_seamDiffeo hz x₀
    · rcases (DPR.mem_U_seam_or_U₁_or_U₂ z).resolve_left hz with ⟨p, _, rfl⟩ | ⟨r, _, rfl⟩
      · have hp : p ∉ cP.target := fun h ↦ hz (Or.inl ⟨p, h, rfl⟩)
        have hEq : (bdySpecPR cP cQ cR hP hQ hR).toCut (DPR.ι₁ p) = D.ιArm 0 (⟨⟨p, not_mem_range_bdy_of_not_target cP hp⟩⟩, ⊥) := by
          change SideBdySpec.toLeft _ p = _; unfold SideBdySpec.toLeft; rw [dif_neg hp]; rfl
        rw [show cutToBdy cP cQ cR hP hQ hR (.inr ⟨DPR.ι₁ p⟩) = ⟨D.ιArm 0 _, hEq ▸ (bdySpecPR cP cQ cR hP hQ hR).toCut_mem_bdy _⟩ from Subtype.ext hEq, cutFromBdy_ιArm0 (hnt := hp)]; dsimp only; rw [if_pos (show (⊥ : Icc (0 : ℝ) 1).1 = 0 from rfl)]
      · have hr : r ∉ cR.target := fun h ↦ hz (Or.inr ⟨r, h, rfl⟩)
        have hEq : (bdySpecPR cP cQ cR hP hQ hR).toCut (DPR.ι₂ r) = D.ιArm 1 (⟨⟨r, not_mem_range_bdy_of_not_target cR hr⟩⟩, ⊥) := by
          change SideBdySpec.toRight _ r = _; unfold SideBdySpec.toRight; rw [dif_neg hr]; rfl
        rw [show cutToBdy cP cQ cR hP hQ hR (.inr ⟨DPR.ι₂ r⟩) = ⟨D.ιArm 1 _, hEq ▸ (bdySpecPR cP cQ cR hP hQ hR).toCut_mem_bdy _⟩ from Subtype.ext hEq, cutFromBdy_ιArm1 (hnt := hr)]; dsimp only; rw [if_pos (show (⊥ : Icc (0 : ℝ) 1).1 = 0 from rfl)]

lemma cutToBdy_fromBdy : RightInverse (cutFromBdy cP cQ cR hP hQ hR) (cutToBdy cP cQ cR hP hQ hR) := fun w ↦ by
  let D := cutStarData cP cQ cR hP hQ hR; apply Subtype.ext; unfold cutFromBdy
  by_cases hc : w.1 ∈ D.coreOpen
  · rw [dif_pos hc]; set p := D.openEmbedCoreDiffeo.symm ⟨w.1, hc⟩
    have hwEq : D.ιCore p = w.1 := congrArg Subtype.val (D.openEmbedCoreDiffeo.apply_symm_apply ⟨w.1, hc⟩)
    have hpb : p.snd ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D := (CutCore.mem_boundary_iff (d := d) (N := N) p).mp
      ((D.openEmbedCoreDiffeo.preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedCoreDiffeo p).1 ∈ _ by rw [show (D.openEmbedCoreDiffeo p).1 = w.1 from hwEq]; exact w.2)))
    by_cases hy0 : p.snd.1.2 = 0
    · rw [if_pos hy0]; change (bdySpecPR cP cQ cR hP hQ hR).toCut _ = w.1
      have hkt : doubleKappa (-p.snd.1.1) ∈ Ioo (0 : ℝ) 2 := doubleKappa_mapsTo ⟨by linarith [p.snd.2.1.2, two_mul_tjL], by linarith [p.snd.2.1.1, two_mul_tjL]⟩
      have hsm : (p.fst, mkHalfClamped (doubleKappa (-p.snd.1.1))) ∈ seamOpen N := by
        change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le]; exact hkt
      rw [(bdySpecPR cP cQ cR hP hQ hR).toCut_seam p.fst ⟨_, hsm⟩, ← hwEq]; congr 1
      refine cutCore_ext rfl (Subtype.ext (Prod.ext ?_ hy0.symm))
      change -doubleKappaInv ((mkHalfClamped _).1 0) = p.snd.1.1
      rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le, doubleKappaInv_doubleKappa, neg_neg]
    · rw [if_neg hy0]; by_cases hx0 : p.snd.1.1 < 0
      · rw [if_pos hx0]; change (bdySpecPQ cP cQ cR hP hQ hR).toCut _ = w.1
        obtain ⟨hxL, _, hlam, heq⟩ := (tjBdy_side_bounds hpb hy0).1 hx0
        have hkt : sideKappa (-p.snd.1.1 - p.snd.1.2) ∈ Ioo (0 : ℝ) 2 := sideKappa_mapsTo hlam
        have hsm : (p.fst, mkHalfClamped (sideKappa (-p.snd.1.1 - p.snd.1.2))) ∈ seamOpen N := by
          change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le]; exact hkt
        rw [(bdySpecPQ cP cQ cR hP hQ hR).toCut_seam p.fst ⟨_, hsm⟩, ← hwEq]; congr 1
        have huq := fillet_curve_unique (x := -p.snd.1.1) (y := p.snd.1.2) hxL (by rw [show 2 * tjL - -p.snd.1.1 = 2 * tjL + p.snd.1.1 by ring]; exact heq)
        refine cutCore_ext rfl (Subtype.ext ?_); change (-filletX (sideKappaInv ((mkHalfClamped _).1 0)), filletY (sideKappaInv ((mkHalfClamped _).1 0))) = p.snd.1
        rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le, sideKappaInv_sideKappa]; exact Prod.ext (by linarith [huq.1]) huq.2.symm
      · rw [if_neg hx0]; change (bdySpecQR cP cQ cR hP hQ hR).toCut _ = w.1
        obtain ⟨hxL, _, hlam, heq⟩ := (tjBdy_side_bounds hpb hy0).2 (not_lt.mp hx0)
        have hkt : sideKappa (p.snd.1.2 - p.snd.1.1) ∈ Ioo (0 : ℝ) 2 := sideKappa_mapsTo hlam
        have hsm : (p.fst, mkHalfClamped (sideKappa (p.snd.1.2 - p.snd.1.1))) ∈ seamOpen N := by
          change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le]; exact hkt
        rw [(bdySpecQR cP cQ cR hP hQ hR).toCut_seam p.fst ⟨_, hsm⟩, ← hwEq]; congr 1
        have huq := fillet_curve_unique (x := p.snd.1.1) (y := p.snd.1.2) hxL heq
        refine cutCore_ext rfl (Subtype.ext ?_); change (filletX (-sideKappaInv ((mkHalfClamped _).1 0)), filletY (-sideKappaInv ((mkHalfClamped _).1 0))) = p.snd.1
        rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le, sideKappaInv_sideKappa, show -(p.snd.1.2 - p.snd.1.1) = p.snd.1.1 - p.snd.1.2 by ring]
        exact Prod.ext huq.1.symm huq.2.symm
  · rw [dif_neg hc]; by_cases h0 : w.1 ∈ D.armOpen 0
    · rw [dif_pos h0]; set a := (D.openEmbedArmDiffeo 0).symm ⟨w.1, h0⟩
      have hwEq : D.ιArm 0 a = w.1 := congrArg Subtype.val ((D.openEmbedArmDiffeo 0).apply_symm_apply ⟨w.1, h0⟩)
      have hnt : a.1.val.1 ∉ cP.target := fun hp ↦ hc ⟨_, (D.ιArm_eq_ιCore 0 ⟨a, hp⟩).symm.trans hwEq⟩
      rcases (mem_boundary_cutArm_iff (c := cP) (hM := hP) a).mp (((D.openEmbedArmDiffeo 0).preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedArmDiffeo 0 a).1 ∈ _ by rw [show (D.openEmbedArmDiffeo 0 a).1 = w.1 from hwEq]; exact w.2))) with ha0 | ha1
      · rw [if_pos ha0]; change SideBdySpec.toLeft _ a.1.val.1 = w.1; unfold SideBdySpec.toLeft; rw [dif_neg hnt, ← hwEq]; exact congrArg (D.ιArm 0) (Prod.ext rfl (Subtype.ext ha0.symm))
      · rw [if_neg (by linarith)]; change SideBdySpec.toLeft _ a.1.val.1 = w.1; unfold SideBdySpec.toLeft; rw [dif_neg hnt, ← hwEq]; exact congrArg (D.ιArm 0) (Prod.ext rfl (Subtype.ext ha1.symm))
    · rw [dif_neg h0]; by_cases h1 : w.1 ∈ D.armOpen 1
      · rw [dif_pos h1]; set a := (D.openEmbedArmDiffeo 1).symm ⟨w.1, h1⟩
        have hwEq : D.ιArm 1 a = w.1 := congrArg Subtype.val ((D.openEmbedArmDiffeo 1).apply_symm_apply ⟨w.1, h1⟩)
        have hnt : a.1.val.1 ∉ cR.target := fun hr ↦ hc ⟨_, (D.ιArm_eq_ιCore 1 ⟨a, hr⟩).symm.trans hwEq⟩
        rcases (mem_boundary_cutArm_iff (c := cR) (hM := hR) a).mp (((D.openEmbedArmDiffeo 1).preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedArmDiffeo 1 a).1 ∈ _ by rw [show (D.openEmbedArmDiffeo 1 a).1 = w.1 from hwEq]; exact w.2))) with ha0 | ha1
        · rw [if_pos ha0]; change SideBdySpec.toRight _ a.1.val.1 = w.1; unfold SideBdySpec.toRight; rw [dif_neg hnt, ← hwEq]; exact congrArg (D.ιArm 1) (Prod.ext rfl (Subtype.ext ha0.symm))
        · rw [if_neg (by linarith)]; change SideBdySpec.toRight _ a.1.val.1 = w.1; unfold SideBdySpec.toRight; rw [dif_neg hnt, ← hwEq]; exact congrArg (D.ιArm 1) (Prod.ext rfl (Subtype.ext ha1.symm))
      · rw [dif_neg h1]
        have h2 : w.1 ∈ D.armOpen 2 := by
          refine Quotient.inductionOn' w.1 (fun | .inr c => fun hc' _ _ ↦ absurd ⟨c, rfl⟩ hc' | .inl ⟨i, a⟩ => fun _ h0' h1' ↦ ?_) hc h0 h1
          match i with
          | 0 => exact absurd ⟨a, rfl⟩ h0'
          | 1 => exact absurd ⟨a, rfl⟩ h1'
          | 2 => exact ⟨a, rfl⟩
        set a := (D.openEmbedArmDiffeo 2).symm ⟨w.1, h2⟩
        have hwEq : D.ιArm 2 a = w.1 := congrArg Subtype.val ((D.openEmbedArmDiffeo 2).apply_symm_apply ⟨w.1, h2⟩)
        have hnt : a.1.val.1 ∉ cQ.target := fun hq ↦ hc ⟨_, (D.ιArm_eq_ιCore 2 ⟨a, hq⟩).symm.trans hwEq⟩
        rcases (mem_boundary_cutArm_iff (c := cQ) (hM := hQ) a).mp (((D.openEmbedArmDiffeo 2).preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedArmDiffeo 2 a).1 ∈ _ by rw [show (D.openEmbedArmDiffeo 2 a).1 = w.1 from hwEq]; exact w.2))) with ha0 | ha1
        · rw [if_pos ha0]; change SideBdySpec.toRight _ a.1.val.1 = w.1; unfold SideBdySpec.toRight; rw [dif_neg hnt, ← hwEq]; exact congrArg (D.ιArm 2) (Prod.ext rfl (Subtype.ext ha0.symm))
        · rw [if_neg (by linarith)]; change SideBdySpec.toLeft _ a.1.val.1 = w.1; unfold SideBdySpec.toLeft; rw [dif_neg hnt, ← hwEq]; exact congrArg (D.ιArm 2) (Prod.ext rfl (Subtype.ext ha1.symm))

end Triad
end CutBdy
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
