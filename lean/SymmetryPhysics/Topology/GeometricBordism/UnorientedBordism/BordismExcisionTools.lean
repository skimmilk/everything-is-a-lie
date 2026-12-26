/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismLevelSetCut
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.RelativeBordism

/-!
# Excision Tools: Collar Retraction, Smooth Collar Cutoff, and Universal Level-Set Cut

Provides the reusable geometric tools for smooth bordism excision:

1. `collarSlab`, `collarRetractHomotopy`, and `collarRetract`: continuous deformation retraction
   of a collar neighborhood onto `∂M` fixing `∂M` pointwise and the complement of `s ≤ 1/2`.
2. `collarStep` and `exists_unique_smoothStep_eq`: smooth cutoff `α(s) = smoothStep (1/32) (1/16) s`
   on a boundary collar together with unique inversion on `(0, 1)`.
3. `exists_shrinkCollar_disjoint_closed` and `shrinkTwoSided`: collar shrinking lemmas for disjoint
   collar placement.
4. `exists_relBordantPos_avoiding_closed`: replaces any relative singular `(d + 1)`-manifold in
   `(X, A)` by a relatively bordant one avoiding any closed `C ⊆ interior A`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Collar-Constant Homotopy Rel Boundary -/

section CollarRetract

variable {d : ℕ} {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]

/-- Compact closed collar slab `c(N × [0, r])` inside `M` for `r ∈ [0, 1)`. -/
def collarSlab (c : BoundaryCollar (𝓡 d) ∞ N M) (r : ℝ) : Set M :=
  {w : M | ∃ hw : w ∈ c.target, (c.symmVal ⟨w, hw⟩).2.1 0 ≤ r}

lemma bdy_mem_collarSlab (c : BoundaryCollar (𝓡 d) ∞ N M) {r : ℝ} (hr : 0 ≤ r) (x : N) :
    c.bdy x ∈ collarSlab c r :=
  ⟨c.bdy_mem_target x, by
    rw [show c.symmVal ⟨c.bdy x, c.bdy_mem_target x⟩ = (x, 0) from
      c.symmVal_val ⟨(x, 0), mem_collarDomain_zero x⟩]
    exact hr⟩

lemma isClosed_collarSlab [CompactSpace N] [T2Space M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsClosed (collarSlab c r) := by
  let emb : N × Icc (0 : ℝ) r → M := fun p ↦
    c.val ⟨(p.1, mkHalfClamped p.2.1), by
      change (mkHalfClamped p.2.1).1 0 < 1
      rw [mkHalfClamped_val_zero, max_eq_left p.2.2.1]; linarith [p.2.2.2]⟩
  have hemb : Continuous emb :=
    (continuous_subtype_val.comp c.toDiffeomorph.continuous).comp
      ((continuous_fst.prodMk (continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have hEq : collarSlab c r = Set.range emb := by
    ext w; constructor
    · rintro ⟨hw, hle⟩
      set q := c.symmVal ⟨w, hw⟩
      refine ⟨(q.1, ⟨q.2.1 0, q.2.2, hle⟩), ?_⟩
      have hEq : (⟨(q.1, mkHalfClamped (q.2.1 0)), by
          change (mkHalfClamped (q.2.1 0)).1 0 < 1
          rw [mkHalfClamped_val_zero, max_eq_left q.2.2]; exact c.symmVal_mem_collar ⟨w, hw⟩⟩ : collarOpen N) =
          ⟨c.symmVal ⟨w, hw⟩, c.symmVal_mem_collar ⟨w, hw⟩⟩ :=
        Subtype.ext (Prod.ext rfl (mkHalfClamped_of_nonneg q.2))
      exact (congrArg c.val hEq).trans (c.val_symmVal ⟨w, hw⟩)
    · rintro ⟨⟨x, ⟨s, hs0, hsr⟩⟩, rfl⟩
      refine ⟨c.val_mem_target _, ?_⟩
      rw [c.symmVal_val]; change (mkHalfClamped s).1 0 ≤ r
      rw [mkHalfClamped_val_zero, max_eq_left hs0]; exact hsr
  rw [hEq]; exact (isCompact_range hemb).isClosed

/-- Continuous 1D radial retraction `[0, ∞) → [0, ∞)` sending `[0, 1/4]` to `0` and fixing `[1/2, ∞)`. -/
def retract1D (s : ℝ) : ℝ := min s (max 0 (2 * s - 1 / 2))

lemma continuous_retract1D : Continuous retract1D :=
  continuous_id.min (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
lemma retract1D_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ retract1D s := le_min hs (le_max_left _ _)
lemma retract1D_le {s : ℝ} : retract1D s ≤ s := min_le_left _ _
lemma retract1D_eq_zero {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) : retract1D s = 0 := by
  unfold retract1D; rw [max_eq_left (by linarith), min_eq_right hs0]
lemma retract1D_eq_self {s : ℝ} (hs : 1 / 2 ≤ s) : retract1D s = s := by
  unfold retract1D; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Continuous homotopy `I × M → M` deforming the collar `[0, 1/4]` onto `∂M` rel `∂M` and
fixing the complement of `collarSlab c (1/2)`. -/
def collarRetractHomotopy (c : BoundaryCollar (𝓡 d) ∞ N M) (p : Icc (0 : ℝ) 1 × M) : M :=
  if hw : p.2 ∈ c.target then
    let q := c.symmVal ⟨p.2, hw⟩
    let s := q.2.1 0
    let s' := (1 - p.1.1) * s + p.1.1 * retract1D s
    c.val ⟨(q.1, mkHalfClamped s'), by
      have hlt : s < 1 := c.symmVal_mem_collar ⟨p.2, hw⟩
      have hnn : 0 ≤ s' := add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) q.2.2)
        (mul_nonneg p.1.2.1 (retract1D_nonneg q.2.2))
      have hle : s' ≤ s := by nlinarith [retract1D_le (s := s), p.1.2.1, p.1.2.2]
      change (mkHalfClamped s').1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left hnn]; linarith⟩
  else p.2

lemma collarRetractHomotopy_zero (c : BoundaryCollar (𝓡 d) ∞ N M) (w : M) :
    collarRetractHomotopy c (⊥, w) = w := by
  unfold collarRetractHomotopy; split_ifs with hw
  · set q := c.symmVal ⟨w, hw⟩
    have hEq : (⟨(q.1, mkHalfClamped ((1 - (0 : ℝ)) * q.2.1 0 + 0 * retract1D (q.2.1 0))), by
        have hlt : q.2.1 0 < 1 := c.symmVal_mem_collar ⟨w, hw⟩
        change (mkHalfClamped _).1 0 < 1
        rw [mkHalfClamped_val_zero, show (1 - (0 : ℝ)) * q.2.1 0 + 0 * retract1D (q.2.1 0) = q.2.1 0 by ring,
          max_eq_left q.2.2]; exact hlt⟩ : collarOpen N) =
        ⟨c.symmVal ⟨w, hw⟩, c.symmVal_mem_collar ⟨w, hw⟩⟩ := by
      apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
      change (mkHalfClamped ((1 - (0 : ℝ)) * q.2.1 0 + 0 * retract1D (q.2.1 0))).1 0 = q.2.1 0
      rw [mkHalfClamped_val_zero, show (1 - (0 : ℝ)) * q.2.1 0 + 0 * retract1D (q.2.1 0) = q.2.1 0 by ring,
        max_eq_left q.2.2]
    exact (congrArg c.val hEq).trans (c.val_symmVal ⟨w, hw⟩)
  · rfl

lemma collarRetractHomotopy_bdy (c : BoundaryCollar (𝓡 d) ∞ N M) (τ : Icc (0 : ℝ) 1) (x : N) :
    collarRetractHomotopy c (τ, c.bdy x) = c.bdy x := by
  unfold collarRetractHomotopy; rw [dif_pos (c.bdy_mem_target x)]
  have hsym : c.symmVal ⟨c.bdy x, c.bdy_mem_target x⟩ = (x, 0) := c.symmVal_val ⟨(x, 0), mem_collarDomain_zero x⟩
  change c.val _ = c.val ⟨(x, 0), mem_collarDomain_zero x⟩
  congr 1; apply Subtype.ext; simp only [hsym]; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
  change (mkHalfClamped ((1 - τ.1) * (0 : EuclideanHalfSpace 1).1 0 +
    τ.1 * retract1D ((0 : EuclideanHalfSpace 1).1 0))).1 0 = 0
  rw [show (0 : EuclideanHalfSpace 1).1 0 = 0 from rfl, retract1D_eq_zero le_rfl (by norm_num)]
  simp [mkHalfClamped_val_zero]

lemma collarRetractHomotopy_eq_self_of_notMem_slab (c : BoundaryCollar (𝓡 d) ∞ N M)
    (τ : Icc (0 : ℝ) 1) {w : M} (hw : w ∉ collarSlab c (1 / 2)) :
    collarRetractHomotopy c (τ, w) = w := by
  unfold collarRetractHomotopy; split_ifs with ht
  · have hgt : 1 / 2 < (c.symmVal ⟨w, ht⟩).2.1 0 := lt_of_not_ge fun hle ↦ hw ⟨ht, hle⟩
    set q := c.symmVal ⟨w, ht⟩
    have hEq : (⟨(q.1, mkHalfClamped ((1 - τ.1) * q.2.1 0 + τ.1 * retract1D (q.2.1 0))), by
        have hlt : q.2.1 0 < 1 := c.symmVal_mem_collar ⟨w, ht⟩
        change (mkHalfClamped _).1 0 < 1
        rw [retract1D_eq_self hgt.le, show (1 - τ.1) * q.2.1 0 + τ.1 * q.2.1 0 = q.2.1 0 by ring,
          mkHalfClamped_val_zero, max_eq_left q.2.2]; exact hlt⟩ : collarOpen N) =
        ⟨c.symmVal ⟨w, ht⟩, c.symmVal_mem_collar ⟨w, ht⟩⟩ := by
      apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
      change (mkHalfClamped ((1 - τ.1) * q.2.1 0 + τ.1 * retract1D (q.2.1 0))).1 0 = q.2.1 0
      rw [retract1D_eq_self hgt.le, show (1 - τ.1) * q.2.1 0 + τ.1 * q.2.1 0 = q.2.1 0 by ring,
        mkHalfClamped_val_zero, max_eq_left q.2.2]
    exact (congrArg c.val hEq).trans (c.val_symmVal ⟨w, ht⟩)
  · rfl

lemma continuous_collarRetractHomotopy [CompactSpace N] [T2Space M] (c : BoundaryCollar (𝓡 d) ∞ N M) :
    Continuous (collarRetractHomotopy c) := by
  rw [continuous_iff_continuousAt]; rintro ⟨τ₀, w₀⟩
  by_cases hw₀ : w₀ ∈ c.target
  · have hopen : IsOpen ((Set.univ : Set (Icc (0 : ℝ) 1)) ×ˢ c.target) := isOpen_univ.prod c.isOpen_target
    let g : Icc (0 : ℝ) 1 × c.targetOpen → M := fun p ↦
      let q := c.symmVal p.2
      let s := q.2.1 0
      c.val ⟨(q.1, mkHalfClamped ((1 - p.1.1) * s + p.1.1 * retract1D s)), by
        have hlt : s < 1 := c.symmVal_mem_collar p.2
        have hnn : 0 ≤ (1 - p.1.1) * s + p.1.1 * retract1D s :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) q.2.2) (mul_nonneg p.1.2.1 (retract1D_nonneg q.2.2))
        have hle : (1 - p.1.1) * s + p.1.1 * retract1D s ≤ s := by nlinarith [retract1D_le (s := s), p.1.2.1, p.1.2.2]
        change (mkHalfClamped _).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left hnn]; linarith⟩
    have hg : Continuous g := by
      have hsym : Continuous (fun p : Icc (0 : ℝ) 1 × c.targetOpen ↦ c.symmVal p.2) :=
        continuous_subtype_val.comp (c.toDiffeomorph.symm.continuous.comp continuous_snd)
      have hs := continuous_halfCoord.comp (continuous_snd.comp hsym)
      have ht : Continuous (fun p : Icc (0 : ℝ) 1 × c.targetOpen ↦ p.1.1) := continuous_subtype_val.comp continuous_fst
      exact (continuous_subtype_val.comp c.toDiffeomorph.continuous).comp
        (((continuous_fst.comp hsym).prodMk (continuous_mkHalfClamped.comp
          (((continuous_const.sub ht).mul hs).add (ht.mul (continuous_retract1D.comp hs))))).subtype_mk _)
    have hcontOn : ContinuousOn (collarRetractHomotopy c) (Set.univ ×ˢ c.target) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hg.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2))).congr fun p ↦ by
          change g (p.1.1, ⟨p.1.2, p.2.2⟩) = collarRetractHomotopy c p.1
          simp only [collarRetractHomotopy, dif_pos p.2.2]; rfl
    exact hcontOn.continuousAt (hopen.mem_nhds ⟨mem_univ _, hw₀⟩)
  · have hnot : w₀ ∉ collarSlab c (1 / 2) := fun h ↦ hw₀ h.1
    exact continuous_snd.continuousAt.congr (Filter.Eventually.mono
      ((isOpen_univ.prod (isClosed_collarSlab c (by norm_num) (by norm_num)).isOpen_compl).mem_nhds ⟨mem_univ _, hnot⟩)
      fun ⟨τ, w⟩ ⟨_, hw⟩ ↦ (collarRetractHomotopy_eq_self_of_notMem_slab c τ hw).symm)

/-- Final retraction `M → M` collapsing `collarSlab c (1/4)` onto `∂M`. -/
def collarRetract (c : BoundaryCollar (𝓡 d) ∞ N M) (w : M) : M := collarRetractHomotopy c (⊤, w)
lemma continuous_collarRetract [CompactSpace N] [T2Space M] (c : BoundaryCollar (𝓡 d) ∞ N M) :
    Continuous (collarRetract c) :=
  (continuous_collarRetractHomotopy c).comp (continuous_const.prodMk continuous_id)
lemma collarRetract_bdy (c : BoundaryCollar (𝓡 d) ∞ N M) (x : N) : collarRetract c (c.bdy x) = c.bdy x :=
  collarRetractHomotopy_bdy c ⊤ x

lemma collarRetract_eq_bdy_of_le (c : BoundaryCollar (𝓡 d) ∞ N M) {p : collarOpen N}
    (hp : p.1.2.1 0 ≤ 1 / 4) : collarRetract c (c.val p) = c.bdy p.1.1 := by
  unfold collarRetract collarRetractHomotopy
  rw [dif_pos (c.val_mem_target p)]
  have hsym : c.symmVal ⟨c.val p, c.val_mem_target p⟩ = p.1 := c.symmVal_val p
  change c.val _ = c.val ⟨(p.1.1, 0), mem_collarDomain_zero p.1.1⟩
  congr 1; apply Subtype.ext; simp only [hsym]; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
  change (mkHalfClamped ((1 - (1 : ℝ)) * p.1.2.1 0 + 1 * retract1D (p.1.2.1 0))).1 0 = 0
  rw [retract1D_eq_zero p.1.2.2 hp]; simp [mkHalfClamped_val_zero]

/-! ### 2. Smooth Collar Step Cutoff `collarStep` and Unique Level Inversion -/

/-- Smooth collar cutoff equal to `smoothStep (1/32) (1/16) s` on `c.target` and `1` outside. -/
def collarStep (c : BoundaryCollar (𝓡 d) ∞ N M) (w : M) : ℝ :=
  if hw : w ∈ c.target then smoothStep (1 / 32) (1 / 16) ((c.symmVal ⟨w, hw⟩).2.1 0) else 1

lemma collarStep_mem_Icc (c : BoundaryCollar (𝓡 d) ∞ N M) (w : M) : collarStep c w ∈ Icc (0 : ℝ) 1 := by
  unfold collarStep; split_ifs; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩; exact ⟨zero_le_one, le_rfl⟩
lemma collarStep_eq_zero_of_le (c : BoundaryCollar (𝓡 d) ∞ N M) {w : M} (hw : w ∈ collarSlab c (1 / 32)) :
    collarStep c w = 0 := by unfold collarStep; rw [dif_pos hw.1]; exact smoothStep_eq_zero (by norm_num) hw.2
lemma collarStep_eq_one_of_notMem_slab (c : BoundaryCollar (𝓡 d) ∞ N M) {w : M} (hw : w ∉ collarSlab c (1 / 16)) :
    collarStep c w = 1 := by
  unfold collarStep; split_ifs with ht; exact smoothStep_eq_one (by norm_num) (le_of_not_ge fun hle ↦ hw ⟨ht, hle⟩); rfl

lemma contMDiff_collarStep [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] (c : BoundaryCollar (𝓡 d) ∞ N M) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (collarStep c) := by
  intro w
  by_cases hw : w ∈ c.target
  · have hloc : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun u : c.targetOpen ↦ smoothStep (1 / 32) (1 / 16) ((c.symmVal u).2.1 0)) :=
      (contDiff_smoothStep (1 / 32) (1 / 16)).contMDiff.comp
        (contMDiff_halfCoord.comp (contMDiff_snd.comp (contMDiff_subtype_val.comp c.toDiffeomorph.symm.contMDiff)))
    rw [← contMDiffAt_subtype_iff (U := c.targetOpen) (x := ⟨w, hw⟩)]
    exact (hloc ⟨w, hw⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [collarStep])
  · have hnot : w ∉ collarSlab c (1 / 16) := fun h ↦ hw h.1
    exact contMDiff_const.contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.mono ((isClosed_collarSlab c (by norm_num) (by norm_num)).isOpen_compl.mem_nhds hnot)
        fun _ hu ↦ collarStep_eq_one_of_notMem_slab c hu)

lemma strictMonoOn_smoothStep {a b : ℝ} (hab : a < b) : StrictMonoOn (smoothStep a b) (Ioo a b) := by
  intro x hx y hy hxy
  have h1 : 0 < (x - a) / (b - a) := div_pos (by linarith [hx.1]) (by linarith)
  have h2 : (x - a) / (b - a) < (y - a) / (b - a) := div_lt_div_of_pos_right (by linarith) (by linarith)
  have h3 : (y - a) / (b - a) < 1 := (div_lt_one (by linarith)).mpr (by linarith [hy.2])
  set u := (x - a) / (b - a); set v := (y - a) / (b - a)
  have hu : 0 < u := h1
  have hv : v < 1 := h3
  have h1u : 0 < 1 - u := by linarith
  have h1v : 0 < 1 - v := by linarith
  have he_lt : ∀ {p q : ℝ}, 0 < p → p < q → expNegInvGlue p < expNegInvGlue q := fun hp hpq ↦ by
    unfold expNegInvGlue; rw [if_neg (not_le.mpr hp), if_neg (not_le.mpr (hp.trans hpq)), Real.exp_lt_exp]
    have := inv_strictAnti₀ hp hpq; linarith
  have he1 : expNegInvGlue u < expNegInvGlue v := he_lt hu h2
  have he2 : expNegInvGlue (1 - v) < expNegInvGlue (1 - u) := he_lt h1v (by linarith)
  have hp1 := expNegInvGlue.pos_of_pos hu; have hp2 := expNegInvGlue.pos_of_pos (hu.trans h2)
  have hp3 := expNegInvGlue.pos_of_pos h1u; have hp4 := expNegInvGlue.pos_of_pos h1v
  change Real.smoothTransition u < Real.smoothTransition v
  unfold Real.smoothTransition
  rw [div_lt_div_iff₀ (add_pos hp1 hp3) (add_pos hp2 hp4)]
  nlinarith

/-- Unique inversion of `smoothStep (1/32) (1/16)` on `(0, 1)`. -/
lemma exists_unique_smoothStep_eq {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ s₀ ∈ Ioo ((1 : ℝ) / 32) (1 / 16),
      smoothStep (1 / 32) (1 / 16) s₀ = c₀ ∧
      ∀ s : ℝ, smoothStep (1 / 32) (1 / 16) s = c₀ ↔ s = s₀ := by
  have hcont : ContinuousOn (smoothStep (1 / 32) (1 / 16)) (Icc (1 / 32) (1 / 16)) :=
    (contDiff_smoothStep (1 / 32) (1 / 16)).continuous.continuousOn
  have hmem : c₀ ∈ Icc (smoothStep (1 / 32) (1 / 16) (1 / 32)) (smoothStep (1 / 32) (1 / 16) (1 / 16)) := by
    rw [smoothStep_eq_zero (by norm_num) le_rfl, smoothStep_eq_one (by norm_num) le_rfl]; exact Ioo_subset_Icc_self hc₀
  obtain ⟨s₀, hs₀Icc, hs₀eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16) hcont hmem
  have hs₀ : s₀ ∈ Ioo ((1 : ℝ) / 32) (1 / 16) := by
    refine ⟨lt_of_le_of_ne hs₀Icc.1 fun h ↦ ?_, lt_of_le_of_ne hs₀Icc.2 fun h ↦ ?_⟩
    · rw [← h, smoothStep_eq_zero (by norm_num) le_rfl] at hs₀eq; linarith [hc₀.1]
    · rw [h, smoothStep_eq_one (by norm_num) le_rfl] at hs₀eq; linarith [hc₀.2]
  refine ⟨s₀, hs₀, hs₀eq, fun s ↦ ⟨fun hs ↦ ?_, fun h ↦ h ▸ hs₀eq⟩⟩
  have hsIoo : s ∈ Ioo ((1 : ℝ) / 32) (1 / 16) := by
    refine ⟨lt_of_not_ge fun h ↦ ?_, lt_of_not_ge fun h ↦ ?_⟩
    · rw [smoothStep_eq_zero (by norm_num) h] at hs; linarith [hc₀.1]
    · rw [smoothStep_eq_one (by norm_num) h] at hs; linarith [hc₀.2]
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · exact ((strictMonoOn_smoothStep (by norm_num) hsIoo hs₀ hlt).ne (hs.trans hs₀eq.symm)).elim
  · rfl
  · exact ((strictMonoOn_smoothStep (by norm_num) hs₀ hsIoo hgt).ne (hs₀eq.trans hs.symm)).elim

/-- Shrink a boundary collar so its target avoids a closed set `K` disjoint from `range c.bdy`. -/
lemma exists_shrinkCollar_disjoint_closed {d : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
    [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) {K : Set M} (hK : IsClosed K)
    (hdisj : Disjoint (Set.range c.bdy) K) {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ 1) :
    ∃ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ r₀),
      Disjoint (shrinkCollar c δ hδ0 (hδ1.trans hr₀1)).target K := by
  have hnbhd : ∀ q : N, ∃ (U : Set N) (δ : ℝ), IsOpen U ∧ q ∈ U ∧ 0 < δ ∧ δ ≤ r₀ ∧
      ∀ p : collarOpen N, p.1.1 ∈ U → p.1.2.1 0 < δ → c.val p ∉ K := fun q ↦ by
    have hopen : IsOpen (c.toDiffeomorph ⁻¹' (Subtype.val ⁻¹' Kᶜ)) :=
      (hK.isOpen_compl.preimage continuous_subtype_val).preimage c.toDiffeomorph.continuous
    have hq0 : (⟨(q, 0), mem_collarDomain_zero q⟩ : collarOpen N) ∈ c.toDiffeomorph ⁻¹' (Subtype.val ⁻¹' Kᶜ) :=
      Set.disjoint_left.mp hdisj ⟨q, rfl⟩
    obtain ⟨W, hWopen, hqW⟩ := isOpen_induced_iff.mp hopen
    have hq0W : (q, (0 : EuclideanHalfSpace 1)) ∈ W := by rwa [← hqW] at hq0
    obtain ⟨U, V, hU, hV, hqU, h0V, hUV⟩ := isOpen_prod_iff.mp hWopen q 0 hq0W
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hV.preimage continuous_mkHalfClamped) 0
      (by rw [mem_preimage, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]; exact h0V)
    refine ⟨U, min (δ / 2) r₀, hU, hqU, lt_min (half_pos hδ) hr₀0, min_le_right _ _, fun p hpU hpδ ↦ ?_⟩
    have hpV : p.1.2 ∈ V := by
      have hcl : mkHalfClamped (p.1.2.1 0) ∈ V := hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg p.1.2.2]
        linarith [min_le_left (δ / 2) r₀])
      rwa [mkHalfClamped_of_nonneg p.1.2] at hcl
    have hpMem : p ∈ c.toDiffeomorph ⁻¹' (Subtype.val ⁻¹' Kᶜ) := by rw [← hqW]; exact hUV ⟨hpU, hpV⟩
    exact hpMem
  choose U δ hUopen hqU hδpos hδle hUδ using hnbhd
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen fun q _ ↦ mem_iUnion.mpr ⟨q, hqU q⟩
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · refine ⟨r₀, hr₀0, le_rfl, Set.disjoint_left.mpr fun w hw _ ↦ ?_⟩
    exact ((by simpa using hs (mem_univ (c.symmVal ⟨w, hw.1⟩).1) : (c.symmVal ⟨w, hw.1⟩).1 ∈ (∅ : Set N))).elim
  · refine ⟨s.inf' hsne δ, (Finset.lt_inf'_iff hsne).mpr fun q _ ↦ hδpos q,
      by obtain ⟨q₀, hq₀⟩ := hsne; exact (Finset.inf'_le δ hq₀).trans (hδle q₀),
      Set.disjoint_left.mpr fun w hw hwK ↦ ?_⟩
    rcases hw with ⟨hwt, hlt⟩
    obtain ⟨q, hqs, hqmem⟩ := mem_iUnion₂.mp (hs (mem_univ (c.symmVal ⟨w, hwt⟩).1))
    have hle := Finset.inf'_le δ hqs
    have hnot := hUδ q ⟨c.symmVal ⟨w, hwt⟩, c.symmVal_mem_collar ⟨w, hwt⟩⟩ hqmem (lt_of_lt_of_le hlt hle)
    rw [c.val_symmVal] at hnot; exact hnot hwK

/-- Shrink a two-sided collar `D` radially to `(1/2, 3/2)` so its open neighborhood has compact
closure inside `D.U` (hence disjoint from `∂P`). -/
def shrinkTwoSided {d : ℕ} {S P : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
    [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    (D : TwoSidedCollarData d S P) : TwoSidedCollarData d S P :=
  let U' : Opens P :=
    ⟨{w : P | ∃ hw : w ∈ D.U, (D.ψ.symm ⟨w, hw⟩).1.2.1 0 ∈ Ioo ((1 : ℝ) / 2) (3 / 2)}, by
      have hEq : {w : P | ∃ hw : w ∈ D.U, (D.ψ.symm ⟨w, hw⟩).1.2.1 0 ∈ Ioo ((1 : ℝ) / 2) (3 / 2)} =
          Subtype.val '' {u : D.U | (D.ψ.symm u).1.2.1 0 ∈ Ioo ((1 : ℝ) / 2) (3 / 2)} := by
        ext w; simp only [mem_ofPred_eq, mem_image, Subtype.exists]
        exact ⟨fun ⟨hw, h⟩ ↦ ⟨w, hw, h, rfl⟩, fun ⟨_, hw, h, hEq⟩ ↦ hEq ▸ ⟨hw, h⟩⟩
      rw [hEq]
      exact D.U.isOpen.isOpenMap_subtype_val _
        (isOpen_Ioo.preimage (continuous_halfCoord.comp (continuous_snd.comp
          (continuous_subtype_val.comp D.ψ.symm.continuous))))⟩
  let toSeam : seamOpen S → seamOpen S := fun q ↦
    ⟨(q.1.1, mkHalfClamped ((q.1.2.1 0 + 1) / 2)), by
      change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith [q.2.1])]; exact ⟨by linarith [q.2.1], by linarith [q.2.2]⟩⟩
  let toF : seamOpen S → U' := fun q ↦
    ⟨(D.ψ (toSeam q)).1, (D.ψ (toSeam q)).2, by
      rw [D.ψ.symm_apply_apply]; change (mkHalfClamped _).1 0 ∈ Ioo ((1 : ℝ) / 2) (3 / 2)
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith [q.2.1])]; exact ⟨by linarith [q.2.1], by linarith [q.2.2]⟩⟩
  let invF : U' → seamOpen S := fun w ↦
    let q := D.ψ.symm ⟨w.1, w.2.1⟩
    ⟨(q.1.1, mkHalfClamped (2 * q.1.2.1 0 - 1)), by
      change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith [w.2.2.1])]; exact ⟨by linarith [w.2.2.1], by linarith [w.2.2.2]⟩⟩
  let ψ' : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (seamOpen S) U' ∞ :=
    { toEquiv :=
        { toFun := toF, invFun := invF
          left_inv := fun q ↦ Subtype.ext (Prod.ext (by simp [invF, toF, toSeam]) (by
            ext i; rw [Subsingleton.elim i 0]
            change (mkHalfClamped (2 * (D.ψ.symm (D.ψ (toSeam q))).1.2.1 0 - 1)).1 0 = q.1.2.1 0
            rw [D.ψ.symm_apply_apply]
            change (mkHalfClamped (2 * (mkHalfClamped ((q.1.2.1 0 + 1) / 2)).1 0 - 1)).1 0 = q.1.2.1 0
            simp only [mkHalfClamped_val_zero, max_eq_left (by linarith [q.2.1] : (0 : ℝ) ≤ (q.1.2.1 0 + 1) / 2),
              max_eq_left (by linarith [q.2.1] : (0 : ℝ) ≤ 2 * ((q.1.2.1 0 + 1) / 2) - 1)]; ring))
          right_inv := fun w ↦ Subtype.ext (by
            change (D.ψ (toSeam (invF w))).1 = w.1
            have hEq : toSeam (invF w) = D.ψ.symm ⟨w.1, w.2.1⟩ := by
              apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
              change (mkHalfClamped (((mkHalfClamped (2 * (D.ψ.symm ⟨w.1, w.2.1⟩).1.2.1 0 - 1)).1 0 + 1) / 2)).1 0 = _
              simp only [mkHalfClamped_val_zero,
                max_eq_left (by linarith [w.2.2.1] : (0 : ℝ) ≤ 2 * (D.ψ.symm ⟨w.1, w.2.1⟩).1.2.1 0 - 1),
                max_eq_left (by linarith [w.2.2.1] : (0 : ℝ) ≤ (2 * (D.ψ.symm ⟨w.1, w.2.1⟩).1.2.1 0 - 1 + 1) / 2)]
              ring
            rw [hEq]; exact congrArg Subtype.val (D.ψ.apply_symm_apply ⟨w.1, w.2.1⟩)) }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        have hts : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ toSeam := by
          rw [BoundaryCollar.contMDiff_opens_iff]
          exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
            (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
              (((contMDiff_halfCoord.comp (contMDiff_snd.comp contMDiff_subtype_val)).add contMDiff_const).div_const 2).contMDiffOn
              fun q _ ↦ by linarith [q.2.1]))
        change ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
          (fun q : seamOpen S ↦ (D.ψ (toSeam q)).1)
        exact contMDiff_subtype_val.comp (D.ψ.contMDiff.comp hts)
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        have hlift : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun w : U' ↦ (⟨w.1, w.2.1⟩ : D.U)) := by
          rw [BoundaryCollar.contMDiff_opens_iff]; exact contMDiff_subtype_val
        have hsym := contMDiff_subtype_val.comp (D.ψ.symm.contMDiff.comp hlift)
        exact (contMDiff_fst.comp hsym).prodMk
          (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
            (((contMDiff_const.mul (contMDiff_halfCoord.comp (contMDiff_snd.comp hsym))).sub contMDiff_const)).contMDiffOn
            fun w _ ↦ by linarith [w.2.2.1])) }
  have hψ' : ∀ q : seamOpen S, (ψ' q).1 = (D.ψ (toSeam q)).1 := fun _ ↦ rfl
  { U := U', ψ := ψ'
    P_lo := D.P_lo, P_hi := D.P_hi
    isClosed_lo := D.isClosed_lo, isClosed_hi := D.isClosed_hi, union_eq := D.union_eq
    U_disj_bdy := D.U_disj_bdy.mono_left fun _ hw ↦ hw.1
    mem_lo_iff := fun q ↦ by
      rw [hψ', D.mem_lo_iff]; change (mkHalfClamped ((q.1.2.1 0 + 1) / 2)).1 0 ≤ 1 ↔ _
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith [q.2.1])]; constructor <;> intro h <;> linarith
    mem_hi_iff := fun q ↦ by
      rw [hψ', D.mem_hi_iff]; change 1 ≤ (mkHalfClamped ((q.1.2.1 0 + 1) / 2)).1 0 ↔ _
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith [q.2.1])]; constructor <;> intro h <;> linarith
    inter_eq := by
      have hts1 : ∀ (p : S) (h : (p, mkHalfClamped 1) ∈ seamOpen S),
          toSeam ⟨(p, mkHalfClamped 1), h⟩ = ⟨(p, mkHalfClamped 1), h⟩ := fun p _ ↦ by
        apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
        change (mkHalfClamped (((mkHalfClamped 1).1 0 + 1) / 2)).1 0 = (mkHalfClamped 1).1 0
        simp only [mkHalfClamped_val_zero]; norm_num
      rw [D.inter_eq]; ext x; constructor
      · rintro ⟨p, rfl⟩; exact ⟨p, by dsimp only; rw [hψ', hts1]⟩
      · rintro ⟨p, rfl⟩; exact ⟨p, by dsimp only; rw [hψ', hts1]⟩ }

lemma isCompact_shrinkTwoSided_closure {d : ℕ} {S P : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S] [CompactSpace S]
    [TopologicalSpace P] [T2Space P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    (D : TwoSidedCollarData d S P) :
    ∃ K : Set P, IsClosed K ∧ ((shrinkTwoSided D).U : Set P) ⊆ K ∧ K ⊆ (D.U : Set P) := by
  let emb : S × Icc ((1 : ℝ) / 2) (3 / 2) → P := fun p ↦
    (D.ψ ⟨(p.1, mkHalfClamped p.2.1), by
      change 0 < (mkHalfClamped p.2.1).1 0 ∧ (mkHalfClamped p.2.1).1 0 < 2
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith [p.2.2.1])]; exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩).1
  have hemb : Continuous emb :=
    continuous_subtype_val.comp (D.ψ.continuous.comp
      ((continuous_fst.prodMk (continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
  refine ⟨Set.range emb, (isCompact_range hemb).isClosed, ?_, ?_⟩
  · rintro w ⟨hw, hlt1, hlt2⟩
    set q := D.ψ.symm ⟨w, hw⟩
    refine ⟨(q.1.1, ⟨q.1.2.1 0, hlt1.le, hlt2.le⟩), ?_⟩
    have hq_mem : (q.1.1, mkHalfClamped (q.1.2.1 0)) ∈ seamOpen S := by
      change 0 < (mkHalfClamped (q.1.2.1 0)).1 0 ∧ (mkHalfClamped (q.1.2.1 0)).1 0 < 2
      rw [mkHalfClamped_val_zero, max_eq_left q.1.2.2]; exact q.2
    have hq : (⟨(q.1.1, mkHalfClamped (q.1.2.1 0)), hq_mem⟩ : seamOpen S) = q :=
      Subtype.ext (Prod.ext rfl (mkHalfClamped_of_nonneg q.1.2))
    change (D.ψ _).1 = w; rw [hq]; exact congrArg Subtype.val (D.ψ.apply_symm_apply ⟨w, hw⟩)
  · rintro _ ⟨p, rfl⟩; exact (D.ψ _).2

end CollarRetract

/-! ### 3. Universal Level-Set Cut Lemma in Degree `n = d + 1` -/

section UniversalCut

variable {d : ℕ} {X : Type} [TopologicalSpace X] {A : Set X}

private lemma relBordantPos_of_homotopy_rel_bdy {s : RelSingularManifoldPos d X A}
    {f' : s.M → X} (hf' : Continuous f') (hA' : Set.MapsTo f' (((𝓡 d).prod (𝓡∂ 1)).boundary s.M) A)
    (H : C(Icc (0 : ℝ) 1 × s.M, X)) (hH0 : ∀ x, H (⊥, x) = s.f x) (hH1 : ∀ x, H (⊤, x) = f' x)
    (hHbdy : ∀ (t : Icc (0 : ℝ) 1) {x : s.M}, x ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary s.M → H (t, x) ∈ A) :
    RelBordantPos ⟨s.M, f', hf', hA'⟩ s := by
  let idS : RelSingularManifoldPos d s.M (((𝓡 d).prod (𝓡∂ 1)).boundary s.M) :=
    ⟨s.M, id, continuous_id, mapsTo_id _⟩
  have heq := congrFun (congrArg DFunLike.coe
    (relBordismMap_of_pairHomotopy (d + 1) (φ₀ := ⟨s.f, s.hf⟩) (φ₁ := ⟨f', hf'⟩)
      s.mapsTo_bdy hA' H hH0 hH1 hHbdy)) (UnorientedRelBordismGroup.mk idS)
  exact relBordantPos_symm (Quotient.exact heq)

/-- **Universal Excision Cut Lemma (`n = d + 1`):** Any relative singular `(d + 1)`-manifold in
`(X, A)` is relatively bordant in `(X, A)` to one whose image completely avoids any closed subset
`C ⊆ interior A`. -/
theorem exists_relBordantPos_avoiding_closed (s : RelSingularManifoldPos d X A)
    {C : Set X} (hC : IsClosed C) (hCA : C ⊆ interior A) :
    ∃ s' : RelSingularManifoldPos d X A, RelBordantPos s' s ∧ ∀ x : s'.M, s'.f x ∉ C := by
  obtain ⟨cM, hcM⟩ := exists_boundaryCollar_of_compact (d := d) (W := s.M)
  have hMr : Set.range cM.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s.M := by ext p; simp [hcM]
  let f' : s.M → X := s.f ∘ collarRetract cM
  have hf' : Continuous f' := s.hf.comp (continuous_collarRetract cM)
  have hA' : Set.MapsTo f' (((𝓡 d).prod (𝓡∂ 1)).boundary s.M) A := fun x hx ↦ by
    change s.f (collarRetract cM x) ∈ A
    rw [show x = cM.bdy ⟨x, hx⟩ from (hcM ⟨x, hx⟩).symm, collarRetract_bdy, hcM]; exact s.mapsTo_bdy hx
  have hhom : RelBordantPos ⟨s.M, f', hf', hA'⟩ s :=
    relBordantPos_of_homotopy_rel_bdy hf' hA'
      ⟨s.f ∘ collarRetractHomotopy cM, s.hf.comp (continuous_collarRetractHomotopy cM)⟩
      (fun x ↦ congrArg s.f (collarRetractHomotopy_zero cM x)) (fun _ ↦ rfl)
      (fun t x hx ↦ by
        change s.f (collarRetractHomotopy cM (t, x)) ∈ A
        rw [show x = cM.bdy ⟨x, hx⟩ from (hcM ⟨x, hx⟩).symm, collarRetractHomotopy_bdy, hcM]
        exact s.mapsTo_bdy hx)
  let c18 := shrinkCollar cM (1 / 8) (by norm_num) (by norm_num)
  let K₁ : Set s.M := f' ⁻¹' C ∪ collarSlab cM (1 / 16)
  let K₂ : Set s.M := f' ⁻¹' (interior A)ᶜ \ c18.target
  have hK₁ : IsClosed K₁ := (hC.preimage hf').union (isClosed_collarSlab cM (by norm_num) (by norm_num))
  have hK₂ : IsClosed K₂ := (isOpen_interior.isClosed_compl.preimage hf').sdiff c18.isOpen_target
  have hdisjK : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases hx₁ with hxC | hxs
    · exact hx₂.1 (hCA hxC)
    · exact hx₂.2 ⟨hxs.1, lt_of_le_of_lt hxs.2 (by norm_num)⟩
  have hnotK₂_A : ∀ x ∉ K₂, f' x ∈ A := fun x hx ↦ by
    by_cases h18 : x ∈ c18.target
    · rcases h18 with ⟨ht, hlt⟩
      have hxEq : x = cM.val ⟨cM.symmVal ⟨x, ht⟩, cM.symmVal_mem_collar ⟨x, ht⟩⟩ := (cM.val_symmVal ⟨x, ht⟩).symm
      change s.f (collarRetract cM x) ∈ A
      rw [hxEq, collarRetract_eq_bdy_of_le cM (by linarith), hcM]
      exact s.mapsTo_bdy (cM.symmVal ⟨x, ht⟩).1.2
    · by_contra hnotA; exact hx ⟨fun hInt ↦ hnotA (interior_subset hInt), h18⟩
  obtain ⟨G, _, O₁, O₂, _, _, hK₁O₁, hK₂O₂, hGO₁, hGO₂⟩ :=
    exists_smooth_zero_one_on_bdy_manifold (d := d) hK₁ hK₂ hdisjK
  obtain ⟨c₀, hc₀, hreg⟩ := exists_regular_level_value G.contMDiff (by norm_num : (0 : ℝ) < 1)
  have hbdyG : ∀ x ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary s.M, G x ≠ c₀ := fun x hx ↦ by
    have hxK₁ : x ∈ K₁ := Or.inr (by rw [show x = cM.bdy ⟨x, hx⟩ from (hcM ⟨x, hx⟩).symm]; exact bdy_mem_collarSlab cM (by norm_num) ⟨x, hx⟩)
    rw [hGO₁ x (hK₁O₁ hxK₁)]; exact hc₀.1.ne
  let S := Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c₀)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S :=
    Transversality.chartedSpaceManifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d)) (contMDiff_toEuclid1 G.contMDiff) hreg
  have _ : IsManifold (𝓡 d) ∞ S :=
    Transversality.isManifold_manifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d)) (contMDiff_toEuclid1 G.contMDiff) hreg
  have _ : CompactSpace S := compactSpace_regularLevel G.contMDiff.continuous hbdyG
  obtain ⟨D₀, hPlo, hPhi, _⟩ := exists_twoSidedCollar_of_regularLevel G.contMDiff hbdyG hreg
  let D := shrinkTwoSided D₀
  obtain ⟨KU, hKU_cl, hDU_sub, hKU_sub⟩ := isCompact_shrinkTwoSided_closure D₀
  obtain ⟨δ, hδ0, hδ16, hdisjδ⟩ := exists_shrinkCollar_disjoint_closed cM hKU_cl
    (D₀.U_disj_bdy.symm.mono (by rw [hMr]) hKU_sub) (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  let cδ := shrinkCollar cM δ hδ0 (hδ16.trans (by norm_num))
  -- `D_rev := D.flip`: `M' := CutLo D_rev` (`{c₀ ≤ G}`) and `V := CutHi D_rev = CutLo D` (`{G ≤ c₀}`).
  let D_rev := D.flip
  let M' := CutLo D_rev
  let V := CutHi D_rev
  have hM'lo : ∀ w : M', c₀ ≤ G w.val := fun w ↦ by simpa [M', CutLo, D_rev, D, shrinkTwoSided, TwoSidedCollarData.flip, hPhi] using w.mem
  have hVhi : ∀ v : V, G v.val ≤ c₀ := fun v ↦ by simpa [V, D_rev, D, shrinkTwoSided, TwoSidedCollarData.flip, hPlo] using v.mem
  have hM'_notK₁ : ∀ w : M', w.val ∉ K₁ := fun w hK ↦ by linarith [hM'lo w, hGO₁ w.val (hK₁O₁ hK), hc₀.1]
  have hM'_bdy : Set.range (CutHi.collar D_rev.flip).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M' := by
    rw [CutHi.boundary_eq D_rev.flip]; ext w; simp only [mem_union, mem_ofPred_eq]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hb ↦ False.elim (hM'_notK₁ w
      (Or.inr (by rw [show w.val = cM.bdy ⟨w.val, hb⟩ from (hcM ⟨w.val, hb⟩).symm]; exact bdy_mem_collarSlab cM (by norm_num) ⟨w.val, hb⟩)))⟩
  have hS_bdyEq : ∀ q : S, ((CutHi.collar D_rev.flip).bdy q).val = ((CutHi.collar D_rev).bdy q).val := fun q ↦ by
    rw [CutHi.collar_bdy_val D_rev.flip q, CutHi.collar_bdy_val D_rev q]
    change (D_rev.ψ (seamFlipDiffeo (d := d) S ⟨(q, mkHalfClamped 1), by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩)).1 = _
    congr 2; apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
    change (mkHalfClamped (2 - (mkHalfClamped 1).1 0)).1 0 = (mkHalfClamped 1).1 0; simp [mkHalfClamped_val_zero]; norm_num
  have hV_A : ∀ v : V, f' v.val ∈ A := fun v ↦ hnotK₂_A v.val fun hK₂v ↦ by linarith [hVhi v, hGO₂ v.val (hK₂O₂ hK₂v), hc₀.2]
  have hM'_mapsTo : Set.MapsTo (f' ∘ CutHi.val) (((𝓡 d).prod (𝓡∂ 1)).boundary M') A := by
    rw [← hM'_bdy]; rintro _ ⟨q, rfl⟩; change f' ((CutHi.collar D_rev.flip).bdy q).val ∈ A
    rw [hS_bdyEq q]; exact hV_A ((CutHi.collar D_rev).bdy q)
  let s' : RelSingularManifoldPos d X A := ⟨M', f' ∘ CutHi.val, hf'.comp (CutHi.continuous_val D_rev.flip), hM'_mapsTo⟩
  -- Build full boundary collar `cV` of `S ⊕ ∂M` in `V = CutLo D` and glue `(M' ⊕ M) ∪ V`.
  have hdisj_hi : Disjoint cδ.target D.P_hi := Set.disjoint_left.mpr fun x hxδ hxhi ↦ by
    have hG0 : G x = 0 := hGO₁ x (hK₁O₁ (Or.inr ⟨hxδ.1, (hxδ.2.le).trans hδ16⟩))
    have hge : c₀ ≤ G x := by simpa [D, shrinkTwoSided, hPhi] using hxhi
    linarith [hc₀.1]
  let cV₂ : BoundaryCollar (𝓡 d) ∞ (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M)) V := liftBdyCollarToCutLo D cδ hdisj_hi
  have hdisjV : Disjoint (CutHi.collar D_rev).target cV₂.target :=
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ Set.disjoint_left.mp hdisjδ hv₂ (hDU_sub hv₁)
  let cV := (CutHi.collar D_rev).sumDisjoint cV₂ hdisjV
  have hV_bdy : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V := by
    rw [CutHi.boundary_eq D_rev]; ext v; constructor
    · rintro ⟨q | p, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
      · refine Or.inr ?_; show (cV₂.bdy p).val ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary s.M
        change cδ.bdy p ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary s.M
        rw [shrinkCollar_bdy, hcM]; exact p.2
    · rintro (⟨q, rfl⟩ | hvb)
      · exact ⟨.inl q, rfl⟩
      · refine ⟨.inr ⟨v.val, hvb⟩, CutHi.ext D_rev ?_⟩
        change cδ.bdy ⟨v.val, hvb⟩ = v.val; rw [shrinkCollar_bdy, hcM]
  have hrb_s' : RelBordantPos s' ⟨s.M, f', hf', hA'⟩ := by
    refine relBordantPos_mk (N₁ := S) (N₂ := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M)) (V := V)
      (fun v ↦ ⟨f' v.val, hV_A v⟩) ((hf'.comp (CutHi.continuous_val D_rev)).subtype_mk _)
      (CutHi.collar D_rev.flip) cM cV hM'_bdy hMr hV_bdy
      (fun q ↦ by change f' ((CutHi.collar D_rev.flip).bdy q).val = f' ((CutHi.collar D_rev).bdy q).val; rw [hS_bdyEq q])
      (fun p ↦ by change f' (cM.bdy p) = f' (cδ.bdy p); rw [shrinkCollar_bdy]) ?_
    -- Split `(M' ⊕ M) ∪_{S ⊕ ∂M} V` into `M ∪_{∂M} (M' ∪_S V) ≃ M ∪_{∂M} M`, which is null-bordant!
    change gluedClosedClass ((CutHi.collar D_rev.flip).sum cM) cV
        (range_sum_bdy_eq (CutHi.collar D_rev.flip) cM hM'_bdy hMr) hV_bdy
        (Sum.elim (f' ∘ CutHi.val) f') (f' ∘ CutHi.val)
        ((hf'.comp (CutHi.continuous_val D_rev.flip)).sumElim hf') (hf'.comp (CutHi.continuous_val D_rev)) _ = 0
    rw [glued_split_eq (CutHi.collar D_rev.flip) cM cV hM'_bdy hMr hV_bdy
      (f' ∘ CutHi.val) f' (f' ∘ CutHi.val) (hf'.comp (CutHi.continuous_val D_rev.flip)) hf'
      (hf'.comp (CutHi.continuous_val D_rev))
      (fun q ↦ by change f' ((CutHi.collar D_rev.flip).bdy q).val = f' ((CutHi.collar D_rev).bdy q).val; rw [hS_bdyEq q])
      (fun p ↦ by change f' (cM.bdy p) = f' (cδ.bdy p); rw [shrinkCollar_bdy])]
    let hclA : IsClosed (Set.range (CutHi.collar D_rev.flip).bdy) :=
      hM'_bdy ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
    let hclW₁ : IsClosed (Set.range cV.splitSumLeft.bdy) := (isCompact_range cV.splitSumLeft.continuous_bdy).isClosed
    let D₁ := splitGluingFirst (CutHi.collar D_rev.flip) cV hclA hclW₁
    let Φ_id := gluedIdDiffeo_right (CutHi.collar D_rev.flip) cV.splitSumLeft (CutHi.collar D_rev)
      hclA hclW₁ (isCompact_range (CutHi.collar D_rev).continuous_bdy).isClosed (fun _ ↦ rfl)
    let Φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) D₁.GluedManifold s.M ∞ :=
      Φ_id.trans (twoSidedCutDiffeo D_rev)
    have hΦ_f : ∀ u : D₁.GluedManifold, D₁.liftMap (f' ∘ CutHi.val) (f' ∘ CutHi.val) (fun q ↦ congrArg f' (hS_bdyEq q)) u = f' (Φ u) :=
      fun u ↦ Quotient.inductionOn' u fun | .inl _ => rfl | .inr _ => rfl
    have hdR : Disjoint cV.splitSumRight.target (Set.range D₁.c₂.bdy) :=
      cV.disjoint_splitSum.symm.mono_right (range_bdy_subset_target cV.splitSumLeft)
    have hΦ_bdy : ∀ p, Φ ((D₁.pushCollarRight cV.splitSumRight hdR).bdy p) = cM.bdy p :=
      fun p ↦ by change (cV₂.bdy p).val = cM.bdy p; change cδ.bdy p = cM.bdy p; exact shrinkCollar_bdy cM δ hδ0 _ p
    refine (gluedClosedClass_symm cM _ hMr _ f' _ hf' _ _).trans
      ((gluedClosedClass_reparam_left (Diffeomorph.refl (𝓡 d) _ ∞) Φ
        (D₁.pushCollarRight cV.splitSumRight hdR) cM _ hMr cM cM hMr hMr hΦ_bdy (fun _ ↦ rfl)
        _ f' f' _ hf' hf' _ (fun _ ↦ rfl) hΦ_f).trans
        (double_nullBordant_anyCollars cM cM hMr hMr rfl f' hf'))
  exact ⟨s', relBordantPos_trans hrb_s' hhom, fun w hC ↦ hM'_notK₁ w (Or.inl hC)⟩

end UniversalCut

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
