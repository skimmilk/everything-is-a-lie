/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.RelativeBordismCore

/-!
# Cutting a Manifold Along a Two-Sided Smooth Collar

Given a smooth `(d + 1)`-manifold with boundary `P` and a two-sided smooth collar embedding
`ψ : S × (0, 2) ≃ₘ^∞ U ⊆ int(P)` separating `P` into two closed halves `P_lo` (`t ≤ 1`) and
`P_hi` (`1 ≤ t`), constructs:

1. `TwoSidedCollarData.flip`: involution swapping `P_lo` and `P_hi` via `t ↦ 2 - t`.
2. `CutHi D` (and `CutLo D := CutHi D.flip`): smooth `(d + 1)`-manifold with boundary structure on
   each half, explicit boundary collar `CutHi.collar : BoundaryCollar (𝓡 d) ∞ S (CutHi D)`, and
   boundary characterization `CutHi.boundary_eq`.
3. `twoSidedCutDiffeo D`: smooth diffeomorphism `CutLo D ∪_S CutHi D ≃ₘ^∞ P`.
4. `BoundaryCollar.shrink` and `CutLo.liftBdyCollar`: shrinking a boundary collar of `P` into an
   open neighborhood of `∂P` disjoint from `P_hi ∪ U`, and lifting it into `CutLo D`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Two-Sided Collar Data and Symmetry Flip -/

section TwoSidedData

variable {d : ℕ} {S P : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
  [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]

/-- Smooth two-sided collar embedding `ψ : S × (0, 2) ≃ₘ^∞ U ⊆ int(P)` separating `P` into two
closed halves `P_lo` and `P_hi` along the hypersurface `t = 1`. -/
structure TwoSidedCollarData (d : ℕ) (S P : Type)
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
    [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P] where
  U : Opens P
  U_disj_bdy : Disjoint (U : Set P) (((𝓡 d).prod (𝓡∂ 1)).boundary P)
  ψ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (seamOpen S) U ∞
  P_lo : Set P
  P_hi : Set P
  isClosed_lo : IsClosed P_lo
  isClosed_hi : IsClosed P_hi
  union_eq : P_lo ∪ P_hi = Set.univ
  mem_lo_iff : ∀ p : seamOpen S, (ψ p).1 ∈ P_lo ↔ p.1.2.1 0 ≤ 1
  mem_hi_iff : ∀ p : seamOpen S, (ψ p).1 ∈ P_hi ↔ 1 ≤ p.1.2.1 0
  inter_eq : P_lo ∩ P_hi = Set.range (fun x : S ↦ (ψ ⟨(x, mkHalfClamped 1), by change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩).1)

/-- Smooth involution `(x, t) ↦ (x, 2 - t)` on `seamOpen S`. -/
def seamFlipDiffeo (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S] :
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (seamOpen S) (seamOpen S) ∞ where
  toEquiv :=
    { toFun := fun p ↦ ⟨(p.1.1, mkHalfClamped (2 - p.1.2.1 0)), by
        have h : 0 < p.1.2.1 0 ∧ p.1.2.1 0 < 2 := p.2
        change 0 < (mkHalfClamped (2 - p.1.2.1 0)).1 0 ∧ (mkHalfClamped (2 - p.1.2.1 0)).1 0 < 2
        rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩⟩
      invFun := fun p ↦ ⟨(p.1.1, mkHalfClamped (2 - p.1.2.1 0)), by
        have h : 0 < p.1.2.1 0 ∧ p.1.2.1 0 < 2 := p.2
        change 0 < (mkHalfClamped (2 - p.1.2.1 0)).1 0 ∧ (mkHalfClamped (2 - p.1.2.1 0)).1 0 < 2
        rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩⟩
      left_inv := fun ⟨⟨x, t⟩, ht⟩ ↦ Subtype.ext (Prod.ext rfl (by
        have h : 0 < t.1 0 ∧ t.1 0 < 2 := ht
        ext i; rw [Subsingleton.elim i 0]
        simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ 2 - t.1 0),
          max_eq_left (by linarith : (0 : ℝ) ≤ 2 - (2 - t.1 0))]; ring))
      right_inv := fun ⟨⟨x, t⟩, ht⟩ ↦ Subtype.ext (Prod.ext rfl (by
        have h : 0 < t.1 0 ∧ t.1 0 < 2 := ht
        ext i; rw [Subsingleton.elim i 0]
        simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ 2 - t.1 0),
          max_eq_left (by linarith : (0 : ℝ) ≤ 2 - (2 - t.1 0))]; ring)) }
  contMDiff_toFun := contMDiff_seamFlip (d := d) S
  contMDiff_invFun := contMDiff_seamFlip (d := d) S

/-- Swap the two halves `P_lo` and `P_hi` by flipping the seam coordinate `t ↦ 2 - t`. -/
def TwoSidedCollarData.flip (D : TwoSidedCollarData d S P) : TwoSidedCollarData d S P where
  U := D.U; U_disj_bdy := D.U_disj_bdy; ψ := (seamFlipDiffeo (d := d) S).trans D.ψ
  P_lo := D.P_hi; P_hi := D.P_lo; isClosed_lo := D.isClosed_hi; isClosed_hi := D.isClosed_lo
  union_eq := Set.union_comm D.P_lo D.P_hi ▸ D.union_eq
  mem_lo_iff := fun p ↦ by
    have h := D.mem_hi_iff (seamFlipDiffeo (d := d) S p); have hp : 0 < p.1.2.1 0 ∧ p.1.2.1 0 < 2 := p.2
    have hval : ((seamFlipDiffeo (d := d) S p).1.2).1 0 = 2 - p.1.2.1 0 := by
      change (mkHalfClamped (2 - p.1.2.1 0)).1 0 = _; rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]
    rw [hval] at h; exact h.trans ⟨by intro; linarith, by intro; linarith⟩
  mem_hi_iff := fun p ↦ by
    have h := D.mem_lo_iff (seamFlipDiffeo (d := d) S p); have hp : 0 < p.1.2.1 0 ∧ p.1.2.1 0 < 2 := p.2
    have hval : ((seamFlipDiffeo (d := d) S p).1.2).1 0 = 2 - p.1.2.1 0 := by
      change (mkHalfClamped (2 - p.1.2.1 0)).1 0 = _; rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]
    rw [hval] at h; exact h.trans ⟨by intro; linarith, by intro; linarith⟩
  inter_eq := by
    rw [Set.inter_comm, D.inter_eq]; ext w; constructor
    · rintro ⟨x, rfl⟩; refine ⟨x, congrArg (fun p ↦ (D.ψ p).1) (Subtype.ext (Prod.ext rfl ?_))⟩
      ext i; rw [Subsingleton.elim i 0]; simp [seamFlipDiffeo]; norm_num
    · rintro ⟨x, rfl⟩; refine ⟨x, congrArg (fun p ↦ (D.ψ p).1) (Subtype.ext (Prod.ext rfl ?_))⟩
      ext i; rw [Subsingleton.elim i 0]; simp [seamFlipDiffeo]; norm_num

end TwoSidedData

/-! ### 2. Smooth Manifold-with-Boundary Structure on `CutHi D` (and `CutLo D`) -/

section CutSideManifold

variable {d : ℕ} {S P : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
  [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]

/-- Wrapper type for the high half `P_hi` of a two-sided collar cut. -/
structure CutHi (D : TwoSidedCollarData d S P) where
  val : P
  mem : val ∈ D.P_hi

/-- Wrapper type for the low half `P_lo` of a two-sided collar cut, defined via `D.flip`. -/
abbrev CutLo (D : TwoSidedCollarData d S P) : Type := CutHi D.flip

namespace CutHi

variable (D : TwoSidedCollarData d S P)

lemma ext {a b : CutHi D} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl

instance : TopologicalSpace (CutHi D) := TopologicalSpace.induced CutHi.val inferInstance

lemma continuous_val : Continuous (CutHi.val (D := D)) := continuous_induced_dom
lemma isInducing_val : Topology.IsInducing (CutHi.val (D := D)) := ⟨rfl⟩
lemma isEmbedding_val : Topology.IsEmbedding (CutHi.val (D := D)) := ⟨isInducing_val D, fun _ _ h ↦ ext D h⟩

instance [T2Space P] : T2Space (CutHi D) := (isEmbedding_val D).t2Space

instance [CompactSpace P] : CompactSpace (CutHi D) := by
  let heq : CutHi D ≃ₜ ↥D.P_hi :=
    { toFun := fun x ↦ ⟨x.val, x.mem⟩, invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_val D).subtype_mk _
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  have : CompactSpace ↥D.P_hi := isCompact_iff_compactSpace.mp D.isClosed_hi.isCompact
  exact heq.symm.compactSpace

/-- Shift `(x, s) ∈ collarOpen S` into `seamOpen S` via `s ↦ 1 + s`. -/
def shiftToSeam (p : collarOpen S) : seamOpen S :=
  ⟨(p.1.1, mkHalfClamped (1 + p.1.2.1 0)), by
    have hlt : p.1.2.1 0 < 1 := p.2; have hnn := p.1.2.2
    change 0 < (mkHalfClamped (1 + p.1.2.1 0)).1 0 ∧ (mkHalfClamped (1 + p.1.2.1 0)).1 0 < 2
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩⟩

lemma contMDiff_shiftToSeam :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (shiftToSeam (S := S)) := by
  rw [BoundaryCollar.contMDiff_opens_iff]
  have h1 : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun p : collarOpen S ↦ 1 + p.1.2.1 0) :=
    contMDiff_const.add (contMDiff_halfCoord.comp (contMDiff_snd.comp contMDiff_subtype_val))
  exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
    (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped h1.contMDiffOn fun p _ ↦ by linarith [p.1.2.2]))

/-- Embedding `collarOpen S → CutHi D` given by `ψ(x, 1 + s)`. -/
def collarFun (p : collarOpen S) : CutHi D :=
  ⟨(D.ψ (shiftToSeam p)).1, (D.mem_hi_iff _).mpr (by
    change 1 ≤ (mkHalfClamped (1 + p.1.2.1 0)).1 0
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith [p.1.2.2])]; linarith [p.1.2.2])⟩

lemma collarFun_mem_U (p : collarOpen S) : (collarFun D p).val ∈ D.U := (D.ψ (shiftToSeam p)).2

/-- Collar open neighborhood `{w : CutHi D | w.val ∈ D.U}`. -/
def collarTargetOpen : Opens (CutHi D) :=
  ⟨CutHi.val ⁻¹' (D.U : Set P), D.U.isOpen.preimage (continuous_val D)⟩

lemma collarFun_mem_targetOpen (p : collarOpen S) : collarFun D p ∈ collarTargetOpen D := collarFun_mem_U D p

/-- Inverse of `collarFun` on `collarTargetOpen D`. -/
def collarInvFun (w : collarTargetOpen D) : collarOpen S :=
  let q := D.ψ.symm ⟨w.1.val, w.2⟩
  ⟨(q.1.1, mkHalfClamped (q.1.2.1 0 - 1)), by
    have hge : 1 ≤ q.1.2.1 0 := (D.mem_hi_iff q).mp (by
      have h := D.ψ.apply_symm_apply ⟨w.1.val, w.2⟩; exact (congrArg Subtype.val h).symm ▸ w.1.mem)
    have hlt : q.1.2.1 0 < 2 := q.2.2
    change (mkHalfClamped (q.1.2.1 0 - 1)).1 0 < 1
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; linarith⟩

lemma collarInv_left (p : collarOpen S) :
    collarInvFun D ⟨collarFun D p, collarFun_mem_U D p⟩ = p := by
  apply Subtype.ext
  have hq : D.ψ.symm ⟨(collarFun D p).val, collarFun_mem_U D p⟩ = shiftToSeam p :=
    D.ψ.symm_apply_apply (shiftToSeam p)
  simp only [collarInvFun, hq]; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
  have hnn := p.1.2.2
  change (mkHalfClamped ((mkHalfClamped (1 + p.1.2.1 0)).1 0 - 1)).1 0 = p.1.2.1 0
  simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ 1 + p.1.2.1 0),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 + p.1.2.1 0 - 1)]; ring

lemma collarInv_right (w : collarTargetOpen D) : collarFun D (collarInvFun D w) = w.1 := by
  apply ext
  set q := D.ψ.symm ⟨w.1.val, w.2⟩
  have hge : 1 ≤ q.1.2.1 0 := (D.mem_hi_iff q).mp (by
    have h := D.ψ.apply_symm_apply ⟨w.1.val, w.2⟩; exact (congrArg Subtype.val h).symm ▸ w.1.mem)
  have hs : shiftToSeam (collarInvFun D w) = q := by
    apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
    change (mkHalfClamped (1 + (mkHalfClamped (q.1.2.1 0 - 1)).1 0)).1 0 = q.1.2.1 0
    simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ q.1.2.1 0 - 1),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 + (q.1.2.1 0 - 1))]; ring
  change (D.ψ (shiftToSeam (collarInvFun D w))).1 = w.1.val
  rw [hs]; exact congrArg Subtype.val (D.ψ.apply_symm_apply ⟨w.1.val, w.2⟩)

/-- Homeomorphism `collarOpen S ≃ₜ collarTargetOpen D`. -/
def collarHomeo : collarOpen S ≃ₜ collarTargetOpen D where
  toFun p := ⟨collarFun D p, collarFun_mem_U D p⟩
  invFun := collarInvFun D
  left_inv := collarInv_left D
  right_inv w := Subtype.ext (collarInv_right D w)
  continuous_toFun :=
    ((continuous_induced_rng.mpr (continuous_subtype_val.comp
      (D.ψ.continuous.comp (contMDiff_shiftToSeam (d := d) (S := S)).continuous)) : Continuous (collarFun D)).subtype_mk _)
  continuous_invFun := by
    have hq : Continuous (fun w : collarTargetOpen D ↦ D.ψ.symm ⟨w.1.val, w.2⟩) :=
      D.ψ.symm.continuous.comp ((continuous_val D).comp continuous_subtype_val |>.subtype_mk _)
    exact ((continuous_fst.comp (continuous_subtype_val.comp hq)).prodMk
      (continuous_mkHalfClamped.comp ((continuous_halfCoord.comp (continuous_snd.comp (continuous_subtype_val.comp hq))).sub continuous_const))).subtype_mk _

lemma mem_hi_of_notMem_lo {x : P} (hx : x ∉ D.P_lo) : x ∈ D.P_hi :=
  ((Set.ext_iff.mp D.union_eq x).mpr trivial).resolve_left hx

/-- Collar chart on `CutHi D` induced by a chart `e` of `S`. -/
def collarChart (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d))) :
    OpenPartialHomeomorph (CutHi D) (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) where
  toFun w := if hw : w ∈ collarTargetOpen D then (e ((collarHomeo D).symm ⟨w, hw⟩).1.1, ((collarHomeo D).symm ⟨w, hw⟩).1.2)
    else (0, 0)
  invFun y :=
    if hy : y.1 ∈ e.target ∧ (e.symm y.1, y.2) ∈ collarOpen S then collarFun D ⟨(e.symm y.1, y.2), hy.2⟩
    else ⟨(D.ψ ⟨(e.symm y.1, mkHalfClamped 1), by change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩).1,
      (D.mem_hi_iff _).mpr (by change 1 ≤ (mkHalfClamped 1).1 0; simp [mkHalfClamped_val_zero])⟩
  source := {w : CutHi D | ∃ hw : w ∈ collarTargetOpen D, ((collarHomeo D).symm ⟨w, hw⟩).1.1 ∈ e.source}
  target := {y | y.1 ∈ e.target ∧ (e.symm y.1, y.2) ∈ collarOpen S}
  map_source' w := fun ⟨hw, he⟩ ↦ by
    change ((if hw : w ∈ collarTargetOpen D then
      (e ((collarHomeo D).symm ⟨w, hw⟩).1.1, ((collarHomeo D).symm ⟨w, hw⟩).1.2) else (0, 0)) :
      ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)).1 ∈ e.target ∧ _
    rw [dif_pos hw]
    exact ⟨e.map_source he, by rw [e.left_inv he]; exact ((collarHomeo D).symm ⟨w, hw⟩).2⟩
  map_target' y hy := by
    have hy' : y.1 ∈ e.target ∧ (e.symm y.1, y.2) ∈ collarOpen S := hy
    change ∃ hw : (if hy : y.1 ∈ e.target ∧ (e.symm y.1, y.2) ∈ collarOpen S then _ else _) ∈ collarTargetOpen D, _
    rw [dif_pos hy']
    refine ⟨collarFun_mem_targetOpen D _, ?_⟩
    rw [show (collarHomeo D).symm ⟨collarFun D _, collarFun_mem_targetOpen D _⟩ = ⟨(e.symm y.1, y.2), hy'.2⟩ from collarInv_left D _]
    exact e.map_target hy'.1
  left_inv' w := fun ⟨hw, he⟩ ↦ by
    have hm : (e ((collarHomeo D).symm ⟨w, hw⟩).1.1, ((collarHomeo D).symm ⟨w, hw⟩).1.2).1 ∈ e.target ∧
        (e.symm (e ((collarHomeo D).symm ⟨w, hw⟩).1.1), ((collarHomeo D).symm ⟨w, hw⟩).1.2) ∈ collarOpen S :=
      ⟨e.map_source he, by rw [e.left_inv he]; exact ((collarHomeo D).symm ⟨w, hw⟩).2⟩
    change (if hy : _ then _ else _) = w
    rw [dif_pos hw, dif_pos hm]
    have hp : (⟨(e.symm (e ((collarHomeo D).symm ⟨w, hw⟩).1.1), ((collarHomeo D).symm ⟨w, hw⟩).1.2), hm.2⟩ : collarOpen S) =
        (collarHomeo D).symm ⟨w, hw⟩ := Subtype.ext (Prod.ext (e.left_inv he) rfl)
    rw [hp]; exact collarInv_right D ⟨w, hw⟩
  right_inv' y hy := by
    have hy' : y.1 ∈ e.target ∧ (e.symm y.1, y.2) ∈ collarOpen S := hy
    change (if hw : _ then _ else _) = y
    rw [dif_pos hy', dif_pos (collarFun_mem_targetOpen D _)]
    rw [show (collarHomeo D).symm ⟨collarFun D _, collarFun_mem_targetOpen D _⟩ = ⟨(e.symm y.1, y.2), hy'.2⟩ from collarInv_left D _]
    exact Prod.ext (e.right_inv hy'.1) rfl
  open_source := by
    have hpre : {w : CutHi D | ∃ hw : w ∈ collarTargetOpen D, ((collarHomeo D).symm ⟨w, hw⟩).1.1 ∈ e.source} =
        Subtype.val '' (((collarHomeo D).symm ⁻¹' {p : collarOpen S | p.1.1 ∈ e.source})) := by
      ext w; simp only [mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨hw, he⟩ ↦ ⟨w, hw, he, rfl⟩, fun ⟨_, hw, he, hEq⟩ ↦ hEq ▸ ⟨hw, he⟩⟩
    rw [hpre]
    exact (collarTargetOpen D).isOpen.isOpenMap_subtype_val _
      ((e.open_source.preimage (continuous_fst.comp continuous_subtype_val)).preimage (collarHomeo D).symm.continuous)
  open_target := (e.open_target.preimage continuous_fst).inter
    ((continuous_halfCoord.comp continuous_snd).isOpen_preimage _ isOpen_Iio)
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : {w : CutHi D | ∃ hw : w ∈ collarTargetOpen D, ((collarHomeo D).symm ⟨w, hw⟩).1.1 ∈ e.source} →
        collarTargetOpen D := fun w ↦ ⟨w.1, w.2.1⟩
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    have h1 : Continuous (fun w : {w : CutHi D | ∃ hw : w ∈ collarTargetOpen D, ((collarHomeo D).symm ⟨w, hw⟩).1.1 ∈ e.source} ↦
        (e ((collarHomeo D).symm (g w)).1.1, ((collarHomeo D).symm (g w)).1.2)) :=
      (e.continuousOn_toFun.comp_continuous (continuous_fst.comp (continuous_subtype_val.comp ((collarHomeo D).symm.continuous.comp hg)))
        fun w ↦ w.2.2).prodMk (continuous_snd.comp (continuous_subtype_val.comp ((collarHomeo D).symm.continuous.comp hg)))
    exact h1.congr fun w ↦ by change _ = (if hw : _ then _ else _); rw [dif_pos w.2.1]
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun y : {y : ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1) |
        y.1 ∈ e.target ∧ (e.symm y.1, y.2) ∈ collarOpen S} ↦ collarFun D ⟨(e.symm y.1.1, y.1.2), y.2.2⟩) :=
      (continuous_subtype_val.comp (collarHomeo D).continuous).comp
        (((e.continuousOn_invFun.comp_continuous (continuous_fst.comp continuous_subtype_val) fun y ↦ y.2.1).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact h1.congr fun y ↦ by
      have hy' : y.1.1 ∈ e.target ∧ (e.symm y.1.1, y.1.2) ∈ collarOpen S := y.2
      change _ = (if hy : y.1.1 ∈ e.target ∧ (e.symm y.1.1, y.1.2) ∈ collarOpen S then _ else _)
      rw [dif_pos hy']

/-- Ambient chart on `CutHi D` obtained by restricting a chart `e` of `P` to `P_loᶜ`. -/
def intChart (w₀ : CutHi D) (e : OpenPartialHomeomorph P (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))) :
    OpenPartialHomeomorph (CutHi D) (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) where
  toFun w := e w.val
  invFun y := if hy : y ∈ e.target ∧ e.symm y ∈ D.P_loᶜ then ⟨e.symm y, mem_hi_of_notMem_lo D hy.2⟩ else w₀
  source := {w : CutHi D | w.val ∈ e.source ∩ D.P_loᶜ}
  target := e.target ∩ e.symm ⁻¹' D.P_loᶜ
  map_source' w hw := ⟨e.map_source hw.1, by simp only [mem_preimage, e.left_inv hw.1]; exact hw.2⟩
  map_target' y hy := by
    have hy' : y ∈ e.target ∧ e.symm y ∈ D.P_loᶜ := hy
    change (if hy : y ∈ e.target ∧ e.symm y ∈ D.P_loᶜ then (⟨e.symm y, _⟩ : CutHi D) else w₀).val ∈ (e.source ∩ D.P_loᶜ : Set P)
    rw [dif_pos hy']; exact ⟨e.map_target hy'.1, hy'.2⟩
  left_inv' w hw := by
    have h1 : e w.val ∈ e.target ∧ e.symm (e w.val) ∈ D.P_loᶜ := ⟨e.map_source hw.1, by rw [e.left_inv hw.1]; exact hw.2⟩
    apply ext; rw [dif_pos h1]; exact e.left_inv hw.1
  right_inv' y hy := by
    have hy' : y ∈ e.target ∧ e.symm y ∈ D.P_loᶜ := hy
    change e (if hy : _ then (⟨e.symm y, _⟩ : CutHi D) else w₀).val = y; rw [dif_pos hy']; exact e.right_inv hy'.1
  open_source := (e.open_source.inter D.isClosed_lo.isOpen_compl).preimage (continuous_val D)
  open_target := e.continuousOn_invFun.isOpen_inter_preimage e.open_target D.isClosed_lo.isOpen_compl
  continuousOn_toFun := e.continuousOn_toFun.comp (continuous_val D).continuousOn fun _ hw ↦ hw.1
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    refine (e.continuousOn_invFun.comp_continuous continuous_subtype_val fun y ↦ y.2.1).congr fun y ↦ ?_
    have hy' : y.1 ∈ e.target ∧ e.symm y.1 ∈ D.P_loᶜ := y.2
    change e.symm y.1 = (if hy : y.1 ∈ e.target ∧ e.symm y.1 ∈ D.P_loᶜ then (⟨e.symm y.1, _⟩ : CutHi D) else w₀).val
    rw [dif_pos hy']

/-- Atlas on `CutHi D` consisting of collar charts and ambient interior charts. -/
instance chartedSpaceCutHi :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) (CutHi D) where
  atlas :=
    {c | ∃ e ∈ atlas (EuclideanSpace ℝ (Fin d)) S, c = collarChart D e} ∪
    {c | ∃ w₀ : CutHi D, ∃ e ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P, c = intChart D w₀ e}
  chartAt w :=
    if hw : w.val ∈ D.U then collarChart D (chartAt (EuclideanSpace ℝ (Fin d)) ((collarHomeo D).symm ⟨w, hw⟩).1.1)
    else intChart D w (chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) w.val)
  mem_chart_source w := by
    by_cases hw : w.val ∈ D.U
    · rw [dif_pos hw]; exact ⟨hw, mem_chart_source _ _⟩
    · rw [dif_neg hw]; refine ⟨mem_chart_source _ w.val, fun hlo ↦ ?_⟩
      have hint : w.val ∈ D.P_lo ∩ D.P_hi := ⟨hlo, w.mem⟩
      rw [D.inter_eq] at hint; rcases hint with ⟨x, hx⟩; exact hw (hx ▸ (D.ψ _).2)
  chart_mem_atlas w := by
    by_cases hw : w.val ∈ D.U
    · rw [dif_pos hw]; exact Or.inl ⟨_, chart_mem_atlas _ _, rfl⟩
    · rw [dif_neg hw]; exact Or.inr ⟨w, _, chart_mem_atlas _ _, rfl⟩

private lemma collarChart_apply {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d))} {w : CutHi D}
    (hw : w ∈ collarTargetOpen D) :
    collarChart D e w = (e ((collarHomeo D).symm ⟨w, hw⟩).1.1, ((collarHomeo D).symm ⟨w, hw⟩).1.2) :=
  dif_pos hw

private lemma collarChart_symm_apply {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d))}
    {y : ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)}
    (hy : y.1 ∈ e.target ∧ (e.symm y.1, y.2) ∈ collarOpen S) :
    (collarChart D e).symm y = collarFun D ⟨(e.symm y.1, y.2), hy.2⟩ :=
  dif_pos hy

private lemma intChart_symm_apply (w₀ : CutHi D)
    {e : OpenPartialHomeomorph P (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    {y : ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)}
    (hy : y ∈ e.target ∧ e.symm y ∈ D.P_loᶜ) :
    (intChart D w₀ e).symm y = ⟨e.symm y, mem_hi_of_notMem_lo D hy.2⟩ :=
  dif_pos hy

private lemma contDiff_affineShift1D (a : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦
      (x.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ a + x.2 0))) :=
  contDiff_fst.prodMk ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_const.add
      (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).comp contDiff_snd)))

private lemma contDiffOn_collar_int (w₀ : CutHi D)
    {e₁ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d))} (he₁ : e₁ ∈ atlas _ S)
    {e₂ : OpenPartialHomeomorph P (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))} (he₂ : e₂ ∈ atlas _ P) :
    ContDiffOn ℝ ∞ (((𝓡 d).prod (𝓡∂ 1)) ∘ ((collarChart D e₁).symm ≫ₕ intChart D w₀ e₂) ∘ ((𝓡 d).prod (𝓡∂ 1)).symm)
      (((𝓡 d).prod (𝓡∂ 1)).symm ⁻¹' ((collarChart D e₁).symm ≫ₕ intChart D w₀ e₂).source ∩ range ((𝓡 d).prod (𝓡∂ 1))) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let f : S × EuclideanHalfSpace 1 → P := fun p ↦ if hp : p ∈ seamOpen S then (D.ψ ⟨p, hp⟩).1 else w₀.val
  have hf : ContMDiffOn J J ∞ f (seamOpen S) := fun p hp ↦ by
    have hat : ContMDiffAt J J ∞ f p := by
      rw [← contMDiffAt_subtype_iff (U := seamOpen S) (x := ⟨p, hp⟩)]
      exact (contMDiff_subtype_val.comp D.ψ.contMDiff ⟨p, hp⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [f, dif_pos q.2])
    exact hat.contMDiffWithinAt
  let eProd : OpenPartialHomeomorph (S × EuclideanHalfSpace 1) (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
    e₁.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let s : Set (S × EuclideanHalfSpace 1) := eProd.source ∩ (seamOpen S : Set _) ∩ f ⁻¹' e₂.source
  have hcd : ContDiffOn ℝ ∞ (e₂.extend J ∘ f ∘ (eProd.extend J).symm) (eProd.extend J '' s) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := f) (e := eProd) (e' := e₂)
      (IsManifold.subset_maximalAtlas (mem_image2_of_mem he₁ (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))))
      (IsManifold.subset_maximalAtlas he₂) (inter_subset_left.trans inter_subset_left) (fun _ hp ↦ hp.2)).mp
      (hf.mono (inter_subset_left.trans inter_subset_right))
  refine (hcd.comp (contDiff_affineShift1D (d := d) 1).contDiffOn fun x hx ↦ ?_).congr fun x hx ↦ ?_
  · rcases hx with ⟨⟨hx1, hx2⟩, hxr⟩
    have hx1' : (J.symm x).1 ∈ e₁.target ∧ (e₁.symm (J.symm x).1, (J.symm x).2) ∈ collarOpen S := hx1
    have hx_eq : J (J.symm x) = x := J.right_inv (J.range_eq_target ▸ hxr)
    have hx2eq : (J.symm x).2.1 0 = x.2 0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦ v.2 0) hx_eq
    have hnn := (J.symm x).2.2
    have hseam : (e₁.symm (J.symm x).1, mkHalfClamped (1 + (J.symm x).2.1 0)) ∈ seamOpen S :=
      (shiftToSeam ⟨(e₁.symm (J.symm x).1, (J.symm x).2), hx1'.2⟩).2
    have hfe2 : f (e₁.symm (J.symm x).1, mkHalfClamped (1 + (J.symm x).2.1 0)) ∈ e₂.source := by
      simp only [f, dif_pos hseam]
      have hw : ((collarChart D e₁).symm (J.symm x)).val ∈ e₂.source := hx2.1
      rw [collarChart_symm_apply D hx1'] at hw; exact hw
    refine ⟨(e₁.symm (J.symm x).1, mkHalfClamped (1 + (J.symm x).2.1 0)), ⟨⟨⟨e₁.map_target hx1'.1, mem_univ _⟩, hseam⟩, hfe2⟩, ?_⟩
    ext1
    · change e₁ (e₁.symm (J.symm x).1) = x.1; rw [e₁.right_inv hx1'.1]; exact congrArg Prod.fst hx_eq
    · ext i; rw [Subsingleton.elim i 0]
      change (mkHalfClamped (1 + (J.symm x).2.1 0)).1 0 = 1 + x.2 0
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith), hx2eq]
  · rcases hx with ⟨⟨hx1, _⟩, hxr⟩
    have hx1' : (J.symm x).1 ∈ e₁.target ∧ (e₁.symm (J.symm x).1, (J.symm x).2) ∈ collarOpen S := hx1
    have hx_eq : J (J.symm x) = x := J.right_inv (J.range_eq_target ▸ hxr)
    have hx2eq : (J.symm x).2.1 0 = x.2 0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦ v.2 0) hx_eq
    have hshift : (eProd.extend J).symm (x.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + x.2 0)) =
        (e₁.symm (J.symm x).1, mkHalfClamped (1 + (J.symm x).2.1 0)) := by
      ext1; · rfl
      · ext i; rw [Subsingleton.elim i 0]; change max (1 + x.2 0) 0 = max (1 + (J.symm x).2.1 0) 0; rw [hx2eq]
    have hseam : (e₁.symm (J.symm x).1, mkHalfClamped (1 + (J.symm x).2.1 0)) ∈ seamOpen S :=
      (shiftToSeam ⟨(e₁.symm (J.symm x).1, (J.symm x).2), hx1'.2⟩).2
    change J (e₂ ((collarChart D e₁).symm (J.symm x)).val) = e₂.extend J (f ((eProd.extend J).symm _))
    rw [collarChart_symm_apply D hx1', hshift]; simp only [f, dif_pos hseam]; rfl

private lemma contDiffOn_int_collar (w₀ : CutHi D)
    {e₁ : OpenPartialHomeomorph P (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))} (he₁ : e₁ ∈ atlas _ P)
    {e₂ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d))} (he₂ : e₂ ∈ atlas _ S) :
    ContDiffOn ℝ ∞ (((𝓡 d).prod (𝓡∂ 1)) ∘ ((intChart D w₀ e₁).symm ≫ₕ collarChart D e₂) ∘ ((𝓡 d).prod (𝓡∂ 1)).symm)
      (((𝓡 d).prod (𝓡∂ 1)).symm ⁻¹' ((intChart D w₀ e₁).symm ≫ₕ collarChart D e₂).source ∩ range ((𝓡 d).prod (𝓡∂ 1))) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  by_cases hne : (((intChart D w₀ e₁).symm ≫ₕ collarChart D e₂).source).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀' : y₀ ∈ e₁.target ∧ e₁.symm y₀ ∈ D.P_loᶜ := hy₀.1
    have hw₀U : e₁.symm y₀ ∈ D.U := by
      have h : (intChart D w₀ e₁).symm y₀ ∈ collarTargetOpen D := hy₀.2.1
      rw [intChart_symm_apply D w₀ hy₀'] at h; exact h
    let p₀ : S × EuclideanHalfSpace 1 := (D.ψ.symm ⟨e₁.symm y₀, hw₀U⟩).1
    let g : P → S × EuclideanHalfSpace 1 := fun x ↦ if hx : x ∈ D.U then (D.ψ.symm ⟨x, hx⟩).1 else p₀
    have hg : ContMDiffOn J J ∞ g (D.U : Set P) := fun x hx ↦ by
      have hat : ContMDiffAt J J ∞ g x := by
        rw [← contMDiffAt_subtype_iff (U := D.U) (x := ⟨x, hx⟩)]
        exact (contMDiff_subtype_val.comp D.ψ.symm.contMDiff ⟨x, hx⟩).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ by simp [g, dif_pos u.2])
      exact hat.contMDiffWithinAt
    let eProd : OpenPartialHomeomorph (S × EuclideanHalfSpace 1) (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
      e₂.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
    let s : Set P := e₁.source ∩ (D.U : Set P) ∩ g ⁻¹' eProd.source
    have hcd : ContDiffOn ℝ ∞ (eProd.extend J ∘ g ∘ (e₁.extend J).symm) (e₁.extend J '' s) :=
      (contMDiffOn_iff_of_mem_maximalAtlas' (f := g) (e := e₁) (e' := eProd)
        (IsManifold.subset_maximalAtlas he₁)
        (IsManifold.subset_maximalAtlas (mem_image2_of_mem he₂ (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))))
        (inter_subset_left.trans inter_subset_left) (fun _ hx ↦ hx.2)).mp
        (hg.mono (inter_subset_left.trans inter_subset_right))
    refine ((contDiff_affineShift1D (d := d) (-1)).contDiffOn.comp hcd (fun _ _ ↦ mem_univ _)).congr_mono (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rcases hx with ⟨⟨hx1, hx2⟩, hxr⟩
      have hx1' : J.symm x ∈ e₁.target ∧ e₁.symm (J.symm x) ∈ D.P_loᶜ := hx1
      have hxU : e₁.symm (J.symm x) ∈ D.U := by
        have h : (intChart D w₀ e₁).symm (J.symm x) ∈ collarTargetOpen D := hx2.1
        rw [intChart_symm_apply D w₀ hx1'] at h; exact h
      have hge : 1 ≤ (D.ψ.symm ⟨e₁.symm (J.symm x), hxU⟩).1.2.1 0 := (D.mem_hi_iff _).mp (by
        have h := D.ψ.apply_symm_apply ⟨e₁.symm (J.symm x), hxU⟩; exact (congrArg Subtype.val h).symm ▸ mem_hi_of_notMem_lo D hx1'.2)
      change J (collarChart D e₂ ((intChart D w₀ e₁).symm (J.symm x))) = _
      rw [intChart_symm_apply D w₀ hx1', collarChart_apply D (show (⟨e₁.symm (J.symm x), mem_hi_of_notMem_lo D hx1'.2⟩ : CutHi D) ∈ collarTargetOpen D from hxU)]
      have hgval : g ((e₁.extend J).symm x) = (D.ψ.symm ⟨e₁.symm (J.symm x), hxU⟩).1 := by
        change g (e₁.symm (J.symm x)) = _; exact dif_pos hxU
      simp only [Function.comp_apply, hgval]
      refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
      change (mkHalfClamped ((D.ψ.symm ⟨e₁.symm (J.symm x), hxU⟩).1.2.1 0 - 1)).1 0 = -1 + (D.ψ.symm ⟨e₁.symm (J.symm x), hxU⟩).1.2.1 0
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; ring
    · rcases hx with ⟨⟨hx1, hx2⟩, hxr⟩
      have hx1' : J.symm x ∈ e₁.target ∧ e₁.symm (J.symm x) ∈ D.P_loᶜ := hx1
      have hxU : e₁.symm (J.symm x) ∈ D.U := by
        have h : (intChart D w₀ e₁).symm (J.symm x) ∈ collarTargetOpen D := hx2.1
        rw [intChart_symm_apply D w₀ hx1'] at h; exact h
      have hge2 : (D.ψ.symm ⟨e₁.symm (J.symm x), hxU⟩).1.1 ∈ e₂.source := by
        have h : ((collarHomeo D).symm ⟨(intChart D w₀ e₁).symm (J.symm x), hx2.1⟩).1.1 ∈ e₂.source := hx2.2
        have heq : (intChart D w₀ e₁).symm (J.symm x) = ⟨e₁.symm (J.symm x), mem_hi_of_notMem_lo D hx1'.2⟩ :=
          intChart_symm_apply D w₀ hx1'
        simp only [heq] at h; exact h
      refine ⟨e₁.symm (J.symm x), ⟨⟨e₁.map_target hx1'.1, hxU⟩, by simp only [mem_preimage, g, dif_pos hxU]; exact ⟨hge2, mem_univ _⟩⟩, ?_⟩
      change J (e₁ (e₁.symm (J.symm x))) = x; rw [e₁.right_inv hx1'.1, J.right_inv (J.range_eq_target ▸ hxr)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne, preimage_empty, empty_inter]; exact contDiffOn_empty

/-- Smoothness of `CutHi D` as a `C^∞` `(d + 1)`-manifold with boundary. -/
instance isManifoldCutHi : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ (CutHi D) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  have hcompat : ∀ c₁ ∈ atlas _ (CutHi D), ∀ c₂ ∈ atlas _ (CutHi D), c₁.symm ≫ₕ c₂ ∈ contDiffGroupoid ∞ J := by
    rintro _ (⟨e₁, he₁, rfl⟩ | ⟨w₁, e₁, he₁, rfl⟩) _ (⟨e₂, he₂, rfl⟩ | ⟨w₂, e₂, he₂, rfl⟩)
    · have hdir : ∀ (eA eB : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d))),
          eA ∈ atlas _ S → eB ∈ atlas _ S →
          ContDiffOn ℝ ∞ (J ∘ ((collarChart D eA).symm ≫ₕ collarChart D eB) ∘ J.symm)
            (J.symm ⁻¹' ((collarChart D eA).symm ≫ₕ collarChart D eB).source ∩ range J) := fun eA eB hA hB ↦ by
        have h12 := ((contDiffGroupoid ∞ (𝓡 d)).compatible hA hB).1
        have hp : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦ (eB (eA.symm p.1), p.2))
            ((eA.symm ≫ₕ eB).source ×ˢ Set.univ) :=
          (h12.comp contDiff_fst.contDiffOn fun p hp ↦ ⟨hp.1, mem_range_self _⟩).prodMk contDiff_snd.contDiffOn
        refine hp.congr_mono (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · rcases hp with ⟨⟨hp1, _⟩, hpr⟩
          have hp1' : (J.symm p).1 ∈ eA.target ∧ (eA.symm (J.symm p).1, (J.symm p).2) ∈ collarOpen S := hp1
          change J (collarChart D eB ((collarChart D eA).symm (J.symm p))) = _
          rw [collarChart_symm_apply D hp1', collarChart_apply D (collarFun_mem_targetOpen D _)]
          rw [show (collarHomeo D).symm ⟨collarFun D _, collarFun_mem_targetOpen D _⟩ = ⟨(eA.symm (J.symm p).1, (J.symm p).2), hp1'.2⟩ from collarInv_left D _]
          rcases hpr with ⟨⟨a, b⟩, rfl⟩; simp only [ModelWithCorners.left_inv]; rfl
        · rcases hp with ⟨⟨hp1, hp2⟩, _⟩
          have hp1' : (J.symm p).1 ∈ eA.target ∧ (eA.symm (J.symm p).1, (J.symm p).2) ∈ collarOpen S := hp1
          have h2 : ((collarHomeo D).symm ⟨(collarChart D eA).symm (J.symm p), hp2.1⟩).1.1 ∈ eB.source := hp2.2
          have heq : (collarChart D eA).symm (J.symm p) = collarFun D ⟨(eA.symm (J.symm p).1, (J.symm p).2), hp1'.2⟩ :=
            collarChart_symm_apply D hp1'
          simp only [heq] at h2
          rw [show (collarHomeo D).symm ⟨collarFun D _, _⟩ = ⟨(eA.symm (J.symm p).1, (J.symm p).2), hp1'.2⟩ from collarInv_left D _] at h2
          exact ⟨⟨hp1'.1, h2⟩, trivial⟩
      exact ⟨hdir e₁ e₂ he₁ he₂, hdir e₂ e₁ he₂ he₁⟩
    · exact ⟨contDiffOn_collar_int D w₂ he₁ he₂, contDiffOn_int_collar D w₂ he₂ he₁⟩
    · exact ⟨contDiffOn_int_collar D w₁ he₁ he₂, contDiffOn_collar_int D w₁ he₂ he₁⟩
    · have hdir : ∀ (wA wB : CutHi D) (eA eB : OpenPartialHomeomorph P _), eA ∈ atlas _ P → eB ∈ atlas _ P →
          ContDiffOn ℝ ∞ (J ∘ ((intChart D wA eA).symm ≫ₕ intChart D wB eB) ∘ J.symm)
            (J.symm ⁻¹' ((intChart D wA eA).symm ≫ₕ intChart D wB eB).source ∩ range J) := fun wA wB eA eB hA hB ↦ by
        have hAB := ((contDiffGroupoid ∞ J).compatible hA hB).1
        refine hAB.congr_mono (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        · have hy1' : J.symm y ∈ eA.target ∧ eA.symm (J.symm y) ∈ D.P_loᶜ := hy.1.1
          change J (eB ((intChart D wA eA).symm (J.symm y)).val) = J (eB (eA.symm (J.symm y)))
          rw [intChart_symm_apply D wA hy1']
        · have hy1' : J.symm y ∈ eA.target ∧ eA.symm (J.symm y) ∈ D.P_loᶜ := hy.1.1
          have hwB : ((intChart D wA eA).symm (J.symm y)).val ∈ eB.source ∩ D.P_loᶜ := hy.1.2
          rw [intChart_symm_apply D wA hy1'] at hwB; exact ⟨⟨hy1'.1, hwB.1⟩, hy.2⟩
      exact ⟨hdir w₁ w₂ e₁ e₂ he₁ he₂, hdir w₂ w₁ e₂ e₁ he₂ he₁⟩
  have : HasGroupoid (CutHi D) (contDiffGroupoid ∞ J) := ⟨fun {_ _} h1 h2 ↦ hcompat _ h1 _ h2⟩
  exact ⟨⟩

end CutHi
end CutSideManifold
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
