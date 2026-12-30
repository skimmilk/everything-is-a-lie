/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.PiecewiseC1Knots
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1Arcs
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1FaceAreas

/-!
# Intrinsic Embedded Plane Graph and Rotation System of a Generic Piecewise-`C¹` Loop

For EVERY `γ : GenericPiecewiseC1Loop` with `m = γ.numPieces ≥ 1` pieces and `K = γ.crossings.length ≥ 0`
transverse crossings (unifying simple `K = 0` and self-crossing `K ≥ 1` loops with corners):
1. Constructs `γ.toPlaneGraph : EmbeddedPiecewiseC1Graph γ.GraphVertex γ.GraphEdge` directly from
   `γ` with `m + K` vertices (`m` degree-2 corner vertices + `K` degree-4 crossing vertices) and
   `m + 2 K` smooth `C¹` sub-arcs;
2. Proves the exact degree-2 corner rotation (`toPlaneGraph_σ_at_corner`, `toPlaneGraph_φ_at_corner`)
   and exact degree-4 crossing rotation (`toPlaneGraph_σ_at_crossing`);
3. Defines the canonical closed loop walk `γ.canonicalWalk` and proves
   `isClosedCycle_canonicalWalk` and `signedArea_canonicalWalk_eq_curvedSignedArea`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-! ### 1. Intrinsic Embedded Plane Graph `γ.toPlaneGraph` -/

private lemma graphVertexPos_inj : Function.Injective γ.graphVertexPos := by
  intro u v heq
  rcases u with k₁ | v₁ <;> rcases v with k₂ | v₂
  · exact congrArg Sum.inl (γ.corner_injective heq)
  · exfalso
    have hsp := γ.crossings_spec _ (List.getElem_mem v₂.2)
    exact γ.corner_ne_interior k₁ _ ⟨hsp.1, hsp.2.1⟩ heq
  · exfalso
    have hsp := γ.crossings_spec _ (List.getElem_mem v₁.2)
    exact γ.corner_ne_interior k₂ _ ⟨hsp.1, hsp.2.1⟩ heq.symm
  · congr 1; apply Fin.ext
    by_contra hne
    have h1 := γ.crossings_spec _ (List.getElem_mem v₁.2)
    have h2 := γ.crossings_spec _ (List.getElem_mem v₂.2)
    have hp_ne : (γ.crossings[v₁.1]'v₁.2).1 ≠ (γ.crossings[v₂.1]'v₂.2).1 := fun h =>
      hne (congrArg Fin.val (List.nodup_iff_injective_getElem.mp γ.crossings_nodup
        (γ.crossings_fst_inj (List.getElem_mem v₁.2) (List.getElem_mem v₂.2) h)))
    have hgp_ne : γ.globalParam (γ.crossings[v₁.1]'v₁.2).1 ≠ γ.globalParam (γ.crossings[v₂.1]'v₂.2).1 :=
      fun h => hp_ne (γ.globalParam_injOn_Ico ⟨h1.1.le, h1.2.1⟩ ⟨h2.1.le, h2.2.1⟩ h)
    rcases lt_or_gt_of_ne hgp_ne with hlt | hgt
    · have hc := γ.selfIntersections_complete h1.1.le h1.2.1 h2.1.le h2.2.1 hlt heq
      exact γ.crossings_fst_ne_snd (List.getElem_mem v₂.2) hc rfl
    · have hc := γ.selfIntersections_complete h2.1.le h2.2.1 h1.1.le h1.2.1 hgt heq.symm
      exact γ.crossings_fst_ne_snd (List.getElem_mem v₁.2) hc rfl

private lemma arcEnd_vel_eq (r : Fin γ.numArcs) :
    let next := finNext γ.numArcs_pos r
    (γ.knot next).2 = 0 ∧
      γ.pieceVel (γ.knot r).1 (γ.arcEnd r) = γ.pieceVel (finPrev γ.numPieces_pos (γ.knot next).1) 1 ∨
    (γ.knot next).2 ≠ 0 ∧
      γ.pieceVel (γ.knot r).1 (γ.arcEnd r) = γ.pieceVel (γ.knot next).1 (γ.knot next).2 := by
  rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
  · left
    have hcor := (γ.knot_finNext_of_arcEnd_eq_one r).2 heq1
    refine ⟨by rw [hcor], ?_⟩
    rw [heq1, hcor, finPrev_finNext]
  · right
    obtain ⟨h1, hfn, hk, ht⟩ := (γ.knot_finNext_of_arcEnd_eq_one r).1 hlt1
    have hne0 : (γ.knot (finNext γ.numArcs_pos r)).2 ≠ 0 := by
      rw [hfn, ht]; linarith only [(γ.knot_mem_Ico r).1, γ.knot_lt_arcEnd r]
    exact ⟨hne0, by rw [hfn, hk, ht]⟩

/-- Intrinsic embedded piecewise-`C¹` plane graph of `γ` with `m + K` vertices (`m` corners +
`K` crossings) and `m + 2 K` smooth `C¹` sub-arcs. -/
def toPlaneGraph : EmbeddedPiecewiseC1Graph γ.GraphVertex γ.GraphEdge where
  nonempty_edges := ⟨⟨0, γ.numArcs_pos⟩⟩
  vertexPos := γ.graphVertexPos
  vertexPos_inj := γ.graphVertexPos_inj
  src r := γ.vertexOfKnot r
  tgt r := γ.vertexOfKnot (finNext γ.numArcs_pos r)
  arc r := γ.arcOfIdx r
  arc_src r := by
    change γ.piecePos (γ.knot r).1 ((γ.knot r).2 + 0 * _) = _
    rw [zero_mul, add_zero, γ.graphVertexPos_vertexOfKnot]
  arc_tgt r := by
    change γ.piecePos (γ.knot r).1 ((γ.knot r).2 + 1 * (γ.arcEnd r - (γ.knot r).2)) = _
    rw [one_mul, add_sub_cancel, γ.arcEnd_pos_eq, γ.graphVertexPos_vertexOfKnot]
  arc_interiors_disjoint {r₁ r₂} hne s₁ hs₁ s₂ hs₂ hpeq := by
    have hL₁ : 0 < γ.arcEnd r₁ - (γ.knot r₁).2 := sub_pos.mpr (γ.knot_lt_arcEnd r₁)
    have hL₂ : 0 < γ.arcEnd r₂ - (γ.knot r₂).2 := sub_pos.mpr (γ.knot_lt_arcEnd r₂)
    set t₁ := (γ.knot r₁).2 + s₁ * (γ.arcEnd r₁ - (γ.knot r₁).2)
    set t₂ := (γ.knot r₂).2 + s₂ * (γ.arcEnd r₂ - (γ.knot r₂).2)
    have ht₁ : t₁ ∈ Set.Ioo (γ.knot r₁).2 (γ.arcEnd r₁) :=
      ⟨by dsimp only [t₁]; nlinarith only [hs₁.1, hL₁], by dsimp only [t₁]; nlinarith only [hs₁.2, hL₁]⟩
    have ht₂ : t₂ ∈ Set.Ioo (γ.knot r₂).2 (γ.arcEnd r₂) :=
      ⟨by dsimp only [t₂]; nlinarith only [hs₂.1, hL₂], by dsimp only [t₂]; nlinarith only [hs₂.2, hL₂]⟩
    have h1_ico : 0 ≤ t₁ ∧ t₁ < 1 := ⟨(γ.knot_mem_Ico r₁).1.trans ht₁.1.le, ht₁.2.trans_le (γ.arcEnd_le_one r₁)⟩
    have h2_ico : 0 ≤ t₂ ∧ t₂ < 1 := ⟨(γ.knot_mem_Ico r₂).1.trans ht₂.1.le, ht₂.2.trans_le (γ.arcEnd_le_one r₂)⟩
    have hgp_ne : γ.globalParam ((γ.knot r₁).1, t₁) ≠ γ.globalParam ((γ.knot r₂).1, t₂) := by
      intro hgp
      have hpair : ((γ.knot r₁).1, t₁) = ((γ.knot r₂).1, t₂) :=
        γ.globalParam_injOn_Ico (p := ((γ.knot r₁).1, t₁)) (q := ((γ.knot r₂).1, t₂)) h1_ico h2_ico hgp
      have hk : (γ.knot r₁).1 = (γ.knot r₂).1 := (Prod.mk.inj hpair).1
      have ht : t₁ = t₂ := (Prod.mk.inj hpair).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : r₁.1 + 1 < γ.numArcs := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) r₂.2
        have hle : (⟨r₁.1 + 1, hlt1⟩ : Fin γ.numArcs) ≤ r₂ :=
          Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
        have hgp_le := γ.knot_strictMono.monotone hle
        rcases eq_or_lt_of_le (γ.arcEnd_le_one r₁) with heq1 | hlt1_e
        · have hcor := (γ.knot_finNext_of_arcEnd_eq_one r₁).2 heq1
          have hfn : finNext γ.numArcs_pos r₁ = ⟨r₁.1 + 1, hlt1⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hlt1)
          rw [hfn] at hcor; rw [hcor] at hgp_le
          have hlt_r := γ.knot_strictMono (show r₁ < ⟨r₁.1 + 1, hlt1⟩ from Fin.lt_def.mpr (Nat.lt_succ_self r₁.1))
          dsimp only at hlt_r; rw [hcor] at hlt_r; unfold globalParam at hlt_r hgp_le
          have hk_lt : (γ.knot r₁).1.1 < (finNext γ.numPieces_pos (γ.knot r₁).1).1 := by
            by_contra hle'; push Not at hle'
            have : ((finNext γ.numPieces_pos (γ.knot r₁).1).1 : ℝ) ≤ ((γ.knot r₁).1.1 : ℝ) := by exact_mod_cast hle'
            linarith only [hlt_r, this, (γ.knot_mem_Ico r₁).1]
          have hcast : ((γ.knot r₁).1.1 : ℝ) + 1 ≤ ((finNext γ.numPieces_pos (γ.knot r₁).1).1 : ℝ) := by exact_mod_cast hk_lt
          rw [← hk] at hgp_le; linarith only [hgp_le, hcast, (γ.knot_mem_Ico r₂).2]
        · obtain ⟨_, _, hk1, ht_e⟩ := (γ.knot_finNext_of_arcEnd_eq_one r₁).1 hlt1_e
          unfold globalParam at hgp_le; rw [hk1, ht_e, ← hk] at hgp_le
          linarith only [hgp_le, ht₁.2, ht₂.1, ht]
      · have hgt1 : r₂.1 + 1 < γ.numArcs := lt_of_le_of_lt (Nat.succ_le_of_lt hgt) r₁.2
        have hle : (⟨r₂.1 + 1, hgt1⟩ : Fin γ.numArcs) ≤ r₁ :=
          Fin.le_def.mpr (Nat.succ_le_of_lt hgt)
        have hgp_le := γ.knot_strictMono.monotone hle
        rcases eq_or_lt_of_le (γ.arcEnd_le_one r₂) with heq1 | hlt1_e
        · have hcor := (γ.knot_finNext_of_arcEnd_eq_one r₂).2 heq1
          have hfn : finNext γ.numArcs_pos r₂ = ⟨r₂.1 + 1, hgt1⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hgt1)
          rw [hfn] at hcor; rw [hcor] at hgp_le
          have hlt_r := γ.knot_strictMono (show r₂ < ⟨r₂.1 + 1, hgt1⟩ from Fin.lt_def.mpr (Nat.lt_succ_self r₂.1))
          dsimp only at hlt_r; rw [hcor] at hlt_r; unfold globalParam at hlt_r hgp_le
          have hk_lt : (γ.knot r₂).1.1 < (finNext γ.numPieces_pos (γ.knot r₂).1).1 := by
            by_contra hle'; push Not at hle'
            have : ((finNext γ.numPieces_pos (γ.knot r₂).1).1 : ℝ) ≤ ((γ.knot r₂).1.1 : ℝ) := by exact_mod_cast hle'
            linarith only [hlt_r, this, (γ.knot_mem_Ico r₂).1]
          have hcast : ((γ.knot r₂).1.1 : ℝ) + 1 ≤ ((finNext γ.numPieces_pos (γ.knot r₂).1).1 : ℝ) := by exact_mod_cast hk_lt
          rw [hk] at hgp_le; linarith only [hgp_le, hcast, (γ.knot_mem_Ico r₁).2]
        · obtain ⟨_, _, hk2, ht_e⟩ := (γ.knot_finNext_of_arcEnd_eq_one r₂).1 hlt1_e
          unfold globalParam at hgp_le; rw [hk2, ht_e, hk] at hgp_le
          linarith only [hgp_le, ht₂.2, ht₁.1, ht]
    rcases lt_or_gt_of_ne hgp_ne with hlt | hgt
    · have hc := γ.selfIntersections_complete h1_ico.1 h1_ico.2 h2_ico.1 h2_ico.2 hlt hpeq
      exact γ.no_knot_in_open_arc r₁ ht₁ ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inl rfl⟩)))
    · have hc := γ.selfIntersections_complete h2_ico.1 h2_ico.2 h1_ico.1 h1_ico.2 hgt hpeq.symm
      exact γ.no_knot_in_open_arc r₁ ht₁ ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inr rfl⟩)))
  arc_interior_disjoint_vertices r s hs v hpeq := by
    have hL : 0 < γ.arcEnd r - (γ.knot r).2 := sub_pos.mpr (γ.knot_lt_arcEnd r)
    set t := (γ.knot r).2 + s * (γ.arcEnd r - (γ.knot r).2)
    have ht : t ∈ Set.Ioo (γ.knot r).2 (γ.arcEnd r) :=
      ⟨by dsimp only [t]; nlinarith only [hs.1, hL], by dsimp only [t]; nlinarith only [hs.2, hL]⟩
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(γ.knot_mem_Ico r).1.trans_lt ht.1, ht.2.trans_le (γ.arcEnd_le_one r)⟩
    rcases v with k | w
    · exact γ.corner_ne_interior k (γ.knot r).1 ht_ioo hpeq.symm
    · have hw := γ.crossings_spec _ (List.getElem_mem w.2)
      have hne_p : ((γ.knot r).1, t) ≠ (γ.crossings[w.1]'w.2).1 := fun h =>
        γ.no_knot_in_open_arc r ht (h ▸ (γ.mem_allKnotsList_iff _).mpr
          (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem w.2, Or.inl rfl⟩)))
      have hgp_ne : γ.globalParam ((γ.knot r).1, t) ≠ γ.globalParam (γ.crossings[w.1]'w.2).1 :=
        fun h => hne_p (γ.globalParam_injOn_Ico ⟨ht_ioo.1.le, ht_ioo.2⟩ ⟨hw.1.le, hw.2.1⟩ h)
      rcases lt_or_gt_of_ne hgp_ne with hlt | hgt
      · have hc := γ.selfIntersections_complete ht_ioo.1.le ht_ioo.2 hw.1.le hw.2.1 hlt hpeq
        exact γ.no_knot_in_open_arc r ht ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inl rfl⟩)))
      · have hc := γ.selfIntersections_complete hw.1.le hw.2.1 ht_ioo.1.le ht_ioo.2 hgt hpeq.symm
        exact γ.no_knot_in_open_arc r ht ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inr rfl⟩)))
  connected u v := by
    let adj := fun x y : γ.GraphVertex =>
      ∃ e : γ.GraphEdge,
        (γ.vertexOfKnot e = x ∧ γ.vertexOfKnot (finNext γ.numArcs_pos e) = y) ∨
        (γ.vertexOfKnot (finNext γ.numArcs_pos e) = x ∧ γ.vertexOfKnot e = y)
    have hreach0 : ∀ k : ℕ, (hk : k < γ.numArcs) →
        Relation.ReflTransGen adj (γ.vertexOfKnot ⟨0, γ.numArcs_pos⟩) (γ.vertexOfKnot ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).tail ⟨⟨k, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)
    have hsurj : ∀ w : γ.GraphVertex, ∃ r : γ.GraphEdge, γ.vertexOfKnot r = w := by
      rintro (k | w)
      · exact ⟨γ.cornerKnotIdx k, γ.vertexOfKnot_corner k⟩
      · exact ⟨γ.knotIdx ((γ.mem_allKnotsList_iff _).mpr
            (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem w.2, Or.inl rfl⟩))),
          γ.vertexOfKnot_eq_inr_of_mem (Or.inl (γ.knot_knotIdx _))⟩
    have hsymm : ∀ a b, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := fun a b h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, h1 | h2⟩
        · exact Relation.ReflTransGen.head ⟨e, Or.inr ⟨h1.2, h1.1⟩⟩ ih
        · exact Relation.ReflTransGen.head ⟨e, Or.inl ⟨h2.2, h2.1⟩⟩ ih
    obtain ⟨ru, hru⟩ := hsurj u; obtain ⟨rv, hrv⟩ := hsurj v
    exact (hsymm _ _ (hru ▸ hreach0 ru.1 ru.2)).trans (hrv ▸ hreach0 rv.1 rv.2)
  transverse_crossings d₁ d₂ hv hne_d hut := by
    -- Compute outgoing unit tangent of any dart `d = (e, b)` at `v = dartVertex d`:
    have hdart_ut : ∀ d : γ.GraphEdge × Bool,
        let r := if d.2 then d.1 else finNext γ.numArcs_pos d.1
        unitTangent (if d.2 then (γ.arcOfIdx d.1).vel 0
          else (-((γ.arcOfIdx d.1).vel 1).1, -((γ.arcOfIdx d.1).vel 1).2)) =
        if d.2 then unitTangent (γ.pieceVel (γ.knot r).1 (γ.knot r).2)
        else if (γ.knot r).2 = 0 then unitTangent (γ.cornerInVel (γ.knot r).1)
        else unitTangent (-(γ.pieceVel (γ.knot r).1 (γ.knot r).2).1,
                          -(γ.pieceVel (γ.knot r).1 (γ.knot r).2).2) := by
      intro ⟨e, b⟩
      have hL : 0 < γ.arcEnd e - (γ.knot e).2 := sub_pos.mpr (γ.knot_lt_arcEnd e)
      cases b
      · dsimp only [arcOfIdx]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_sub_cancel]
        have hrew : (-((γ.arcEnd e - (γ.knot e).2) * (γ.pieceVel (γ.knot e).1 (γ.arcEnd e)).1),
            -((γ.arcEnd e - (γ.knot e).2) * (γ.pieceVel (γ.knot e).1 (γ.arcEnd e)).2)) =
            ((γ.arcEnd e - (γ.knot e).2) * (-(γ.pieceVel (γ.knot e).1 (γ.arcEnd e)).1),
             (γ.arcEnd e - (γ.knot e).2) * (-(γ.pieceVel (γ.knot e).1 (γ.arcEnd e)).2)) := by
          ext <;> ring
        rw [hrew, unitTangent_scale_pos hL (-(γ.pieceVel (γ.knot e).1 (γ.arcEnd e)).1,
          -(γ.pieceVel (γ.knot e).1 (γ.arcEnd e)).2)]
        rcases γ.arcEnd_vel_eq e with ⟨h0, hve⟩ | ⟨hne0, hve⟩
        · rw [if_pos h0, hve]; rfl
        · rw [if_neg hne0, hve]
      · dsimp only [arcOfIdx]; simp only [↓reduceIte, zero_mul, add_zero]
        exact unitTangent_scale_pos hL _
    rw [hdart_ut d₁, hdart_ut d₂] at hut
    set r₁ := if d₁.2 then d₁.1 else finNext γ.numArcs_pos d₁.1
    set r₂ := if d₂.2 then d₂.1 else finNext γ.numArcs_pos d₂.1
    have hv_eq : γ.vertexOfKnot r₁ = γ.vertexOfKnot r₂ := by
      rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩; cases b₁ <;> cases b₂ <;> exact hv
    have hr_eq_b : r₁ = r₂ → d₁.2 ≠ d₂.2 := fun hreq hbeq => by
      rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩; dsimp only [r₁, r₂] at hreq hbeq; subst hbeq
      cases b₁
      · exact hne_d (Prod.ext (by have := congrArg (finPrev γ.numArcs_pos) hreq; simpa [finPrev_finNext] using this) rfl)
      · exact hne_d (Prod.ext hreq rfl)
    cases hv1 : γ.vertexOfKnot r₁ with
    | inl k =>
      have hv2 : γ.vertexOfKnot r₂ = Sum.inl k := hv_eq.symm.trans hv1
      have hkr1 : γ.knot r₁ = (k, 0) := by
        unfold vertexOfKnot at hv1
        by_cases h0 : (γ.knot r₁).2 = 0
        · rw [dif_pos h0] at hv1; exact Prod.ext (Sum.inl.inj hv1) h0
        · rw [dif_neg h0] at hv1; cases hv1
      have hkr2 : γ.knot r₂ = (k, 0) := by
        unfold vertexOfKnot at hv2
        by_cases h0 : (γ.knot r₂).2 = 0
        · rw [dif_pos h0] at hv2; exact Prod.ext (Sum.inl.inj hv2) h0
        · rw [dif_neg h0] at hv2; cases hv2
      have hreq : r₁ = r₂ := γ.knot_injective (hkr1.trans hkr2.symm)
      have hbn : d₁.2 ≠ d₂.2 := hr_eq_b hreq
      rw [hkr1] at hut; rw [hkr2] at hut
      rcases d₁ with ⟨_, b₁⟩; rcases d₂ with ⟨_, b₂⟩; cases b₁ <;> cases b₂
      · exact hbn rfl
      · exact γ.corner_unitTangent_ne k (by simpa [cornerOutVel] using hut.symm)
      · exact γ.corner_unitTangent_ne k (by simpa [cornerOutVel] using hut)
      · exact hbn rfl
    | inr w =>
      have hv2 : γ.vertexOfKnot r₂ = Sum.inr w := hv_eq.symm.trans hv1
      have hsp1 := γ.vertexOfKnot_crossing_spec hv1
      have hsp2 := γ.vertexOfKnot_crossing_spec hv2
      have hcw := γ.crossings_spec _ (List.getElem_mem w.2)
      have h01 : (γ.knot r₁).2 ≠ 0 := by rcases hsp1 with h | h <;> (rw [h]; linarith only [hcw.1, hcw.2.2.1])
      have h02 : (γ.knot r₂).2 ≠ 0 := by rcases hsp2 with h | h <;> (rw [h]; linarith only [hcw.1, hcw.2.2.1])
      simp only [h01, h02, ↓reduceIte] at hut
      by_cases hreq : r₁ = r₂
      · have hbn : d₁.2 ≠ d₂.2 := hr_eq_b hreq
        rw [hreq] at hut
        have hne0 := γ.piece_vel_ne_zero (γ.knot r₂).1 (γ.knot r₂).2 ⟨(γ.knot_mem_Ico r₂).1, (γ.knot_mem_Ico r₂).2.le⟩
        have hneg_ne : unitTangent (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2) ≠
            unitTangent (-(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).1, -(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).2) := by
          intro h
          have hvc : vecToComplex (-(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).1,
              -(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).2) = -vecToComplex (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2) := by
            apply Complex.ext <;> simp [vecToComplex]
          have hnu : unitTangent (-(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).1,
              -(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).2) =
              (-(unitTangent (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2)).1,
               -(unitTangent (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2)).2) := by
            unfold unitTangent; rw [hvc, norm_neg]; ext <;> ring
          rw [hnu] at h
          have h1 : (unitTangent (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2)).1 = 0 := by linarith only [congrArg Prod.fst h]
          have h2 : (unitTangent (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2)).2 = 0 := by linarith only [congrArg Prod.snd h]
          have hzn : ‖vecToComplex (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 =>
            hne0 (Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
              (by simpa [vecToComplex] using congrArg Complex.im h0))
          unfold unitTangent at h1 h2
          exact hne0 (Prod.ext ((div_eq_zero_iff.mp h1).resolve_right hzn) ((div_eq_zero_iff.mp h2).resolve_right hzn))
        rcases d₁ with ⟨_, b₁⟩; rcases d₂ with ⟨_, b₂⟩; cases b₁ <;> cases b₂
        · exact hbn rfl
        · exact hneg_ne hut.symm
        · exact hneg_ne hut
        · exact hbn rfl
      · have hcr_ne : cross2 (γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2) (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2) ≠ 0 := by
          have hk_ne : γ.knot r₁ ≠ γ.knot r₂ := fun h => hreq (γ.knot_injective h)
          rcases hsp1 with h1 | h1 <;> rcases hsp2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hk_ne
          · rw [h1, h2]; exact hcw.2.2.2.2.2.2
          · rw [h1, h2, cross2_anticomm]; exact neg_ne_zero.mpr hcw.2.2.2.2.2.2
          · exact absurd (h1.trans h2.symm) hk_ne
        have hcr_ut : cross2 (if d₁.2 then unitTangent (γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2)
            else unitTangent (-(γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2).1, -(γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2).2))
            (if d₂.2 then unitTangent (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2)
            else unitTangent (-(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).1, -(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).2)) = 0 := by
          rw [hut]; unfold cross2; ring
        have hsc_ne : ∀ {w₁ w₂ : ℝ × ℝ}, cross2 w₁ w₂ ≠ 0 → cross2 (unitTangent w₁) (unitTangent w₂) ≠ 0 := by
          intro w₁ w₂ hw
          have h1 : ‖vecToComplex w₁‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 => hw (by
            have : w₁ = (0, 0) := Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
              (by simpa [vecToComplex] using congrArg Complex.im h0)
            rw [this]; unfold cross2; ring)
          have h2 : ‖vecToComplex w₂‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 => hw (by
            have : w₂ = (0, 0) := Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
              (by simpa [vecToComplex] using congrArg Complex.im h0)
            rw [this]; unfold cross2; ring)
          have hrew : cross2 (unitTangent w₁) (unitTangent w₂) = cross2 w₁ w₂ / (‖vecToComplex w₁‖ * ‖vecToComplex w₂‖) := by
            unfold cross2 unitTangent; field_simp [h1, h2]
          rw [hrew]; exact div_ne_zero hw (mul_ne_zero h1 h2)
        rcases d₁ with ⟨_, b₁⟩; rcases d₂ with ⟨_, b₂⟩; cases b₁ <;> cases b₂
        · exact hsc_ne (by simpa only [cross2, neg_mul, mul_neg, neg_neg] using hcr_ne) hcr_ut
        · exact hsc_ne (by
            have : cross2 (-(γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2).1, -(γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2).2)
              (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2) =
              -cross2 (γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2) (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2) := by unfold cross2; ring
            rw [this]; exact neg_ne_zero.mpr hcr_ne) hcr_ut
        · exact hsc_ne (by
            have : cross2 (γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2)
              (-(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).1, -(γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2).2) =
              -cross2 (γ.pieceVel (γ.knot r₁).1 (γ.knot r₁).2) (γ.pieceVel (γ.knot r₂).1 (γ.knot r₂).2) := by unfold cross2; ring
            rw [this]; exact neg_ne_zero.mpr hcr_ne) hcr_ut
        · exact hsc_ne hcr_ne hcr_ut

/-! ### 2. Exact Rotation System at Corners (Degree 2) and Crossings (Degree 4) -/

/-- Exact degree-2 rotation `σ` and face map `φ` at every corner vertex `Sum.inl k`. -/
theorem toPlaneGraph_σ_at_corner (k : Fin γ.numPieces) :
    let r := γ.cornerKnotIdx k
    let rp := finPrev γ.numArcs_pos r
    γ.toPlaneGraph.σ (r, true) = (rp, false) ∧
    γ.toPlaneGraph.σ (rp, false) = (r, true) ∧
    γ.toPlaneGraph.φ (rp, true) = (r, true) ∧
    γ.toPlaneGraph.φ (r, false) = (rp, false) := by
  intro r rp
  set G := γ.toPlaneGraph
  have hmem : ∀ d : γ.GraphEdge × Bool, G.dartVertex d = Sum.inl k ↔ d = (r, true) ∨ d = (rp, false) := by
    intro ⟨e, b⟩; cases b
    · change γ.vertexOfKnot (finNext γ.numArcs_pos e) = Sum.inl k ↔ _
      constructor
      · intro hv; right
        have hkr : γ.knot (finNext γ.numArcs_pos e) = (k, 0) := by
          unfold vertexOfKnot at hv
          by_cases h0 : (γ.knot (finNext γ.numArcs_pos e)).2 = 0
          · rw [dif_pos h0] at hv; exact Prod.ext (Sum.inl.inj hv) h0
          · rw [dif_neg h0] at hv; cases hv
        have heq : finNext γ.numArcs_pos e = r := γ.knot_injective (hkr.trans (γ.knot_cornerKnotIdx k).symm)
        exact Prod.ext (by rw [← finPrev_finNext γ.numArcs_pos e, heq]) rfl
      · rintro (h | h)
        · exact Bool.noConfusion (congrArg Prod.snd h)
        · have he : e = rp := congrArg Prod.fst h
          rw [he, finNext_finPrev]; exact γ.vertexOfKnot_corner k
    · change γ.vertexOfKnot e = Sum.inl k ↔ _
      constructor
      · intro hv; left
        have hkr : γ.knot e = (k, 0) := by
          unfold vertexOfKnot at hv
          by_cases h0 : (γ.knot e).2 = 0
          · rw [dif_pos h0] at hv; exact Prod.ext (Sum.inl.inj hv) h0
          · rw [dif_neg h0] at hv; cases hv
        exact Prod.ext (γ.knot_injective (hkr.trans (γ.knot_cornerKnotIdx k).symm)) rfl
      · rintro (h | h)
        · have he : e = r := congrArg Prod.fst h
          rw [he]; exact γ.vertexOfKnot_corner k
        · exact Bool.noConfusion (congrArg Prod.snd h)
  have hne : (r, true) ≠ (rp, false) := fun h => Bool.noConfusion (congrArg Prod.snd h)
  have hfl_len : (G.fiberList (Sum.inl k)).length = 2 := by
    have hperm : (G.fiberList (Sum.inl k)).Perm [(r, true), (rp, false)] := by
      refine (List.perm_ext_iff_of_nodup (G.fiberList_nodup _) (by simp [hne])).mpr fun d => ?_
      rw [G.mem_fiberList_iff, hmem]; simp
    exact hperm.length_eq
  have h1_mem : (r, true) ∈ G.fiberList (Sum.inl k) := (G.mem_fiberList_iff _ _).mpr ((hmem _).mpr (Or.inl rfl))
  have h2_mem : (rp, false) ∈ G.fiberList (Sum.inl k) := (G.mem_fiberList_iff _ _).mpr ((hmem _).mpr (Or.inr rfl))
  have hfl_cases : G.fiberList (Sum.inl k) = [(r, true), (rp, false)] ∨
      G.fiberList (Sum.inl k) = [(rp, false), (r, true)] := by
    match hfl : G.fiberList (Sum.inl k) with
    | [a, b] =>
      have ha : a = (r, true) ∨ a = (rp, false) := (hmem a).mp ((G.mem_fiberList_iff _ _).mp (hfl ▸ List.mem_cons_self ..))
      have hb : b = (r, true) ∨ b = (rp, false) := (hmem b).mp ((G.mem_fiberList_iff _ _).mp (hfl ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hab : a ≠ b := by
        have hnd := G.fiberList_nodup (Sum.inl k); rw [hfl, List.nodup_cons] at hnd
        exact fun h => hnd.1 (h ▸ List.mem_cons_self ..)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hab
    | [] => rw [hfl] at hfl_len; simp at hfl_len
    | [_] => rw [hfl] at hfl_len; simp at hfl_len
    | _ :: _ :: _ :: _ => rw [hfl] at hfl_len; simp at hfl_len
  have hσ1 : G.σ (r, true) = (rp, false) := by
    have hccw : G.σ_ccw (rp, false) = (r, true) := by
      have hv2 : G.dartVertex (rp, false) = Sum.inl k := (hmem _).mpr (Or.inr rfl)
      change cycleOfList (G.fiberList (G.dartVertex (rp, false))) (rp, false) = (r, true)
      rw [hv2]
      rcases hfl_cases with h | h <;> rw [h]
      · simpa using cycleOfList_getElem (L := [(r, true), (rp, false)]) (by simp [hne]) (i := 1) (by simp)
      · simpa using cycleOfList_getElem (L := [(rp, false), (r, true)]) (by simp [hne.symm]) (i := 0) (by simp)
    exact (Equiv.Perm.inv_eq_iff_eq.mpr hccw.symm)
  have hσ2 : G.σ (rp, false) = (r, true) := by
    have hccw : G.σ_ccw (r, true) = (rp, false) := by
      have hv1 : G.dartVertex (r, true) = Sum.inl k := (hmem _).mpr (Or.inl rfl)
      change cycleOfList (G.fiberList (G.dartVertex (r, true))) (r, true) = (rp, false)
      rw [hv1]
      rcases hfl_cases with h | h <;> rw [h]
      · simpa using cycleOfList_getElem (L := [(r, true), (rp, false)]) (by simp [hne]) (i := 0) (by simp)
      · simpa using cycleOfList_getElem (L := [(rp, false), (r, true)]) (by simp [hne.symm]) (i := 1) (by simp)
    exact (Equiv.Perm.inv_eq_iff_eq.mpr hccw.symm)
  exact ⟨hσ1, hσ2, by change G.σ (rp, false) = (r, true); exact hσ2, by change G.σ (r, true) = (rp, false); exact hσ1⟩

/-- Exact 4-cycle rotation `σ` at every crossing vertex `Sum.inr v` of `γ.toPlaneGraph`. -/
theorem toPlaneGraph_σ_at_crossing (v : Fin γ.crossings.length) :
    let c := γ.crossings[v.1]'v.2
    let r₁ := γ.knotIdx ((γ.mem_allKnotsList_iff c.1).mpr (Or.inr ((γ.mem_crossingParams_iff c.1).mpr ⟨c, List.getElem_mem v.2, Or.inl rfl⟩)))
    let r₂ := γ.knotIdx ((γ.mem_allKnotsList_iff c.2).mpr (Or.inr ((γ.mem_crossingParams_iff c.2).mpr ⟨c, List.getElem_mem v.2, Or.inr rfl⟩)))
    let d1p : γ.GraphEdge × Bool := (r₁, true)
    let d1m : γ.GraphEdge × Bool := (finPrev γ.numArcs_pos r₁, false)
    let d2p : γ.GraphEdge × Bool := (r₂, true)
    let d2m : γ.GraphEdge × Bool := (finPrev γ.numArcs_pos r₂, false)
    let G := γ.toPlaneGraph
    (0 < cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) →
      G.σ d2p = d1p ∧ G.σ d1m = d2p ∧ G.σ d2m = d1m ∧ G.σ d1p = d2m) ∧
    (cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) < 0 →
      G.σ d2m = d1p ∧ G.σ d1m = d2m ∧ G.σ d2p = d1m ∧ G.σ d1p = d2p) := by
  intro c r₁ r₂ d1p d1m d2p d2m G
  have hr₁ : γ.knot r₁ = c.1 := γ.knot_knotIdx _
  have hr₂ : γ.knot r₂ = c.2 := γ.knot_knotIdx _
  have hmem : ∀ d : γ.GraphEdge × Bool, G.dartVertex d = Sum.inr v ↔ d = d1p ∨ d = d2p ∨ d = d1m ∨ d = d2m := by
    intro ⟨e, b⟩; cases b
    · change γ.vertexOfKnot (finNext γ.numArcs_pos e) = Sum.inr v ↔ _
      constructor
      · intro hv
        rcases γ.vertexOfKnot_crossing_spec hv with h1 | h2
        · right; right; left; refine Prod.ext ?_ rfl
          rw [← finPrev_finNext γ.numArcs_pos e, γ.knot_injective (h1.trans hr₁.symm)]
        · right; right; right; refine Prod.ext ?_ rfl
          rw [← finPrev_finNext γ.numArcs_pos e, γ.knot_injective (h2.trans hr₂.symm)]
      · rintro (h | h | h | h)
        · exact Bool.noConfusion (congrArg Prod.snd h)
        · exact Bool.noConfusion (congrArg Prod.snd h)
        · have he : e = finPrev γ.numArcs_pos r₁ := congrArg Prod.fst h
          rw [he, finNext_finPrev]; exact γ.vertexOfKnot_eq_inr_of_mem (Or.inl hr₁)
        · have he : e = finPrev γ.numArcs_pos r₂ := congrArg Prod.fst h
          rw [he, finNext_finPrev]; exact γ.vertexOfKnot_eq_inr_of_mem (Or.inr hr₂)
    · change γ.vertexOfKnot e = Sum.inr v ↔ _
      constructor
      · intro hv
        rcases γ.vertexOfKnot_crossing_spec hv with h1 | h2
        · left; exact Prod.ext (γ.knot_injective (h1.trans hr₁.symm)) rfl
        · right; left; exact Prod.ext (γ.knot_injective (h2.trans hr₂.symm)) rfl
      · rintro (h | h | h | h)
        · have he : e = r₁ := congrArg Prod.fst h
          rw [he]; exact γ.vertexOfKnot_eq_inr_of_mem (Or.inl hr₁)
        · have he : e = r₂ := congrArg Prod.fst h
          rw [he]; exact γ.vertexOfKnot_eq_inr_of_mem (Or.inr hr₂)
        · exact Bool.noConfusion (congrArg Prod.snd h)
        · exact Bool.noConfusion (congrArg Prod.snd h)
  have hsp := γ.crossings_spec c (List.getElem_mem v.2)
  have hv1p : ∃ s > 0, G.dartVel d1p = smul2 s (γ.pieceVel c.1.1 c.1.2) :=
    ⟨γ.arcEnd r₁ - (γ.knot r₁).2, sub_pos.mpr (γ.knot_lt_arcEnd r₁), by
      dsimp only [G, d1p, EmbeddedPiecewiseC1Graph.dartVel, toPlaneGraph, arcOfIdx]
      simp only [↓reduceIte, zero_mul, add_zero, hr₁]; rfl⟩
  have hv2p : ∃ s > 0, G.dartVel d2p = smul2 s (γ.pieceVel c.2.1 c.2.2) :=
    ⟨γ.arcEnd r₂ - (γ.knot r₂).2, sub_pos.mpr (γ.knot_lt_arcEnd r₂), by
      dsimp only [G, d2p, EmbeddedPiecewiseC1Graph.dartVel, toPlaneGraph, arcOfIdx]
      simp only [↓reduceIte, zero_mul, add_zero, hr₂]; rfl⟩
  have hvel_prev : ∀ (r : Fin γ.numArcs), (γ.knot r).2 ≠ 0 →
      ∃ s > 0, G.dartVel (finPrev γ.numArcs_pos r, false) =
        smul2 s (-(γ.pieceVel (γ.knot r).1 (γ.knot r).2).1, -(γ.pieceVel (γ.knot r).1 (γ.knot r).2).2) := by
    intro r hr0
    refine ⟨γ.arcEnd (finPrev γ.numArcs_pos r) - (γ.knot (finPrev γ.numArcs_pos r)).2,
      sub_pos.mpr (γ.knot_lt_arcEnd _), ?_⟩
    dsimp only [G, EmbeddedPiecewiseC1Graph.dartVel, toPlaneGraph, arcOfIdx]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_sub_cancel]
    rcases γ.arcEnd_vel_eq (finPrev γ.numArcs_pos r) with ⟨h0, _⟩ | ⟨_, hve⟩
    · rw [finNext_finPrev] at h0; exact absurd h0 hr0
    · rw [finNext_finPrev] at hve; rw [hve]; unfold smul2; ext <;> ring
  have hv1m := hvel_prev r₁ (by rw [hr₁]; linarith only [hsp.1]); rw [hr₁] at hv1m
  have hv2m := hvel_prev r₂ (by rw [hr₂]; linarith only [hsp.2.2.1]); rw [hr₂] at hv2m
  refine ⟨fun hpos => embedded_σ_of_four_cross_pos G hpos hmem hv1p hv2p hv1m hv2m, fun hneg => ?_⟩
  have hpos' : 0 < cross2 (γ.pieceVel c.1.1 c.1.2) (-(γ.pieceVel c.2.1 c.2.2).1, -(γ.pieceVel c.2.1 c.2.2).2) := by
    have : cross2 (γ.pieceVel c.1.1 c.1.2) (-(γ.pieceVel c.2.1 c.2.2).1, -(γ.pieceVel c.2.1 c.2.2).2) =
        -cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) := by unfold cross2; ring
    linarith only [this, hneg]
  have hmem' : ∀ d : γ.GraphEdge × Bool, G.dartVertex d = Sum.inr v ↔ d = d1p ∨ d = d2m ∨ d = d1m ∨ d = d2p :=
    fun d => by rw [hmem]; tauto
  exact embedded_σ_of_four_cross_pos G hpos' hmem' hv1p hv2m hv1m (by simpa only [neg_neg] using hv2p)

/-! ### 3. Canonical Walk and Exact Signed-Area Identity -/

/-- Canonical closed dart walk traversing all `m + 2 K` curved `C¹` arcs of `γ` in order. -/
def canonicalWalk : List (γ.GraphEdge × Bool) :=
  (List.finRange γ.numArcs).map fun r => (r, true)

lemma isClosedCycle_canonicalWalk :
    γ.toPlaneGraph.IsClosedCycle (Sum.inl ⟨0, γ.numPieces_pos⟩) γ.canonicalWalk := by
  have hwalk : ∀ (m : ℕ) (hm : m ≤ γ.numArcs),
      γ.toPlaneGraph.IsDartWalk
        (γ.vertexOfKnot ⟨(γ.numArcs - m) % γ.numArcs, Nat.mod_lt _ γ.numArcs_pos⟩)
        (γ.vertexOfKnot ⟨0, γ.numArcs_pos⟩)
        (((List.finRange γ.numArcs).drop (γ.numArcs - m)).map fun r => (r, true)) := by
    intro m; induction m with
    | zero =>
      intro _; simp only [Nat.sub_zero, Nat.mod_self]
      rw [List.drop_eq_nil_of_le (by simp)]; rfl
    | succ m ih =>
      intro hm
      set i := γ.numArcs - (m + 1)
      have hi : i < γ.numArcs := by have := γ.numArcs_pos; omega
      have hdrop : (List.finRange γ.numArcs).drop i = ⟨i, hi⟩ :: (List.finRange γ.numArcs).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi])]; simp
      rw [hdrop, List.map_cons]
      refine ⟨by change γ.vertexOfKnot ⟨i, hi⟩ = _; simp [Nat.mod_eq_of_lt hi], ?_⟩
      have hnext : γ.numArcs - m = i + 1 := by omega
      have hih := ih (by omega); rw [hnext] at hih; exact hih
  have h0 := hwalk γ.numArcs le_rfl
  simp only [Nat.sub_self, Nat.zero_mod, List.drop_zero] at h0
  rwa [← γ.cornerKnotIdx_zero, γ.vertexOfKnot_corner] at h0

/-- Exact Green's-theorem line integral along curved edge `r` equals the piece integral on
`[(γ.knot r).2, γ.arcEnd r]`. -/
lemma dartGreenIntegral_true_eq (r : Fin γ.numArcs) :
    γ.toPlaneGraph.dartGreenIntegral (r, true) =
      (1 / 2 : ℝ) * ∫ t in (γ.knot r).2..γ.arcEnd r,
        cross2 (γ.piecePos (γ.knot r).1 t) (γ.pieceVel (γ.knot r).1 t) := by
  set a := (γ.knot r).2; set b := γ.arcEnd r; set L := b - a
  have hL_pos : 0 < L := sub_pos.mpr (γ.knot_lt_arcEnd r)
  change (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
      ((γ.piecePos (γ.knot r).1 (a + s * L)).1 * (L * (γ.pieceVel (γ.knot r).1 (a + s * L)).2) -
       (γ.piecePos (γ.knot r).1 (a + s * L)).2 * (L * (γ.pieceVel (γ.knot r).1 (a + s * L)).1)) = _
  congr 1
  have hrew : ∀ s : ℝ,
      (γ.piecePos (γ.knot r).1 (a + s * L)).1 * (L * (γ.pieceVel (γ.knot r).1 (a + s * L)).2) -
      (γ.piecePos (γ.knot r).1 (a + s * L)).2 * (L * (γ.pieceVel (γ.knot r).1 (a + s * L)).1) =
      L * cross2 (γ.piecePos (γ.knot r).1 (L * s + a)) (γ.pieceVel (γ.knot r).1 (L * s + a)) := by
    intro s; unfold cross2; rw [show a + s * L = L * s + a by ring]; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.mul_integral_comp_mul_add
    (f := fun t => cross2 (γ.piecePos (γ.knot r).1 t) (γ.pieceVel (γ.knot r).1 t))
    (a := (0 : ℝ)) (b := 1) (c := L) (d := a)
  rw [mul_zero, zero_add, mul_one, show L + a = b by dsimp only [L]; ring] at hsub
  exact hsub

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
