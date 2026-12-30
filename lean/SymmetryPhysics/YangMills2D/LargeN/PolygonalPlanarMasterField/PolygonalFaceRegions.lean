/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Basic
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalEuler
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalLocalBalls
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.ImmersedLoopDecomposition

/-!
# Open Face Regions and Connected-Component Bijection for Planar Straight-Line Graphs

For every finite connected planar straight-line graph `G : StraightLineGraph V E` with
`Nonempty E`, proves:

1. **Exact Open Face-Region Partition (`faceRegion`):**
   each combinatorial face `f : G.Face` corresponds to a nonempty, open, path-connected subset
   `G.faceRegion hconn hne f ⊆ ℝ² \ G.graphImage`, pairwise disjoint and covering `G.graphImageᶜ`.
2. **Connected-Component Bijection (`faceComponentEquiv`, `faceComponentEquiv_fiber`):**
   an explicit equivalence `G.Face ≃ ConnectedComponents ↥(G.graphImageᶜ)` matching each face
   cycle `f` to its exact connected component `G.faceRegion hconn hne f` of `ℝ² \ G.graphImage`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-- Canonical transport of a face of `G` to a face of `G.toEmbeddedGraph hconn hne`. -/
def faceToEmbedded (hconn : G.IsConnected) (hne : Nonempty E) :
    G.Face ≃ (G.toEmbeddedGraph hconn hne).Face where
  toFun := PlanarPiecewiseC1Map.permOrbitCast (G.toEmbeddedGraph_φ hconn hne).symm
  invFun := PlanarPiecewiseC1Map.permOrbitCast (G.toEmbeddedGraph_φ hconn hne)
  left_inv f := by
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
    rw [PlanarPiecewiseC1Map.permOrbitCast_mk, PlanarPiecewiseC1Map.permOrbitCast_mk]
  right_inv f := by
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective (G.toEmbeddedGraph hconn hne).φ f
    rw [PlanarPiecewiseC1Map.permOrbitCast_mk, PlanarPiecewiseC1Map.permOrbitCast_mk]

@[simp] lemma faceToEmbedded_mk (hconn : G.IsConnected) (hne : Nonempty E) (d : E × Bool) :
    G.faceToEmbedded hconn hne (permOrbitMk G.φ d) =
      permOrbitMk (G.toEmbeddedGraph hconn hne).φ d :=
  PlanarPiecewiseC1Map.permOrbitCast_mk (G.toEmbeddedGraph_φ hconn hne).symm d

lemma distSq_lt_of_dist_lt {p q : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (h : dist q p < r / 2) :
    distSq p q < r ^ 2 := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  have hsq1 : (p.1 - q.1) ^ 2 < (r / 2) ^ 2 := by
    rw [← sq_abs (p.1 - q.1), abs_sub_comm]; nlinarith [abs_nonneg (q.1 - p.1), h.1]
  have hsq2 : (p.2 - q.2) ^ 2 < (r / 2) ^ 2 := by
    rw [← sq_abs (p.2 - q.2), abs_sub_comm]; nlinarith [abs_nonneg (q.2 - p.2), h.2]
  unfold distSq; nlinarith

/-! ### 1. Open Face Regions and Path Connectivity -/

/-- Open planar region associated with face `f : G.Face`: the unbounded component where all face
winding numbers vanish for `f = outerFace`, and `{ p ∉ G.graphImage | G.faceWind f p = 1 }` for
every bounded face `f ≠ outerFace`. -/
def faceRegion (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) : Set (ℝ × ℝ) :=
  if f = G.outerFace hconn hne then
    { p : ℝ × ℝ | p ∉ G.graphImage ∧ ∀ g : G.Face, G.faceWind g p = 0 }
  else
    { p : ℝ × ℝ | p ∉ G.graphImage ∧ G.faceWind f p = 1 }

lemma faceRegion_subset_compl (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) :
    G.faceRegion hconn hne f ⊆ G.graphImageᶜ := by
  intro p hp; unfold faceRegion at hp; split_ifs at hp <;> exact hp.1

lemma dartLeftPt_mem_faceRegion (hconn : G.IsConnected) (hne : Nonempty E) (d : E × Bool) :
    G.dartLeftPt d ∈ G.faceRegion hconn hne (permOrbitMk G.φ d) := by
  have hnot : G.dartLeftPt d ∉ G.graphImage :=
    G.polyPathDisjoint_left_notMem (G.polyPath_dartLeftPt_φ d)
  unfold faceRegion
  split_ifs with h
  · refine ⟨hnot, fun g => ?_⟩
    rw [G.faceWind_dartLeftPt_eq hconn hne g d, h]; simp
  · refine ⟨hnot, ?_⟩
    rw [G.faceWind_dartLeftPt_eq hconn hne _ d]
    simp [h]

lemma mem_faceRegion_of_polyPath (hconn : G.IsConnected) (hne : Nonempty E) {f : G.Face}
    {p q : ℝ × ℝ} (hp : p ∈ G.faceRegion hconn hne f) (hpath : G.PolyPathDisjoint p q) :
    q ∈ G.faceRegion hconn hne f := by
  have hqnot : q ∉ G.graphImage := G.polyPathDisjoint_left_notMem (G.polyPathDisjoint_symm hpath)
  unfold faceRegion at hp ⊢
  split_ifs at hp ⊢ with h
  · exact ⟨hqnot, fun g => (G.faceWind_eq_of_polyPathDisjoint g hpath).symm.trans (hp.2 g)⟩
  · exact ⟨hqnot, (G.faceWind_eq_of_polyPathDisjoint f hpath).symm.trans hp.2⟩

lemma dartLeftPt_mem_faceRegion_iff (hconn : G.IsConnected) (hne : Nonempty E)
    (f : G.Face) (d : E × Bool) :
    G.dartLeftPt d ∈ G.faceRegion hconn hne f ↔ permOrbitMk G.φ d = f := by
  constructor
  · intro hmem
    unfold faceRegion at hmem
    split_ifs at hmem with h
    · by_contra hne_f
      have h1 := hmem.2 (permOrbitMk G.φ d)
      rw [G.faceWind_dartLeftPt_eq hconn hne _ d] at h1
      have hne_o : permOrbitMk G.φ d ≠ G.outerFace hconn hne := h ▸ hne_f
      simp [hne_o] at h1
    · have h1 := hmem.2
      rw [G.faceWind_dartLeftPt_eq hconn hne f d] at h1
      by_contra hne_f
      have : f ≠ permOrbitMk G.φ d := fun heq => hne_f heq.symm
      simp [this, h] at h1
  · rintro rfl; exact G.dartLeftPt_mem_faceRegion hconn hne d

lemma polyPath_to_dartLeftPt_of_mem_faceRegion (hconn : G.IsConnected) (hne : Nonempty E)
    {f : G.Face} {p : ℝ × ℝ} (hp : p ∈ G.faceRegion hconn hne f) {d : E × Bool}
    (hd : permOrbitMk G.φ d = f) :
    G.PolyPathDisjoint p (G.dartLeftPt d) := by
  have hpnot : p ∉ G.graphImage := G.faceRegion_subset_compl hconn hne f hp
  rcases G.exists_polyPath_to_dartLeftPt_or_east hne hpnot with heast | ⟨d', hd'⟩
  · have hpath_out : G.PolyPathDisjoint p (G.dartLeftPt (G.outerDart hconn hne)) :=
      heast.trans (G.polyPathDisjoint_symm (G.polyPath_outerDart_east hconn hne))
    have hmem_out := G.mem_faceRegion_of_polyPath hconn hne hp hpath_out
    have hfeq : permOrbitMk G.φ (G.outerDart hconn hne) = f :=
      (G.dartLeftPt_mem_faceRegion_iff hconn hne f _).mp hmem_out
    have hreach : permReach G.φ (G.outerDart hconn hne) d :=
      (permOrbitMk_eq_iff G.φ).mp (hfeq.trans hd.symm)
    exact hpath_out.trans (G.polyPath_dartLeftPt_of_permReach hreach)
  · have hmem_d' := G.mem_faceRegion_of_polyPath hconn hne hp hd'
    have hfeq : permOrbitMk G.φ d' = f :=
      (G.dartLeftPt_mem_faceRegion_iff hconn hne f d').mp hmem_d'
    have hreach : permReach G.φ d' d :=
      (permOrbitMk_eq_iff G.φ).mp (hfeq.trans hd.symm)
    exact hd'.trans (G.polyPath_dartLeftPt_of_permReach hreach)

lemma exists_mem_faceRegion (hconn : G.IsConnected) (hne : Nonempty E) {p : ℝ × ℝ}
    (hp : p ∉ G.graphImage) :
    ∃ f : G.Face, p ∈ G.faceRegion hconn hne f := by
  rcases G.exists_polyPath_to_dartLeftPt_or_east hne hp with heast | ⟨d, hd⟩
  · refine ⟨G.outerFace hconn hne, ?_⟩
    have hpath := heast.trans (G.polyPathDisjoint_symm (G.polyPath_outerDart_east hconn hne))
    exact G.mem_faceRegion_of_polyPath hconn hne
      (G.dartLeftPt_mem_faceRegion hconn hne (G.outerDart hconn hne)) (G.polyPathDisjoint_symm hpath)
  · exact ⟨permOrbitMk G.φ d, G.mem_faceRegion_of_polyPath hconn hne
      (G.dartLeftPt_mem_faceRegion hconn hne d) (G.polyPathDisjoint_symm hd)⟩

lemma pairwise_disjoint_faceRegion (hconn : G.IsConnected) (hne : Nonempty E)
    {f₁ f₂ : G.Face} (hne_f : f₁ ≠ f₂) :
    Disjoint (G.faceRegion hconn hne f₁) (G.faceRegion hconn hne f₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨d₁, rfl⟩ := permOrbitMk_surjective G.φ f₁
  have hpath := G.polyPath_to_dartLeftPt_of_mem_faceRegion hconn hne hp₁ rfl
  have hmem₂ := G.mem_faceRegion_of_polyPath hconn hne hp₂ hpath
  exact hne_f ((G.dartLeftPt_mem_faceRegion_iff hconn hne f₂ d₁).mp hmem₂)

lemma iUnion_faceRegion (hconn : G.IsConnected) (hne : Nonempty E) :
    (⋃ f : G.Face, G.faceRegion hconn hne f) = G.graphImageᶜ := by
  ext p; simp only [Set.mem_iUnion, Set.mem_compl_iff]
  exact ⟨fun ⟨f, hf⟩ => G.faceRegion_subset_compl hconn hne f hf,
    fun hp => G.exists_mem_faceRegion hconn hne hp⟩

lemma isOpen_faceRegion (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) :
    IsOpen (G.faceRegion hconn hne f) := by
  rw [Metric.isOpen_iff]
  intro p hp
  have hpnot : p ∉ G.graphImage := G.faceRegion_subset_compl hconn hne f hp
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_compact_closed isCompact_singleton G.isClosed_graphImage
    (Set.disjoint_singleton_left.mpr hpnot)
  refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
  have hds_pq : distSq p q < δ ^ 2 := distSq_lt_of_dist_lt hδ hq
  have hseg : G.PolyPathDisjoint p q := by
    refine PolyPathDisjoint.seg (Set.disjoint_right.mpr fun z ⟨t, ht, htz⟩ hzG => ?_)
    have hd : δ ^ 2 < distSq p z := hsep p rfl z hzG
    have hz_dist : distSq p z = t ^ 2 * distSq p q := by
      rw [← htz]; unfold distSq segPos; ring
    have ht_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hnonneg : 0 ≤ distSq p q := by unfold distSq; positivity
    nlinarith
  exact G.mem_faceRegion_of_polyPath hconn hne hp hseg

lemma joinedIn_faceRegion_of_polyPath (hconn : G.IsConnected) (hne : Nonempty E) {f : G.Face}
    {p q : ℝ × ℝ} (hp : p ∈ G.faceRegion hconn hne f) (hpath : G.PolyPathDisjoint p q) :
    JoinedIn (G.faceRegion hconn hne f) p q := by
  induction hpath with
  | refl p _ => exact JoinedIn.refl hp
  | @seg a b hdisj =>
    refine ⟨{ toFun := fun t => segPos a b t.1
              continuous_toFun := by
                unfold segPos
                exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  (continuous_subtype_val.mul continuous_const)).prodMk
                  (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                    (continuous_subtype_val.mul continuous_const))
              source' := segPos_zero a b
              target' := segPos_one a b }, fun t => ?_⟩
    have hsub : G.PolyPathDisjoint a (segPos a b t.1) := by
      refine PolyPathDisjoint.seg (Set.disjoint_right.mpr fun z ⟨s, hs, hsz⟩ hzG => ?_)
      have hz_ab : z ∈ closedSeg a b := by
        refine ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩, ?_⟩
        rw [← hsz]; unfold segPos; ext <;> ring
      exact Set.disjoint_left.mp hdisj hzG hz_ab
    exact G.mem_faceRegion_of_polyPath hconn hne hp hsub
  | trans h1 h2 ih1 ih2 =>
    exact (ih1 hp).trans (ih2 (G.mem_faceRegion_of_polyPath hconn hne hp h1))

lemma isPathConnected_faceRegion (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) :
    IsPathConnected (G.faceRegion hconn hne f) := by
  obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
  refine ⟨G.dartLeftPt d, G.dartLeftPt_mem_faceRegion hconn hne d, fun q hq => ?_⟩
  have hpath := G.polyPath_to_dartLeftPt_of_mem_faceRegion hconn hne hq rfl
  exact G.joinedIn_faceRegion_of_polyPath hconn hne
    (G.dartLeftPt_mem_faceRegion hconn hne d) (G.polyPathDisjoint_symm hpath)

lemma isConnected_faceRegion (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) :
    _root_.IsConnected (G.faceRegion hconn hne f) :=
  (G.isPathConnected_faceRegion hconn hne f).isConnected

/-! ### 2. Explicit Bijection Between Combinatorial Faces and Connected Components of `ℝ² \ G.graphImage` -/

/-- The unique combinatorial face containing a given point `p ∉ G.graphImage`. -/
def faceOfPoint (hconn : G.IsConnected) (hne : Nonempty E) (p : ↥(G.graphImageᶜ)) : G.Face :=
  Classical.choose (G.exists_mem_faceRegion hconn hne p.2)

lemma mem_faceRegion_faceOfPoint (hconn : G.IsConnected) (hne : Nonempty E)
    (p : ↥(G.graphImageᶜ)) : p.1 ∈ G.faceRegion hconn hne (G.faceOfPoint hconn hne p) :=
  Classical.choose_spec (G.exists_mem_faceRegion hconn hne p.2)

lemma faceOfPoint_eq_iff (hconn : G.IsConnected) (hne : Nonempty E)
    (p : ↥(G.graphImageᶜ)) (f : G.Face) :
    G.faceOfPoint hconn hne p = f ↔ p.1 ∈ G.faceRegion hconn hne f := by
  constructor
  · rintro rfl; exact G.mem_faceRegion_faceOfPoint hconn hne p
  · intro hp
    by_contra hne_f
    exact Set.disjoint_left.mp (G.pairwise_disjoint_faceRegion hconn hne hne_f)
      (G.mem_faceRegion_faceOfPoint hconn hne p) hp

lemma isClopen_preimage_faceRegion (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) :
    IsClopen (Subtype.val ⁻¹' G.faceRegion hconn hne f : Set ↥(G.graphImageᶜ)) := by
  refine ⟨?_, (G.isOpen_faceRegion hconn hne f).preimage continuous_subtype_val⟩
  rw [← isOpen_compl_iff]
  have hcompl : (Subtype.val ⁻¹' G.faceRegion hconn hne f : Set ↥(G.graphImageᶜ))ᶜ =
      ⋃ g : { g : G.Face // g ≠ f }, Subtype.val ⁻¹' G.faceRegion hconn hne g.1 := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hnot
      obtain ⟨g, hg⟩ := G.exists_mem_faceRegion hconn hne x.2
      exact ⟨g, fun heq => hnot (heq ▸ hg), hg⟩
    · rintro ⟨g, hne_g, hg⟩ hf
      exact Set.disjoint_left.mp (G.pairwise_disjoint_faceRegion hconn hne hne_g) hg hf
  rw [hcompl]
  exact isOpen_iUnion fun g => (G.isOpen_faceRegion hconn hne g.1).preimage continuous_subtype_val

/-- **Connected-Component Bijection:** explicit equivalence matching the combinatorial face cycles
`G.Face` of the planar straight-line graph to the topological connected components of
`ℝ² \ G.graphImage`. -/
def faceComponentEquiv (hconn : G.IsConnected) (hne : Nonempty E) :
    G.Face ≃ ConnectedComponents ↥(G.graphImageᶜ) where
  toFun f :=
    let d := Quotient.out f
    ConnectedComponents.mk ⟨G.dartLeftPt d,
      G.faceRegion_subset_compl hconn hne f
        (Quotient.out_eq f ▸ G.dartLeftPt_mem_faceRegion hconn hne d)⟩
  invFun :=
    Quotient.lift (G.faceOfPoint hconn hne) (by
      intro x y hxy
      set f := G.faceOfPoint hconn hne x
      have hclopen := G.isClopen_preimage_faceRegion hconn hne f
      have hsub : connectedComponent x ⊆ Subtype.val ⁻¹' G.faceRegion hconn hne f :=
        hclopen.connectedComponent_subset (G.mem_faceRegion_faceOfPoint hconn hne x)
      have hy_cc : y ∈ connectedComponent x := by
        change connectedComponent x = connectedComponent y at hxy
        rw [hxy]; exact mem_connectedComponent
      exact ((G.faceOfPoint_eq_iff hconn hne y f).mpr (hsub hy_cc)).symm)
  left_inv f := by
    change G.faceOfPoint hconn hne _ = f
    have hmem : G.dartLeftPt (Quotient.out f) ∈ G.faceRegion hconn hne f := by
      have := G.dartLeftPt_mem_faceRegion hconn hne (Quotient.out f)
      rwa [show permOrbitMk G.φ (Quotient.out f) = f from Quotient.out_eq f] at this
    exact (G.faceOfPoint_eq_iff hconn hne _ f).mpr hmem
  right_inv c := by
    refine Quotient.inductionOn c fun x => ?_
    change ConnectedComponents.mk _ = ConnectedComponents.mk x
    apply Quotient.sound
    set f := G.faceOfPoint hconn hne x
    let d := Quotient.out f
    have hd_eq : permOrbitMk G.φ d = f := Quotient.out_eq f
    have hx_mem : x.1 ∈ G.faceRegion hconn hne f := G.mem_faceRegion_faceOfPoint hconn hne x
    obtain ⟨γ, hγ⟩ := G.joinedIn_faceRegion_of_polyPath hconn hne hx_mem
      (G.polyPath_to_dartLeftPt_of_mem_faceRegion hconn hne hx_mem hd_eq)
    let γ_sub : Path x ⟨G.dartLeftPt d, G.faceRegion_subset_compl hconn hne f
        (hd_eq ▸ G.dartLeftPt_mem_faceRegion hconn hne d)⟩ :=
      { toFun := fun t => ⟨γ t, G.faceRegion_subset_compl hconn hne f (hγ t)⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    exact connectedComponent_eq
      ((isConnected_range γ_sub.continuous).isPreconnected.subset_connectedComponent
        ⟨1, γ_sub.target⟩ ⟨0, γ_sub.source⟩)

/-- Every connected component of `ℝ² \ G.graphImage` equals `G.faceRegion hconn hne f` for the
corresponding combinatorial face `f`. -/
theorem faceComponentEquiv_fiber (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) :
    { p : ℝ × ℝ | ∃ hp : p ∈ G.graphImageᶜ,
      ConnectedComponents.mk ⟨p, hp⟩ = G.faceComponentEquiv hconn hne f } =
    G.faceRegion hconn hne f := by
  ext p; constructor
  · rintro ⟨hp, heq⟩
    have hinv := congrArg (G.faceComponentEquiv hconn hne).symm heq
    rw [Equiv.symm_apply_apply] at hinv
    change G.faceOfPoint hconn hne ⟨p, hp⟩ = f at hinv
    exact (G.faceOfPoint_eq_iff hconn hne ⟨p, hp⟩ f).mp hinv
  · intro hp
    refine ⟨G.faceRegion_subset_compl hconn hne f hp, ?_⟩
    apply (G.faceComponentEquiv hconn hne).symm.injective
    rw [Equiv.symm_apply_apply]
    change G.faceOfPoint hconn hne ⟨p, G.faceRegion_subset_compl hconn hne f hp⟩ = f
    exact (G.faceOfPoint_eq_iff hconn hne _ f).mpr hp

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
