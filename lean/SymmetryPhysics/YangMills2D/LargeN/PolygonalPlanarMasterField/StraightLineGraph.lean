/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1Bridge
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalShoelaceFubini

/-!
# Finite Planar Straight-Line Graphs (PSLGs) and Canonical Bridge to `EmbeddedPiecewiseC1Graph`

Defines finite planar straight-line graphs `StraightLineGraph V E` in `ℝ²` (without requiring
connectivity in the structure so edge-deletion subgraphs work directly in Euler induction) and
proves:

1. **Automatic Distinct Outgoing Tangents (`dartUnitTangent_ne_of_ne`):**
   non-intersection of open segments and vertices automatically forces all darts leaving any vertex
   to have pairwise distinct outgoing unit tangents and `Complex.arg` angles.
2. **Geometric Rotation System `(α, σ_ccw, σ, φ)` and Face Invariants:**
   defines `Face := PermOrbit G.φ`, `graphImage` (compact, closed, 2D Lebesgue measure zero),
   `faceWind`, `faceShoelaceArea`, exact face-sum cancellation `∑ f, faceWind f p = 0`, and
   exact Fubini integration `∫ p, (G.faceWind f p : ℝ) = G.faceShoelaceArea f`.
3. **Canonical Straight-Line Bridge `toEmbeddedGraph`:**
   turns any connected `StraightLineGraph V E` with `Nonempty E` into an
   `EmbeddedPiecewiseC1Graph V E` with identical `(α, σ_ccw, σ, φ)` and
   `faceSignedArea f = G.faceShoelaceArea f`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. Finite Straight-Line Plane Graphs in `ℝ²` -/

/-- A finite straight-line graph embedded in `ℝ²` whose open edges are pairwise disjoint and avoid
all vertices. Connectivity is kept as a separate predicate `IsConnected` so edge-deletion
subgraphs remain `StraightLineGraph`s. -/
structure StraightLineGraph (V E : Type) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] where
  pos : V → ℝ × ℝ
  pos_inj : Function.Injective pos
  src : E → V
  tgt : E → V
  src_ne_tgt : ∀ e : E, src e ≠ tgt e
  seg_disjoint_seg : ∀ {e₁ e₂ : E}, e₁ ≠ e₂ →
    Disjoint (openSeg (pos (src e₁)) (pos (tgt e₁))) (openSeg (pos (src e₂)) (pos (tgt e₂)))
  seg_disjoint_vert : ∀ (e : E) (v : V), pos v ∉ openSeg (pos (src e)) (pos (tgt e))

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-- Graph connectivity predicate on `V`. -/
def IsConnected : Prop :=
  ∀ u v : V, Relation.ReflTransGen
    (fun x y => ∃ e : E, (G.src e = x ∧ G.tgt e = y) ∨ (G.tgt e = x ∧ G.src e = y)) u v

/-- Source vertex of a dart `d = (e, dir)`. -/
def dartVertex (d : E × Bool) : V :=
  if d.2 then G.src d.1 else G.tgt d.1

/-- Target vertex of a dart `d = (e, dir)`. -/
def dartTarget (d : E × Bool) : V :=
  if d.2 then G.tgt d.1 else G.src d.1

/-- Directed displacement vector `pos (dartTarget d) - pos (dartVertex d)`. -/
def dartVel (d : E × Bool) : ℝ × ℝ :=
  sub2 (G.pos (G.dartTarget d)) (G.pos (G.dartVertex d))

/-- Directed segment `(pos (dartVertex d), pos (dartTarget d))` of dart `d`. -/
def dartSeg (d : E × Bool) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (G.pos (G.dartVertex d), G.pos (G.dartTarget d))

/-- Outgoing tangent angle `Complex.arg (dartVel d) ∈ (-π, π]`. -/
def dartAngle (d : E × Bool) : ℝ :=
  tangentAngle (G.dartVel d)

/-- Fixed-point-free edge involution `α (e, b) = (e, !b)`. -/
def α (_ : StraightLineGraph V E) : Equiv.Perm (E × Bool) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv d := by rcases d with ⟨e, b⟩; cases b <;> rfl
  right_inv d := by rcases d with ⟨e, b⟩; cases b <;> rfl

@[simp] lemma α_apply (d : E × Bool) : G.α d = (d.1, !d.2) := rfl

lemma dartVertex_α (d : E × Bool) : G.dartVertex (G.α d) = G.dartTarget d := by
  rcases d with ⟨e, b⟩; cases b <;> rfl

lemma dartTarget_α (d : E × Bool) : G.dartTarget (G.α d) = G.dartVertex d := by
  rcases d with ⟨e, b⟩; cases b <;> rfl

lemma dartVertex_ne_dartTarget (d : E × Bool) : G.dartVertex d ≠ G.dartTarget d := by
  rcases d with ⟨e, b⟩; cases b
  · exact (G.src_ne_tgt e).symm
  · exact G.src_ne_tgt e

lemma dartVel_ne_zero (d : E × Bool) : G.dartVel d ≠ (0, 0) := by
  intro h
  apply G.dartVertex_ne_dartTarget d
  apply G.pos_inj
  have h1 : (G.pos (G.dartTarget d)).1 - (G.pos (G.dartVertex d)).1 = 0 := congrArg Prod.fst h
  have h2 : (G.pos (G.dartTarget d)).2 - (G.pos (G.dartVertex d)).2 = 0 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

lemma openSeg_dartSeg (d : E × Bool) :
    openSeg (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) =
      openSeg (G.pos (G.src d.1)) (G.pos (G.tgt d.1)) := by
  rcases d with ⟨e, b⟩; cases b
  · exact openSeg_symm _ _
  · rfl

lemma closedSeg_dartSeg (d : E × Bool) :
    closedSeg (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) =
      closedSeg (G.pos (G.src d.1)) (G.pos (G.tgt d.1)) := by
  rcases d with ⟨e, b⟩; cases b
  · exact closedSeg_symm _ _
  · rfl

/-- Non-intersection of straight segments automatically forces distinct darts leaving the same
vertex to have distinct unit tangent vectors. -/
theorem dartUnitTangent_ne_of_ne {d₁ d₂ : E × Bool}
    (hv : G.dartVertex d₁ = G.dartVertex d₂) (hne : d₁ ≠ d₂) :
    unitTangent (G.dartVel d₁) ≠ unitTangent (G.dartVel d₂) := by
  intro hu
  have hne_edge : d₁.1 ≠ d₂.1 := by
    intro heq
    rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
    dsimp only at heq; subst heq
    cases b₁ <;> cases b₂
    · exact hne rfl
    · exact (G.src_ne_tgt e₁).symm hv
    · exact G.src_ne_tgt e₁ hv
    · exact hne rfl
  have hn1 : 0 < ‖vecToComplex (G.dartVel d₁)‖ :=
    norm_pos_iff.mpr (vecToComplex_ne_zero (G.dartVel_ne_zero d₁))
  have hn2 : 0 < ‖vecToComplex (G.dartVel d₂)‖ :=
    norm_pos_iff.mpr (vecToComplex_ne_zero (G.dartVel_ne_zero d₂))
  let c := ‖vecToComplex (G.dartVel d₂)‖ / ‖vecToComplex (G.dartVel d₁)‖
  have hc_pos : 0 < c := div_pos hn2 hn1
  have hfst : (G.dartVel d₁).1 / ‖vecToComplex (G.dartVel d₁)‖ =
      (G.dartVel d₂).1 / ‖vecToComplex (G.dartVel d₂)‖ := congrArg Prod.fst hu
  have hsnd : (G.dartVel d₁).2 / ‖vecToComplex (G.dartVel d₁)‖ =
      (G.dartVel d₂).2 / ‖vecToComplex (G.dartVel d₂)‖ := congrArg Prod.snd hu
  have hvel1 : (G.dartVel d₂).1 = c * (G.dartVel d₁).1 := by
    dsimp only [c]; field_simp [hn1.ne', hn2.ne'] at hfst ⊢; linarith
  have hvel2 : (G.dartVel d₂).2 = c * (G.dartVel d₁).2 := by
    dsimp only [c]; field_simp [hn1.ne', hn2.ne'] at hsnd ⊢; linarith
  rcases lt_trichotomy c 1 with hlt | heq | hgt
  · have hmem : G.pos (G.dartTarget d₂) ∈
        openSeg (G.pos (G.dartVertex d₁)) (G.pos (G.dartTarget d₁)) := by
      refine ⟨c, ⟨hc_pos, hlt⟩, Prod.ext ?_ ?_⟩
      · simp only [segPos, dartVel, sub2] at hvel1 ⊢; rw [hv] at hvel1 ⊢; linarith
      · simp only [segPos, dartVel, sub2] at hvel2 ⊢; rw [hv] at hvel2 ⊢; linarith
    rw [G.openSeg_dartSeg d₁] at hmem
    exact G.seg_disjoint_vert d₁.1 (G.dartTarget d₂) hmem
  · have hm1 : segPos (G.pos (G.dartVertex d₁)) (G.pos (G.dartTarget d₁)) (1 / 2) ∈
        openSeg (G.pos (G.src d₁.1)) (G.pos (G.tgt d₁.1)) := by
      rw [← G.openSeg_dartSeg d₁]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hm2 : segPos (G.pos (G.dartVertex d₁)) (G.pos (G.dartTarget d₁)) (1 / 2) ∈
        openSeg (G.pos (G.src d₂.1)) (G.pos (G.tgt d₂.1)) := by
      rw [← G.openSeg_dartSeg d₂]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Prod.ext ?_ ?_⟩
      · simp only [segPos, dartVel, sub2] at hvel1 ⊢; rw [heq] at hvel1; rw [hv] at hvel1 ⊢; linarith
      · simp only [segPos, dartVel, sub2] at hvel2 ⊢; rw [heq] at hvel2; rw [hv] at hvel2 ⊢; linarith
    exact Set.disjoint_left.mp (G.seg_disjoint_seg hne_edge) hm1 hm2
  · have hmem : G.pos (G.dartTarget d₁) ∈
        openSeg (G.pos (G.dartVertex d₂)) (G.pos (G.dartTarget d₂)) := by
      refine ⟨1 / c, ⟨div_pos one_pos hc_pos, (div_lt_one hc_pos).mpr hgt⟩, Prod.ext ?_ ?_⟩
      · simp only [segPos, dartVel, sub2] at hvel1 ⊢; rw [hv] at hvel1
        field_simp [hc_pos.ne']; linarith
      · simp only [segPos, dartVel, sub2] at hvel2 ⊢; rw [hv] at hvel2
        field_simp [hc_pos.ne']; linarith
    rw [G.openSeg_dartSeg d₂] at hmem
    exact G.seg_disjoint_vert d₂.1 (G.dartTarget d₁) hmem

lemma dartAngle_inj_on_fiber {d₁ d₂ : E × Bool} (hv : G.dartVertex d₁ = G.dartVertex d₂)
    (ha : G.dartAngle d₁ = G.dartAngle d₂) : d₁ = d₂ := by
  by_contra hne
  have hu := (tangentAngle_eq_iff_unitTangent_eq (G.dartVel_ne_zero d₁) (G.dartVel_ne_zero d₂)).mp ha
  exact G.dartUnitTangent_ne_of_ne hv hne hu

/-! ### 2. Geometric Rotation System and Face Invariants -/

/-- Darts leaving vertex `v`, sorted in strictly increasing counterclockwise order of `dartAngle`. -/
def fiberList (v : V) : List (E × Bool) :=
  ((Finset.univ.filter (fun d : E × Bool => G.dartVertex d = v)).toList).mergeSort
    (fun d₁ d₂ => decide (G.dartAngle d₁ ≤ G.dartAngle d₂))

lemma mem_fiberList_iff (v : V) (d : E × Bool) : d ∈ G.fiberList v ↔ G.dartVertex d = v := by
  unfold fiberList
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_filter]; simp

lemma fiberList_nodup (v : V) : (G.fiberList v).Nodup :=
  ((List.mergeSort_perm _ _).nodup_iff).mpr (Finset.nodup_toList _)

lemma fiberList_pairwise_lt (v : V) :
    (G.fiberList v).Pairwise (fun d₁ d₂ => G.dartAngle d₁ < G.dartAngle d₂) := by
  have hle : (G.fiberList v).Pairwise (fun d₁ d₂ => G.dartAngle d₁ ≤ G.dartAngle d₂) := by
    have hms := List.pairwise_mergeSort
      (l := (Finset.univ.filter (fun d : E × Bool => G.dartVertex d = v)).toList)
      (le := fun d₁ d₂ => decide (G.dartAngle d₁ ≤ G.dartAngle d₂))
      (fun _ _ _ hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total (G.dartAngle a) (G.dartAngle b) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
    exact hms.imp fun h => of_decide_eq_true h
  have hpair := List.pairwise_and_iff.mpr ⟨hle, G.fiberList_nodup v⟩
  refine pairwise_imp_of_mem hpair fun a ha b hb h => ?_
  refine lt_of_le_of_ne h.1 fun heq => h.2 ?_
  exact G.dartAngle_inj_on_fiber
    (((G.mem_fiberList_iff v a).mp ha).trans ((G.mem_fiberList_iff v b).mp hb).symm) heq

/-- Counterclockwise cyclic vertex-rotation permutation `σ_ccw`. -/
def σ_ccw : Equiv.Perm (E × Bool) where
  toFun d := cycleOfList (G.fiberList (G.dartVertex d)) d
  invFun d := cycleOfListInv (G.fiberList (G.dartVertex d)) d
  left_inv d := by
    dsimp only
    have hv : G.dartVertex (cycleOfList (G.fiberList (G.dartVertex d)) d) = G.dartVertex d :=
      (G.mem_fiberList_iff _ _).mp
        ((cycleOfList_mem_iff d).mpr ((G.mem_fiberList_iff _ _).mpr rfl))
    rw [hv, cycleOfListInv_cycleOfList (G.fiberList_nodup _)]
  right_inv d := by
    dsimp only
    have hv : G.dartVertex (cycleOfListInv (G.fiberList (G.dartVertex d)) d) = G.dartVertex d :=
      (G.mem_fiberList_iff _ _).mp
        ((cycleOfListInv_mem_iff d).mpr ((G.mem_fiberList_iff _ _).mpr rfl))
    rw [hv, cycleOfList_cycleOfListInv (G.fiberList_nodup _)]

/-- Clockwise vertex-rotation permutation `σ := σ_ccw⁻¹`. -/
def σ : Equiv.Perm (E × Bool) := G.σ_ccw⁻¹

/-- Face-boundary permutation `φ := σ * α`. -/
def φ : Equiv.Perm (E × Bool) := G.σ * G.α

/-- Faces (`φ`-orbits) of the straight-line graph. -/
abbrev Face : Type := PermOrbit G.φ

lemma dartVertex_σ_ccw (d : E × Bool) : G.dartVertex (G.σ_ccw d) = G.dartVertex d :=
  (G.mem_fiberList_iff _ _).mp
    ((cycleOfList_mem_iff d).mpr ((G.mem_fiberList_iff _ _).mpr rfl))

lemma dartVertex_σ (d : E × Bool) : G.dartVertex (G.σ d) = G.dartVertex d := by
  have h := G.dartVertex_σ_ccw (G.σ d); simpa [σ] using h.symm

lemma dartVertex_φ (d : E × Bool) : G.dartVertex (G.φ d) = G.dartTarget d := by
  change G.dartVertex (G.σ (G.α d)) = G.dartTarget d
  rw [G.dartVertex_σ, G.dartVertex_α]

/-- Point-set image `⋃ e, [pos (src e), pos (tgt e)]` of `G` in `ℝ²`. -/
def graphImage : Set (ℝ × ℝ) :=
  ⋃ e : E, closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))

lemma isCompact_graphImage : IsCompact G.graphImage :=
  isCompact_iUnion fun _ => isCompact_closedSeg _ _

lemma isClosed_graphImage : IsClosed G.graphImage :=
  G.isCompact_graphImage.isClosed

lemma volume_graphImage_eq_zero : volume G.graphImage = 0 :=
  measure_iUnion_null fun _ => volume_closedSeg_eq_zero _ _

lemma pos_mem_graphImage_of_incident {v : V} {e : E} (h : G.src e = v ∨ G.tgt e = v) :
    G.pos v ∈ G.graphImage := by
  refine Set.mem_iUnion.mpr ⟨e, ?_⟩
  rcases h with rfl | rfl
  · exact left_mem_closedSeg _ _
  · exact right_mem_closedSeg _ _

open Classical in
/-- Oriented winding number `faceWind f p` of face `f` around `p ∈ ℝ²`. -/
def faceWind (f : G.Face) (p : ℝ × ℝ) : ℤ :=
  ∑ d ∈ Finset.univ.filter (fun d : E × Bool => permOrbitMk G.φ d = f),
    segWind (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) p

open Classical in
/-- Exact shoelace signed area of face `f`. -/
def faceShoelaceArea (f : G.Face) : ℝ :=
  (1 / 2 : ℝ) * ∑ d ∈ Finset.univ.filter (fun d : E × Bool => permOrbitMk G.φ d = f),
    cross2 (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d))

lemma isClosedSegWalk_orbitList (d : E × Bool) :
    IsClosedSegWalk ((permOrbitList G.φ d).map G.dartSeg) := by
  intro i hi
  simp only [List.getElem_map, List.length_map, permOrbitList, List.length_range,
    List.getElem_range, dartSeg]
  have hpow : (G.φ ^ ((i + 1) % permPeriod G.φ d)) d = G.φ ((G.φ ^ i) d) := by
    rw [pow_mod_permPeriod, pow_succ', Equiv.Perm.mul_apply]
  rw [hpow, G.dartVertex_φ]

lemma faceWind_eq_walkWind_orbitList (d : E × Bool) (p : ℝ × ℝ) :
    G.faceWind (permOrbitMk G.φ d) p = walkWind ((permOrbitList G.φ d).map G.dartSeg) p := by
  classical
  unfold faceWind walkWind
  rw [List.map_map]
  have hset : (permOrbitList G.φ d).toFinset =
      Finset.univ.filter (fun d' : E × Bool => permOrbitMk G.φ d' = permOrbitMk G.φ d) := by
    ext d'; simp [mem_permOrbitList_iff]
  rw [← hset, List.sum_toFinset _ (permOrbitList_nodup G.φ d)]; rfl

lemma faceShoelaceArea_eq_shoelaceArea_orbitList (d : E × Bool) :
    G.faceShoelaceArea (permOrbitMk G.φ d) = shoelaceArea ((permOrbitList G.φ d).map G.dartSeg) := by
  classical
  unfold faceShoelaceArea shoelaceArea
  rw [List.map_map]
  have hset : (permOrbitList G.φ d).toFinset =
      Finset.univ.filter (fun d' : E × Bool => permOrbitMk G.φ d' = permOrbitMk G.φ d) := by
    ext d'; simp [mem_permOrbitList_iff]
  rw [← hset, List.sum_toFinset _ (permOrbitList_nodup G.φ d)]; rfl

/-- Exact face-sum cancellation `∑ f, G.faceWind f p = 0` at every point `p ∈ ℝ²`. -/
theorem sum_faceWind_eq_zero (p : ℝ × ℝ) :
    letI : Fintype G.Face := Fintype.ofFinite G.Face
    ∑ f : G.Face, G.faceWind f p = 0 := by
  classical
  let : Fintype G.Face := Fintype.ofFinite G.Face
  unfold faceWind
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := permOrbitMk G.φ) (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Fintype.sum_bool]
  change segWind (G.pos (G.src e)) (G.pos (G.tgt e)) p +
    segWind (G.pos (G.tgt e)) (G.pos (G.src e)) p = 0
  rw [segWind_rev]; ring

/-- Exact 2D Lebesgue Fubini integration of `G.faceWind f` equals `G.faceShoelaceArea f`. -/
theorem integral_faceWind_eq_faceShoelaceArea (f : G.Face) :
    Integrable (fun p : ℝ × ℝ => (G.faceWind f p : ℝ)) volume ∧
    ∫ p : ℝ × ℝ, (G.faceWind f p : ℝ) = G.faceShoelaceArea f := by
  obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
  have hfun : (fun p : ℝ × ℝ => (G.faceWind (permOrbitMk G.φ d) p : ℝ)) =
      fun p => (walkWind ((permOrbitList G.φ d).map G.dartSeg) p : ℝ) :=
    funext fun p => by rw [G.faceWind_eq_walkWind_orbitList]
  rw [hfun, G.faceShoelaceArea_eq_shoelaceArea_orbitList]
  exact integral_walkWind_eq_shoelaceArea (G.isClosedSegWalk_orbitList d)

/-! ### 3. Canonical Bridge to `EmbeddedPiecewiseC1Graph` -/

/-- Straight-line `PiecewiseC1Arc` from `a` to `b` (`b ≠ a`). -/
def segPiecewiseC1Arc (a b : ℝ × ℝ) (h : b ≠ a) : PiecewiseC1Arc where
  pos t := segPos a b t
  vel _ := sub2 b a
  hasDeriv t _ := by
    refine ⟨?_, ?_⟩
    · have h1 : (fun s : ℝ => (segPos a b s).1) = fun s => a.1 + s * (b.1 - a.1) := by
        funext s; unfold segPos; ring
      rw [h1]
      have hd : HasDerivAt (fun s : ℝ => s * (b.1 - a.1)) (1 * (b.1 - a.1)) t :=
        (hasDerivAt_id t).mul_const (b.1 - a.1)
      simpa [sub2] using hd.const_add a.1
    · have h2 : (fun s : ℝ => (segPos a b s).2) = fun s => a.2 + s * (b.2 - a.2) := by
        funext s; unfold segPos; ring
      rw [h2]
      have hd : HasDerivAt (fun s : ℝ => s * (b.2 - a.2)) (1 * (b.2 - a.2)) t :=
        (hasDerivAt_id t).mul_const (b.2 - a.2)
      simpa [sub2] using hd.const_add a.2
  cont_vel := continuousOn_const
  vel_ne_zero _ _ h0 := by
    apply h
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h0)) (sub_eq_zero.mp (congrArg Prod.snd h0))
  injOn_Ioo t₁ _ t₂ _ heq := by
    by_contra hne
    have h1 : (t₁ - t₂) * (b.1 - a.1) = 0 := by
      have := congrArg Prod.fst heq; unfold segPos at this; linarith
    have h2 : (t₁ - t₂) * (b.2 - a.2) = 0 := by
      have := congrArg Prod.snd heq; unfold segPos at this; linarith
    have ht : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
    apply h
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ht))
      (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ht))

/-- Exact Green's-theorem line integral of a straight segment equals `(1 / 2) * cross2 a b`. -/
lemma arcGreenIntegral_segPiecewiseC1Arc (a b : ℝ × ℝ) (h : b ≠ a) :
    arcGreenIntegral (segPiecewiseC1Arc a b h) = (1 / 2 : ℝ) * cross2 a b := by
  unfold arcGreenIntegral
  congr 1
  have hconst : (fun t : ℝ => ((segPiecewiseC1Arc a b h).pos t).1 * ((segPiecewiseC1Arc a b h).vel t).2 -
      ((segPiecewiseC1Arc a b h).pos t).2 * ((segPiecewiseC1Arc a b h).vel t).1) =
      fun _ => cross2 a b := by
    funext t; simp only [segPiecewiseC1Arc, segPos, sub2, cross2]; ring
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Canonical `EmbeddedPiecewiseC1Graph V E` constructed from any connected `StraightLineGraph`
with `Nonempty E`. -/
def toEmbeddedGraph (hconn : G.IsConnected) (hne : Nonempty E) : EmbeddedPiecewiseC1Graph V E where
  nonempty_edges := hne
  vertexPos := G.pos
  vertexPos_inj := G.pos_inj
  src := G.src
  tgt := G.tgt
  arc e := segPiecewiseC1Arc (G.pos (G.src e)) (G.pos (G.tgt e))
    (fun h => (G.src_ne_tgt e).symm (G.pos_inj h))
  arc_src e := segPos_zero _ _
  arc_tgt e := segPos_one _ _
  arc_interiors_disjoint hne_e t₁ ht₁ t₂ ht₂ heq :=
    Set.disjoint_left.mp (G.seg_disjoint_seg hne_e) ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq.symm⟩
  arc_interior_disjoint_vertices e t ht v heq :=
    G.seg_disjoint_vert e v ⟨t, ht, heq⟩
  connected := hconn
  transverse_crossings d₁ d₂ hv hne_d := by
    have hvel : ∀ d : E × Bool,
        (if d.2 then sub2 (G.pos (G.tgt d.1)) (G.pos (G.src d.1))
          else (-(sub2 (G.pos (G.tgt d.1)) (G.pos (G.src d.1))).1,
                -(sub2 (G.pos (G.tgt d.1)) (G.pos (G.src d.1))).2)) = G.dartVel d := by
      rintro ⟨e, b⟩; cases b
      · simp [dartVel, dartTarget, dartVertex, sub2]
      · rfl
    change unitTangent (if d₁.2 then sub2 (G.pos (G.tgt d₁.1)) (G.pos (G.src d₁.1))
        else (-(sub2 (G.pos (G.tgt d₁.1)) (G.pos (G.src d₁.1))).1,
              -(sub2 (G.pos (G.tgt d₁.1)) (G.pos (G.src d₁.1))).2)) ≠
      unitTangent (if d₂.2 then sub2 (G.pos (G.tgt d₂.1)) (G.pos (G.src d₂.1))
        else (-(sub2 (G.pos (G.tgt d₂.1)) (G.pos (G.src d₂.1))).1,
              -(sub2 (G.pos (G.tgt d₂.1)) (G.pos (G.src d₂.1))).2))
    rw [hvel d₁, hvel d₂]
    exact G.dartUnitTangent_ne_of_ne hv hne_d

lemma toEmbeddedGraph_dartVel (hconn : G.IsConnected) (hne : Nonempty E) (d : E × Bool) :
    (G.toEmbeddedGraph hconn hne).dartVel d = G.dartVel d := by
  rcases d with ⟨e, b⟩; cases b
  · simp [EmbeddedPiecewiseC1Graph.dartVel, toEmbeddedGraph, segPiecewiseC1Arc,
      dartVel, dartTarget, dartVertex, sub2]
  · rfl

lemma toEmbeddedGraph_fiberList (hconn : G.IsConnected) (hne : Nonempty E) (v : V) :
    (G.toEmbeddedGraph hconn hne).fiberList v = G.fiberList v := by
  refine list_eq_of_pairwise_lt (f := G.dartAngle) ?_ (G.fiberList_pairwise_lt v) ?_
  · have h := (G.toEmbeddedGraph hconn hne).fiberList_pairwise_lt v
    simpa only [EmbeddedPiecewiseC1Graph.dartAngle, dartAngle,
      G.toEmbeddedGraph_dartVel hconn hne] using h
  · intro d
    rw [(G.toEmbeddedGraph hconn hne).mem_fiberList_iff, G.mem_fiberList_iff]; rfl

lemma toEmbeddedGraph_α (hconn : G.IsConnected) (hne : Nonempty E) :
    (G.toEmbeddedGraph hconn hne).α = G.α := rfl

lemma toEmbeddedGraph_σ_ccw (hconn : G.IsConnected) (hne : Nonempty E) :
    (G.toEmbeddedGraph hconn hne).σ_ccw = G.σ_ccw :=
  Equiv.ext fun d => by
    change cycleOfList ((G.toEmbeddedGraph hconn hne).fiberList (G.dartVertex d)) d =
      cycleOfList (G.fiberList (G.dartVertex d)) d
    rw [G.toEmbeddedGraph_fiberList hconn hne]

lemma toEmbeddedGraph_σ (hconn : G.IsConnected) (hne : Nonempty E) :
    (G.toEmbeddedGraph hconn hne).σ = G.σ := by
  simp [EmbeddedPiecewiseC1Graph.σ, σ, G.toEmbeddedGraph_σ_ccw hconn hne]

lemma toEmbeddedGraph_φ (hconn : G.IsConnected) (hne : Nonempty E) :
    (G.toEmbeddedGraph hconn hne).φ = G.φ := by
  simp [EmbeddedPiecewiseC1Graph.φ, φ, G.toEmbeddedGraph_σ hconn hne, G.toEmbeddedGraph_α hconn hne]

lemma toEmbeddedGraph_dartGreenIntegral (hconn : G.IsConnected) (hne : Nonempty E) (d : E × Bool) :
    (G.toEmbeddedGraph hconn hne).dartGreenIntegral d =
      (1 / 2 : ℝ) * cross2 (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) := by
  rcases d with ⟨e, b⟩; cases b
  · simp only [EmbeddedPiecewiseC1Graph.dartGreenIntegral, EmbeddedPiecewiseC1Graph.dartArc,
      Bool.false_eq_true, ↓reduceIte, arcGreenIntegral_reverse, toEmbeddedGraph,
      arcGreenIntegral_segPiecewiseC1Arc, dartVertex, dartTarget]
    rw [cross2_anticomm]; ring
  · simp only [EmbeddedPiecewiseC1Graph.dartGreenIntegral, EmbeddedPiecewiseC1Graph.dartArc,
      ↓reduceIte, toEmbeddedGraph, arcGreenIntegral_segPiecewiseC1Arc, dartVertex, dartTarget]

lemma toEmbeddedGraph_faceSignedArea (hconn : G.IsConnected) (hne : Nonempty E) (d : E × Bool) :
    (G.toEmbeddedGraph hconn hne).faceSignedArea (permOrbitMk (G.toEmbeddedGraph hconn hne).φ d) =
      G.faceShoelaceArea (permOrbitMk G.φ d) := by
  classical
  rw [(G.toEmbeddedGraph hconn hne).faceSignedArea_eq_signedArea_orbitList d,
    G.toEmbeddedGraph_φ hconn hne, G.faceShoelaceArea_eq_shoelaceArea_orbitList d]
  unfold EmbeddedPiecewiseC1Graph.signedArea shoelaceArea
  rw [List.map_map]
  have hcongr : (permOrbitList G.φ d).map (G.toEmbeddedGraph hconn hne).dartGreenIntegral =
      (permOrbitList G.φ d).map (fun x => (1 / 2 : ℝ) * cross2 (G.pos (G.dartVertex x)) (G.pos (G.dartTarget x))) :=
    List.map_congr_left fun x _ => G.toEmbeddedGraph_dartGreenIntegral hconn hne x
  rw [hcongr]
  clear hcongr
  induction permOrbitList G.φ d with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Function.comp_def, dartSeg] at ih ⊢; linarith

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
