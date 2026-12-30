/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.PlanarTreeDuality
import SymmetryPhysics.YangMills2D.LargeN.PlanarGraphReduction.PlanarGraphReductionMaster

/-!
# Automatic Triangulation of Combinatorial Planar Maps and Bridge to Lévy's Master Field

Converts any finite connected combinatorial planar map `M : CombinatorialPlanarMap D` (supplied
with only raw dart permutations `(α, σ)`, Euler sphere planarity `|V| - |E| + |F| = 2`, a
distinguished outer face `outerFace`, and positive bounded-face areas `area : M.BoundedFace → ℝ`)
into a `PlanarGraphReduction.PlanarGraph M.numVertices M.numEdges (M.numFaces - 1)` with:

1. **Automatic Rooted Primal Spanning Tree:** transported from `M.primalTree` (`|T| = |V| - 1`);
2. **Automatic Lower-Triangular Peeling Order:** obtained by reversing the discovery order of the
   dual spanning tree `M.dualTree` rooted at `M.outerFace`, anchoring each bounded face boundary
   at the unique dart of its own dual-tree parent edge (`facePrefix = []`, `faceSuffix_lt`);
3. **Direct Composition with `PlanarGraphReductionMaster`:** proves that every finite connected
   combinatorial planar map enjoys exact `U(N)`/`SU(N)`/`SU(2)` Haar pushforwards, automatic
   `Z = 1`, exact `SU(2)` Borel measure pushforward, Driver's reduction to independent faces,
   uniform compact-box `O(1 / N²)` convergence, all-tuple factorization to `levyMasterField`, and
   `O(1 / N²)` two-loop covariance decay.
-/

namespace SymmetryPhysics.YangMills2D.PlanarMapTriangulation

open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField
open SymmetryPhysics.LatticeGauge.SU2Temporal

namespace CombinatorialPlanarMap

noncomputable section Bridge

open Classical

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialPlanarMap D)

/-- Canonical `Fin`-indexing of vertices `M.Vertex ≃ Fin M.numVertices`. -/
noncomputable def vertexEquiv : M.Vertex ≃ Fin M.numVertices :=
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := M.Vertex)).symm

/-- Canonical `Fin`-indexing of edges `M.Edge ≃ Fin M.numEdges`. -/
noncomputable def edgeEquiv : M.Edge ≃ Fin M.numEdges :=
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := M.Edge)).symm

/-- Oriented edge endpoints in `Fin M.numVertices`. -/
noncomputable def finSrc (e : Fin M.numEdges) : Fin M.numVertices :=
  M.vertexEquiv (M.srcEdge (M.edgeEquiv.symm e))

noncomputable def finTgt (e : Fin M.numEdges) : Fin M.numVertices :=
  M.vertexEquiv (M.tgtEdge (M.edgeEquiv.symm e))

/-- Tree-edge indicator on `Fin M.numEdges`. -/
noncomputable def isTreeEdgeFin (e : Fin M.numEdges) : Bool :=
  decide (M.edgeEquiv.symm e ∈ M.primalTree.edgeFinset)

/-- Translate a dart `d : D` to its oriented edge step `(e, dir) : Fin M.numEdges × Bool`. -/
noncomputable def dartToFinStep (d : D) : Fin M.numEdges × Bool :=
  (M.edgeEquiv (M.edgeOf d), M.dartDir d)

lemma walkStepSrc_dartToFinStep (d : D) :
    walkStepSrc M.finSrc M.finTgt (M.dartToFinStep d) = M.vertexEquiv (M.vertexOf d) := by
  unfold walkStepSrc finSrc finTgt dartToFinStep
  have h1 := M.vertexOf_dartEquiv_inv (M.dartEquivEdgeBool d)
  rw [M.dartEquivEdgeBool.symm_apply_apply] at h1
  dsimp only [dartEquivEdgeBool, Equiv.coe_fn_mk] at h1
  rw [M.edgeEquiv.symm_apply_apply]
  cases hdir : M.dartDir d <;> simp [h1, hdir]

lemma walkStepTgt_dartToFinStep (d : D) :
    walkStepTgt M.finSrc M.finTgt (M.dartToFinStep d) = M.vertexEquiv (M.vertexOf (M.α d)) := by
  unfold walkStepTgt finSrc finTgt dartToFinStep
  have h1 := M.vertexOf_α_dartEquiv_inv (M.dartEquivEdgeBool d)
  rw [M.dartEquivEdgeBool.symm_apply_apply] at h1
  dsimp only [dartEquivEdgeBool, Equiv.coe_fn_mk] at h1
  rw [M.edgeEquiv.symm_apply_apply]
  cases hdir : M.dartDir d <;> simp [h1, hdir]

/-- Face-boundary walk starting at dart `d` obtained from its cyclic `φ`-orbit list. -/
noncomputable def faceWalkFromDart (d : D) : List (Fin M.numEdges × Bool) :=
  (permOrbitList M.φ d).map M.dartToFinStep

lemma faceWalkFromDart_closed (d : D) :
    IsClosedWalk M.finSrc M.finTgt (M.vertexEquiv (M.vertexOf d)) (M.faceWalkFromDart d) := by
  have hpow : ∀ (n : ℕ),
      IsWalk M.finSrc M.finTgt (M.vertexEquiv (M.vertexOf d))
        (M.vertexEquiv (M.vertexOf ((M.φ ^ n) d)))
        (((List.range n).map fun k => (M.φ ^ k) d).map M.dartToFinStep) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.map_append, List.map_singleton]
      refine isWalk_append ih ⟨M.walkStepSrc_dartToFinStep ((M.φ ^ n) d), ?_⟩
      rw [M.walkStepTgt_dartToFinStep, ← M.vertexOf_φ, pow_succ', Equiv.Perm.mul_apply]
      rfl
  have h := hpow (permPeriod M.φ d)
  rw [pow_permPeriod] at h
  exact h

/-- Reversed discovery index `revIdx i = (|F| - 1) - 1 - i` into `M.dualTree.steps`. -/
def revIdx (i : Fin (M.numFaces - 1)) : ℕ :=
  (M.numFaces - 1) - 1 - i.1

lemma revIdx_lt (i : Fin (M.numFaces - 1)) : M.revIdx i < M.dualTree.steps.length := by
  rw [M.dualTree_steps_length]; unfold revIdx; omega

/-- `(face, parentNonTreeEdge)` pair assigned to peeling index `i : Fin (|F| - 1)`. -/
noncomputable def peeledPair (i : Fin (M.numFaces - 1)) : M.Face × M.NonTreeEdge :=
  M.dualTree.steps[M.revIdx i]'(M.revIdx_lt i)

/-- Bounded face assigned to peeling index `i : Fin (|F| - 1)`. -/
noncomputable def peeledFace (i : Fin (M.numFaces - 1)) : M.BoundedFace :=
  ⟨(M.peeledPair i).1, M.dualTree.steps_fst_ne_root _ (List.getElem_mem (M.revIdx_lt i))⟩

/-- Non-tree edge assigned to peeling index `i : Fin (|F| - 1)`. -/
noncomputable def peeledNonTree (i : Fin (M.numFaces - 1)) : M.NonTreeEdge :=
  (M.peeledPair i).2

lemma peeledFace_injective : Function.Injective M.peeledFace := by
  intro i j hij
  have hval : (M.peeledPair i).1 = (M.peeledPair j).1 := congrArg Subtype.val hij
  have hidx := M.dualTree.steps_fst_injective (M.revIdx_lt i) (M.revIdx_lt j) hval
  apply Fin.ext
  unfold revIdx at hidx
  omega

lemma peeledNonTree_injective : Function.Injective M.peeledNonTree := by
  intro i j hij
  have hidx := M.dualTree.steps_snd_injective (M.revIdx_lt i) (M.revIdx_lt j) hij
  apply Fin.ext
  unfold revIdx at hidx
  omega

/-- Bijection `Fin (|F| - 1) ≃ M.BoundedFace` given by reversed dual-tree peeling. -/
noncomputable def boundedFaceEquiv : Fin (M.numFaces - 1) ≃ M.BoundedFace := by
  haveI : Fintype M.BoundedFace := Fintype.ofFinite M.BoundedFace
  have hcard : Fintype.card (Fin (M.numFaces - 1)) = Fintype.card M.BoundedFace := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, M.card_boundedFace]
  exact Equiv.ofBijective M.peeledFace
    ((Fintype.bijective_iff_injective_and_card M.peeledFace).mpr ⟨M.peeledFace_injective, hcard⟩)

/-- Bijection `Fin (|F| - 1) ≃ { e : Fin M.numEdges // M.isTreeEdgeFin e = false }` pairing each
peeled bounded face with its dual-tree parent edge. -/
noncomputable def nonTreeEdgeEquiv :
    Fin (M.numFaces - 1) ≃ { e : Fin M.numEdges // M.isTreeEdgeFin e = false } := by
  let toF : Fin (M.numFaces - 1) → { e : Fin M.numEdges // M.isTreeEdgeFin e = false } :=
    fun i => ⟨M.edgeEquiv (M.peeledNonTree i).1, by
      unfold isTreeEdgeFin
      rw [M.edgeEquiv.symm_apply_apply, decide_eq_false (M.peeledNonTree i).2]⟩
  have hinj : Function.Injective toF := by
    intro i j hij
    have h1 : M.edgeEquiv (M.peeledNonTree i).1 = M.edgeEquiv (M.peeledNonTree j).1 :=
      congrArg Subtype.val hij
    exact M.peeledNonTree_injective (Subtype.ext (M.edgeEquiv.injective h1))
  have hcard_nt : Fintype.card { e : Fin M.numEdges // M.isTreeEdgeFin e = false } =
      Fintype.card M.NonTreeEdge := by
    refine Fintype.card_congr
      { toFun := fun ⟨e, he⟩ => ⟨M.edgeEquiv.symm e, by
          unfold isTreeEdgeFin at he; exact of_decide_eq_false he⟩
        invFun := fun ⟨e, he⟩ => ⟨M.edgeEquiv e, by
          unfold isTreeEdgeFin; rw [M.edgeEquiv.symm_apply_apply, decide_eq_false he]⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext (M.edgeEquiv.apply_symm_apply e)
        right_inv := fun ⟨e, _⟩ => Subtype.ext (M.edgeEquiv.symm_apply_apply e) }
  have hcard : Fintype.card (Fin (M.numFaces - 1)) =
      Fintype.card { e : Fin M.numEdges // M.isTreeEdgeFin e = false } := by
    rw [Fintype.card_fin, hcard_nt, M.card_nonTreeEdge]
  exact Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcard⟩)

lemma nonTreeEdgeEquiv_val (i : Fin (M.numFaces - 1)) :
    (M.nonTreeEdgeEquiv i).1 = M.edgeEquiv (M.peeledNonTree i).1 := rfl

/-- Unique dart of the dual-tree parent edge `peeledNonTree i` lying on the boundary of
`peeledFace i`. -/
noncomputable def peeledAnchorDart (i : Fin (M.numFaces - 1)) : D :=
  let e := (M.peeledNonTree i).1
  if M.faceOf (M.repDart e) = (M.peeledFace i).1 then M.repDart e else M.α (M.repDart e)

lemma edgeOf_peeledAnchorDart (i : Fin (M.numFaces - 1)) :
    M.edgeOf (M.peeledAnchorDart i) = (M.peeledNonTree i).1 := by
  unfold peeledAnchorDart; dsimp only
  split_ifs
  · exact M.edgeOf_repDart _
  · rw [M.edgeOf_α, M.edgeOf_repDart]

lemma faceOf_peeledAnchorDart (i : Fin (M.numFaces - 1)) :
    M.faceOf (M.peeledAnchorDart i) = (M.peeledFace i).1 := by
  unfold peeledAnchorDart; dsimp only
  split_ifs with h
  · exact h
  · rcases M.dualTree.step_endpoints_prefix (M.revIdx i) (M.revIdx_lt i) with ⟨hs, _⟩ | ⟨ht, _⟩
    · exact absurd hs h
    · exact ht

lemma faceOf_α_peeledAnchorDart_ne (i : Fin (M.numFaces - 1)) :
    M.faceOf (M.α (M.peeledAnchorDart i)) ≠ (M.peeledFace i).1 := by
  have hne : M.faceLeft (M.peeledNonTree i).1 ≠ M.faceRight (M.peeledNonTree i).1 :=
    M.nonTreeEdge_distinct_faces (M.peeledNonTree i)
  unfold peeledAnchorDart; dsimp only
  split_ifs with h
  · rw [← h]; exact hne.symm
  · rw [M.α_involution]; exact h

/-- Transport a multigraph walk on `(M.Vertex, M.Edge)` to a `Fin`-indexed walk. -/
noncomputable def mgWalkToFin (w : List (M.Edge × Bool)) : List (Fin M.numEdges × Bool) :=
  w.map fun s => (M.edgeEquiv s.1, s.2)

lemma isWalk_mgWalkToFin {u v : M.Vertex} {w : List (M.Edge × Bool)}
    (hw : IsMGWalk M.srcEdge M.tgtEdge u v w) :
    IsWalk M.finSrc M.finTgt (M.vertexEquiv u) (M.vertexEquiv v) (M.mgWalkToFin w) := by
  induction w generalizing u with
  | nil => exact congrArg M.vertexEquiv hw
  | cons s w ih =>
    refine ⟨?_, ?_⟩
    · rcases s with ⟨e, b⟩
      cases b
      · simp only [walkStepSrc, Bool.false_eq_true, ↓reduceIte, finTgt, M.edgeEquiv.symm_apply_apply]
        exact congrArg M.vertexEquiv hw.1
      · simp only [walkStepSrc, ↓reduceIte, finSrc, M.edgeEquiv.symm_apply_apply]
        exact congrArg M.vertexEquiv hw.1
    · have htgt : walkStepTgt M.finSrc M.finTgt (M.edgeEquiv s.1, s.2) =
          M.vertexEquiv (mgWalkTgt M.srcEdge M.tgtEdge s) := by
        rcases s with ⟨e, b⟩
        cases b <;> simp [walkStepTgt, mgWalkTgt, finSrc, finTgt]
      rw [htgt]
      exact ih hw.2

/-- **Main Bridge Construction (`CombinatorialPlanarMap → PlanarGraph`):**
builds a complete `PlanarGraphReduction.PlanarGraph M.numVertices M.numEdges (M.numFaces - 1)`
directly from `M : CombinatorialPlanarMap D` and positive bounded-face areas `area`, with zero
spanning-tree or triangular-order inputs. -/
noncomputable def toPlanarGraph (area : M.BoundedFace → ℝ)
    (hArea : ∀ f : M.BoundedFace, 0 < area f) :
    PlanarGraph M.numVertices M.numEdges (M.numFaces - 1) where
  src := M.finSrc
  tgt := M.finTgt
  area := fun i => area (M.peeledFace i)
  area_pos := fun i => hArea (M.peeledFace i)
  faceBase := fun i => M.vertexEquiv (M.vertexOf (M.peeledAnchorDart i))
  faceBoundary := fun i => M.faceWalkFromDart (M.peeledAnchorDart i)
  faceBoundary_closed := fun i => M.faceWalkFromDart_closed (M.peeledAnchorDart i)
  root := M.vertexEquiv M.rootVertex
  isTreeEdge := M.isTreeEdgeFin
  treePath := fun v => M.mgWalkToFin (M.primalTree.treePath (M.vertexEquiv.symm v))
  treePath_root := by
    rw [M.vertexEquiv.symm_apply_apply, M.primalTree.treePath_root]; rfl
  treePath_valid := fun v => by
    have hv : M.vertexEquiv.symm v ∈ M.primalTree.discovered := by
      rw [M.primalTree_discovered]; exact Finset.mem_univ _
    have h := M.isWalk_mgWalkToFin (M.primalTree.treePath_valid _ hv)
    rwa [M.vertexEquiv.apply_symm_apply] at h
  treePath_in_tree := fun v s hs => by
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    have hv : M.vertexEquiv.symm v ∈ M.primalTree.discovered := by
      rw [M.primalTree_discovered]; exact Finset.mem_univ _
    have ht_in := M.primalTree.treePath_in_tree _ hv t ht
    unfold isTreeEdgeFin
    rw [M.edgeEquiv.symm_apply_apply, decide_eq_true ((M.primalTree.mem_edgeFinset_iff _).mpr ht_in)]
  tree_edge_compat := fun e he => by
    have heT : M.edgeEquiv.symm e ∈ M.primalTree.steps.map Prod.snd := by
      rw [← M.primalTree.mem_edgeFinset_iff]
      unfold isTreeEdgeFin at he
      exact of_decide_eq_true he
    rcases M.primalTree.tree_edge_compat _ heT with h1 | h2
    · left
      unfold finTgt finSrc mgWalkToFin
      rw [M.vertexEquiv.symm_apply_apply, M.vertexEquiv.symm_apply_apply, h1, List.map_append,
        List.map_singleton, M.edgeEquiv.apply_symm_apply]
    · right
      unfold finTgt finSrc mgWalkToFin
      rw [M.vertexEquiv.symm_apply_apply, M.vertexEquiv.symm_apply_apply, h2, List.map_append,
        List.map_singleton, M.edgeEquiv.apply_symm_apply]
  nonTreeEdge := M.nonTreeEdgeEquiv
  faceSign := fun i => M.dartDir (M.peeledAnchorDart i)
  facePrefix := fun _ => []
  faceSuffix := fun i =>
    extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
      (((List.range (permPeriod M.φ (M.peeledAnchorDart i) - 1)).map
        fun k => (M.φ ^ (k + 1)) (M.peeledAnchorDart i)).map M.dartToFinStep)
  faceBoundary_nonTree := fun i => by
    unfold faceWalkFromDart
    rw [permOrbitList_cons_eq, List.map_cons]
    dsimp only [dartToFinStep]
    have hnt : M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf (M.peeledAnchorDart i))) = false := by
      unfold isTreeEdgeFin
      rw [M.edgeEquiv.symm_apply_apply, M.edgeOf_peeledAnchorDart,
        decide_eq_false (M.peeledNonTree i).2]
    rw [extractNonTree, dif_pos hnt]
    have heq_idx : M.nonTreeEdgeEquiv.symm
        ⟨M.edgeEquiv (M.edgeOf (M.peeledAnchorDart i)), hnt⟩ = i := by
      apply M.nonTreeEdgeEquiv.injective
      rw [M.nonTreeEdgeEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [M.nonTreeEdgeEquiv_val]
      dsimp only
      rw [M.edgeOf_peeledAnchorDart]
    rw [heq_idx]
    rfl
  facePrefix_lt := fun _ _ h => nomatch h
  faceSuffix_lt := fun i s hs => by
    let tail := (List.range (permPeriod M.φ (M.peeledAnchorDart i) - 1)).map
      fun k => (M.φ ^ (k + 1)) (M.peeledAnchorDart i)
    -- Every extracted non-tree step comes from some dart `d' ∈ tail`.
    have hex : ∀ (L : List D),
        s ∈ extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv (L.map M.dartToFinStep) →
        ∃ d' ∈ L, ∃ hnt : M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf d')) = false,
          s.1 = M.nonTreeEdgeEquiv.symm ⟨M.edgeEquiv (M.edgeOf d'), hnt⟩ := by
      intro L
      induction L with
      | nil => intro h; exact nomatch h
      | cons d L ih =>
        intro h
        rw [List.map_cons, dartToFinStep, extractNonTree] at h
        split_ifs at h with hnt
        · simp only [List.mem_cons] at h
          rcases h with rfl | hrest
          · exact ⟨d, List.mem_cons_self, hnt, rfl⟩
          · rcases ih hrest with ⟨d', hd', hnt', hs1⟩
            exact ⟨d', List.mem_cons_of_mem _ hd', hnt', hs1⟩
        · rcases ih h with ⟨d', hd', hnt', hs1⟩
          exact ⟨d', List.mem_cons_of_mem _ hd', hnt', hs1⟩
    rcases hex tail hs with ⟨d', hd'_tail, hnt, hs1⟩
    have hnodup : (M.peeledAnchorDart i :: tail).Nodup := by
      rw [← permOrbitList_cons_eq]; exact permOrbitList_nodup M.φ _
    have hd'_ne_anchor : d' ≠ M.peeledAnchorDart i :=
      fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ hd'_tail)
    have hd'_in_orbit : d' ∈ permOrbitList M.φ (M.peeledAnchorDart i) := by
      rw [permOrbitList_cons_eq]; exact List.mem_cons_of_mem _ hd'_tail
    have hface_d' : M.faceOf d' = (M.peeledFace i).1 := by
      have h1 := (mem_permOrbitList_iff M.φ (M.peeledAnchorDart i) d').mp hd'_in_orbit
      exact h1.trans (M.faceOf_peeledAnchorDart i)
    have hedge_d' : M.edgeOf d' = (M.peeledNonTree s.1).1 := by
      have h1 : M.nonTreeEdgeEquiv s.1 = ⟨M.edgeEquiv (M.edgeOf d'), hnt⟩ := by
        rw [hs1, M.nonTreeEdgeEquiv.apply_symm_apply]
      have h2 : M.edgeEquiv (M.peeledNonTree s.1).1 = M.edgeEquiv (M.edgeOf d') :=
        congrArg Subtype.val h1
      exact (M.edgeEquiv.injective h2).symm
    have hne_idx : s.1 ≠ i := by
      intro heqi
      rw [heqi, ← M.edgeOf_peeledAnchorDart i] at hedge_d'
      rcases (M.edgeOf_eq_iff d' (M.peeledAnchorDart i)).mp hedge_d' with h1 | h2
      · exact hd'_ne_anchor h1
      · exact M.faceOf_α_peeledAnchorDart_ne i (h2 ▸ hface_d')
    have hend : M.dualSrc (M.peeledNonTree s.1) = (M.peeledFace i).1 ∨
        M.dualTgt (M.peeledNonTree s.1) = (M.peeledFace i).1 := by
      have hor := (M.edgeOf_eq_iff d' (M.repDart (M.peeledNonTree s.1).1)).mp
        (hedge_d'.trans (M.edgeOf_repDart _).symm)
      rcases hor with h1 | h2
      · left; change M.faceOf (M.repDart _) = _; rw [← h1, hface_d']
      · right; change M.faceOf (M.α (M.repDart _)) = _; rw [← h2, hface_d']
    have hle := M.dualTree.index_le_of_endpoint (M.revIdx_lt i) (M.revIdx_lt s.1) hend
    have hne_val : s.1.1 ≠ i.1 := fun h => hne_idx (Fin.ext h)
    unfold revIdx at hle
    exact Fin.lt_def.mpr (by omega)

/-- Changing areas via `PlanarGraph.withAreas` agrees with `M.toPlanarGraph` on the new areas. -/
lemma toPlanarGraph_withAreas (area₁ area₂ : M.BoundedFace → ℝ)
    (h₁ : ∀ f, 0 < area₁ f) (h₂ : ∀ f, 0 < area₂ f) :
    (M.toPlanarGraph area₁ h₁).withAreas (fun i => area₂ (M.peeledFace i)) (fun _ => h₂ _) =
      M.toPlanarGraph area₂ h₂ := rfl

/-! ### Direct Reduction of Every Combinatorial Planar Map to Lévy's Master Field -/

/-- For every `CombinatorialPlanarMap D`, bounded face-lasso generation holds for all closed edge
walks with zero hand-supplied tree or triangular-order data. -/
theorem combinatorialPlanarMap_rootLasso (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) {G : Type} [Group G]
    (U : Fin M.numEdges → G) {v₀ : Fin M.numVertices} {γ : List (Fin M.numEdges × Bool)}
    (hγ : IsClosedWalk M.finSrc M.finTgt v₀ γ) :
    let Γ := M.toPlanarGraph area hArea
    edgePathHol U (Γ.treePath v₀ ++ γ ++ walkInv (Γ.treePath v₀)) =
      wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ) :=
  yang_mills_2d_planar_graph_driver_reduction_master.1 (M.toPlanarGraph area hArea) U hγ

/-- Exact `U(N)`, `SU(N)`, and `SU(2)` Haar pushforwards for every `CombinatorialPlanarMap D`. -/
theorem combinatorialPlanarMap_haar_pushforward (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) :
    let Γ := M.toPlanarGraph area hArea
    (∀ {N : ℕ}, 1 ≤ N →
      MeasurePreserving (Γ.lassoMap (G := CompactU N))
        (Measure.pi fun _ : Fin M.numEdges => uNHaarMeasure N)
        (Measure.pi fun _ : Fin (M.numFaces - 1) => uNHaarMeasure N)) ∧
    (∀ N : ℕ,
      MeasurePreserving (Γ.lassoMap (G := CompactSU N))
        (Measure.pi fun _ : Fin M.numEdges => suNHaarMeasure N)
        (Measure.pi fun _ : Fin (M.numFaces - 1) => suNHaarMeasure N)) ∧
    MeasurePreserving (Γ.lassoMap (G := CompactSU 2))
      (Measure.pi fun _ : Fin M.numEdges => su2HaarMeasure)
      (Measure.pi fun _ : Fin (M.numFaces - 1) => su2HaarMeasure) :=
  yang_mills_2d_planar_graph_driver_reduction_master.2.1 (M.toPlanarGraph area hArea)

/-- Exact `SU(2)` Borel measure pushforward and probability normalization for every
`CombinatorialPlanarMap D`. -/
theorem combinatorialPlanarMap_su2_measure_pushforward (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) :
    let Γ := M.toPlanarGraph area hArea
    Measure.map (Γ.lassoMap (G := CompactSU 2)) (ym2DMeasure Γ.toPlanarGraphYM) =
      Measure.pi (fun f : Fin (M.numFaces - 1) => su2HeatKernelMeasure (Γ.area f)) ∧
    IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM) :=
  yang_mills_2d_planar_graph_driver_reduction_master.2.2.1 (M.toPlanarGraph area hArea)

/-- Automatic unit partition functions (`Z = 1`) for every `CombinatorialPlanarMap D`. -/
theorem combinatorialPlanarMap_partition_eq_one (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) :
    let Γ := M.toPlanarGraph area hArea
    (∀ {N : ℕ}, 1 ≤ N → uNPlanarExpect N Γ (fun _ => 1) = 1) ∧
    (∀ {N : ℕ} (h2 : 2 ≤ N), suNPlanarExpect N h2 Γ (fun _ => 1) = 1) :=
  yang_mills_2d_planar_graph_driver_reduction_master.2.2.2.1 (M.toPlanarGraph area hArea)

/-- Exact Driver reduction of multi-loop edge-variable expectations to `uNMultiWordExpect` and
`suNMultiWordExpect` for every `CombinatorialPlanarMap D`. -/
theorem combinatorialPlanarMap_driver_reduction (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) (γs : List (List (Fin M.numEdges × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin M.numVertices, IsClosedWalk M.finSrc M.finTgt v₀ γ) :
    let Γ := M.toPlanarGraph area hArea
    (∀ {N : ℕ}, 1 ≤ N →
      uNPlanarLoopExpect N Γ γs =
        uNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area) ∧
    (∀ {N : ℕ} (h2 : 2 ≤ N),
      suNPlanarLoopExpect N h2 Γ γs =
        suNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area) :=
  yang_mills_2d_planar_graph_driver_reduction_master.2.2.2.2.1
    (M.toPlanarGraph area hArea) γs hclosed

/-- Uniform compact-box `O(1 / N²)` convergence rate to Lévy's master field for every
`CombinatorialPlanarMap D`. -/
theorem combinatorialPlanarMap_levy_rate_box (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) (γs : List (List (Fin M.numEdges × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin M.numVertices, IsClosedWalk M.finSrc M.finTgt v₀ γ)
    {B : ℝ} (hB : 0 < B) :
    let Γ := M.toPlanarGraph area hArea
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin (M.numFaces - 1) → ℝ}
        (hA : ∀ f : Fin (M.numFaces - 1), 0 < A f ∧ A f ≤ B),
      ∀ {N : ℕ}, 1 ≤ N →
        ‖uNPlanarLoopExpect N (Γ.withAreas A (fun f => (hA f).1)) γs -
          (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
          C / (N : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin (M.numFaces - 1) → ℝ}
        (hA : ∀ f : Fin (M.numFaces - 1), 0 < A f ∧ A f ≤ B),
      ∀ {N : ℕ} (h2 : 2 ≤ N),
        ‖suNPlanarLoopExpect N h2 (Γ.withAreas A (fun f => (hA f).1)) γs -
          (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
          C / (N : ℝ) ^ 2) :=
  yang_mills_2d_planar_graph_driver_reduction_master.2.2.2.2.2.1
    (M.toPlanarGraph area hArea) γs hclosed hB

/-- All-tuple large-`N` convergence and factorization to Lévy's master field for every
`CombinatorialPlanarMap D`. -/
theorem combinatorialPlanarMap_levy_factorization (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) (γs : List (List (Fin M.numEdges × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin M.numVertices, IsClosedWalk M.finSrc M.finTgt v₀ γ) :
    let Γ := M.toPlanarGraph area hArea
    Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ γs) atTop
      (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then suNPlanarLoopExpect N h2 Γ γs else 0) atTop
      (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod)) :=
  yang_mills_2d_planar_graph_driver_reduction_master.2.2.2.2.2.2.1
    (M.toPlanarGraph area hArea) γs hclosed

/-- Explicit `O(1 / N²)` two-loop covariance decay for every `CombinatorialPlanarMap D`. -/
theorem combinatorialPlanarMap_twoLoop_cov_rate (area : M.BoundedFace → ℝ)
    (hArea : ∀ f, 0 < area f) {v₁ v₂ : Fin M.numVertices}
    {γ₁ γ₂ : List (Fin M.numEdges × Bool)}
    (hγ₁ : IsClosedWalk M.finSrc M.finTgt v₁ γ₁)
    (hγ₂ : IsClosedWalk M.finSrc M.finTgt v₂ γ₂) :
    let Γ := M.toPlanarGraph area hArea
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ‖uNPlanarLoopExpect N Γ [γ₁, γ₂] -
        uNPlanarLoopExpect N Γ [γ₁] * uNPlanarLoopExpect N Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (h2 : 2 ≤ N),
      ‖suNPlanarLoopExpect N h2 Γ [γ₁, γ₂] -
        suNPlanarLoopExpect N h2 Γ [γ₁] * suNPlanarLoopExpect N h2 Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2) :=
  yang_mills_2d_planar_graph_driver_reduction_master.2.2.2.2.2.2.2.1
    (M.toPlanarGraph area hArea) hγ₁ hγ₂

end Bridge

end CombinatorialPlanarMap

end SymmetryPhysics.YangMills2D.PlanarMapTriangulation
