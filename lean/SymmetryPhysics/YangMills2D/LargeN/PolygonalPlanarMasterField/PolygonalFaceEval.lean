/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalMasterFieldEval

/-!
# Spanning-Tree-Independent Master-Field Evaluation Templates

Proves four reusable spanning-tree-independent evaluation theorems for `PlanarPiecewiseC1Map V E`
using the core identity `loopToFaceWord_anchorDart` (`w([peeledAnchorDart i]) = [(i, true)] ++ wordInv (w(rest))`):

1. `masterField_simpleLoop`: single bounded face (`F = 2`) → `exp(-a / 2)`.
2. `masterField_figureEight`: two disjointly-touching bounded faces (`F = 3`) → `exp(-(a + b) / 2)`.
3. `masterField_doubleWound`: nested inner/outer bounded faces (`F = 3`) → `exp(-s / 2 - t) * (1 - t)`.
4. `masterField_trefoilShadow`: 3-petal + central-triangle trefoil shadow (`F = 5`) →
   `exp(-(p₁ + p₂ + p₃) / 2 - t) * (1 - t)`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

namespace PlanarPiecewiseC1Map

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (P : PlanarPiecewiseC1Map V E)

/-- Shorthand for the face word of a dart list in `P.toPlanarGraph`. -/
def dartListWord (W : List (E × Bool)) :
    FaceWord (P.toCombinatorialPlanarMap.numFaces - 1) :=
  P.toPlanarGraph.loopToFaceWord (P.cycleToFinWalk W)

lemma dartListWord_nil : dartListWord P [] = [] := by
  simp [dartListWord, PlanarPiecewiseC1Map.cycleToFinWalk, PlanarGraph.loopToFaceWord,
    PlanarGraph.expandNonTreeWord_nil]

lemma dartListWord_append (U W : List (E × Bool)) :
    dartListWord P (U ++ W) = dartListWord P U ++ dartListWord P W := by
  unfold dartListWord PlanarPiecewiseC1Map.cycleToFinWalk
  rw [List.map_append, PlanarGraph.loopToFaceWord_append]

lemma dartListWord_revWalk (W : List (E × Bool)) :
    dartListWord P (W.reverse.map P.toEmbeddedPiecewiseC1Graph.α) = wordInv (dartListWord P W) :=
  loopToFaceWord_revWalk P W

lemma dartListWord_dart_α (d : E × Bool) :
    dartListWord P [P.toEmbeddedPiecewiseC1Graph.α d] = wordInv (dartListWord P [d]) :=
  loopToFaceWord_dart_α P d

lemma masterField_eq_levy (W : List (E × Bool)) :
    P.masterField W = levyMasterField (dartListWord P W) P.toPlanarGraph.area := rfl

/-- If a dart `d` is neither `peeledAnchorDart i` nor `α (peeledAnchorDart i)` for any `i`,
then `d` lies on a primal tree edge and `dartListWord P [d] = []`. -/
lemma dartListWord_eq_nil_of_not_anchor (d : E × Bool)
    (h : ∀ i : Fin (P.toCombinatorialPlanarMap.numFaces - 1),
      d ≠ P.toCombinatorialPlanarMap.peeledAnchorDart i ∧
      d ≠ P.toEmbeddedPiecewiseC1Graph.α (P.toCombinatorialPlanarMap.peeledAnchorDart i)) :
    dartListWord P [d] = [] := by
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  have htree : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf d)) = true := by
    by_contra hnt_ne
    have hnt : M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf d)) = false :=
      Bool.eq_false_iff.mpr hnt_ne
    let i := M.nonTreeEdgeEquiv.symm ⟨M.edgeEquiv (M.edgeOf d), hnt⟩
    have hedge : M.edgeOf d = M.edgeOf (M.peeledAnchorDart i) := by
      apply M.edgeEquiv.injective
      have h1 : (M.nonTreeEdgeEquiv i).1 = M.edgeEquiv (M.edgeOf d) := by
        simp only [i]; exact congrArg Subtype.val (M.nonTreeEdgeEquiv.apply_symm_apply ⟨M.edgeEquiv (M.edgeOf d), hnt⟩)
      rw [← h1, M.nonTreeEdgeEquiv_val, M.edgeOf_peeledAnchorDart]
    have hreach : permReach M.α d (M.peeledAnchorDart i) :=
      (permOrbitMk_eq_iff M.α).mp hedge
    rcases hreach with ⟨n, hn⟩
    have hpow : ∀ k : ℕ, (M.α ^ k) d = if Even k then d else M.α d := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        by_cases he : Even k
        · simp [he, Nat.even_add_one]
        · have hαα : M.α (M.α d) = d := by rcases d with ⟨_, dir⟩; cases dir <;> rfl
          simp [he, Nat.even_add_one, hαα]
    rw [hpow n] at hn
    split_ifs at hn
    · exact (h i).1 hn
    · have hαα : M.α (M.α d) = d := by rcases d with ⟨_, dir⟩; cases dir <;> rfl
      exact (h i).2 (by rw [← hn]; exact hαα.symm)
  change Γ.loopToFaceWord [M.dartToFinStep d] = []
  unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
  simp [extractNonTree, htree, PlanarGraph.expandNonTreeWord_nil]

/-- Core anchor-dart identity: if `permOrbitList P.φ (peeledAnchorDart i)` equals
`(peeledAnchorDart i) :: rest`, then `dartListWord P [peeledAnchorDart i] = [(i, true)] ++ wordInv (dartListWord P rest)`. -/
lemma dartListWord_peeledAnchorDart (i : Fin (P.toCombinatorialPlanarMap.numFaces - 1)) :
    let M := P.toCombinatorialPlanarMap
    let d₀ := M.peeledAnchorDart i
    let rest := (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀).tail
    dartListWord P [d₀] = [(i, true)] ++ wordInv (dartListWord P rest) := by
  intro M d₀ rest
  let Γ := P.toPlanarGraph
  have hnt : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf d₀)) = false := by
    change M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf d₀)) = false
    unfold CombinatorialPlanarMap.isTreeEdgeFin
    rw [M.edgeEquiv.symm_apply_apply, M.edgeOf_peeledAnchorDart,
      decide_eq_false (M.peeledNonTree i).2]
  have hidx : Γ.nonTreeEdge.symm ⟨M.edgeEquiv (M.edgeOf d₀), hnt⟩ = i := by
    apply Γ.nonTreeEdge.injective; rw [Γ.nonTreeEdge.apply_symm_apply]; apply Subtype.ext
    change M.edgeEquiv (M.edgeOf d₀) = (M.nonTreeEdgeEquiv i).1
    rw [M.nonTreeEdgeEquiv_val, M.edgeOf_peeledAnchorDart]
  have hsign : Γ.faceSign i = M.dartDir d₀ := rfl
  have hpre : Γ.facePrefix i = [] := rfl
  have hsuf : Γ.expandNonTreeWord (Γ.faceSuffix i) = dartListWord P rest := by
    have hbd : P.cycleToFinWalk (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀) =
        M.dartToFinStep d₀ :: P.cycleToFinWalk rest := by
      have hpos : 0 < permPeriod P.toEmbeddedPiecewiseC1Graph.φ d₀ := permPeriod_pos _ _
      have hcons : permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀ = d₀ :: rest := by
        unfold rest permOrbitList
        cases hper : permPeriod P.toEmbeddedPiecewiseC1Graph.φ d₀ with
        | zero => omega
        | succ k => simp [List.range_succ_eq_map]
      conv_lhs => rw [hcons]
      rfl
    have hsuf_eq : Γ.faceSuffix i = extractNonTree Γ.isTreeEdge Γ.nonTreeEdge (P.cycleToFinWalk rest) := by
      have hbd2 := Γ.faceBoundary_nonTree i
      change extractNonTree Γ.isTreeEdge Γ.nonTreeEdge (P.cycleToFinWalk (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀)) = _ at hbd2
      rw [hbd, hpre, List.nil_append] at hbd2
      unfold CombinatorialPlanarMap.dartToFinStep at hbd2
      rw [extractNonTree, dif_pos hnt, hidx] at hbd2
      exact ((List.cons.inj hbd2).2).symm.trans (List.nil_append _)
    unfold dartListWord PlanarGraph.loopToFaceWord; rw [hsuf_eq]
  change Γ.loopToFaceWord [M.dartToFinStep d₀] = _
  unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
  rw [extractNonTree, dif_pos hnt, extractNonTree, hidx, Γ.expandNonTreeWord_cons,
    Γ.expandNonTreeWord_nil, List.append_nil, ← hsign, Γ.nonTreeToFaceWord_eq i,
    hpre, Γ.expandNonTreeWord_nil, hsuf]
  cases Γ.faceSign i
  · simp [wordInv]
  · simp [wordInv]

/-- Any two darts in the same `φ`-orbit have cyclic-shift `permOrbitList`s: if `L` is a cyclic
rotation of `permOrbitList P.φ d₀` with `L = U ++ [d₀] ++ V`, then
`(permOrbitList P.φ d₀).tail = V ++ U`. -/
lemma permOrbitList_tail_of_cyclic_shift {d₀ : E × Bool} {U V : List (E × Bool)}
    (hcyc : permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀ = d₀ :: (V ++ U)) :
    (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀).tail = V ++ U := by
  rw [hcyc]; rfl

/-- If `d` is the unique non-tree dart in `O` (i.e. `O = U ++ [d] ++ V` with `d = peeledAnchorDart i`
and all other darts of `O` are tree darts) and `permOrbitList P.φ d = d :: (V ++ R ++ U)`,
then `dartListWord P O = [(i, true)] ++ wordInv (dartListWord P R)`. -/
lemma dartListWord_outerChain_hit {i : Fin (P.toCombinatorialPlanarMap.numFaces - 1)}
    {O R : List (E × Bool)}
    (hhit : P.toCombinatorialPlanarMap.peeledAnchorDart i ∈ O)
    (hother : ∀ d ∈ O, d ≠ P.toCombinatorialPlanarMap.peeledAnchorDart i → dartListWord P [d] = [])
    (hcyc : ∀ U V : List (E × Bool), O = U ++ [P.toCombinatorialPlanarMap.peeledAnchorDart i] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ (P.toCombinatorialPlanarMap.peeledAnchorDart i)).tail =
        V ++ R ++ U) :
    dartListWord P O = [(i, true)] ++ wordInv (dartListWord P R) := by
  set d₀ := P.toCombinatorialPlanarMap.peeledAnchorDart i
  obtain ⟨U, V, hO_eq⟩ := List.append_of_mem hhit
  have hO_eq' : O = U ++ [d₀] ++ V := by simpa [List.append_assoc] using hO_eq
  have hnil : ∀ L : List (E × Bool), (∀ d ∈ L, dartListWord P [d] = []) → dartListWord P L = [] := by
    intro L hL; induction L with
    | nil => exact dartListWord_nil P
    | cons x xs ih =>
      rw [show x :: xs = [x] ++ xs from rfl, dartListWord_append P [x] xs,
        hL x (List.mem_cons_self), ih (fun y hy => hL y (List.mem_cons_of_mem x hy)), List.nil_append]
  have hnd : (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀).Nodup := permOrbitList_nodup _ _
  have htail := hcyc U V hO_eq'
  have hcons : permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d₀ = d₀ :: (V ++ R ++ U) := by
    rw [← htail]; unfold permOrbitList
    cases hper : permPeriod P.toEmbeddedPiecewiseC1Graph.φ d₀ with
    | zero => exact absurd hper (permPeriod_pos _ _).ne'
    | succ k => simp [List.range_succ_eq_map]
  rw [hcons, List.nodup_cons] at hnd
  have hd_notU : d₀ ∉ U := fun hm => hnd.1 (List.mem_append_right _ hm)
  have hd_notV : d₀ ∉ V := fun hm => hnd.1 (List.mem_append_left _ (List.mem_append_left _ hm))
  have hU_nil : dartListWord P U = [] := hnil U fun d hd =>
    hother d (hO_eq' ▸ List.mem_append_left _ (List.mem_append_left _ hd)) (fun h => hd_notU (h ▸ hd))
  have hV_nil : dartListWord P V = [] := hnil V fun d hd =>
    hother d (hO_eq' ▸ List.mem_append_right _ hd) (fun h => hd_notV (h ▸ hd))
  rw [hO_eq', dartListWord_append, dartListWord_append, hU_nil, hV_nil, List.nil_append, List.append_nil]
  have hanch := dartListWord_peeledAnchorDart P i
  change dartListWord P [d₀] = [(i, true)] ++ wordInv (dartListWord P _) at hanch
  rw [hanch, htail, dartListWord_append, dartListWord_append, hV_nil, hU_nil,
    List.nil_append, List.append_nil]

/-- Helper: every dart in an outer chain `O` (where `faceOf d = f` and `faceOf (α d) = outerFace`)
that differs from `peeledAnchorDart i` (where `peeledFace i = f`) is a tree dart. -/
lemma dartListWord_eq_nil_of_outerChain_other {i : Fin (P.toCombinatorialPlanarMap.numFaces - 1)}
    {d : E × Bool}
    (hf : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = (P.toCombinatorialPlanarMap.peeledFace i).1)
    (hαf : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hne : d ≠ P.toCombinatorialPlanarMap.peeledAnchorDart i) :
    dartListWord P [d] = [] := by
  let M := P.toCombinatorialPlanarMap
  refine dartListWord_eq_nil_of_not_anchor P d fun j => ⟨?_, ?_⟩
  · intro heq
    have hfj : (M.peeledFace j).1 = (M.peeledFace i).1 := by
      rw [← M.faceOf_peeledAnchorDart j, ← heq]; exact hf
    exact hne (by rw [heq, M.peeledFace_injective (Subtype.ext hfj)])
  · intro heq
    have hα_inv : P.toEmbeddedPiecewiseC1Graph.α d = M.peeledAnchorDart j := by
      rw [heq]; rcases M.peeledAnchorDart j with ⟨_, dir⟩; cases dir <;> rfl
    have hfj : (M.peeledFace j).1 = P.outerFace := by
      rw [← M.faceOf_peeledAnchorDart j, ← hα_inv]; exact hαf
    exact (M.peeledFace j).2 hfj

/-- Helper: if `permOrbitMk φ d` is a bounded face `f ≠ outerFace`, there exists a unique peeled
index `i` with `(M.peeledFace i).1 = f`. -/
lemma exists_peeledIndex {f : P.toEmbeddedPiecewiseC1Graph.Face} (hf : f ≠ P.outerFace) :
    ∃ i : Fin (P.toCombinatorialPlanarMap.numFaces - 1),
      (P.toCombinatorialPlanarMap.peeledFace i).1 = f ∧
      P.toPlanarGraph.area i = P.toEmbeddedPiecewiseC1Graph.faceSignedArea f := by
  let i := P.toCombinatorialPlanarMap.boundedFaceEquiv.symm ⟨f, hf⟩
  have hi : (P.toCombinatorialPlanarMap.peeledFace i).1 = f :=
    congrArg Subtype.val (P.toCombinatorialPlanarMap.boundedFaceEquiv.apply_symm_apply ⟨f, hf⟩)
  exact ⟨i, hi, by change P.toEmbeddedPiecewiseC1Graph.faceSignedArea (P.toCombinatorialPlanarMap.peeledFace i).1 = _; rw [hi]⟩

/-- Helper: every dart in `permOrbitList φ d₀` lies in the same `φ`-orbit as `d₀`; conversely if
`permOrbitMk φ d = permOrbitMk φ d₀`, then `d ∈ permOrbitList φ d₀`. -/
lemma peeledAnchorDart_mem_of_face_eq {i : Fin (P.toCombinatorialPlanarMap.numFaces - 1)}
    {L : List (E × Bool)}
    (hcov : ∀ d : E × Bool, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d =
      (P.toCombinatorialPlanarMap.peeledFace i).1 → d ∈ L) :
    P.toCombinatorialPlanarMap.peeledAnchorDart i ∈ L :=
  hcov _ (P.toCombinatorialPlanarMap.faceOf_peeledAnchorDart i)

/-- Peeling-order monotonicity: if the opposite dart `α (peeledAnchorDart j)` of a distinct
peeled face `j ≠ i` lies on the boundary of `peeledFace i`, then `j < i`. -/
lemma peeledIndex_lt_of_α_face_eq {i j : Fin (P.toCombinatorialPlanarMap.numFaces - 1)}
    (hne : j ≠ i)
    (hface : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ
      (P.toEmbeddedPiecewiseC1Graph.α (P.toCombinatorialPlanarMap.peeledAnchorDart j)) =
      (P.toCombinatorialPlanarMap.peeledFace i).1) :
    j < i := by
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  let d₀ := M.peeledAnchorDart i
  let d₁ := P.toEmbeddedPiecewiseC1Graph.α (M.peeledAnchorDart j)
  have hmem_orb : d₁ ∈ permOrbitList M.φ d₀ := by
    have heq : permOrbitMk M.φ d₀ = permOrbitMk M.φ d₁ :=
      (M.faceOf_peeledAnchorDart i).trans hface.symm
    rcases (permOrbitMk_eq_iff M.φ).mp heq with ⟨k, hk⟩
    have hpow_mul : ∀ q : ℕ, (M.φ ^ (permPeriod M.φ d₀ * q)) d₀ = d₀ := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_permPeriod, ih]
    have hmod' : (M.φ ^ (k % permPeriod M.φ d₀)) d₀ = d₁ := by
      rw [← hk]
      conv_rhs => rw [← Nat.div_add_mod k (permPeriod M.φ d₀), add_comm, pow_add,
        Equiv.Perm.mul_apply, hpow_mul]
    exact List.mem_map.mpr ⟨k % permPeriod M.φ d₀,
      List.mem_range.mpr (Nat.mod_lt _ (permPeriod_pos M.φ d₀)), hmod'⟩
  have hd₁_edge : M.edgeOf d₁ = (M.peeledNonTree j).1 :=
    (M.edgeOf_α (M.peeledAnchorDart j)).trans (M.edgeOf_peeledAnchorDart j)
  have hd_ne : d₁ ≠ d₀ := by
    intro heq
    have hedge : (M.peeledNonTree j).1 = (M.peeledNonTree i).1 := by
      rw [← hd₁_edge, heq, M.edgeOf_peeledAnchorDart]
    exact hne (M.peeledNonTree_injective (Subtype.ext hedge))
  let tail := (List.range (permPeriod M.φ d₀ - 1)).map fun k => (M.φ ^ (k + 1)) d₀
  have hmem_tail : d₁ ∈ tail := by
    have hcons : permOrbitList M.φ d₀ = d₀ :: tail := permOrbitList_cons_eq M.φ d₀
    rw [hcons] at hmem_orb
    rcases List.mem_cons.mp hmem_orb with h | h
    · exact absurd h hd_ne
    · exact h
  have hnt : M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf d₁)) = false := by
    unfold CombinatorialPlanarMap.isTreeEdgeFin
    rw [M.edgeEquiv.symm_apply_apply, hd₁_edge, decide_eq_false (M.peeledNonTree j).2]
  have hidx : M.nonTreeEdgeEquiv.symm ⟨M.edgeEquiv (M.edgeOf d₁), hnt⟩ = j := by
    apply M.nonTreeEdgeEquiv.injective
    rw [M.nonTreeEdgeEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [M.nonTreeEdgeEquiv_val]; dsimp only; rw [hd₁_edge]
  have hmem_ext : ∀ (L : List (E × Bool)), d₁ ∈ L →
      (j, M.dartDir d₁) ∈ extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
        (L.map M.dartToFinStep) := by
    intro L hL
    induction L with
    | nil => cases hL
    | cons x xs ih =>
      rw [List.map_cons, CombinatorialPlanarMap.dartToFinStep, extractNonTree]
      rcases List.mem_cons.mp hL with rfl | hxs
      · rw [dif_pos hnt, hidx]; exact List.mem_cons_self
      · split_ifs
        · exact List.mem_cons_of_mem _ (ih hxs)
        · exact ih hxs
  have hs_mem : (j, M.dartDir d₁) ∈ Γ.faceSuffix i := hmem_ext tail hmem_tail
  exact Γ.faceSuffix_lt i (j, M.dartDir d₁) hs_mem

/-! ### 1. Template 1: Simple Polygon (`F = 2`, 1 Bounded Face) -/

/-- **Template 1 (Simple Loop):** on any `PlanarPiecewiseC1Map` where every dart of a bounded
face `f₀` lies in `C`, and `C` is a cyclic permutation of `permOrbitList P.φ d₀`,
`P.masterField C = Real.exp (-P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₀ / 2)`. -/
theorem masterField_simpleLoop {C : List (E × Bool)} {f₀ : P.toEmbeddedPiecewiseC1Graph.Face}
    (hf₀ : f₀ ≠ P.outerFace)
    (hcov : ∀ d : E × Bool, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₀ → d ∈ C)
    (hface : ∀ d ∈ C, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₀ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hcyc : ∀ U V : List (E × Bool), ∀ d ∈ C, C = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail = V ++ U) :
    P.masterField C = Real.exp (-P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₀ / 2) := by
  obtain ⟨i₀, hi₀, hA₀⟩ := exists_peeledIndex P hf₀
  have hmem : P.toCombinatorialPlanarMap.peeledAnchorDart i₀ ∈ C :=
    peeledAnchorDart_mem_of_face_eq P (fun d hd => hcov d (hd.trans hi₀))
  have hw : dartListWord P C = [(i₀, true)] := by
    have h1 := dartListWord_outerChain_hit P (R := []) hmem
      (fun d hd hne => dartListWord_eq_nil_of_outerChain_other P (hi₀.symm ▸ (hface d hd).1).symm.symm
        (hface d hd).2 hne)
      (fun U V hUV => by simpa using hcyc U V _ hmem hUV)
    simpa [dartListWord_nil, wordInv] using h1
  rw [masterField_eq_levy, hw, levyMasterField_single, hA₀]

/-! ### 2. Template 2: Figure-Eight (`F = 3`, 2 Disjointly-Touching Bounded Faces) -/

/-- **Template 2 (Figure-Eight):** for a loop `C = B₁ ++ revWalk B₂` bounding two distinct
bounded faces `f₁, f₂` whose edges all separate `f₁`/`f₂` from `outerFace`,
`P.masterField C = Real.exp (-(A₁ + A₂) / 2)`. -/
theorem masterField_figureEight {B₁ B₂ : List (E × Bool)}
    {f₁ f₂ : P.toEmbeddedPiecewiseC1Graph.Face}
    (hf₁ : f₁ ≠ P.outerFace) (hf₂ : f₂ ≠ P.outerFace) (hne : f₁ ≠ f₂)
    (hcov₁ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ → d ∈ B₁)
    (hcov₂ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ → d ∈ B₂)
    (hface₁ : ∀ d ∈ B₁, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hface₂ : ∀ d ∈ B₂, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hcyc₁ : ∀ U V d, d ∈ B₁ → B₁ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail = V ++ U)
    (hcyc₂ : ∀ U V d, d ∈ B₂ → B₂ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail = V ++ U) :
    P.masterField (B₁ ++ B₂.reverse.map P.toEmbeddedPiecewiseC1Graph.α) =
      Real.exp (-(P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₁ +
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₂) / 2) := by
  obtain ⟨i₁, hi₁, hA₁⟩ := exists_peeledIndex P hf₁
  obtain ⟨i₂, hi₂, hA₂⟩ := exists_peeledIndex P hf₂
  have hi_ne : i₁ ≠ i₂ := fun h => hne (hi₁.symm.trans (by rw [h]; exact hi₂))
  have hm₁ : P.toCombinatorialPlanarMap.peeledAnchorDart i₁ ∈ B₁ :=
    peeledAnchorDart_mem_of_face_eq P (fun d hd => hcov₁ d (hd.trans hi₁))
  have hm₂ : P.toCombinatorialPlanarMap.peeledAnchorDart i₂ ∈ B₂ :=
    peeledAnchorDart_mem_of_face_eq P (fun d hd => hcov₂ d (hd.trans hi₂))
  have hw₁ : dartListWord P B₁ = [(i₁, true)] := by
    have h := dartListWord_outerChain_hit P (R := []) hm₁
      (fun d hd hne' => dartListWord_eq_nil_of_outerChain_other P (hi₁.symm ▸ (hface₁ d hd).1) (hface₁ d hd).2 hne')
      (fun U V hUV => by simpa using hcyc₁ U V _ hm₁ hUV)
    simpa [dartListWord_nil, wordInv] using h
  have hw₂ : dartListWord P B₂ = [(i₂, true)] := by
    have h := dartListWord_outerChain_hit P (R := []) hm₂
      (fun d hd hne' => dartListWord_eq_nil_of_outerChain_other P (hi₂.symm ▸ (hface₂ d hd).1) (hface₂ d hd).2 hne')
      (fun U V hUV => by simpa using hcyc₂ U V _ hm₂ hUV)
    simpa [dartListWord_nil, wordInv] using h
  rw [masterField_eq_levy, dartListWord_append, dartListWord_revWalk, hw₁, hw₂]
  have hinv : wordInv ([(i₂, true)] : FaceWord _) = [(i₂, false)] := rfl
  rw [hinv]
  have hstep1 := levyMasterField_insert_fresh i₁ true [] [(i₂, false)] P.toPlanarGraph.area
    (by simp [hi_ne.symm])
  have hstep2 := levyMasterField_insert_fresh i₂ false [] [] P.toPlanarGraph.area (by simp)
  simp only [List.nil_append, List.append_nil, levyMasterField_nil, mul_one] at hstep1 hstep2
  rw [hstep1, hstep2, hA₁, hA₂, ← Real.exp_add]
  congr 1; ring

/-! ### 3. Template 3: Double-Wound Nested Loop (`F = 3`, Inner + Outer Annulus) -/

/-- **Template 3 (Double-Wound Nested Loop):** for an inner face `f_in` (area `t`, boundary `B_in`
whose every opposite dart lies in `f_out`) and outer annulus `f_out` (area `s`, boundary
`O_out ++ revWalk B_in` where every opposite dart of `O_out` lies in `outerFace`),
`P.masterField (B_in ++ O_out) = Real.exp (-s / 2 - t) * (1 - t)`. -/
theorem masterField_doubleWound {B_in O_out : List (E × Bool)}
    {f_in f_out : P.toEmbeddedPiecewiseC1Graph.Face}
    (hf_in : f_in ≠ P.outerFace) (hf_out : f_out ≠ P.outerFace) (hne : f_in ≠ f_out)
    (hcov_in : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f_in → d ∈ B_in)
    (hcov_out : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f_out →
      d ∈ O_out ∨ P.toEmbeddedPiecewiseC1Graph.α d ∈ B_in)
    (hface_in : ∀ d ∈ B_in, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f_in ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = f_out)
    (hface_out : ∀ d ∈ O_out, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f_out ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hcyc_in : ∀ U V d, d ∈ B_in → B_in = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail = V ++ U)
    (hcyc_out : ∀ U V d, d ∈ O_out → O_out = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ (B_in.reverse.map P.toEmbeddedPiecewiseC1Graph.α) ++ U) :
    P.masterField (B_in ++ O_out) =
      Real.exp (-P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_out / 2 -
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in) *
        (1 - P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in) := by
  let M := P.toCombinatorialPlanarMap
  obtain ⟨i_in, hi_in, hA_in⟩ := exists_peeledIndex P hf_in
  obtain ⟨i_out, hi_out, hA_out⟩ := exists_peeledIndex P hf_out
  have hi_ne : i_in ≠ i_out := fun h => hne (hi_in.symm.trans (by rw [h]; exact hi_out))
  have hm_in : M.peeledAnchorDart i_in ∈ B_in :=
    peeledAnchorDart_mem_of_face_eq P (fun d hd => hcov_in d (hd.trans hi_in))
  have hm_out : M.peeledAnchorDart i_out ∈ O_out := by
    rcases hcov_out (M.peeledAnchorDart i_out) ((M.faceOf_peeledAnchorDart i_out).trans hi_out) with hO | hB
    · exact hO
    · exfalso
      have h1 : i_in < i_out := peeledIndex_lt_of_α_face_eq P hi_ne (hi_out.symm ▸ (hface_in _ hm_in).2)
      have h2 : i_out < i_in := peeledIndex_lt_of_α_face_eq P hi_ne.symm (hi_in.symm ▸ (hface_in _ hB).1)
      exact lt_asymm h1 h2
  have hB_other : ∀ d ∈ B_in, d ≠ M.peeledAnchorDart i_in → dartListWord P [d] = [] := by
    intro d hd hne'
    refine dartListWord_eq_nil_of_not_anchor P d fun j => ⟨?_, ?_⟩
    · intro heq
      have hfj : (M.peeledFace j).1 = (M.peeledFace i_in).1 := by
        rw [← M.faceOf_peeledAnchorDart j, ← heq, hi_in]; exact (hface_in d hd).1
      exact hne' (by rw [heq, M.peeledFace_injective (Subtype.ext hfj)])
    · intro heq
      have hα_inv : P.toEmbeddedPiecewiseC1Graph.α d = M.peeledAnchorDart j := by
        rw [heq]; rcases M.peeledAnchorDart j with ⟨_, dir⟩; cases dir <;> rfl
      have hfj : (M.peeledFace j).1 = (M.peeledFace i_out).1 := by
        rw [← M.faceOf_peeledAnchorDart j, ← hα_inv, hi_out]; exact (hface_in d hd).2
      have hji : j = i_out := M.peeledFace_injective (Subtype.ext hfj)
      subst j
      have hmem_O : M.peeledAnchorDart i_out ∈ O_out := hm_out
      have hα_O : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ
          (P.toEmbeddedPiecewiseC1Graph.α (M.peeledAnchorDart i_out)) = P.outerFace := (hface_out _ hmem_O).2
      rw [← hα_inv, show P.toEmbeddedPiecewiseC1Graph.α (P.toEmbeddedPiecewiseC1Graph.α d) = d from by
        rcases d with ⟨_, dir⟩; cases dir <;> rfl] at hα_O
      exact hf_in ((hface_in d hd).1.symm.trans hα_O)
  have hw_in : dartListWord P B_in = [(i_in, true)] := by
    have h := dartListWord_outerChain_hit P (R := []) hm_in hB_other
      (fun U V hUV => by simpa using hcyc_in U V _ hm_in hUV)
    simpa [dartListWord_nil, wordInv] using h
  have hw_out : dartListWord P O_out = [(i_out, true), (i_in, true)] := by
    have h := dartListWord_outerChain_hit P (R := B_in.reverse.map P.toEmbeddedPiecewiseC1Graph.α) hm_out
      (fun d hd hne' => dartListWord_eq_nil_of_outerChain_other P (hi_out.symm ▸ (hface_out d hd).1) (hface_out d hd).2 hne')
      (fun U V hUV => hcyc_out U V _ hm_out hUV)
    rw [h, dartListWord_revWalk, wordInv_wordInv, hw_in]; rfl
  rw [masterField_eq_levy, dartListWord_append, hw_in, hw_out]
  have hstep1 := levyMasterField_insert_fresh i_out true [(i_in, true)] [(i_in, true)]
    P.toPlanarGraph.area (by simp [hi_ne])
  simp only [List.cons_append, List.nil_append] at hstep1 ⊢
  rw [hstep1, levyMasterField_double_self, hA_in, hA_out]
  have hexp : Real.exp (-P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_out / 2) *
      ((1 - P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in) *
        Real.exp (-P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in)) =
      Real.exp (-P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_out / 2 -
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in) *
      (1 - P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in) := by
    rw [show -P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_out / 2 -
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in =
        -P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_out / 2 +
        -P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_in by ring, Real.exp_add]
    ring
  exact hexp

end PlanarPiecewiseC1Map

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
