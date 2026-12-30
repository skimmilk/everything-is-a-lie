/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldAlgebra

/-!
# Graphs with Rooted Spanning Tree and Triangular Face-Edge Data

Defines the combinatorial structure `PlanarGraph V E F` of a finite oriented graph with `V`
vertices, `E` oriented edges, and `F` distinguished faces of positive areas, taking as explicit
input data a rooted spanning tree `T ⊆ Fin E`, a bijection between non-tree edges and faces, and a
strictly lower-triangular ordering of the face boundaries. (Every finite connected plane graph
admits such data via a dual spanning tree, while the structure itself does not encode a planar
embedding and also admits non-planar connected graphs via fundamental cycles; constructing this
spanning tree, dual spanning tree, and triangular face order automatically for every finite
connected combinatorial planar map `(D, α, σ)` with `V - E + F = 2` is proved downstream in
`PlanarMapTriangulation/PlanarMapTriangulationMaster.lean`, leaving open arbitrary continuous or
piecewise-`C¹` curves in `ℝ²`.)

1. **Oriented Walks, Holonomies, and Gauge Transformations (`IsWalk`, `IsClosedWalk`,
   `edgePathHol`, `gaugeAct`):** defines edge-walk holonomies in any group `G` and proves the
   exact endpoint and closed-loop gauge transformation laws (`edgePathHol_gaugeAct`,
   `edgePathHol_gaugeAct_closed`).
2. **Rooted Spanning-Tree Axial Gauge (`treeGauge`, `axialConfig`, `lassoMap`):** constructs the
   explicit tree gauge transformation `g_T(U) : Fin V → G` trivializing `U` on every tree edge
   (`gaugeAct_treeGauge_treeEdge`) and the root-anchored face-lasso holonomy map `lassoMap`.
3. **Triangular Non-Tree-to-Face Bijection (`nonTreeToFaceWord`, `loopToFaceWord`,
   `nonTreeFromFace`, `faceHolonomyFromNonTree`):** solves the triangular face-holonomy relations
   by strong induction on `Fin F`, proves exact two-sided inversion between non-tree edge variables
   and face holonomies, and expresses every closed edge-walk holonomy up to conjugation as
   `wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ)`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarGraphReduction

open SymmetryPhysics.YangMills2D.LevyMasterField

section WalksAndGauge

/-- Starting vertex of an oriented edge traversal `s = (e, dir)` (`dir = true`: `src → tgt`,
`dir = false`: `tgt → src`). -/
def walkStepSrc {V E : ℕ} (src tgt : Fin E → Fin V) (s : Fin E × Bool) : Fin V :=
  if s.2 then src s.1 else tgt s.1

/-- Ending vertex of an oriented edge traversal `s = (e, dir)`. -/
def walkStepTgt {V E : ℕ} (src tgt : Fin E → Fin V) (s : Fin E × Bool) : Fin V :=
  if s.2 then tgt s.1 else src s.1

/-- Predicate asserting that `w` is a valid oriented walk from vertex `v₀` to vertex `v₁`. -/
def IsWalk {V E : ℕ} (src tgt : Fin E → Fin V) : Fin V → Fin V → List (Fin E × Bool) → Prop
  | v₀, v₁, [] => v₀ = v₁
  | v₀, v₁, s :: w => walkStepSrc src tgt s = v₀ ∧ IsWalk src tgt (walkStepTgt src tgt s) v₁ w

/-- Predicate asserting that `w` is a closed oriented walk based at vertex `v₀`. -/
def IsClosedWalk {V E : ℕ} (src tgt : Fin E → Fin V) (v₀ : Fin V) (w : List (Fin E × Bool)) : Prop :=
  IsWalk src tgt v₀ v₀ w

lemma isWalk_append {V E : ℕ} {src tgt : Fin E → Fin V} {v₀ v₁ v₂ : Fin V}
    {w₁ w₂ : List (Fin E × Bool)}
    (h₁ : IsWalk src tgt v₀ v₁ w₁) (h₂ : IsWalk src tgt v₁ v₂ w₂) :
    IsWalk src tgt v₀ v₂ (w₁ ++ w₂) := by
  induction w₁ generalizing v₀ with
  | nil => exact h₁ ▸ h₂
  | cons s w ih => exact ⟨h₁.1, ih h₁.2⟩

/-- Formal reverse of an edge walk (reversing order and flipping each edge orientation). -/
def walkInv {E : ℕ} (w : List (Fin E × Bool)) : List (Fin E × Bool) :=
  w.reverse.map fun s => (s.1, !s.2)

lemma isWalk_walkInv {V E : ℕ} {src tgt : Fin E → Fin V} {v₀ v₁ : Fin V}
    {w : List (Fin E × Bool)} (hw : IsWalk src tgt v₀ v₁ w) :
    IsWalk src tgt v₁ v₀ (walkInv w) := by
  induction w generalizing v₀ with
  | nil => exact hw.symm
  | cons s w ih =>
    have hstep : IsWalk src tgt (walkStepTgt src tgt s) (walkStepSrc src tgt s) [(s.1, !s.2)] := by
      rcases s with ⟨e, b⟩; cases b <;> simp [IsWalk, walkStepSrc, walkStepTgt]
    rw [walkInv, List.reverse_cons, List.map_append]
    exact isWalk_append (ih hw.2) (hw.1 ▸ hstep)

/-- Holonomy of a single oriented edge traversal `s = (e, dir)` under edge configuration `U`. -/
def edgeStepHol {G : Type*} [Group G] {E : ℕ} (U : Fin E → G) (s : Fin E × Bool) : G :=
  if s.2 then U s.1 else (U s.1)⁻¹

/-- Holonomy along an oriented edge walk `w : List (Fin E × Bool)` under edge configuration `U`. -/
def edgePathHol {G : Type*} [Group G] {E : ℕ} (U : Fin E → G) : List (Fin E × Bool) → G
  | [] => 1
  | s :: w => edgeStepHol U s * edgePathHol U w

@[simp] lemma edgePathHol_nil {G : Type*} [Group G] {E : ℕ} (U : Fin E → G) :
    edgePathHol U ([] : List (Fin E × Bool)) = 1 := rfl

@[simp] lemma edgePathHol_cons {G : Type*} [Group G] {E : ℕ} (U : Fin E → G)
    (s : Fin E × Bool) (w : List (Fin E × Bool)) :
    edgePathHol U (s :: w) = edgeStepHol U s * edgePathHol U w := rfl

lemma edgePathHol_singleton {G : Type*} [Group G] {E : ℕ} (U : Fin E → G) (s : Fin E × Bool) :
    edgePathHol U [s] = edgeStepHol U s := by simp

lemma edgePathHol_append {G : Type*} [Group G] {E : ℕ} (U : Fin E → G)
    (w₁ w₂ : List (Fin E × Bool)) :
    edgePathHol U (w₁ ++ w₂) = edgePathHol U w₁ * edgePathHol U w₂ := by
  induction w₁ with
  | nil => simp
  | cons s w ih => simp [ih, mul_assoc]

lemma edgePathHol_walkInv {G : Type*} [Group G] {E : ℕ} (U : Fin E → G)
    (w : List (Fin E × Bool)) :
    edgePathHol U (walkInv w) = (edgePathHol U w)⁻¹ := by
  induction w with
  | nil => simp [walkInv]
  | cons s w ih =>
    rw [walkInv, List.reverse_cons, List.map_append, List.map_singleton, edgePathHol_append,
      ← walkInv, ih, edgePathHol_singleton, edgePathHol_cons, mul_inv_rev]
    congr 1; rcases s with ⟨e, b⟩; cases b <;> simp [edgeStepHol]

/-- Vertex gauge transformation `h : Fin V → G` acting on edge configurations by
`(gaugeAct src tgt h U) e = h (src e) * U e * (h (tgt e))⁻¹`. -/
def gaugeAct {G : Type*} [Group G] {V E : ℕ} (src tgt : Fin E → Fin V)
    (h : Fin V → G) (U : Fin E → G) (e : Fin E) : G :=
  h (src e) * U e * (h (tgt e))⁻¹

lemma edgeStepHol_gaugeAct {G : Type*} [Group G] {V E : ℕ} (src tgt : Fin E → Fin V)
    (h : Fin V → G) (U : Fin E → G) (s : Fin E × Bool) :
    edgeStepHol (gaugeAct src tgt h U) s =
      h (walkStepSrc src tgt s) * edgeStepHol U s * (h (walkStepTgt src tgt s))⁻¹ := by
  rcases s with ⟨e, b⟩
  cases b
  · simp [edgeStepHol, walkStepSrc, walkStepTgt, gaugeAct, mul_inv_rev, mul_assoc]
  · simp [edgeStepHol, walkStepSrc, walkStepTgt, gaugeAct]

/-- Endpoint transformation law for edge-walk holonomies under a vertex gauge transformation. -/
theorem edgePathHol_gaugeAct {G : Type*} [Group G] {V E : ℕ} (src tgt : Fin E → Fin V)
    (h : Fin V → G) (U : Fin E → G) :
    ∀ {v₀ v₁ : Fin V} {w : List (Fin E × Bool)},
      IsWalk src tgt v₀ v₁ w →
        edgePathHol (gaugeAct src tgt h U) w = h v₀ * edgePathHol U w * (h v₁)⁻¹
  | v₀, v₁, [], hw => by rw [show v₀ = v₁ from hw]; simp
  | v₀, v₁, s :: w, ⟨hs, hw⟩ => by
    rw [edgePathHol_cons, edgePathHol_cons, edgeStepHol_gaugeAct,
      edgePathHol_gaugeAct src tgt h U hw, hs]
    group

/-- Closed-walk conjugation law under a vertex gauge transformation. -/
theorem edgePathHol_gaugeAct_closed {G : Type*} [Group G] {V E : ℕ} (src tgt : Fin E → Fin V)
    (h : Fin V → G) (U : Fin E → G) {v₀ : Fin V} {w : List (Fin E × Bool)}
    (hw : IsClosedWalk src tgt v₀ w) :
    edgePathHol (gaugeAct src tgt h U) w = h v₀ * edgePathHol U w * (h v₀)⁻¹ :=
  edgePathHol_gaugeAct src tgt h U hw

/-- Extract the subsequence of non-tree edge traversals from an edge walk, reindexed by `Fin F`. -/
def extractNonTree {E F : ℕ} (isTreeEdge : Fin E → Bool)
    (nonTreeEdge : Fin F ≃ { e : Fin E // isTreeEdge e = false }) :
    List (Fin E × Bool) → List (Fin F × Bool)
  | [] => []
  | (e, dir) :: w =>
      if h : isTreeEdge e = false then
        (nonTreeEdge.symm ⟨e, h⟩, dir) :: extractNonTree isTreeEdge nonTreeEdge w
      else
        extractNonTree isTreeEdge nonTreeEdge w

@[simp] lemma extractNonTree_nil {E F : ℕ} (isTreeEdge : Fin E → Bool)
    (nonTreeEdge : Fin F ≃ { e : Fin E // isTreeEdge e = false }) :
    extractNonTree isTreeEdge nonTreeEdge [] = [] := rfl

lemma extractNonTree_append {E F : ℕ} (isTreeEdge : Fin E → Bool)
    (nonTreeEdge : Fin F ≃ { e : Fin E // isTreeEdge e = false })
    (w₁ w₂ : List (Fin E × Bool)) :
    extractNonTree isTreeEdge nonTreeEdge (w₁ ++ w₂) =
      extractNonTree isTreeEdge nonTreeEdge w₁ ++ extractNonTree isTreeEdge nonTreeEdge w₂ := by
  induction w₁ with
  | nil => rfl
  | cons s w ih =>
    rcases s with ⟨e, dir⟩
    simp only [List.cons_append, extractNonTree]
    split_ifs <;> simp [ih]

end WalksAndGauge

/-! ### 2. Finite Graph with Rooted Spanning Tree & Triangular Face Bijection (Input Data) -/

/-- A finite oriented graph with `V` vertices, `E` edges, and `F` faces of positive areas, taking
as explicit input data:
1. Closed oriented boundary walks `faceBoundary f` anchored at `faceBase f`;
2. A rooted spanning tree `T = {e | isTreeEdge e = true}` with unique tree paths `treePath v` from
   `root` to every vertex `v`;
3. A bijection `nonTreeEdge : Fin F ≃ {e | isTreeEdge e = false}` between faces and non-tree edges
   satisfying Driver's strict lower-triangularity condition: the non-tree subsequence of
   `faceBoundary f` equals `facePrefix f ++ [(f, faceSign f)] ++ faceSuffix f` where every face
   index in `facePrefix f` and `faceSuffix f` is strictly smaller than `f`.

Note: planarity is not encoded as a field here (every finite connected graph fits via fundamental
cycles); constructing this tree, bijection, and triangular ordering automatically from any finite
connected combinatorial planar map `(D, α, σ)` with `V - E + F = 2` is proved downstream in
`PlanarMapTriangulation/PlanarMapTriangulationMaster.lean` (arbitrary continuous or piecewise-`C¹`
curves in `ℝ²` remain open). -/
structure PlanarGraph (V E F : ℕ) where
  src : Fin E → Fin V
  tgt : Fin E → Fin V
  area : Fin F → ℝ
  area_pos : ∀ f : Fin F, 0 < area f
  faceBase : Fin F → Fin V
  faceBoundary : Fin F → List (Fin E × Bool)
  faceBoundary_closed : ∀ f : Fin F, IsClosedWalk src tgt (faceBase f) (faceBoundary f)
  root : Fin V
  isTreeEdge : Fin E → Bool
  treePath : Fin V → List (Fin E × Bool)
  treePath_root : treePath root = []
  treePath_valid : ∀ v : Fin V, IsWalk src tgt root v (treePath v)
  treePath_in_tree : ∀ v : Fin V, ∀ s ∈ treePath v, isTreeEdge s.1 = true
  tree_edge_compat : ∀ e : Fin E, isTreeEdge e = true →
    treePath (tgt e) = treePath (src e) ++ [(e, true)] ∨
    treePath (src e) = treePath (tgt e) ++ [(e, false)]
  nonTreeEdge : Fin F ≃ { e : Fin E // isTreeEdge e = false }
  faceSign : Fin F → Bool
  facePrefix : Fin F → List (Fin F × Bool)
  faceSuffix : Fin F → List (Fin F × Bool)
  faceBoundary_nonTree : ∀ f : Fin F,
    extractNonTree isTreeEdge nonTreeEdge (faceBoundary f) =
      facePrefix f ++ [(f, faceSign f)] ++ faceSuffix f
  facePrefix_lt : ∀ f : Fin F, ∀ s ∈ facePrefix f, s.1 < f
  faceSuffix_lt : ∀ f : Fin F, ∀ s ∈ faceSuffix f, s.1 < f

namespace PlanarGraph

variable {V E F : ℕ}

/-- Replace the face areas of a planar graph while preserving all combinatorial graph, tree,
and face-boundary data identically. -/
def withAreas (Γ : PlanarGraph V E F) (A : Fin F → ℝ) (hA : ∀ f : Fin F, 0 < A f) :
    PlanarGraph V E F :=
  { Γ with area := A, area_pos := hA }

/-- Explicit spanning-tree gauge transformation `g_T(U)(v) = edgePathHol U (treePath v)` taking
`root` to `1` and trivializing `U` on every spanning-tree edge. -/
def treeGauge {G : Type*} [Group G] (Γ : PlanarGraph V E F) (U : Fin E → G) (v : Fin V) : G :=
  edgePathHol U (Γ.treePath v)

@[simp] lemma treeGauge_root {G : Type*} [Group G] (Γ : PlanarGraph V E F) (U : Fin E → G) :
    Γ.treeGauge U Γ.root = 1 := by
  simp [treeGauge, Γ.treePath_root]

/-- `treeGauge` depends only on the values of `U` on tree edges (`isTreeEdge e = true`). -/
lemma treeGauge_congr_tree {G : Type*} [Group G] (Γ : PlanarGraph V E F) {U₁ U₂ : Fin E → G}
    (h : ∀ e : Fin E, Γ.isTreeEdge e = true → U₁ e = U₂ e) (v : Fin V) :
    Γ.treeGauge U₁ v = Γ.treeGauge U₂ v := by
  have hwalk : ∀ w : List (Fin E × Bool), (∀ s ∈ w, Γ.isTreeEdge s.1 = true) →
      edgePathHol U₁ w = edgePathHol U₂ w := by
    intro w hw
    induction w with
    | nil => rfl
    | cons s w ih =>
      rw [edgePathHol_cons, edgePathHol_cons, ih fun t ht => hw t (List.mem_cons_of_mem _ ht)]
      congr 1
      have hs := h s.1 (hw s List.mem_cons_self)
      rcases s with ⟨e, b⟩; cases b <;> simp [edgeStepHol, hs]
  exact hwalk (Γ.treePath v) (Γ.treePath_in_tree v)

/-- **Spanning-Tree Trivialization:** applying `treeGauge U` maps every tree edge `e ∈ T` to `1`. -/
theorem gaugeAct_treeGauge_treeEdge {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (U : Fin E → G) {e : Fin E} (he : Γ.isTreeEdge e = true) :
    gaugeAct Γ.src Γ.tgt (Γ.treeGauge U) U e = 1 := by
  unfold gaugeAct treeGauge
  rcases Γ.tree_edge_compat e he with h1 | h2
  · rw [h1, edgePathHol_append, edgePathHol_singleton]; simp [edgeStepHol]
  · rw [h2, edgePathHol_append, edgePathHol_singleton]; simp [edgeStepHol]

/-- Reconstruct an axial-gauge edge configuration (`U_e = 1` on all tree edges) from non-tree
edge variables `V : Fin F → G`. -/
def axialConfig {G : Type*} [Group G] (Γ : PlanarGraph V E F) (V : Fin F → G) (e : Fin E) : G :=
  if h : Γ.isTreeEdge e = false then V (Γ.nonTreeEdge.symm ⟨e, h⟩) else 1

@[simp] lemma axialConfig_treeEdge {G : Type*} [Group G] (Γ : PlanarGraph V E F) (V : Fin F → G)
    {e : Fin E} (he : Γ.isTreeEdge e = true) :
    Γ.axialConfig V e = 1 := by
  unfold axialConfig; rw [dif_neg (by simp [he])]

@[simp] lemma axialConfig_nonTreeEdge {G : Type*} [Group G] (Γ : PlanarGraph V E F) (V : Fin F → G)
    (f : Fin F) :
    Γ.axialConfig V (Γ.nonTreeEdge f).1 = V f := by
  unfold axialConfig
  rw [dif_pos (Γ.nonTreeEdge f).2]
  simp

/-- Any edge configuration that is `1` on all tree edges equals `axialConfig` of its non-tree
restriction. -/
lemma eq_axialConfig_of_tree_one {G : Type*} [Group G] (Γ : PlanarGraph V E F) {U : Fin E → G}
    (hT : ∀ e : Fin E, Γ.isTreeEdge e = true → U e = 1) :
    U = Γ.axialConfig (fun f => U (Γ.nonTreeEdge f).1) := by
  funext e
  by_cases h : Γ.isTreeEdge e = false
  · unfold axialConfig; rw [dif_pos h]; dsimp only
    have heq : (Γ.nonTreeEdge (Γ.nonTreeEdge.symm ⟨e, h⟩)).1 = e := by simp
    rw [heq]
  · have ht : Γ.isTreeEdge e = true := by cases hb : Γ.isTreeEdge e <;> simp_all
    rw [hT e ht, Γ.axialConfig_treeEdge _ ht]

/-- Under `treeGauge U`, the transformed configuration is in axial gauge. -/
lemma gaugeAct_treeGauge_eq_axialConfig {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (U : Fin E → G) :
    gaugeAct Γ.src Γ.tgt (Γ.treeGauge U) U =
      Γ.axialConfig (fun f => gaugeAct Γ.src Γ.tgt (Γ.treeGauge U) U (Γ.nonTreeEdge f).1) :=
  Γ.eq_axialConfig_of_tree_one fun _ he => Γ.gaugeAct_treeGauge_treeEdge U he

/-- On an axial-gauge configuration `axialConfig V`, every edge-walk holonomy depends only on its
non-tree subsequence `extractNonTree`. -/
lemma edgePathHol_axialConfig {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (V : Fin F → G) (w : List (Fin E × Bool)) :
    edgePathHol (Γ.axialConfig V) w =
      wordEval V (extractNonTree Γ.isTreeEdge Γ.nonTreeEdge w) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rcases s with ⟨e, dir⟩
    simp only [edgePathHol_cons, extractNonTree]
    by_cases h : Γ.isTreeEdge e = false
    · rw [dif_pos h, wordEval_cons, ih]
      congr 1
      cases dir <;> simp [edgeStepHol, stepEval, axialConfig, h]
    · have ht : Γ.isTreeEdge e = true := by cases hb : Γ.isTreeEdge e <;> simp_all
      rw [dif_neg h, ih]
      cases dir <;> simp [edgeStepHol, Γ.axialConfig_treeEdge V ht]

/-- Root-anchored face-lasso holonomy map `lassoMap Γ U f`: the holonomy of the lasso going from
`root` to `faceBase f` along `T`, around `faceBoundary f`, and back to `root` along `T`. -/
def lassoMap {G : Type*} [Group G] (Γ : PlanarGraph V E F) (U : Fin E → G) (f : Fin F) : G :=
  Γ.treeGauge U (Γ.faceBase f) * edgePathHol U (Γ.faceBoundary f) *
    (Γ.treeGauge U (Γ.faceBase f))⁻¹

/-- Pointwise face-boundary conjugation identity: `lassoMap Γ U f` equals the face boundary
holonomy evaluated in tree axial gauge. -/
lemma lassoMap_eq_faceBoundary_gaugeAct {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (U : Fin E → G) (f : Fin F) :
    Γ.lassoMap U f = edgePathHol (gaugeAct Γ.src Γ.tgt (Γ.treeGauge U) U) (Γ.faceBoundary f) :=
  (edgePathHol_gaugeAct_closed Γ.src Γ.tgt (Γ.treeGauge U) U (Γ.faceBoundary_closed f)).symm

/-- Inverse face-boundary conjugation identity expressing `edgePathHol U (faceBoundary f)` as a
conjugate of `lassoMap Γ U f`. -/
lemma edgePathHol_faceBoundary_eq_conj_lassoMap {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (U : Fin E → G) (f : Fin F) :
    edgePathHol U (Γ.faceBoundary f) =
      (Γ.treeGauge U (Γ.faceBase f))⁻¹ * Γ.lassoMap U f * Γ.treeGauge U (Γ.faceBase f) := by
  unfold lassoMap; group

/-! ### 3. Triangular Non-Tree-to-Face Word Inversion and Exact Bijection -/

private lemma flatMap_attach_eq {α β : Type*} (L : List α) (f : α → List β) :
    L.attach.flatMap (fun x => f x.1) = L.flatMap f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (f a ++ ·) ih

/-- Express non-tree edge `f : Fin F` as a free-group word in independent face holonomies
`Fin F` by strong induction along Driver's triangular face ordering. -/
def nonTreeToFaceWord (Γ : PlanarGraph V E F) (f : Fin F) : FaceWord F :=
  let pref : FaceWord F := (Γ.facePrefix f).attach.flatMap fun ⟨s, hs⟩ =>
    have _ : s.1.1 < f.1 := Γ.facePrefix_lt f s hs
    if s.2 then Γ.nonTreeToFaceWord s.1 else wordInv (Γ.nonTreeToFaceWord s.1)
  let suff : FaceWord F := (Γ.faceSuffix f).attach.flatMap fun ⟨s, hs⟩ =>
    have _ : s.1.1 < f.1 := Γ.faceSuffix_lt f s hs
    if s.2 then Γ.nonTreeToFaceWord s.1 else wordInv (Γ.nonTreeToFaceWord s.1)
  if Γ.faceSign f then
    wordInv pref ++ [(f, true)] ++ wordInv suff
  else
    suff ++ [(f, false)] ++ pref
termination_by f.1

/-- Expand a list of oriented non-tree edge steps `(f, dir)` into a face word over `Fin F`. -/
def expandNonTreeWord (Γ : PlanarGraph V E F) (L : List (Fin F × Bool)) : FaceWord F :=
  L.flatMap fun s => if s.2 then Γ.nonTreeToFaceWord s.1 else wordInv (Γ.nonTreeToFaceWord s.1)

lemma expandNonTreeWord_nil (Γ : PlanarGraph V E F) : Γ.expandNonTreeWord [] = [] := rfl

lemma expandNonTreeWord_cons (Γ : PlanarGraph V E F) (s : Fin F × Bool) (L : List (Fin F × Bool)) :
    Γ.expandNonTreeWord (s :: L) =
      (if s.2 then Γ.nonTreeToFaceWord s.1 else wordInv (Γ.nonTreeToFaceWord s.1)) ++
        Γ.expandNonTreeWord L := rfl

lemma expandNonTreeWord_append (Γ : PlanarGraph V E F) (L₁ L₂ : List (Fin F × Bool)) :
    Γ.expandNonTreeWord (L₁ ++ L₂) = Γ.expandNonTreeWord L₁ ++ Γ.expandNonTreeWord L₂ :=
  List.flatMap_append

lemma nonTreeToFaceWord_eq (Γ : PlanarGraph V E F) (f : Fin F) :
    Γ.nonTreeToFaceWord f =
      if Γ.faceSign f then
        wordInv (Γ.expandNonTreeWord (Γ.facePrefix f)) ++ [(f, true)] ++
          wordInv (Γ.expandNonTreeWord (Γ.faceSuffix f))
      else
        Γ.expandNonTreeWord (Γ.faceSuffix f) ++ [(f, false)] ++
          Γ.expandNonTreeWord (Γ.facePrefix f) := by
  conv_lhs => rw [nonTreeToFaceWord]
  have h1 := flatMap_attach_eq (Γ.facePrefix f)
    (fun s => if s.2 then Γ.nonTreeToFaceWord s.1 else wordInv (Γ.nonTreeToFaceWord s.1))
  have h2 := flatMap_attach_eq (Γ.faceSuffix f)
    (fun s => if s.2 then Γ.nonTreeToFaceWord s.1 else wordInv (Γ.nonTreeToFaceWord s.1))
  change (if Γ.faceSign f then _ else _) = _
  simp only [h1, h2]; rfl

/-- Translate any edge walk `γ` on `Γ` to its corresponding free-group word `FaceWord F` in
independent face holonomies. -/
def loopToFaceWord (Γ : PlanarGraph V E F) (γ : List (Fin E × Bool)) : FaceWord F :=
  Γ.expandNonTreeWord (extractNonTree Γ.isTreeEdge Γ.nonTreeEdge γ)

lemma loopToFaceWord_append (Γ : PlanarGraph V E F) (γ₁ γ₂ : List (Fin E × Bool)) :
    Γ.loopToFaceWord (γ₁ ++ γ₂) = Γ.loopToFaceWord γ₁ ++ Γ.loopToFaceWord γ₂ := by
  unfold loopToFaceWord; rw [extractNonTree_append, expandNonTreeWord_append]

/-- Every face index occurring in `nonTreeToFaceWord f` is at most `f` (lower-triangular support). -/
theorem nonTreeToFaceWord_mem_le (Γ : PlanarGraph V E F) :
    ∀ (f : Fin F), ∀ l ∈ Γ.nonTreeToFaceWord f, l.1 ≤ f := by
  have haux : ∀ (k : ℕ), ∀ (f : Fin F), f.1 = k → ∀ l ∈ Γ.nonTreeToFaceWord f, l.1 ≤ f := fun k =>
    Nat.strongRecOn k fun n ih f hfk l hl => by
      have hexp : ∀ (L : List (Fin F × Bool)), (∀ s ∈ L, s.1 < f) →
          ∀ x ∈ Γ.expandNonTreeWord L, x.1 < f := by
        intro L hL x hx
        rcases List.mem_flatMap.mp hx with ⟨s, hs, hxs⟩
        have hsf : s.1 < f := hL s hs
        have hlt : s.1.1 < n := hfk ▸ hsf
        split_ifs at hxs
        · exact lt_of_le_of_lt (ih s.1.1 hlt s.1 rfl x hxs) hsf
        · simp only [wordInv, List.mem_map, List.mem_reverse] at hxs
          rcases hxs with ⟨y, hy, rfl⟩
          exact lt_of_le_of_lt (ih s.1.1 hlt s.1 rfl y hy) hsf
      have hinv_lt : ∀ (w : FaceWord F), (∀ x ∈ w, x.1 < f) → ∀ x ∈ wordInv w, x.1 < f := by
        intro w hw x hx
        simp only [wordInv, List.mem_map, List.mem_reverse] at hx
        rcases hx with ⟨y, hy, rfl⟩; exact hw y hy
      rw [Γ.nonTreeToFaceWord_eq f] at hl
      split_ifs at hl <;> simp only [List.mem_append, List.mem_singleton] at hl
      · rcases hl with (hl | rfl) | hl
        · exact le_of_lt (hinv_lt _ (hexp _ (Γ.facePrefix_lt f)) l hl)
        · exact le_rfl
        · exact le_of_lt (hinv_lt _ (hexp _ (Γ.faceSuffix_lt f)) l hl)
      · rcases hl with (hl | rfl) | hl
        · exact le_of_lt (hexp _ (Γ.faceSuffix_lt f) l hl)
        · exact le_rfl
        · exact le_of_lt (hexp _ (Γ.facePrefix_lt f) l hl)
  intro f; exact haux f.1 f rfl

/-- If every index in `L` is strictly less than `f`, then every index in `expandNonTreeWord L`
is strictly less than `f`. -/
lemma expandNonTreeWord_lt (Γ : PlanarGraph V E F) {f : Fin F} {L : List (Fin F × Bool)}
    (hL : ∀ s ∈ L, s.1 < f) : ∀ l ∈ Γ.expandNonTreeWord L, l.1 < f := by
  intro l hl
  rcases List.mem_flatMap.mp hl with ⟨s, hs, hls⟩
  have hsf : s.1 < f := hL s hs
  split_ifs at hls
  · exact lt_of_le_of_lt (Γ.nonTreeToFaceWord_mem_le s.1 l hls) hsf
  · simp only [wordInv, List.mem_map, List.mem_reverse] at hls
    rcases hls with ⟨y, hy, rfl⟩
    exact lt_of_le_of_lt (Γ.nonTreeToFaceWord_mem_le s.1 y hy) hsf

/-- Map independent face holonomies `H : Fin F → G` to non-tree edge variables `Fin F → G`. -/
def nonTreeFromFace {G : Type*} [Group G] (Γ : PlanarGraph V E F) (H : Fin F → G) (f : Fin F) : G :=
  wordEval H (Γ.nonTreeToFaceWord f)

/-- Map axial-gauge non-tree edge variables `V : Fin F → G` to face holonomies `Fin F → G`. -/
def faceHolonomyFromNonTree {G : Type*} [Group G] (Γ : PlanarGraph V E F) (V : Fin F → G)
    (f : Fin F) : G :=
  edgePathHol (Γ.axialConfig V) (Γ.faceBoundary f)

/-- Reconstruct an axial-gauge edge configuration directly from independent face holonomies `H`. -/
def axialFromFace {G : Type*} [Group G] (Γ : PlanarGraph V E F) (H : Fin F → G) : Fin E → G :=
  Γ.axialConfig (Γ.nonTreeFromFace H)

lemma wordEval_expandNonTreeWord {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (H : Fin F → G) (L : List (Fin F × Bool)) :
    wordEval H (Γ.expandNonTreeWord L) = wordEval (Γ.nonTreeFromFace H) L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [expandNonTreeWord_cons, wordEval_append, ih, wordEval_cons]
    congr 1; rcases s with ⟨f, b⟩; cases b <;> simp [stepEval, nonTreeFromFace, wordEval_wordInv]

lemma faceHolonomyFromNonTree_eq {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (V : Fin F → G) (f : Fin F) :
    Γ.faceHolonomyFromNonTree V f =
      wordEval V (Γ.facePrefix f) * stepEval V (f, Γ.faceSign f) * wordEval V (Γ.faceSuffix f) := by
  unfold faceHolonomyFromNonTree
  rw [Γ.edgePathHol_axialConfig, Γ.faceBoundary_nonTree f, wordEval_append, wordEval_append,
    wordEval_singleton]

/-- Right-inverse identity: evaluating face holonomies on `nonTreeFromFace H` recovers `H`. -/
theorem faceHolonomyFromNonTree_nonTreeFromFace {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (H : Fin F → G) :
    Γ.faceHolonomyFromNonTree (Γ.nonTreeFromFace H) = H := by
  funext f
  rw [Γ.faceHolonomyFromNonTree_eq, ← Γ.wordEval_expandNonTreeWord H (Γ.facePrefix f),
    ← Γ.wordEval_expandNonTreeWord H (Γ.faceSuffix f)]
  cases hsign : Γ.faceSign f
  · simp only [stepEval, Bool.false_eq_true, ↓reduceIte, nonTreeFromFace, Γ.nonTreeToFaceWord_eq f,
      hsign, wordEval_append, wordEval_singleton, mul_inv_rev, inv_inv]
    group
  · simp only [stepEval, ↓reduceIte, nonTreeFromFace, Γ.nonTreeToFaceWord_eq f, hsign,
      wordEval_append, wordEval_singleton, wordEval_wordInv]
    group

/-- Left-inverse identity: reconstructing non-tree edges from `faceHolonomyFromNonTree V`
recovers `V`. -/
theorem nonTreeFromFace_faceHolonomyFromNonTree {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (V : Fin F → G) :
    Γ.nonTreeFromFace (Γ.faceHolonomyFromNonTree V) = V := by
  have haux : ∀ (k : ℕ), ∀ (f : Fin F), f.1 = k →
      Γ.nonTreeFromFace (Γ.faceHolonomyFromNonTree V) f = V f := fun k =>
    Nat.strongRecOn k fun n ih f hfk => by
      have heval_lt : ∀ (L : List (Fin F × Bool)), (∀ s ∈ L, s.1 < f) →
          wordEval (Γ.faceHolonomyFromNonTree V) (Γ.expandNonTreeWord L) = wordEval V L := by
        intro L hL; rw [Γ.wordEval_expandNonTreeWord]
        induction L with
        | nil => rfl
        | cons s L ihL =>
          rw [wordEval_cons, wordEval_cons, ihL fun t ht => hL t (List.mem_cons_of_mem _ ht)]
          congr 1
          have heq := ih s.1.1 (hfk ▸ hL s List.mem_cons_self) s.1 rfl
          rcases s with ⟨c, b⟩; cases b <;> simp [stepEval, heq]
      have hP := heval_lt (Γ.facePrefix f) (Γ.facePrefix_lt f)
      have hS := heval_lt (Γ.faceSuffix f) (Γ.faceSuffix_lt f)
      have hH := Γ.faceHolonomyFromNonTree_eq V f
      unfold nonTreeFromFace; rw [Γ.nonTreeToFaceWord_eq f]
      cases hsign : Γ.faceSign f
      · simp only [hsign, Bool.false_eq_true, ↓reduceIte] at hH ⊢
        rw [wordEval_append, wordEval_append, wordEval_singleton, hP, hS]
        simp only [stepEval, Bool.false_eq_true, ↓reduceIte] at hH ⊢; rw [hH]; group
      · simp only [hsign, ↓reduceIte] at hH ⊢
        rw [wordEval_append, wordEval_append, wordEval_singleton, wordEval_wordInv,
          wordEval_wordInv, hP, hS]
        simp only [stepEval, ↓reduceIte] at hH ⊢; rw [hH]; group
  funext f; exact haux f.1 f rfl

/-- Evaluating any edge walk on `axialFromFace H` gives `wordEval H (loopToFaceWord γ)`. -/
lemma edgePathHol_axialFromFace {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (H : Fin F → G) (γ : List (Fin E × Bool)) :
    edgePathHol (Γ.axialFromFace H) γ = wordEval H (Γ.loopToFaceWord γ) := by
  unfold axialFromFace loopToFaceWord
  rw [Γ.edgePathHol_axialConfig, Γ.wordEval_expandNonTreeWord]

/-- Evaluating any face boundary on `axialFromFace H` recovers `H f`. -/
lemma edgePathHol_axialFromFace_faceBoundary {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (H : Fin F → G) (f : Fin F) :
    edgePathHol (Γ.axialFromFace H) (Γ.faceBoundary f) = H f :=
  congrFun (Γ.faceHolonomyFromNonTree_nonTreeFromFace H) f

/-- `lassoMap Γ U` equals `faceHolonomyFromNonTree` applied to the tree-gauge-fixed non-tree
edge variables. -/
lemma lassoMap_eq_faceHolonomyFromNonTree {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (U : Fin E → G) :
    Γ.lassoMap U =
      Γ.faceHolonomyFromNonTree (fun f => gaugeAct Γ.src Γ.tgt (Γ.treeGauge U) U (Γ.nonTreeEdge f).1) := by
  funext f
  rw [Γ.lassoMap_eq_faceBoundary_gaugeAct, faceHolonomyFromNonTree]
  conv_lhs => rw [Γ.gaugeAct_treeGauge_eq_axialConfig]

/-- Applying `treeGauge U` maps `U` identically to `axialFromFace (lassoMap U)`. -/
theorem gaugeAct_treeGauge_eq_axialFromFace_lassoMap {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (U : Fin E → G) :
    gaugeAct Γ.src Γ.tgt (Γ.treeGauge U) U = Γ.axialFromFace (Γ.lassoMap U) := by
  rw [Γ.gaugeAct_treeGauge_eq_axialConfig, Γ.lassoMap_eq_faceHolonomyFromNonTree,
    axialFromFace, Γ.nonTreeFromFace_faceHolonomyFromNonTree]

/-- **Pointwise Closed-Loop Holonomy Reduction:** for every edge configuration `U : Fin E → G`
and every closed walk `γ` based at `v₀`, `edgePathHol U γ` is conjugate via `treeGauge U v₀` to
`wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ)`. -/
theorem edgePathHol_closed_eq_conj_wordEval_lassoMap {G : Type*} [Group G] (Γ : PlanarGraph V E F)
    (U : Fin E → G) {v₀ : Fin V} {γ : List (Fin E × Bool)}
    (hγ : IsClosedWalk Γ.src Γ.tgt v₀ γ) :
    edgePathHol U γ =
      (Γ.treeGauge U v₀)⁻¹ * wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ) * Γ.treeGauge U v₀ := by
  have h1 := edgePathHol_gaugeAct_closed Γ.src Γ.tgt (Γ.treeGauge U) U hγ
  rw [Γ.gaugeAct_treeGauge_eq_axialFromFace_lassoMap, Γ.edgePathHol_axialFromFace] at h1
  calc edgePathHol U γ
      = (Γ.treeGauge U v₀)⁻¹ * (Γ.treeGauge U v₀ * edgePathHol U γ * (Γ.treeGauge U v₀)⁻¹) *
          Γ.treeGauge U v₀ := by group
    _ = (Γ.treeGauge U v₀)⁻¹ * wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ) *
          Γ.treeGauge U v₀ := by rw [← h1]

end PlanarGraph

end SymmetryPhysics.YangMills2D.PlanarGraphReduction
