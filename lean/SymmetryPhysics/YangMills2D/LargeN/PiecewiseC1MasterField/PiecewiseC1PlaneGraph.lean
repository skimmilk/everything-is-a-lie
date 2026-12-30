/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1Arcs
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.CombinatorialPlanarMap

/-!
# Embedded Piecewise-`C¹` Plane Graphs and Geometric Rotation Systems

Defines finite connected embedded piecewise-`C¹` plane graphs `EmbeddedPiecewiseC1Graph V E` in
`ℝ²` with transverse vertex crossings and derives their canonical combinatorial rotation system
`(α, σ_ccw, σ := σ_ccw⁻¹, φ := σ * α)` purely from the Euclidean outgoing `C¹` tangent angles
(`Complex.arg`) at every vertex:

1. **Geometric Rotation System (`α`, `σ_ccw`, `σ`, `φ`):**
   - `α (e, b) = (e, !b)` is the fixed-point-free edge involution (`PermOrbit α ≃ E`);
   - `σ_ccw` cycles the half-edges at every vertex `v` in strictly increasing counterclockwise
     `tangentAngle` order;
   - `σ := σ_ccw⁻¹` (`PermOrbit σ ≃ V`) ensures `φ := σ * α` turns sharply left at every vertex
     and traces every bounded face counterclockwise;
   - `{α, σ}` acts transitively on `E × Bool` (`dartConnected`).
2. **Exact Invariance under Reparametrization and `ISO⁺(2)`:**
   proves that orientation-preserving `C¹` arc reparametrization (`reparam`), translation
   (`translate`), and `SO(2)` rotation (`rotate`) preserve `α`, `σ_ccw`, `σ`, and `φ` identically.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped Real
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation

noncomputable section

/-- A finite connected embedded piecewise-`C¹` plane graph in `ℝ²` with transverse vertex
crossings. No abstract rotation system is supplied as input: the cyclic ordering around every
vertex is derived strictly from the `C¹` outgoing tangent angles. -/
structure EmbeddedPiecewiseC1Graph (V E : Type) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] where
  nonempty_edges : Nonempty E
  vertexPos : V → ℝ × ℝ
  vertexPos_inj : Function.Injective vertexPos
  src : E → V
  tgt : E → V
  arc : E → PiecewiseC1Arc
  arc_src : ∀ e : E, (arc e).pos 0 = vertexPos (src e)
  arc_tgt : ∀ e : E, (arc e).pos 1 = vertexPos (tgt e)
  arc_interiors_disjoint : ∀ {e₁ e₂ : E}, e₁ ≠ e₂ →
    ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, (arc e₁).pos t₁ ≠ (arc e₂).pos t₂
  arc_interior_disjoint_vertices : ∀ (e : E) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ v : V, (arc e).pos t ≠ vertexPos v
  connected : ∀ u v : V, Relation.ReflTransGen
    (fun x y => ∃ e : E, (src e = x ∧ tgt e = y) ∨ (tgt e = x ∧ src e = y)) u v
  transverse_crossings : ∀ (d₁ d₂ : E × Bool),
    (if d₁.2 then src d₁.1 else tgt d₁.1) = (if d₂.2 then src d₂.1 else tgt d₂.1) →
    d₁ ≠ d₂ →
    unitTangent (if d₁.2 then (arc d₁.1).vel 0 else (-((arc d₁.1).vel 1).1, -((arc d₁.1).vel 1).2)) ≠
    unitTangent (if d₂.2 then (arc d₂.1).vel 0 else (-((arc d₂.1).vel 1).1, -((arc d₂.1).vel 1).2))

namespace EmbeddedPiecewiseC1Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : EmbeddedPiecewiseC1Graph V E)

/-- Dart type `E × Bool`: `(e, true)` leaves `src e` forward along `arc e`; `(e, false)` leaves
`tgt e` backward along `arc e`. -/
abbrev Dart := E × Bool

lemma nonempty_dart (G : EmbeddedPiecewiseC1Graph V E) : Nonempty (E × Bool) := by
  obtain ⟨e⟩ := G.nonempty_edges
  exact ⟨(e, true)⟩

/-- Source vertex of a dart `d = (e, dir)`. -/
def dartVertex (d : E × Bool) : V :=
  if d.2 then G.src d.1 else G.tgt d.1

/-- Outgoing `C¹` tangent vector of dart `d` at `dartVertex d`. -/
def dartVel (d : E × Bool) : ℝ × ℝ :=
  if d.2 then (G.arc d.1).vel 0 else (-((G.arc d.1).vel 1).1, -((G.arc d.1).vel 1).2)

/-- Outgoing unit tangent vector `T_d ∈ S¹` of dart `d` at `dartVertex d`. -/
def dartUnitTangent (d : E × Bool) : ℝ × ℝ :=
  unitTangent (G.dartVel d)

/-- Canonical counterclockwise tangent angle `arg(T_d) ∈ (-π, π]` of dart `d`. -/
def dartAngle (d : E × Bool) : ℝ :=
  tangentAngle (G.dartVel d)

lemma dartVel_ne_zero (d : E × Bool) : G.dartVel d ≠ (0, 0) := by
  rcases d with ⟨e, b⟩
  cases b
  · intro h
    apply (G.arc e).vel_ne_zero 1 ⟨zero_le_one, le_rfl⟩
    exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h))
  · exact (G.arc e).vel_ne_zero 0 ⟨le_rfl, zero_le_one⟩

lemma dartAngle_inj_on_fiber {d₁ d₂ : E × Bool} (hv : G.dartVertex d₁ = G.dartVertex d₂)
    (ha : G.dartAngle d₁ = G.dartAngle d₂) : d₁ = d₂ := by
  by_contra hne
  have hu := (tangentAngle_eq_iff_unitTangent_eq (G.dartVel_ne_zero d₁) (G.dartVel_ne_zero d₂)).mp ha
  exact G.transverse_crossings d₁ d₂ hv hne hu

/-- Darts incident to vertex `v`, sorted in strictly increasing counterclockwise order of
`dartAngle`. -/
def fiberList (v : V) : List (E × Bool) :=
  ((Finset.univ.filter (fun d : E × Bool => G.dartVertex d = v)).toList).mergeSort
    (fun d₁ d₂ => decide (G.dartAngle d₁ ≤ G.dartAngle d₂))

lemma mem_fiberList_iff (v : V) (d : E × Bool) : d ∈ G.fiberList v ↔ G.dartVertex d = v := by
  unfold fiberList
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_filter]
  simp

lemma fiberList_nodup (v : V) : (G.fiberList v).Nodup := by
  unfold fiberList
  exact ((List.mergeSort_perm _ _).nodup_iff).mpr (Finset.nodup_toList _)

lemma fiberList_pairwise_lt (v : V) :
    (G.fiberList v).Pairwise (fun d₁ d₂ => G.dartAngle d₁ < G.dartAngle d₂) := by
  have hle : (G.fiberList v).Pairwise (fun d₁ d₂ => G.dartAngle d₁ ≤ G.dartAngle d₂) := by
    have hms := List.pairwise_mergeSort
      (l := (Finset.univ.filter (fun d : E × Bool => G.dartVertex d = v)).toList)
      (le := fun d₁ d₂ => decide (G.dartAngle d₁ ≤ G.dartAngle d₂))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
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

/-- Fixed-point-free edge involution `α (e, b) = (e, !b)`. -/
def α (_ : EmbeddedPiecewiseC1Graph V E) : Equiv.Perm (E × Bool) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv d := by rcases d with ⟨e, b⟩; cases b <;> rfl
  right_inv d := by rcases d with ⟨e, b⟩; cases b <;> rfl

@[simp] lemma α_apply (d : E × Bool) : G.α d = (d.1, !d.2) := rfl

lemma α_involution (d : E × Bool) : G.α (G.α d) = d := by
  rcases d with ⟨e, b⟩; cases b <;> rfl

lemma α_no_fixed (d : E × Bool) : G.α d ≠ d := by
  rcases d with ⟨e, b⟩; cases b <;> simp

/-- Canonical geometric counterclockwise cyclic vertex-rotation permutation `σ_ccw`, derived
strictly from the outgoing `C¹` tangent angles at each vertex. -/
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

/-- Clockwise cyclic vertex-rotation permutation `σ := σ_ccw⁻¹`, chosen so that the face-boundary
permutation `φ := σ * α` turns sharply left at every vertex and traces every bounded face
counterclockwise (with positive Green's-theorem signed area). -/
def σ : Equiv.Perm (E × Bool) := G.σ_ccw⁻¹

/-- Face-boundary permutation `φ := σ * α`. -/
def φ : Equiv.Perm (E × Bool) := G.σ * G.α

/-- Faces of the embedded piecewise-`C¹` graph (`φ`-orbits). -/
abbrev Face : Type := PermOrbit G.φ

lemma dartVertex_σ_ccw (d : E × Bool) : G.dartVertex (G.σ_ccw d) = G.dartVertex d :=
  (G.mem_fiberList_iff _ _).mp
    ((cycleOfList_mem_iff d).mpr ((G.mem_fiberList_iff _ _).mpr rfl))

lemma dartVertex_σ (d : E × Bool) : G.dartVertex (G.σ d) = G.dartVertex d := by
  have h := G.dartVertex_σ_ccw (G.σ d)
  simpa [σ] using h.symm

lemma dartVertex_surjective : Function.Surjective G.dartVertex := by
  intro v
  obtain ⟨e₀⟩ := G.nonempty_edges
  cases G.connected (G.src e₀) v with
  | refl => exact ⟨(e₀, true), rfl⟩
  | tail _ hstep =>
    rcases hstep with ⟨e, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact ⟨(e, false), rfl⟩
    · exact ⟨(e, true), rfl⟩

lemma permReach_σ_ccw_of_dartVertex_eq {d₁ d₂ : E × Bool}
    (hv : G.dartVertex d₁ = G.dartVertex d₂) : permReach G.σ_ccw d₁ d₂ := by
  set v := G.dartVertex d₁
  have h1 : d₁ ∈ G.fiberList v := (G.mem_fiberList_iff v d₁).mpr rfl
  have h2 : d₂ ∈ G.fiberList v := (G.mem_fiberList_iff v d₂).mpr hv.symm
  have hnd := G.fiberList_nodup v
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h2
  have hpow : ∀ k : ℕ, ((G.σ_ccw ^ k) ((G.fiberList v)[i]'hi)) =
      (G.fiberList v)[(i + k) % (G.fiberList v).length]'(Nat.mod_lt _ (by omega)) := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hvm : G.dartVertex ((G.fiberList v)[(i + k) % (G.fiberList v).length]'(Nat.mod_lt _ (by omega))) = v :=
        (G.mem_fiberList_iff v _).mp (List.getElem_mem _)
      change cycleOfList (G.fiberList (G.dartVertex _)) _ = _
      rw [hvm, cycleOfList_getElem hnd]
      congr 1
      rw [Nat.mod_add_mod, add_assoc]
  refine ⟨(j + (G.fiberList v).length - i) % (G.fiberList v).length, ?_⟩
  rw [← hi_eq, ← hj_eq, hpow]
  congr 1
  rw [Nat.add_mod_mod, show i + (j + (G.fiberList v).length - i) = j + (G.fiberList v).length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma permReach_σ_of_dartVertex_eq {d₁ d₂ : E × Bool}
    (hv : G.dartVertex d₁ = G.dartVertex d₂) : permReach G.σ d₁ d₂ := by
  rcases G.permReach_σ_ccw_of_dartVertex_eq hv.symm with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [σ, inv_pow]
  exact Equiv.Perm.inv_eq_iff_eq.mpr hn.symm

/-- Exact bijection `PermOrbit G.α ≃ E`. -/
def edgeOrbitEquiv : PermOrbit G.α ≃ E :=
  permOrbitEquivOfLabel G.α Prod.fst (fun e => ⟨(e, true), rfl⟩) (fun _ => rfl) fun d₁ d₂ h => by
    rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
    dsimp only at h; subst h
    cases b₁ <;> cases b₂
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

lemma card_edgeOrbit : Nat.card (PermOrbit G.α) = Fintype.card E := by
  rw [Nat.card_congr G.edgeOrbitEquiv, Nat.card_eq_fintype_card]

/-- Exact bijection `PermOrbit G.σ ≃ V` certifying that the geometric tangent-angle rotation
orbits coincide with the embedded vertices. -/
def vertexOrbitEquiv : PermOrbit G.σ ≃ V :=
  permOrbitEquivOfLabel G.σ G.dartVertex G.dartVertex_surjective G.dartVertex_σ
    (fun _ _ h => G.permReach_σ_of_dartVertex_eq h)

lemma card_vertexOrbit : Nat.card (PermOrbit G.σ) = Fintype.card V := by
  rw [Nat.card_congr G.vertexOrbitEquiv, Nat.card_eq_fintype_card]

lemma dartConnected :
    ∀ d₁ d₂ : E × Bool, Relation.ReflTransGen (fun x y => y = G.α x ∨ y = G.σ x) d₁ d₂ := by
  have hσ_path : ∀ a b : E × Bool, G.dartVertex a = G.dartVertex b →
      Relation.ReflTransGen (fun x y => y = G.α x ∨ y = G.σ x) a b := by
    intro a b hab
    rcases G.permReach_σ_of_dartVertex_eq hab with ⟨n, rfl⟩
    clear hab
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.tail (Or.inr rfl)
  intro d₁ d₂
  have hreach : ∀ v : V, Relation.ReflTransGen
      (fun x y => ∃ e : E, (G.src e = x ∧ G.tgt e = y) ∨ (G.tgt e = x ∧ G.src e = y))
      (G.dartVertex d₁) v →
      ∀ d : E × Bool, G.dartVertex d = v →
        Relation.ReflTransGen (fun x y => y = G.α x ∨ y = G.σ x) d₁ d := by
    intro v hp
    induction hp with
    | refl => intro d hd; exact hσ_path d₁ d hd.symm
    | tail _ hstep ih =>
      intro d hd
      rcases hstep with ⟨e, ⟨hsrc, htgt⟩ | ⟨htgt, hsrc⟩⟩
      · have h1 := ih (e, true) hsrc
        have h2 : Relation.ReflTransGen (fun x y => y = G.α x ∨ y = G.σ x) (e, true) (e, false) :=
          Relation.ReflTransGen.single (Or.inl rfl)
        exact (h1.trans h2).trans (hσ_path (e, false) d (htgt.trans hd.symm))
      · have h1 := ih (e, false) htgt
        have h2 : Relation.ReflTransGen (fun x y => y = G.α x ∨ y = G.σ x) (e, false) (e, true) :=
          Relation.ReflTransGen.single (Or.inl rfl)
        exact (h1.trans h2).trans (hσ_path (e, true) d (hsrc.trans hd.symm))
  exact hreach (G.dartVertex d₂) (G.connected (G.dartVertex d₁) (G.dartVertex d₂)) d₂ rfl

/-! ### Reparametrization and `ISO⁺(2)` Invariance of the Geometric Rotation System -/

/-- Reparametrize every arc `e` of `G` by an orientation-preserving `C¹` diffeomorphism `ψ e`. -/
def reparam (ψ : E → C1Reparam) : EmbeddedPiecewiseC1Graph V E where
  nonempty_edges := G.nonempty_edges
  vertexPos := G.vertexPos
  vertexPos_inj := G.vertexPos_inj
  src := G.src
  tgt := G.tgt
  arc e := (G.arc e).reparam (ψ e)
  arc_src e := by simp [PiecewiseC1Arc.reparam, (ψ e).map_zero, G.arc_src]
  arc_tgt e := by simp [PiecewiseC1Arc.reparam, (ψ e).map_one, G.arc_tgt]
  arc_interiors_disjoint hne _ ht₁ _ ht₂ :=
    G.arc_interiors_disjoint hne _ ((ψ _).mapsTo_Ioo ht₁) _ ((ψ _).mapsTo_Ioo ht₂)
  arc_interior_disjoint_vertices e _ ht v :=
    G.arc_interior_disjoint_vertices e _ ((ψ e).mapsTo_Ioo ht) v
  connected := G.connected
  transverse_crossings d₁ d₂ hv hne := by
    have hU : ∀ d : E × Bool,
        unitTangent (if d.2 then ((G.arc d.1).reparam (ψ d.1)).vel 0
          else (-(((G.arc d.1).reparam (ψ d.1)).vel 1).1, -(((G.arc d.1).reparam (ψ d.1)).vel 1).2)) =
        G.dartUnitTangent d := by
      rintro ⟨e, b⟩
      cases b
      · dsimp only [PiecewiseC1Arc.reparam, dartUnitTangent, dartVel]
        have hpos := (ψ e).deriv_pos 1 ⟨zero_le_one, le_rfl⟩
        simpa [(ψ e).map_one, mul_neg] using
          unitTangent_scale_pos hpos (-((G.arc e).vel 1).1, -((G.arc e).vel 1).2)
      · dsimp only [PiecewiseC1Arc.reparam, dartUnitTangent, dartVel]
        have hpos := (ψ e).deriv_pos 0 ⟨le_rfl, zero_le_one⟩
        simpa [(ψ e).map_zero] using unitTangent_scale_pos hpos ((G.arc e).vel 0)
    rw [hU d₁, hU d₂]
    exact G.transverse_crossings d₁ d₂ hv hne

lemma dartAngle_reparam (ψ : E → C1Reparam) (d : E × Bool) :
    (G.reparam ψ).dartAngle d = G.dartAngle d := by
  rcases d with ⟨e, b⟩
  cases b
  · dsimp only [dartAngle, dartVel, reparam, PiecewiseC1Arc.reparam]
    have hpos := (ψ e).deriv_pos 1 ⟨zero_le_one, le_rfl⟩
    simpa [(ψ e).map_one, mul_neg] using
      tangentAngle_scale_pos hpos (-((G.arc e).vel 1).1, -((G.arc e).vel 1).2)
  · dsimp only [dartAngle, dartVel, reparam, PiecewiseC1Arc.reparam]
    have hpos := (ψ e).deriv_pos 0 ⟨le_rfl, zero_le_one⟩
    simpa [(ψ e).map_zero] using tangentAngle_scale_pos hpos ((G.arc e).vel 0)

theorem σ_ccw_reparam (ψ : E → C1Reparam) : (G.reparam ψ).σ_ccw = G.σ_ccw := by
  have hfib : ∀ v : V, (G.reparam ψ).fiberList v = G.fiberList v := fun v =>
    list_eq_of_pairwise_lt (f := G.dartAngle)
      (by simpa only [G.dartAngle_reparam ψ] using (G.reparam ψ).fiberList_pairwise_lt v)
      (G.fiberList_pairwise_lt v)
      (fun d => by rw [(G.reparam ψ).mem_fiberList_iff, G.mem_fiberList_iff]; rfl)
  exact Equiv.ext fun d => by
    change cycleOfList ((G.reparam ψ).fiberList (G.dartVertex d)) d =
      cycleOfList (G.fiberList (G.dartVertex d)) d
    rw [hfib]

theorem σ_reparam (ψ : E → C1Reparam) : (G.reparam ψ).σ = G.σ := by
  simp [σ, G.σ_ccw_reparam ψ]

theorem φ_reparam (ψ : E → C1Reparam) : (G.reparam ψ).φ = G.φ := by
  simp [φ, G.σ_reparam ψ, α]

/-- Translate an `EmbeddedPiecewiseC1Graph` by `a ∈ ℝ²`. -/
def translate (a : ℝ × ℝ) : EmbeddedPiecewiseC1Graph V E where
  nonempty_edges := G.nonempty_edges
  vertexPos v := ((G.vertexPos v).1 + a.1, (G.vertexPos v).2 + a.2)
  vertexPos_inj _ _ h := G.vertexPos_inj (Prod.ext (add_right_cancel (congrArg Prod.fst h))
    (add_right_cancel (congrArg Prod.snd h)))
  src := G.src
  tgt := G.tgt
  arc e := (G.arc e).translate a
  arc_src e := by simp [PiecewiseC1Arc.translate, C1Segment.translate, G.arc_src]
  arc_tgt e := by simp [PiecewiseC1Arc.translate, C1Segment.translate, G.arc_tgt]
  arc_interiors_disjoint hne t₁ ht₁ t₂ ht₂ h :=
    G.arc_interiors_disjoint hne t₁ ht₁ t₂ ht₂
      (Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h)))
  arc_interior_disjoint_vertices e t ht v h :=
    G.arc_interior_disjoint_vertices e t ht v
      (Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h)))
  connected := G.connected
  transverse_crossings := G.transverse_crossings

theorem σ_ccw_translate (a : ℝ × ℝ) : (G.translate a).σ_ccw = G.σ_ccw := rfl
theorem σ_translate (a : ℝ × ℝ) : (G.translate a).σ = G.σ := rfl
theorem φ_translate (a : ℝ × ℝ) : (G.translate a).φ = G.φ := rfl

/-- Rotate an `EmbeddedPiecewiseC1Graph` counterclockwise by angle `θ` (`SO(2)` action). -/
def rotate (θ : ℝ) : EmbeddedPiecewiseC1Graph V E where
  nonempty_edges := G.nonempty_edges
  vertexPos v := PiecewiseC1Arc.rotVec θ (G.vertexPos v)
  vertexPos_inj _ _ h := G.vertexPos_inj (PiecewiseC1Arc.rotVec_injective θ h)
  src := G.src
  tgt := G.tgt
  arc e := (G.arc e).rotate θ
  arc_src e := by simp [PiecewiseC1Arc.rotate, C1Segment.rotate, PiecewiseC1Arc.rotVec, G.arc_src]
  arc_tgt e := by simp [PiecewiseC1Arc.rotate, C1Segment.rotate, PiecewiseC1Arc.rotVec, G.arc_tgt]
  arc_interiors_disjoint hne t₁ ht₁ t₂ ht₂ h :=
    G.arc_interiors_disjoint hne t₁ ht₁ t₂ ht₂ (PiecewiseC1Arc.rotVec_injective θ h)
  arc_interior_disjoint_vertices e t ht v h :=
    G.arc_interior_disjoint_vertices e t ht v (PiecewiseC1Arc.rotVec_injective θ h)
  connected := G.connected
  transverse_crossings d₁ d₂ hv hne h := by
    have hvel : ∀ d : E × Bool,
        (if d.2 then ((G.arc d.1).rotate θ).vel 0
          else (-(((G.arc d.1).rotate θ).vel 1).1, -(((G.arc d.1).rotate θ).vel 1).2)) =
        PiecewiseC1Arc.rotVec θ (G.dartVel d) := by
      rintro ⟨e, b⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, PiecewiseC1Arc.rotate, C1Segment.rotate,
          PiecewiseC1Arc.rotVec, dartVel]
        exact Prod.ext (by ring) (by ring)
      · rfl
    rw [hvel d₁, hvel d₂] at h
    have hrot_ne : ∀ d, PiecewiseC1Arc.rotVec θ (G.dartVel d) ≠ (0, 0) := fun d h0 =>
      G.dartVel_ne_zero d (PiecewiseC1Arc.rotVec_injective θ (by simpa [PiecewiseC1Arc.rotVec] using h0))
    have harg := (tangentAngle_eq_iff_unitTangent_eq (hrot_ne d₁) (hrot_ne d₂)).mpr h
    have hunit : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have hnorm : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I‖ = 1 :=
        Complex.norm_cos_add_sin_mul_I θ
      rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have h1 := (Complex.arg_eq_arg_iff (vecToComplex_ne_zero (hrot_ne d₁))
      (vecToComplex_ne_zero (hrot_ne d₂))).mp harg
    rw [vecToComplex_rotVec, vecToComplex_rotVec, norm_mul, norm_mul,
      Complex.norm_cos_add_sin_mul_I, mul_one, mul_one, ← mul_assoc] at h1
    have h2 := mul_right_cancel₀ hunit h1
    have harg0 := (Complex.arg_eq_arg_iff (vecToComplex_ne_zero (G.dartVel_ne_zero d₁))
      (vecToComplex_ne_zero (G.dartVel_ne_zero d₂))).mpr h2
    exact G.transverse_crossings d₁ d₂ hv hne
      ((tangentAngle_eq_iff_unitTangent_eq (G.dartVel_ne_zero d₁) (G.dartVel_ne_zero d₂)).mp harg0)

lemma dartVel_rotate (θ : ℝ) (d : E × Bool) :
    (G.rotate θ).dartVel d = PiecewiseC1Arc.rotVec θ (G.dartVel d) := by
  rcases d with ⟨e, b⟩
  cases b
  · simp only [rotate, PiecewiseC1Arc.rotate, C1Segment.rotate, PiecewiseC1Arc.rotVec, dartVel,
      Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by ring) (by ring)
  · rfl

private lemma split_sorted_at_cutoff {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ {L : List α}, L.Pairwise (fun a b => f a < f b) →
      L = L.filter (fun x => decide (f x ≤ c)) ++ L.filter (fun x => decide (c < f x))
  | [], _ => rfl
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    have ih := split_sorted_at_cutoff f c h.2
    by_cases ha : f a ≤ c
    · have ha' : ¬(c < f a) := not_lt.mpr ha
      simp only [List.filter_cons, decide_eq_true ha, decide_eq_false ha', Bool.false_eq_true,
        ↓reduceIte, List.cons_append]
      congr 1
    · have hgt : c < f a := lt_of_not_ge ha
      have hnil : t.filter (fun x => decide (f x ≤ c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_le]
        exact hgt.trans (h.1 x hx)
      have hall : t.filter (fun x => decide (c < f x)) = t := by
        rw [List.filter_eq_self]
        intro x hx
        exact decide_eq_true (hgt.trans (h.1 x hx))
      simp [ha, hgt, hnil, hall]

private lemma cycleOfList_eq_of_piecewise_shift {α : Type*} [DecidableEq α]
    {f g : α → ℝ} {L₁ L₂ : List α} (c sLo sHi : ℝ)
    (h₁ : L₁.Pairwise (fun a b => f a < f b))
    (h₂ : L₂.Pairwise (fun a b => g a < g b))
    (hnd₁ : L₁.Nodup)
    (hmem : ∀ x, x ∈ L₂ ↔ x ∈ L₁)
    (hg : ∀ x ∈ L₁, g x = if f x ≤ c then f x + sLo else f x + sHi)
    (hcross : ∀ x ∈ L₁, ∀ y ∈ L₁, c < f x → f y ≤ c → f x + sHi < f y + sLo) :
    ∀ x : α, cycleOfList L₂ x = cycleOfList L₁ x := by
  set A := L₁.filter (fun x => decide (f x ≤ c))
  set B := L₁.filter (fun x => decide (c < f x))
  have hsplit : L₁ = A ++ B := split_sorted_at_cutoff f c h₁
  have hBA_lt : (B ++ A).Pairwise (fun x y => g x < g y) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine pairwise_imp_of_mem (h₁.filter _) fun x hx y hy hxy => ?_
      have hx' := List.mem_filter.mp hx
      have hy' := List.mem_filter.mp hy
      rw [hg x hx'.1, hg y hy'.1, if_neg (not_le.mpr (of_decide_eq_true hx'.2)),
        if_neg (not_le.mpr (of_decide_eq_true hy'.2))]
      linarith
    · refine pairwise_imp_of_mem (h₁.filter _) fun x hx y hy hxy => ?_
      have hx' := List.mem_filter.mp hx
      have hy' := List.mem_filter.mp hy
      rw [hg x hx'.1, hg y hy'.1, if_pos (of_decide_eq_true hx'.2),
        if_pos (of_decide_eq_true hy'.2)]
      linarith
    · intro x hx y hy
      have hx' := List.mem_filter.mp hx
      have hy' := List.mem_filter.mp hy
      have hxc : c < f x := of_decide_eq_true hx'.2
      have hyc : f y ≤ c := of_decide_eq_true hy'.2
      rw [hg x hx'.1, hg y hy'.1, if_neg (not_le.mpr hxc), if_pos hyc]
      exact hcross x hx'.1 y hy'.1 hxc hyc
  have hL2 : L₂ = B ++ A := list_eq_of_pairwise_lt h₂ hBA_lt fun x => by
    rw [hmem x, hsplit, List.mem_append, List.mem_append, or_comm]
  intro x
  rw [hL2, hsplit, cycleOfList_append_comm (hsplit ▸ hnd₁)]

/-- **Exact `SO(2)` rotation invariance of the geometric counterclockwise rotation system `σ_ccw`:**
rotating all tangent vectors by `θ` cyclically shifts every vertex's sorted angle list `A ++ B` to
`B ++ A`, leaving the cyclic permutation `σ_ccw` identically unchanged. -/
theorem σ_ccw_rotate (θ : ℝ) : (G.rotate θ).σ_ccw = G.σ_ccw := by
  set φ₀ := Complex.arg (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)
  have hφ₀ : φ₀ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  refine Equiv.ext fun d => ?_
  set v := G.dartVertex d
  change cycleOfList ((G.rotate θ).fiberList v) d = cycleOfList (G.fiberList v) d
  have hmem : ∀ x, x ∈ (G.rotate θ).fiberList v ↔ x ∈ G.fiberList v := fun x => by
    rw [(G.rotate θ).mem_fiberList_iff, G.mem_fiberList_iff]; rfl
  by_cases hφ_nn : 0 ≤ φ₀
  · refine cycleOfList_eq_of_piecewise_shift (Real.pi - φ₀) φ₀ (φ₀ - 2 * Real.pi)
      (G.fiberList_pairwise_lt v) ((G.rotate θ).fiberList_pairwise_lt v)
      (G.fiberList_nodup v) hmem ?_ ?_ d
    · intro x _
      have h := tangentAngle_rotVec θ (G.dartVel_ne_zero x)
      have hxm : G.dartAngle x ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel x)
      change tangentAngle ((G.rotate θ).dartVel x) = _
      rw [G.dartVel_rotate θ x, h]
      change (if G.dartAngle x + φ₀ ≤ -Real.pi then G.dartAngle x + φ₀ + 2 * Real.pi
        else if Real.pi < G.dartAngle x + φ₀ then G.dartAngle x + φ₀ - 2 * Real.pi
        else G.dartAngle x + φ₀) = _
      rw [if_neg (by linarith [hxm.1])]
      split_ifs with h1 h2
      · linarith
      · ring
      · rfl
      · linarith
    · intro x _ y _ _ _
      have hxm : G.dartAngle x ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel x)
      have hym : G.dartAngle y ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel y)
      linarith [hxm.2, hym.1]
  · have hφ_neg : φ₀ < 0 := lt_of_not_ge hφ_nn
    refine cycleOfList_eq_of_piecewise_shift (-Real.pi - φ₀) (φ₀ + 2 * Real.pi) φ₀
      (G.fiberList_pairwise_lt v) ((G.rotate θ).fiberList_pairwise_lt v)
      (G.fiberList_nodup v) hmem ?_ ?_ d
    · intro x _
      have h := tangentAngle_rotVec θ (G.dartVel_ne_zero x)
      have hxm : G.dartAngle x ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel x)
      change tangentAngle ((G.rotate θ).dartVel x) = _
      rw [G.dartVel_rotate θ x, h]
      change (if G.dartAngle x + φ₀ ≤ -Real.pi then G.dartAngle x + φ₀ + 2 * Real.pi
        else if Real.pi < G.dartAngle x + φ₀ then G.dartAngle x + φ₀ - 2 * Real.pi
        else G.dartAngle x + φ₀) = _
      split_ifs with h1 h2 h3
      · ring
      · linarith
      · linarith [hxm.2]
      · linarith [hxm.2]
      · linarith
      · rfl
    · intro x _ y _ _ _
      have hxm : G.dartAngle x ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel x)
      have hym : G.dartAngle y ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc (G.dartVel y)
      linarith [hxm.2, hym.1]

theorem σ_rotate (θ : ℝ) : (G.rotate θ).σ = G.σ := by
  simp [σ, G.σ_ccw_rotate θ]

theorem φ_rotate (θ : ℝ) : (G.rotate θ).φ = G.φ := by
  simp [φ, G.σ_rotate θ, α]

end EmbeddedPiecewiseC1Graph

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
