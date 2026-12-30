/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1Bridge

/-!
# Automatic Plane-Graph and Geometric Rotation-System Construction from Piecewise-`C¹` Immersed Loops

Takes a closed piecewise-`C¹` **immersed** loop `γ : [0, 1] → ℝ²` (`γ 0 = γ 1`) with:
- finitely many regular `C¹` pieces (nonvanishing velocity on every piece),
- finitely many transverse self-crossings (none lying on a corner), and
- non-cusp corners,

with **zero** graph, vertex set, edge set, or combinatorial rotation system supplied as input, and
**constructs** directly from `γ`:
1. The finite vertex set `γ.Vertex ⊆ ℝ²` (the image of the crossing and corner knots in `ℝ²`);
2. The finite edge set `γ.Edge := Fin γ.numPieces` and regular `C¹` sub-arcs `γ.pieceArc`;
3. The induced embedded plane graph `γ.toPlaneGraph : EmbeddedPiecewiseC1Graph γ.Vertex γ.Edge`
   together with its canonical geometric rotation system `(α, σ_ccw, σ, φ)`, faces `γ.Face`,
   face-boundary curves `γ.faceBoundaryImage f`, and per-face boundary line-integral areas
   `faceSignedArea f`;
4. The canonical closed loop walk `γ.canonicalWalk` representing `γ` itself;
5. The geometric `FaceEnclosure` certificate certifying that a face's constructed boundary curve
   `∂f` is the topological boundary `frontier Ω` of an open region `Ω ⊆ ℝ²` whose 2D Lebesgue
   measure (`MeasureTheory.volume Ω`) equals `faceSignedArea f`.

**Scope honesty:** For a general `ImmersedPiecewiseC1Loop`, only the embedded plane graph,
geometric rotation system, face cycles, and boundary line integrals are constructed automatically.
Euler's sphere formula `|V| - |E| + |F| = 2`, the choice of `outerFace`, and positivity of the
bounded-face areas are explicit hypotheses of `PlanarPiecewiseC1Map` (not deduced automatically
from an arbitrary immersed curve); each concrete witness curve proves all three together with
explicit `FaceEnclosure` Lebesgue-measure certificates for its bounded faces.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation

noncomputable section

/-! ### 1. Closed Piecewise-`C¹` Immersed Loops in `ℝ²` -/

/-- A closed piecewise-`C¹` immersed loop `γ : [0, 1] → ℝ²` (`γ 0 = γ 1`) with finitely many
regular `C¹` pieces, non-cusp corners, and finitely many transverse self-crossings (no corner lies
on a self-crossing). No graph or rotation system is supplied as input. -/
structure ImmersedPiecewiseC1Loop where
  pos : ℝ → ℝ × ℝ
  closed : pos 0 = pos 1
  knots : List ℝ
  knots_ge_two : 2 ≤ knots.length
  knots_head : knots[0]'(by omega) = 0
  knots_last : knots[knots.length - 1]'(by omega) = 1
  knots_strictMono : knots.Pairwise (· < ·)
  piecePos : Fin (knots.length - 1) → ℝ → ℝ × ℝ
  piecePos_eq : ∀ (i : Fin (knots.length - 1)) (t : ℝ),
    t ∈ Set.Icc (knots[i.1]'(by omega)) (knots[i.1 + 1]'(by omega)) →
    piecePos i t = pos t
  pieceVel : Fin (knots.length - 1) → ℝ → ℝ × ℝ
  piece_hasDeriv : ∀ (i : Fin (knots.length - 1)) (t : ℝ),
    t ∈ Set.Icc (knots[i.1]'(by omega)) (knots[i.1 + 1]'(by omega)) →
    HasDerivAt (fun s => (piecePos i s).1) (pieceVel i t).1 t ∧
    HasDerivAt (fun s => (piecePos i s).2) (pieceVel i t).2 t
  piece_contVel : ∀ i : Fin (knots.length - 1),
    ContinuousOn (pieceVel i) (Set.Icc (knots[i.1]'(by omega)) (knots[i.1 + 1]'(by omega)))
  piece_vel_ne_zero : ∀ (i : Fin (knots.length - 1)) (t : ℝ),
    t ∈ Set.Icc (knots[i.1]'(by omega)) (knots[i.1 + 1]'(by omega)) →
    pieceVel i t ≠ (0, 0)
  selfIntersections_subset_knots : ∀ {t₁ t₂ : ℝ},
    t₁ ∈ Set.Ico (0 : ℝ) 1 → t₂ ∈ Set.Ico (0 : ℝ) 1 → t₁ ≠ t₂ → pos t₁ = pos t₂ →
    t₁ ∈ knots ∧ t₂ ∈ knots
  no_corner_on_crossing : ∀ (i : Fin (knots.length - 1)),
    (∃ j : Fin (knots.length - 1), j ≠ i ∧
      pos (knots[j.1]'(by omega)) = pos (knots[i.1]'(by omega))) →
    let prev : Fin (knots.length - 1) :=
      ⟨(i.1 + (knots.length - 1) - 1) % (knots.length - 1), Nat.mod_lt _ (by omega)⟩
    unitTangent (pieceVel i (knots[i.1]'(by omega))) =
      unitTangent (pieceVel prev (knots[prev.1 + 1]'(by omega)))
  no_cusp : ∀ (i : Fin (knots.length - 1)),
    let prev : Fin (knots.length - 1) :=
      ⟨(i.1 + (knots.length - 1) - 1) % (knots.length - 1), Nat.mod_lt _ (by omega)⟩
    let vPrev := pieceVel prev (knots[prev.1 + 1]'(by omega))
    unitTangent (pieceVel i (knots[i.1]'(by omega))) ≠ unitTangent (-vPrev.1, -vPrev.2)
  transverse_crossings : ∀ (i j : Fin (knots.length - 1)),
    i ≠ j → pos (knots[i.1]'(by omega)) = pos (knots[j.1]'(by omega)) →
    let u₁ := unitTangent (pieceVel i (knots[i.1]'(by omega)))
    let u₂ := unitTangent (pieceVel j (knots[j.1]'(by omega)))
    u₁ ≠ u₂ ∧ u₁ ≠ (-u₂.1, -u₂.2)

namespace ImmersedPiecewiseC1Loop

variable (γ : ImmersedPiecewiseC1Loop)

/-- Number of `C¹` sub-arcs between consecutive knots (`≥ 1`). -/
abbrev numPieces : ℕ := γ.knots.length - 1

lemma numPieces_pos : 0 < γ.numPieces := by
  dsimp only [numPieces]; have := γ.knots_ge_two; omega

/-- Start knot `τ_i` of piece `i : Fin γ.numPieces`. -/
def knotStart (i : Fin γ.numPieces) : ℝ :=
  γ.knots[i.1]'(by have := i.isLt; dsimp only [numPieces] at this; have := γ.knots_ge_two; omega)

/-- End knot `τ_{i+1}` of piece `i : Fin γ.numPieces`. -/
def knotEnd (i : Fin γ.numPieces) : ℝ :=
  γ.knots[i.1 + 1]'(by have := i.isLt; dsimp only [numPieces] at this; have := γ.knots_ge_two; omega)

/-- Preceding piece index `(i - 1) mod numPieces`. -/
def prevPiece (i : Fin γ.numPieces) : Fin γ.numPieces :=
  ⟨(i.1 + γ.numPieces - 1) % γ.numPieces, Nat.mod_lt _ γ.numPieces_pos⟩

/-- Next piece index `(i + 1) mod numPieces`. -/
def nextPiece (i : Fin γ.numPieces) : Fin γ.numPieces :=
  ⟨(i.1 + 1) % γ.numPieces, Nat.mod_lt _ γ.numPieces_pos⟩

lemma prevPiece_nextPiece (i : Fin γ.numPieces) : γ.prevPiece (γ.nextPiece i) = i := by
  apply Fin.ext
  have hpos := γ.numPieces_pos
  have hi := i.isLt
  dsimp only [prevPiece, nextPiece]
  by_cases h : i.1 + 1 < γ.numPieces
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + γ.numPieces - 1 = i.1 + γ.numPieces by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = γ.numPieces := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : γ.numPieces - 1 < γ.numPieces)]
    omega

lemma nextPiece_prevPiece (i : Fin γ.numPieces) : γ.nextPiece (γ.prevPiece i) = i := by
  apply Fin.ext
  have hpos := γ.numPieces_pos
  have hi := i.isLt
  dsimp only [prevPiece, nextPiece]
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : γ.numPieces - 1 < γ.numPieces),
      show γ.numPieces - 1 + 1 = γ.numPieces by omega, Nat.mod_self]
  · rw [show i.1 + γ.numPieces - 1 = (i.1 - 1) + γ.numPieces by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.1 - 1 < γ.numPieces),
      show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

lemma knot_lt_of_lt {a b : ℕ} (ha : a < γ.knots.length) (hb : b < γ.knots.length) (hab : a < b) :
    γ.knots[a]'ha < γ.knots[b]'hb :=
  List.pairwise_iff_getElem.mp γ.knots_strictMono a b ha hb hab

lemma knotStart_lt_knotEnd (i : Fin γ.numPieces) : γ.knotStart i < γ.knotEnd i :=
  γ.knot_lt_of_lt _ _ (Nat.lt_succ_self i.1)

lemma knotStart_nonneg (i : Fin γ.numPieces) : 0 ≤ γ.knotStart i := by
  by_cases h0 : i.1 = 0
  · unfold knotStart; simp only [h0, γ.knots_head, le_rfl]
  · rw [← γ.knots_head]
    exact (γ.knot_lt_of_lt _ _ (by omega)).le

lemma knotStart_lt_one (i : Fin γ.numPieces) : γ.knotStart i < 1 := by
  rw [← γ.knots_last]
  exact γ.knot_lt_of_lt _ _ (by have := i.isLt; dsimp only [numPieces] at this; have := γ.knots_ge_two; omega)

lemma knotEnd_le_one (i : Fin γ.numPieces) : γ.knotEnd i ≤ 1 := by
  by_cases hlast : i.1 + 1 = γ.knots.length - 1
  · unfold knotEnd; simp only [hlast, γ.knots_last, le_rfl]
  · rw [← γ.knots_last]
    exact (γ.knot_lt_of_lt _ _ (by have := i.isLt; dsimp only [numPieces] at this; have := γ.knots_ge_two; omega)).le

lemma pos_knotEnd_eq_pos_nextPiece (i : Fin γ.numPieces) :
    γ.pos (γ.knotEnd i) = γ.pos (γ.knotStart (γ.nextPiece i)) := by
  have hi := i.isLt
  have hnp : γ.numPieces = γ.knots.length - 1 := rfl
  by_cases h : i.1 + 1 < γ.numPieces
  · unfold knotEnd knotStart nextPiece
    simp [Nat.mod_eq_of_lt h]
  · have heq : i.1 + 1 = γ.knots.length - 1 := by omega
    have hmod : (i.1 + 1) % γ.numPieces = 0 := by
      rw [show i.1 + 1 = γ.numPieces by omega, Nat.mod_self]
    change γ.pos (γ.knots[i.1 + 1]'(by omega)) =
      γ.pos (γ.knots[(i.1 + 1) % γ.numPieces]'(by omega))
    simp only [hmod, γ.knots_head]
    simp only [heq, γ.knots_last, γ.closed]

lemma interior_not_mem_knots (i : Fin γ.numPieces) {t : ℝ}
    (ht : t ∈ Set.Ioo (γ.knotStart i) (γ.knotEnd i)) : t ∉ γ.knots := by
  intro hmem
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
  by_cases h1 : k ≤ i.1
  · have hle : γ.knots[k]'hk ≤ γ.knotStart i := by
      rcases lt_or_eq_of_le h1 with hlt | rfl
      · exact (γ.knot_lt_of_lt hk _ hlt).le
      · exact le_rfl
    linarith [ht.1, hkeq]
  · have hge : γ.knotEnd i ≤ γ.knots[k]'hk := by
      have h2 : i.1 + 1 ≤ k := by omega
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · exact (γ.knot_lt_of_lt _ hk hlt).le
      · exact le_rfl
    linarith [ht.2, hkeq]

/-- Affine parameter map `[0, 1] → [τ_i, τ_{i+1}]` for piece `i`. -/
def pieceParam (i : Fin γ.numPieces) (s : ℝ) : ℝ :=
  γ.knotStart i + s * (γ.knotEnd i - γ.knotStart i)

lemma pieceParam_mapsTo_Icc (i : Fin γ.numPieces) :
    Set.MapsTo (γ.pieceParam i) (Set.Icc 0 1) (Set.Icc (γ.knotStart i) (γ.knotEnd i)) := by
  intro s hs
  have hlen : 0 < γ.knotEnd i - γ.knotStart i := sub_pos.mpr (γ.knotStart_lt_knotEnd i)
  refine ⟨by unfold pieceParam; nlinarith [hs.1], by unfold pieceParam; nlinarith [hs.2]⟩

lemma pieceParam_mapsTo_Ioo (i : Fin γ.numPieces) :
    Set.MapsTo (γ.pieceParam i) (Set.Ioo 0 1) (Set.Ioo (γ.knotStart i) (γ.knotEnd i)) := by
  intro s hs
  have hlen : 0 < γ.knotEnd i - γ.knotStart i := sub_pos.mpr (γ.knotStart_lt_knotEnd i)
  refine ⟨by unfold pieceParam; nlinarith [hs.1], by unfold pieceParam; nlinarith [hs.2]⟩

/-- Regular `C¹` sub-arc constructed from piece `i` of the immersed loop `γ`. -/
def pieceArc (i : Fin γ.numPieces) : PiecewiseC1Arc where
  pos s := γ.piecePos i (γ.pieceParam i s)
  vel s :=
    let L := γ.knotEnd i - γ.knotStart i
    (L * (γ.pieceVel i (γ.pieceParam i s)).1, L * (γ.pieceVel i (γ.pieceParam i s)).2)
  hasDeriv s hs := by
    have hL : HasDerivAt (γ.pieceParam i) (γ.knotEnd i - γ.knotStart i) s := by
      have h1 : HasDerivAt (fun x : ℝ => x * (γ.knotEnd i - γ.knotStart i))
          (1 * (γ.knotEnd i - γ.knotStart i)) s :=
        (hasDerivAt_id s).mul_const (γ.knotEnd i - γ.knotStart i)
      exact (h1.const_add (γ.knotStart i)).congr_deriv (one_mul _)
    have hd := γ.piece_hasDeriv i (γ.pieceParam i s) (γ.pieceParam_mapsTo_Icc i hs)
    exact ⟨(hd.1.comp s hL).congr_deriv (by ring), (hd.2.comp s hL).congr_deriv (by ring)⟩
  cont_vel := by
    have hpc : ContinuousOn (γ.pieceParam i) (Set.Icc 0 1) := by
      unfold pieceParam; fun_prop
    have hcomp : ContinuousOn (fun s => γ.pieceVel i (γ.pieceParam i s)) (Set.Icc 0 1) :=
      (γ.piece_contVel i).comp hpc (γ.pieceParam_mapsTo_Icc i)
    exact (continuousOn_const.mul (continuous_fst.comp_continuousOn hcomp)).prodMk
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hcomp))
  vel_ne_zero s hs h := by
    have hL : γ.knotEnd i - γ.knotStart i ≠ 0 := (sub_pos.mpr (γ.knotStart_lt_knotEnd i)).ne'
    apply γ.piece_vel_ne_zero i (γ.pieceParam i s) (γ.pieceParam_mapsTo_Icc i hs)
    exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hL)
      ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hL)
  injOn_Ioo s₁ hs₁ s₂ hs₂ h := by
    by_contra hne
    have hlen : 0 < γ.knotEnd i - γ.knotStart i := sub_pos.mpr (γ.knotStart_lt_knotEnd i)
    have ht1 : γ.pieceParam i s₁ ∈ Set.Ioo (γ.knotStart i) (γ.knotEnd i) :=
      γ.pieceParam_mapsTo_Ioo i hs₁
    have ht2 : γ.pieceParam i s₂ ∈ Set.Ioo (γ.knotStart i) (γ.knotEnd i) :=
      γ.pieceParam_mapsTo_Ioo i hs₂
    have hpos : γ.pos (γ.pieceParam i s₁) = γ.pos (γ.pieceParam i s₂) := by
      rw [← γ.piecePos_eq i _ (Set.Ioo_subset_Icc_self ht1),
        ← γ.piecePos_eq i _ (Set.Ioo_subset_Icc_self ht2)]
      exact h
    have htne : γ.pieceParam i s₁ ≠ γ.pieceParam i s₂ := by
      intro heq; apply hne
      unfold pieceParam at heq
      exact mul_right_cancel₀ hlen.ne' (add_left_cancel heq)
    have h1_ico : γ.pieceParam i s₁ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(γ.knotStart_nonneg i).trans ht1.1.le, ht1.2.trans_le (γ.knotEnd_le_one i)⟩
    have h2_ico : γ.pieceParam i s₂ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(γ.knotStart_nonneg i).trans ht2.1.le, ht2.2.trans_le (γ.knotEnd_le_one i)⟩
    have hmem := (γ.selfIntersections_subset_knots h1_ico h2_ico htne hpos).1
    exact γ.interior_not_mem_knots i ht1 hmem

lemma pieceArc_pos_eq (i : Fin γ.numPieces) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (γ.pieceArc i).pos s = γ.pos (γ.pieceParam i s) :=
  γ.piecePos_eq i _ (γ.pieceParam_mapsTo_Icc i hs)

/-! ### 2. Automatic Construction of the Induced Plane Graph `γ.toPlaneGraph` -/

open Classical in
/-- Finite set of geometric vertex positions in `ℝ²` (crossings and corners of `γ`). -/
def vertexFinset : Finset (ℝ × ℝ) :=
  Finset.univ.image (fun i : Fin γ.numPieces => γ.pos (γ.knotStart i))

/-- Constructed vertex type: actual points in `ℝ²` visited by `γ` at its knots. -/
abbrev Vertex : Type := { p : ℝ × ℝ // p ∈ γ.vertexFinset }

/-- Constructed edge type: the `numPieces` regular `C¹` sub-arcs of `γ`. -/
abbrev Edge : Type := Fin γ.numPieces

/-- Vertex corresponding to knot `i`. -/
def vertexOfKnot (i : Fin γ.numPieces) : γ.Vertex :=
  ⟨γ.pos (γ.knotStart i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

private lemma unitTangent_neg (v : ℝ × ℝ) :
    unitTangent (-v.1, -v.2) = (-(unitTangent v).1, -(unitTangent v).2) := by
  have hvc : vecToComplex (-v.1, -v.2) = -vecToComplex v := by
    apply Complex.ext <;> simp [vecToComplex]
  unfold unitTangent
  rw [hvc, norm_neg, neg_div, neg_div]

private lemma dart_unitTangent_pieceArc (d : γ.Edge × Bool) :
    unitTangent (if d.2 then (γ.pieceArc d.1).vel 0
      else (-((γ.pieceArc d.1).vel 1).1, -((γ.pieceArc d.1).vel 1).2)) =
    if d.2 then unitTangent (γ.pieceVel d.1 (γ.knotStart d.1))
    else (-(unitTangent (γ.pieceVel d.1 (γ.knotEnd d.1))).1,
          -(unitTangent (γ.pieceVel d.1 (γ.knotEnd d.1))).2) := by
  rcases d with ⟨i, b⟩
  have hL : 0 < γ.knotEnd i - γ.knotStart i := sub_pos.mpr (γ.knotStart_lt_knotEnd i)
  cases b
  · simp only [pieceArc, pieceParam, Bool.false_eq_true, ↓reduceIte]
    have h1 : γ.knotStart i + 1 * (γ.knotEnd i - γ.knotStart i) = γ.knotEnd i := by ring
    rw [h1]
    have hneg : (-((γ.knotEnd i - γ.knotStart i) * (γ.pieceVel i (γ.knotEnd i)).1),
        -((γ.knotEnd i - γ.knotStart i) * (γ.pieceVel i (γ.knotEnd i)).2)) =
        ((γ.knotEnd i - γ.knotStart i) * (-(γ.pieceVel i (γ.knotEnd i)).1),
         (γ.knotEnd i - γ.knotStart i) * (-(γ.pieceVel i (γ.knotEnd i)).2)) :=
      Prod.ext (by ring) (by ring)
    rw [hneg, unitTangent_scale_pos hL (-(γ.pieceVel i (γ.knotEnd i)).1,
      -(γ.pieceVel i (γ.knotEnd i)).2), unitTangent_neg]
  · simp only [pieceArc, pieceParam, ↓reduceIte]
    have h0 : γ.knotStart i + 0 * (γ.knotEnd i - γ.knotStart i) = γ.knotStart i := by ring
    rw [h0, unitTangent_scale_pos hL]

/-- **Automatic Plane-Graph Construction from an Immersed Piecewise-`C¹` Loop:**
constructs the complete `EmbeddedPiecewiseC1Graph γ.Vertex γ.Edge` (vertices in `ℝ²`, `C¹` sub-arcs,
disjoint interiors, connectivity, and transverse crossings) purely from `γ : ImmersedPiecewiseC1Loop`. -/
def toPlaneGraph : EmbeddedPiecewiseC1Graph γ.Vertex γ.Edge where
  nonempty_edges := ⟨⟨0, γ.numPieces_pos⟩⟩
  vertexPos := Subtype.val
  vertexPos_inj := Subtype.val_injective
  src i := γ.vertexOfKnot i
  tgt i := γ.vertexOfKnot (γ.nextPiece i)
  arc i := γ.pieceArc i
  arc_src i := by
    rw [γ.pieceArc_pos_eq i ⟨le_rfl, zero_le_one⟩]
    simp [pieceParam, vertexOfKnot]
  arc_tgt i := by
    rw [γ.pieceArc_pos_eq i ⟨zero_le_one, le_rfl⟩]
    simp only [pieceParam, one_mul, add_sub_cancel, vertexOfKnot]
    exact γ.pos_knotEnd_eq_pos_nextPiece i
  arc_interiors_disjoint := by
    intro e₁ e₂ hne s₁ hs₁ s₂ hs₂ h
    rw [γ.pieceArc_pos_eq e₁ (Set.Ioo_subset_Icc_self hs₁),
      γ.pieceArc_pos_eq e₂ (Set.Ioo_subset_Icc_self hs₂)] at h
    have ht1 := γ.pieceParam_mapsTo_Ioo e₁ hs₁
    have ht2 := γ.pieceParam_mapsTo_Ioo e₂ hs₂
    have htne : γ.pieceParam e₁ s₁ ≠ γ.pieceParam e₂ s₂ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : γ.knotEnd e₁ ≤ γ.knotStart e₂ := by
          have hle_idx : e₁.1 + 1 ≤ e₂.1 := by omega
          rcases lt_or_eq_of_le hle_idx with hlt' | heq'
          · exact (γ.knot_lt_of_lt _ _ hlt').le
          · unfold knotEnd knotStart; simp [heq']
        linarith [ht1.2, ht2.1]
      · have hle : γ.knotEnd e₂ ≤ γ.knotStart e₁ := by
          have hle_idx : e₂.1 + 1 ≤ e₁.1 := by omega
          rcases lt_or_eq_of_le hle_idx with hlt' | heq'
          · exact (γ.knot_lt_of_lt _ _ hlt').le
          · unfold knotEnd knotStart; simp [heq']
        linarith [ht2.2, ht1.1]
    have h1_ico : γ.pieceParam e₁ s₁ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(γ.knotStart_nonneg e₁).trans ht1.1.le, ht1.2.trans_le (γ.knotEnd_le_one e₁)⟩
    have h2_ico : γ.pieceParam e₂ s₂ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(γ.knotStart_nonneg e₂).trans ht2.1.le, ht2.2.trans_le (γ.knotEnd_le_one e₂)⟩
    exact γ.interior_not_mem_knots e₁ ht1
      (γ.selfIntersections_subset_knots h1_ico h2_ico htne h).1
  arc_interior_disjoint_vertices e s hs v h := by
    rw [γ.pieceArc_pos_eq e (Set.Ioo_subset_Icc_self hs)] at h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp v.2
    have ht := γ.pieceParam_mapsTo_Ioo e hs
    have ht_not : γ.pieceParam e s ∉ γ.knots := γ.interior_not_mem_knots e ht
    have hj_mem : γ.knotStart j ∈ γ.knots := List.getElem_mem _
    have htne : γ.pieceParam e s ≠ γ.knotStart j := fun heq => ht_not (heq ▸ hj_mem)
    have h1_ico : γ.pieceParam e s ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(γ.knotStart_nonneg e).trans ht.1.le, ht.2.trans_le (γ.knotEnd_le_one e)⟩
    have h2_ico : γ.knotStart j ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨γ.knotStart_nonneg j, γ.knotStart_lt_one j⟩
    exact ht_not (γ.selfIntersections_subset_knots h1_ico h2_ico htne (h.trans hj.symm)).1
  connected := by
    let R := fun x y : γ.Vertex =>
      ∃ e : γ.Edge, (γ.vertexOfKnot e = x ∧ γ.vertexOfKnot (γ.nextPiece e) = y) ∨
        (γ.vertexOfKnot (γ.nextPiece e) = x ∧ γ.vertexOfKnot e = y)
    have hfrom0 : ∀ k : ℕ, (hk : k < γ.numPieces) →
        Relation.ReflTransGen R (γ.vertexOfKnot ⟨0, γ.numPieces_pos⟩) (γ.vertexOfKnot ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        have hstep : R (γ.vertexOfKnot ⟨k, by omega⟩) (γ.vertexOfKnot ⟨k + 1, hk⟩) := by
          refine ⟨⟨k, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
          congr 1; apply Fin.ext; simp [nextPiece, Nat.mod_eq_of_lt hk]
        exact (ih (by omega)).tail hstep
    have hsymm : ∀ a b : γ.Vertex, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b' c' _ hstep ih =>
        have hrev : R c' b' := by
          rcases hstep with ⟨e, h1 | h2⟩
          · exact ⟨e, Or.inr ⟨h1.2, h1.1⟩⟩
          · exact ⟨e, Or.inl ⟨h2.2, h2.1⟩⟩
        exact (Relation.ReflTransGen.single hrev).trans ih
    intro u v
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp u.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp v.2
    have hu : γ.vertexOfKnot i = u := Subtype.ext hi
    have hv : γ.vertexOfKnot j = v := Subtype.ext hj
    rw [← hu, ← hv]
    exact (hsymm _ _ (hfrom0 i.1 i.isLt)).trans (hfrom0 j.1 j.isLt)
  transverse_crossings := by
    intro d₁ d₂ hv hne
    rw [γ.dart_unitTangent_pieceArc d₁, γ.dart_unitTangent_pieceArc d₂]
    have hpt : γ.pos (γ.knotStart (if d₁.2 then d₁.1 else γ.nextPiece d₁.1)) =
        γ.pos (γ.knotStart (if d₂.2 then d₂.1 else γ.nextPiece d₂.1)) := by
      have hv' := congrArg Subtype.val hv
      rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simpa [vertexOfKnot] using hv'
    have hprev_eq : ∀ i : Fin γ.numPieces,
        (∃ j : Fin γ.numPieces, j ≠ i ∧ γ.pos (γ.knotStart j) = γ.pos (γ.knotStart i)) →
        unitTangent (γ.pieceVel (γ.prevPiece i) (γ.knotEnd (γ.prevPiece i))) =
          unitTangent (γ.pieceVel i (γ.knotStart i)) := fun i h =>
      (γ.no_corner_on_crossing i h).symm
    rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
    cases b₁ <;> cases b₂
    · -- both `false`: incoming along `e₁` and `e₂` to `nextPiece e₁` and `nextPiece e₂`
      simp only [Bool.false_eq_true, ↓reduceIte] at hpt ⊢
      have hne_next : γ.nextPiece e₁ ≠ γ.nextPiece e₂ := fun heq => by
        apply hne
        have := congrArg γ.prevPiece heq
        rw [γ.prevPiece_nextPiece, γ.prevPiece_nextPiece] at this
        simp [this]
      have h1 := hprev_eq (γ.nextPiece e₁) ⟨γ.nextPiece e₂, hne_next.symm, hpt.symm⟩
      have h2 := hprev_eq (γ.nextPiece e₂) ⟨γ.nextPiece e₁, hne_next, hpt⟩
      rw [γ.prevPiece_nextPiece] at h1 h2
      rw [h1, h2]
      intro hneg
      have hu : unitTangent (γ.pieceVel (γ.nextPiece e₁) (γ.knotStart (γ.nextPiece e₁))) =
          unitTangent (γ.pieceVel (γ.nextPiece e₂) (γ.knotStart (γ.nextPiece e₂))) :=
        Prod.ext (neg_inj.mp (congrArg Prod.fst hneg)) (neg_inj.mp (congrArg Prod.snd hneg))
      exact (γ.transverse_crossings (γ.nextPiece e₁) (γ.nextPiece e₂) hne_next hpt).1 hu
    · -- `d₁ = (e₁, false)` (incoming to `nextPiece e₁`), `d₂ = (e₂, true)` (outgoing from `e₂`)
      simp only [Bool.false_eq_true, ↓reduceIte] at hpt ⊢
      by_cases heq : γ.nextPiece e₁ = e₂
      · subst heq
        have hnc : unitTangent (γ.pieceVel (γ.nextPiece e₁) (γ.knotStart (γ.nextPiece e₁))) ≠
            unitTangent (-(γ.pieceVel (γ.prevPiece (γ.nextPiece e₁)) (γ.knotEnd (γ.prevPiece (γ.nextPiece e₁)))).1,
              -(γ.pieceVel (γ.prevPiece (γ.nextPiece e₁)) (γ.knotEnd (γ.prevPiece (γ.nextPiece e₁)))).2) :=
          γ.no_cusp (γ.nextPiece e₁)
        rw [γ.prevPiece_nextPiece, unitTangent_neg] at hnc
        exact hnc.symm
      · have h1 := hprev_eq (γ.nextPiece e₁) ⟨e₂, Ne.symm heq, hpt.symm⟩
        rw [γ.prevPiece_nextPiece] at h1
        rw [h1]
        intro hequ
        have htr := (γ.transverse_crossings (γ.nextPiece e₁) e₂ heq hpt).2
        apply htr
        have hfst : -(unitTangent (γ.pieceVel (γ.nextPiece e₁) (γ.knotStart (γ.nextPiece e₁)))).1 =
            (unitTangent (γ.pieceVel e₂ (γ.knotStart e₂))).1 := congrArg Prod.fst hequ
        have hsnd : -(unitTangent (γ.pieceVel (γ.nextPiece e₁) (γ.knotStart (γ.nextPiece e₁)))).2 =
            (unitTangent (γ.pieceVel e₂ (γ.knotStart e₂))).2 := congrArg Prod.snd hequ
        dsimp only [knotStart] at hfst hsnd
        exact Prod.ext (by linarith) (by linarith)
    · -- `d₁ = (e₁, true)`, `d₂ = (e₂, false)`
      simp only [Bool.false_eq_true, ↓reduceIte] at hpt ⊢
      by_cases heq : e₁ = γ.nextPiece e₂
      · subst heq
        have hnc : unitTangent (γ.pieceVel (γ.nextPiece e₂) (γ.knotStart (γ.nextPiece e₂))) ≠
            unitTangent (-(γ.pieceVel (γ.prevPiece (γ.nextPiece e₂)) (γ.knotEnd (γ.prevPiece (γ.nextPiece e₂)))).1,
              -(γ.pieceVel (γ.prevPiece (γ.nextPiece e₂)) (γ.knotEnd (γ.prevPiece (γ.nextPiece e₂)))).2) :=
          γ.no_cusp (γ.nextPiece e₂)
        rw [γ.prevPiece_nextPiece, unitTangent_neg] at hnc
        exact hnc
      · have h2 := hprev_eq (γ.nextPiece e₂) ⟨e₁, heq, hpt⟩
        rw [γ.prevPiece_nextPiece] at h2
        rw [h2]
        exact (γ.transverse_crossings e₁ (γ.nextPiece e₂) heq hpt).2
    · -- both `true`
      simp only [↓reduceIte] at hpt ⊢
      have hne_e : e₁ ≠ e₂ := fun h => hne (by simp [h])
      exact (γ.transverse_crossings e₁ e₂ hne_e hpt).1

/-- Canonical closed dart walk `[(0, true), (1, true), ..., (m - 1, true)]` tracing `γ` once. -/
def canonicalWalk : List (γ.Edge × Bool) :=
  (List.finRange γ.numPieces).map (fun i => (i, true))

lemma canonicalWalk_isClosedCycle :
    γ.toPlaneGraph.IsClosedCycle (γ.vertexOfKnot ⟨0, γ.numPieces_pos⟩) γ.canonicalWalk := by
  have hwalk : ∀ (k : ℕ) (hk : k ≤ γ.numPieces),
      γ.toPlaneGraph.IsDartWalk
        (γ.vertexOfKnot ⟨0, γ.numPieces_pos⟩)
        (if h : k < γ.numPieces then γ.vertexOfKnot ⟨k, h⟩ else γ.vertexOfKnot ⟨0, γ.numPieces_pos⟩)
        (((List.finRange γ.numPieces).take k).map (fun i => (i, true))) := by
    intro k
    induction k with
    | zero => intro _; simp [γ.numPieces_pos, EmbeddedPiecewiseC1Graph.IsDartWalk]
    | succ k ih =>
      intro hk
      have hk_lt : k < γ.numPieces := by omega
      have htake : (List.finRange γ.numPieces).take (k + 1) =
          (List.finRange γ.numPieces).take k ++ [⟨k, hk_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [htake, List.map_append, List.map_singleton]
      have hih := ih (by omega)
      rw [dif_pos hk_lt] at hih
      refine γ.toPlaneGraph.isDartWalk_append hih ⟨rfl, ?_⟩
      change γ.vertexOfKnot (γ.nextPiece ⟨k, hk_lt⟩) = _
      split_ifs with hnext
      · congr 1; apply Fin.ext; simp [nextPiece, Nat.mod_eq_of_lt hnext]
      · have heq : k + 1 = γ.numPieces := by omega
        congr 1; apply Fin.ext; simp [nextPiece, heq]
  have h := hwalk γ.numPieces le_rfl
  rw [List.take_of_length_le (by simp), dif_neg (lt_irrefl _)] at h
  exact h

end ImmersedPiecewiseC1Loop

/-! ### 3. Per-Face Geometric Boundary Image & `FaceEnclosure` Certificate -/

namespace EmbeddedPiecewiseC1Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : EmbeddedPiecewiseC1Graph V E)

/-- Exact point-set image in `ℝ²` of the constructed face-boundary curve `∂f` of face `f`. -/
def faceBoundaryImage (f : G.Face) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | ∃ d : E × Bool, permOrbitMk G.φ d = f ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (G.dartArc d).pos t = p }

/-- **Per-Face Geometric Enclosure Certificate:**
certifies that an open region `Ω ⊆ ℝ²` is bounded precisely by the constructed face-boundary curve
`∂f` (`frontier Ω = G.faceBoundaryImage f`) and that its exact 2D Lebesgue measure equals the
per-face Green's-theorem line integral `G.faceSignedArea f`. -/
structure FaceEnclosure (f : G.Face) where
  region : Set (ℝ × ℝ)
  isOpen : IsOpen region
  frontier_eq : frontier region = G.faceBoundaryImage f
  area_eq : MeasureTheory.volume region = ENNReal.ofReal (G.faceSignedArea f)

end EmbeddedPiecewiseC1Graph

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
