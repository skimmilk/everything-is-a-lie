/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.BouquetBase

/-!
# Family 2A: Automatic Planarity, Disjoint Polar Enclosures, and Large-`N` Limits for `m`-Petal Bouquets (`∀ m ≥ 1`)

Constructs the `m`-petal smooth transverse polar bouquet for **EVERY `m ≥ 1`** and **EVERY**
positive petal-area vector `A : Fin m → ℝ` (`∀ j, 0 < A j`) purely as a geometric
`EmbeddedPiecewiseC1Graph PUnit (Fin m)` (1 vertex at `(0, 0)`, `m` curved `C¹` petal arcs in
pairwise-disjoint sectors `[a_j, b_j] ⊂ (-π, π)`, with zero hand-supplied rotation system —
`(α, σ_ccw, σ, φ)` is derived automatically from `Complex.arg` outgoing tangents):

1. **Automatic Planarity (`bouquetPlanarMap`):**
   proves automatically `V = 1, E = m, F = m + 1` (`1 - m + (m + 1) = 2`) and
   `faceSignedArea (petalFace j) = A j > 0` for every `j : Fin m`.
2. **Pairwise-Disjoint Open Polar `FaceEnclosure`s (`bouquetFaceEnclosure`):**
   for every `j : Fin m`, certifies an open polar region `Ω_j` with
   `frontier Ω_j = faceBoundaryImage (petalFace j)`, `volume Ω_j = ENNReal.ofReal (A j)`, and
   `Disjoint Ω_{j₁} Ω_{j₂}` for `j₁ ≠ j₂`.
3. **Universal `U(N)` and `SU(N)` Large-`N` Master-Field Limit (`bouquet_masterField_limit`):**
   for EVERY `m ≥ 1` and EVERY `A : Fin m → ℝ` (`A j > 0`), proves
   `⟨W_γ⟩_N → exp(-(∑ j, A j) / 2)` as `N → ∞` for both `U(N)` and `SU(N)`, plus concrete
   witnesses for `m = 1, 2, 3, 4` (including the 4-leaf bouquet).

**Parity note:** A corner-free `ImmersedPiecewiseC1Loop` through `(0, 0)` with `m` disjoint sectors
is constructed for every odd `m` in `OddRoseLoop.lean` (and for `m = 2` in
`WitnessFigureEight.lean`). For even `m = 2q ≥ 4`, the combinatorial parity obstruction
`even_bouquet_antipodal_split` (proved in `PiecewiseC1GeneralPlanarityMaster.lean`) shows that on
`2m` cyclically ordered rays partitioned into `m` consecutive sector pairs `{2j, 2j + 1}`, the
antipodal half-turn `r ↦ (r + m) mod 2m` pairs sector `j` exclusively with sector `(j + q) mod m`
and cannot visit all `m` sectors in one cycle (the full topological reduction of an arbitrary
corner-free immersed curve in disjoint sectors to this cyclic ray-order model is not formalized
here). Hence for general `m ≥ 1` (including even `m ≥ 4`), the `m`-petal bouquet is formalized as a
purely geometric plane graph `EmbeddedPiecewiseC1Graph` with closed bouquet walk
`[(0, true), ..., (m - 1, true)]`, whose large-`N` master-field limit is still
`exp(-(∑ j, A j) / 2)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. Reusable Single-Dart Bounded-Face Word Lemma -/

/-- For any `PlanarPiecewiseC1Map` `P` and any dart `d` fixed by `φ` (`φ d = d`) whose face is
`peeledFace i`, the single-dart step `[dartToFinStep d]` maps to the single-letter face word
`[(i, true)]`. -/
lemma single_dart_face_word {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (P : PlanarPiecewiseC1Map V E) (i : Fin (P.toCombinatorialPlanarMap.numFaces - 1))
    (d : E × Bool) (hd : P.toEmbeddedPiecewiseC1Graph.φ d = d)
    (hface : (P.toCombinatorialPlanarMap.peeledFace i).1 =
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d) :
    P.toPlanarGraph.loopToFaceWord [P.toCombinatorialPlanarMap.dartToFinStep d] = [(i, true)] := by
  classical
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  have hfix : ∀ k : ℕ, (P.toEmbeddedPiecewiseC1Graph.φ ^ k) d = d := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd]
  have hanch : M.peeledAnchorDart i = d := by
    have hfa := M.faceOf_peeledAnchorDart i
    rw [hface] at hfa
    rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hfa) with ⟨n, hn⟩
    change (P.toEmbeddedPiecewiseC1Graph.φ ^ n) d = M.peeledAnchorDart i at hn
    rw [hfix n] at hn; exact hn.symm
  have hper : permPeriod M.φ d = 1 := by
    have h1 : 0 < 1 ∧ (M.φ ^ 1) d = d :=
      ⟨zero_lt_one, by change P.toEmbeddedPiecewiseC1Graph.φ d = d; exact hd⟩
    exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) _ 1 h1) (permPeriod_pos _ _)
  have hsuf : Γ.faceSuffix i = [] := by
    change extractNonTree M.isTreeEdgeFin M.nonTreeEdgeEquiv
      (((List.range (permPeriod M.φ (M.peeledAnchorDart i) - 1)).map _).map _) = []
    rw [hanch, hper]; rfl
  have hnt : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf d)) = false := by
    change M.isTreeEdgeFin (M.edgeEquiv (M.edgeOf d)) = false
    rw [← hanch]; unfold CombinatorialPlanarMap.isTreeEdgeFin
    rw [M.edgeEquiv.symm_apply_apply, M.edgeOf_peeledAnchorDart,
      decide_eq_false (M.peeledNonTree i).2]
  have hidx : Γ.nonTreeEdge.symm ⟨M.edgeEquiv (M.edgeOf d), hnt⟩ = i := by
    apply Γ.nonTreeEdge.injective
    rw [Γ.nonTreeEdge.apply_symm_apply]
    apply Subtype.ext
    change M.edgeEquiv (M.edgeOf d) = (M.nonTreeEdgeEquiv i).1
    rw [M.nonTreeEdgeEquiv_val, ← hanch]
    exact congrArg M.edgeEquiv (M.edgeOf_peeledAnchorDart i)
  have hntWord : Γ.nonTreeToFaceWord i = [(i, Γ.faceSign i)] := by
    rw [Γ.nonTreeToFaceWord_eq i, show Γ.facePrefix i = [] from rfl, hsuf]
    cases Γ.faceSign i <;> rfl
  have hsign : Γ.faceSign i = M.dartDir d := by rw [← hanch]; rfl
  unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
  rw [extractNonTree, dif_pos hnt, extractNonTree, hidx, Γ.expandNonTreeWord_cons,
    Γ.expandNonTreeWord_nil, List.append_nil, hntWord, ← hsign]
  cases Γ.faceSign i <;> rfl

/-! ### 2. General `m`-Petal Geometric Bouquet Graph (`∀ m ≥ 1`) -/

/-- Geometric `m`-petal smooth transverse polar bouquet (`V = 1, E = m`) with arbitrary positive
petal areas `A : Fin m → ℝ`, constructed purely from `C¹` polar petal arcs with zero hand-supplied
rotation system. -/
def bouquetGraph (m : ℕ) (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) :
    EmbeddedPiecewiseC1Graph PUnit (Fin m) where
  nonempty_edges := ⟨⟨0, hm⟩⟩
  vertexPos _ := (0, 0)
  vertexPos_inj _ _ _ := rfl
  src _ := PUnit.unit
  tgt _ := PUnit.unit
  arc j := petalArc m hm j (A j) (hA j)
  arc_src j := petalArc_pos_zero hm j (hA j)
  arc_tgt j := petalArc_pos_one hm j (hA j)
  arc_interiors_disjoint hne _ hs₁ _ hs₂ :=
    petalArc_interiors_disjoint hm hne (hA _) (hA _) hs₁ hs₂
  arc_interior_disjoint_vertices j s hs _ h := by
    obtain ⟨hr, _, hp⟩ := petalArc_interior_polar hm j (hA j) hs
    rw [hp] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    have hsq : (petalAmp m (A j) * Real.sin (Real.pi * s)) ^ 2 = 0 := by
      linear_combination (petalAmp m (A j) * Real.sin (Real.pi * s) *
          Real.cos (bouquetStart m j + Real.pi / (m : ℝ) * s)) * h1 +
        (petalAmp m (A j) * Real.sin (Real.pi * s) *
          Real.sin (bouquetStart m j + Real.pi / (m : ℝ) * s)) * h2 -
        (petalAmp m (A j) * Real.sin (Real.pi * s)) ^ 2 *
          Real.sin_sq_add_cos_sq (bouquetStart m j + Real.pi / (m : ℝ) * s)
    nlinarith
  connected _ _ := Relation.ReflTransGen.refl
  transverse_crossings d₁ d₂ _ hne hu := by
    have hne0 : ∀ d : Fin m × Bool,
        (if d.2 then (petalArc m hm d.1 (A d.1) (hA d.1)).vel 0
         else (-((petalArc m hm d.1 (A d.1) (hA d.1)).vel 1).1,
               -((petalArc m hm d.1 (A d.1) (hA d.1)).vel 1).2)) ≠ (0, 0) := by
      rintro ⟨j, b⟩; cases b
      · intro h
        apply (petalArc m hm j (A j) (hA j)).vel_ne_zero 1 ⟨zero_le_one, le_rfl⟩
        exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h))
      · exact (petalArc m hm j (A j) (hA j)).vel_ne_zero 0 ⟨le_rfl, zero_le_one⟩
    have hang := (tangentAngle_eq_iff_unitTangent_eq (hne0 d₁) (hne0 d₂)).mpr hu
    have hval : ∀ d : Fin m × Bool,
        tangentAngle (if d.2 then (petalArc m hm d.1 (A d.1) (hA d.1)).vel 0
          else (-((petalArc m hm d.1 (A d.1) (hA d.1)).vel 1).1,
                -((petalArc m hm d.1 (A d.1) (hA d.1)).vel 1).2)) =
        if d.2 then bouquetStart m d.1 else bouquetEnd m d.1 := by
      rintro ⟨j, b⟩; cases b
      · exact petalArc_angle_one_neg hm j (hA j)
      · exact petalArc_angle_zero hm j (hA j)
    rw [hval d₁, hval d₂] at hang
    rcases d₁ with ⟨j₁, b₁⟩; rcases d₂ with ⟨j₂, b₂⟩
    by_cases hj : j₁ = j₂
    · subst hj
      cases b₁ <;> cases b₂
      · exact hne rfl
      · simp only [↓reduceIte, Bool.false_eq_true] at hang; linarith [bouquetStart_lt_bouquetEnd hm j₁]
      · simp only [↓reduceIte, Bool.false_eq_true] at hang; linarith [bouquetStart_lt_bouquetEnd hm j₁]
      · exact hne rfl
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hang <;>
          linarith [bouquetStart_lt_bouquetEnd hm j₁, bouquetStart_lt_bouquetEnd hm j₂,
            bouquetEnd_lt_bouquetStart_of_lt hm hlt]
      · cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hang <;>
          linarith [bouquetStart_lt_bouquetEnd hm j₁, bouquetStart_lt_bouquetEnd hm j₂,
            bouquetEnd_lt_bouquetStart_of_lt hm hgt]

/-- Indexed dart order `0 ↦ (0, true), 1 ↦ (0, false), 2 ↦ (1, true), ..., 2m - 1 ↦ (m - 1, false)`. -/
def bouquetDartAt (m : ℕ) (r : Fin (2 * m)) : Fin m × Bool :=
  (⟨r.1 / 2, by omega⟩, decide (r.1 % 2 = 0))

/-- Strictly angle-sorted dart list of `bouquetGraph m hm A hA` around `(0, 0)`. -/
def bouquetDartList (m : ℕ) : List (Fin m × Bool) :=
  (List.finRange (2 * m)).map (bouquetDartAt m)

lemma bouquetGraph_dartAngle {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j)
    (d : Fin m × Bool) :
    (bouquetGraph m hm A hA).dartAngle d =
      if d.2 then bouquetStart m d.1 else bouquetEnd m d.1 := by
  rcases d with ⟨j, b⟩
  cases b
  · exact petalArc_angle_one_neg hm j (hA j)
  · exact petalArc_angle_zero hm j (hA j)

lemma bouquetGraph_fiberList {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) :
    (bouquetGraph m hm A hA).fiberList PUnit.unit = bouquetDartList m := by
  let G := bouquetGraph m hm A hA
  refine list_eq_of_pairwise_lt (f := G.dartAngle) (G.fiberList_pairwise_lt PUnit.unit) ?_ ?_
  · rw [bouquetDartList, List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    simp only [List.length_finRange] at ha hb
    rw [bouquetGraph_dartAngle hm A hA, bouquetGraph_dartAngle hm A hA]
    have ha_eq : (List.finRange (2 * m))[a]'(by simp; exact ha) = ⟨a, ha⟩ := by
      apply Fin.ext; simp
    have hb_eq : (List.finRange (2 * m))[b]'(by simp; exact hb) = ⟨b, hb⟩ := by
      apply Fin.ext; simp
    rw [ha_eq, hb_eq]
    dsimp only [bouquetDartAt]
    by_cases hdiv : a / 2 = b / 2
    · have ha0 : a % 2 = 0 := by omega
      have hb1 : b % 2 = 1 := by omega
      simp only [ha0, hb1, decide_true, ↓reduceIte, Nat.one_ne_zero, decide_false,
        Bool.false_eq_true]
      have hfin : (⟨a / 2, by omega⟩ : Fin m) = ⟨b / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin]
      exact bouquetStart_lt_bouquetEnd hm _
    · have hlt_fin : (⟨a / 2, by omega⟩ : Fin m) < ⟨b / 2, by omega⟩ := by
        change a / 2 < b / 2; omega
      have hgap := bouquetEnd_lt_bouquetStart_of_lt hm hlt_fin
      have h1 := bouquetStart_lt_bouquetEnd hm (⟨a / 2, by omega⟩ : Fin m)
      have h2 := bouquetStart_lt_bouquetEnd hm (⟨b / 2, by omega⟩ : Fin m)
      by_cases ha0 : a % 2 = 0 <;> by_cases hb0 : b % 2 = 0 <;>
        simp only [ha0, hb0, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
        linarith
  · intro ⟨j, b⟩
    rw [G.mem_fiberList_iff]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rw [bouquetDartList, List.mem_map]
    cases b
    · exact ⟨⟨2 * j.1 + 1, by omega⟩, List.mem_finRange _,
        Prod.ext (Fin.ext (by dsimp only [bouquetDartAt]; omega))
          (by dsimp only [bouquetDartAt]; simp [Nat.add_mod])⟩
    · exact ⟨⟨2 * j.1, by omega⟩, List.mem_finRange _,
        Prod.ext (Fin.ext (by dsimp only [bouquetDartAt]; omega))
          (by dsimp only [bouquetDartAt]; simp)⟩

lemma bouquetGraph_φ {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) :
    (∀ j : Fin m, (bouquetGraph m hm A hA).φ (j, true) = (j, true)) ∧
    (∀ j : Fin m, (bouquetGraph m hm A hA).φ (j, false) =
      (⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩, false)) := by
  let G := bouquetGraph m hm A hA
  have hnd : (bouquetDartList m).Nodup := by
    rw [← bouquetGraph_fiberList hm A hA]; exact G.fiberList_nodup PUnit.unit
  have hlen : (bouquetDartList m).length = 2 * m := by simp [bouquetDartList]
  have hget : ∀ (r : ℕ) (hr : r < 2 * m),
      (bouquetDartList m)[r]'(by omega) = bouquetDartAt m ⟨r, hr⟩ := fun r hr => by
    simp [bouquetDartList]
  have hσ_ccw_true : ∀ j : Fin m, G.σ_ccw (j, true) = (j, false) := fun j => by
    change cycleOfList (G.fiberList PUnit.unit) (j, true) = (j, false)
    rw [bouquetGraph_fiberList hm A hA]
    have hidx : (bouquetDartList m)[2 * j.1]'(by omega) = (j, true) := by
      rw [hget (2 * j.1) (by omega)]; apply Prod.ext <;> simp [bouquetDartAt]
    rw [← hidx, cycleOfList_getElem hnd (2 * j.1) (by omega)]
    have hmod : (2 * j.1 + 1) % (bouquetDartList m).length = 2 * j.1 + 1 := by
      rw [hlen, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]
    rw [hget (2 * j.1 + 1) (by omega)]
    exact Prod.ext (Fin.ext (by dsimp only [bouquetDartAt]; omega))
      (by dsimp only [bouquetDartAt]; simp [Nat.add_mod])
  have hσ_ccw_false : ∀ j : Fin m,
      G.σ_ccw (j, false) = (⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩, true) := fun j => by
    change cycleOfList (G.fiberList PUnit.unit) (j, false) = _
    rw [bouquetGraph_fiberList hm A hA]
    have hidx : (bouquetDartList m)[2 * j.1 + 1]'(by omega) = (j, false) := by
      rw [hget (2 * j.1 + 1) (by omega)]
      exact Prod.ext (Fin.ext (by dsimp only [bouquetDartAt]; omega))
        (by dsimp only [bouquetDartAt]; simp [Nat.add_mod])
    rw [← hidx, cycleOfList_getElem hnd (2 * j.1 + 1) (by omega)]
    have hmod : (2 * j.1 + 1 + 1) % (bouquetDartList m).length = 2 * ((j.1 + 1) % m) := by
      rw [hlen]
      by_cases hlast : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
      · have heq : j.1 + 1 = m := by omega
        rw [heq, Nat.mod_self, mul_zero, show 2 * j.1 + 1 + 1 = 2 * m by omega, Nat.mod_self]
    simp only [hmod]
    rw [hget (2 * ((j.1 + 1) % m)) (by have := Nat.mod_lt (j.1 + 1) (by omega : 0 < m); omega)]
    apply Prod.ext <;> simp [bouquetDartAt]
  constructor
  · intro j
    change G.σ (j, false) = (j, true)
    rw [EmbeddedPiecewiseC1Graph.σ, Equiv.Perm.inv_eq_iff_eq]
    exact (hσ_ccw_true j).symm
  · intro j
    let prev : Fin m := ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    change G.σ (j, true) = (prev, false)
    rw [EmbeddedPiecewiseC1Graph.σ, Equiv.Perm.inv_eq_iff_eq, hσ_ccw_false prev]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only [prev]
    by_cases h0 : j.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show j.1 + m - 1 = (j.1 - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.1 - 1 < m), show j.1 - 1 + 1 = j.1 by omega,
        Nat.mod_eq_of_lt j.isLt]

private lemma bouquetGraph_φ_pow_false {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j)
    (j : Fin m) (n : ℕ) :
    ((bouquetGraph m hm A hA).φ ^ n) (j, false) =
      (⟨(j.1 + n * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩, false) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, (bouquetGraph_φ hm A hA).2]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only
    have hstep : ((j.1 + n * (m - 1)) % m + m - 1) % m =
        (j.1 + (n + 1) * (m - 1)) % m := by
      have h1 : (j.1 + n * (m - 1)) % m + m - 1 = (j.1 + n * (m - 1)) % m + (m - 1) := by omega
      rw [h1, Nat.mod_add_mod, show j.1 + n * (m - 1) + (m - 1) = j.1 + (n + 1) * (m - 1) by ring]
    exact hstep

lemma bouquetGraph_card_face {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) :
    Nat.card (bouquetGraph m hm A hA).Face = m + 1 := by
  let G := bouquetGraph m hm A hA
  let label : Fin m × Bool → Fin (m + 1) := fun d =>
    if d.2 then ⟨d.1.1, by omega⟩ else ⟨m, by omega⟩
  rw [natCard_permOrbit_of_label G.φ label
    (fun k => by
      by_cases hk : k.1 < m
      · exact ⟨(⟨k.1, hk⟩, true), by simp [label]⟩
      · have heq : k.1 = m := by omega
        exact ⟨(⟨0, hm⟩, false), by apply Fin.ext; simp [label, heq]⟩)
    (fun ⟨j, b⟩ => by
      cases b
      · rw [(bouquetGraph_φ hm A hA).2]; simp [label]
      · rw [(bouquetGraph_φ hm A hA).1])
    (fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h => by
      cases b₁ <;> cases b₂
      · refine ⟨(j₁.1 + m - j₂.1) % m, ?_⟩
        rw [bouquetGraph_φ_pow_false hm A hA]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp only
        have hcong : (j₁.1 + ((j₁.1 + m - j₂.1) % m) * (m - 1)) % m = j₂.1 := by
          have hm0 : 0 < m := by omega
          zify [hm0.le, show j₂.1 ≤ j₁.1 + m by omega, show 1 ≤ m by omega]
          have hmod : (((j₁.1 : ℤ) + (m : ℤ) - (j₂.1 : ℤ)) % (m : ℤ)) ≡
              (j₁.1 : ℤ) - (j₂.1 : ℤ) [ZMOD (m : ℤ)] := by
            rw [Int.ModEq, Int.emod_emod, show (j₁.1 : ℤ) + (m : ℤ) - (j₂.1 : ℤ) =
              ((j₁.1 : ℤ) - (j₂.1 : ℤ)) + (m : ℤ) by ring, Int.add_emod_right]
          have hmul : ((j₁.1 : ℤ) + (((j₁.1 : ℤ) + (m : ℤ) - (j₂.1 : ℤ)) % (m : ℤ)) * ((m : ℤ) - 1)) ≡
              (j₂.1 : ℤ) [ZMOD (m : ℤ)] := by
            refine (hmod.mul_right ((m : ℤ) - 1)).add_left (j₁.1 : ℤ) |>.trans ?_
            rw [Int.ModEq]
            have hrew : (j₁.1 : ℤ) + ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * ((m : ℤ) - 1) =
                (j₂.1 : ℤ) + ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * (m : ℤ) := by ring
            rw [hrew, Int.add_mul_emod_self_right]
          rw [Int.ModEq] at hmul
          rw [hmul, Int.emod_eq_of_lt (by omega) (by omega)]
        exact hcong
      · exfalso; simp only [label, Bool.false_eq_true, ↓reduceIte] at h
        have := congrArg Fin.val h; dsimp only at this; omega
      · exfalso; simp only [label, Bool.false_eq_true, ↓reduceIte] at h
        have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [label, ↓reduceIte] at h
        have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val h)
        subst hj; exact ⟨0, rfl⟩)]
  simp

lemma bouquetGraph_petal_faceSignedArea {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j)
    (j : Fin m) :
    (bouquetGraph m hm A hA).faceSignedArea
      (permOrbitMk (bouquetGraph m hm A hA).φ (j, true)) = A j := by
  classical
  let G := bouquetGraph m hm A hA
  unfold EmbeddedPiecewiseC1Graph.faceSignedArea
  have hfilt : Finset.univ.filter (fun d' : Fin m × Bool =>
      permOrbitMk G.φ d' = permOrbitMk G.φ (j, true)) = {(j, true)} := by
    ext ⟨j', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      permOrbitMk_eq_iff]
    constructor
    · intro hreach
      rcases permReach_symm G.φ hreach with ⟨n, hn⟩
      have hfix : ∀ k : ℕ, (G.φ ^ k) (j, true) = (j, true) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, (bouquetGraph_φ hm A hA).1 j]
      rw [hfix n] at hn; exact hn.symm
    · intro heq; rw [heq]; exact ⟨0, rfl⟩
  rw [hfilt, Finset.sum_singleton]
  exact arcGreenIntegral_petalArc hm j (hA j)

/-- **Automatic Planar Map for Every `m`-Petal Bouquet (`∀ m ≥ 1`):**
proves `V = 1, E = m, F = m + 1` (`1 - m + (m + 1) = 2`) and strict positivity `A j > 0` on every
petal face. -/
def bouquetPlanarMap (m : ℕ) (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) :
    PlanarPiecewiseC1Map PUnit (Fin m) where
  toEmbeddedPiecewiseC1Graph := bouquetGraph m hm A hA
  euler_planar := by
    rw [Fintype.card_punit, Fintype.card_fin, bouquetGraph_card_face hm A hA]
    push_cast; ring
  outerFace := permOrbitMk (bouquetGraph m hm A hA).φ (⟨0, hm⟩, false)
  boundedFace_area_pos := by
    intro f hf
    let G := bouquetGraph m hm A hA
    obtain ⟨⟨j, b⟩, rfl⟩ := permOrbitMk_surjective G.φ f
    cases b
    · exfalso; apply hf
      rw [permOrbitMk_eq_iff]
      refine ⟨j.1, ?_⟩
      rw [bouquetGraph_φ_pow_false hm A hA]
      refine Prod.ext (Fin.ext ?_) rfl; dsimp only
      have hrew : j.1 + j.1 * (m - 1) = j.1 * m := by
        have : 1 + (m - 1) = m := by omega
        calc j.1 + j.1 * (m - 1) = j.1 * (1 + (m - 1)) := by ring
          _ = j.1 * m := by rw [this]
      rw [hrew, Nat.mul_mod_left]
    · rw [bouquetGraph_petal_faceSignedArea hm A hA j]; exact hA j

/-- **Automatic Polar `FaceEnclosure` for Petal `j : Fin m` of the `m`-Petal Bouquet:**
certifies `IsOpen Ω_j`, `frontier Ω_j = faceBoundaryImage (petalFace j)`, and
`volume Ω_j = ENNReal.ofReal (A j)`. -/
def bouquetFaceEnclosure (m : ℕ) (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) (j : Fin m) :
    (bouquetGraph m hm A hA).FaceEnclosure
      (permOrbitMk (bouquetGraph m hm A hA).φ (j, true)) where
  region := petalRegion m j (A j)
  isOpen := isOpen_petalRegion hm j (A j)
  frontier_eq := by
    rw [frontier_petalRegion hm j (hA j)]
    ext p
    simp only [Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(j, true), rfl, s, hs, rfl⟩
    · rintro ⟨d, hd, s, hs, rfl⟩
      have hd_eq : d = (j, true) := by
        rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hd) with ⟨n, hn⟩
        have hfix : ∀ k : ℕ, ((bouquetGraph m hm A hA).φ ^ k) (j, true) = (j, true) := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, (bouquetGraph_φ hm A hA).1 j]
        rw [hfix n] at hn; exact hn.symm
      subst hd_eq
      exact ⟨s, hs, rfl⟩
  area_eq := by
    rw [volume_petalRegion hm j (hA j), bouquetGraph_petal_faceSignedArea hm A hA j]

lemma bouquetFaceEnclosures_disjoint {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j)
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    Disjoint (bouquetFaceEnclosure m hm A hA j₁).region
      (bouquetFaceEnclosure m hm A hA j₂).region :=
  petalRegion_disjoint hm hne (A j₁) (A j₂)

/-! ### 3. Universal `U(N)` and `SU(N)` Large-`N` Master-Field Limit (`∀ m ≥ 1`) -/

/-- Closed bouquet walk tracing all `m` petals once counterclockwise: `[(0, true), ..., (m - 1, true)]`. -/
def bouquetWalk (m : ℕ) : List (Fin m × Bool) :=
  (List.finRange m).map fun j => (j, true)

lemma bouquetWalk_isClosedCycle {m : ℕ} (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) :
    (bouquetGraph m hm A hA).IsClosedCycle PUnit.unit (bouquetWalk m) := by
  have hgen : ∀ L : List (Fin m × Bool), (bouquetGraph m hm A hA).IsClosedCycle PUnit.unit L := by
    intro L; induction L with
    | nil => rfl
    | cons d rest ih => exact ⟨rfl, ih⟩
  exact hgen _

/-- **Family 2A Headline Theorem — `m`-Petal Transverse Bouquet (`∀ m ≥ 1`, Arbitrary Areas `A j > 0`):**
for EVERY `m ≥ 1` and EVERY positive petal-area vector `A : Fin m → ℝ`, proves automatically:
- `1 - m + (m + 1) = 2`;
- `m` pairwise-disjoint open polar `FaceEnclosure`s with `volume Ω_j = ENNReal.ofReal (A j)`;
- exact `U(N)` and `SU(N)` large-`N` master-field limit `⟨W_γ⟩_N → exp(-(∑ j, A j) / 2)`. -/
theorem bouquet_masterField_limit (m : ℕ) (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j) :
    let P := bouquetPlanarMap m hm A hA
    let C := bouquetWalk m
    (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      Disjoint (bouquetFaceEnclosure m hm A hA j₁).region
        (bouquetFaceEnclosure m hm A hA j₂).region) ∧
    (∀ j : Fin m, volume (bouquetFaceEnclosure m hm A hA j).region = ENNReal.ofReal (A j)) ∧
    P.masterField C = Real.exp (-(∑ j : Fin m, A j) / 2) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [C]) atTop
      (nhds (Real.exp (-(∑ j : Fin m, A j) / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [C] else 0) atTop
      (nhds (Real.exp (-(∑ j : Fin m, A j) / 2) : ℂ)) := by
  classical
  intro P C
  let G := bouquetGraph m hm A hA
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  have hne_out : ∀ j : Fin m, permOrbitMk G.φ (j, true) ≠ P.outerFace := fun j h => by
    rcases (permOrbitMk_eq_iff _).mp h with ⟨n, hn⟩
    have hfix : ∀ k : ℕ, (G.φ ^ k) (j, true) = (j, true) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, (bouquetGraph_φ hm A hA).1 j]
    rw [hfix n] at hn; simp at hn
  let fIdx : Fin m → Fin (M.numFaces - 1) := fun j =>
    M.boundedFaceEquiv.symm ⟨permOrbitMk G.φ (j, true), hne_out j⟩
  have hfIdx_face : ∀ j : Fin m, (M.peeledFace (fIdx j)).1 = permOrbitMk G.φ (j, true) := fun j =>
    congrArg Subtype.val (M.boundedFaceEquiv.apply_symm_apply _)
  have hfIdx_inj : Function.Injective fIdx := fun j₁ j₂ h => by
    have h1 : permOrbitMk G.φ (j₁, true) = permOrbitMk G.φ (j₂, true) := by
      rw [← hfIdx_face j₁, h, hfIdx_face j₂]
    rcases (permOrbitMk_eq_iff _).mp h1 with ⟨n, hn⟩
    have hfix : ∀ k : ℕ, (G.φ ^ k) (j₁, true) = (j₁, true) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, (bouquetGraph_φ hm A hA).1 j₁]
    rw [hfix n] at hn; exact congrArg Prod.fst hn
  have hstep : ∀ j : Fin m, Γ.loopToFaceWord [M.dartToFinStep (j, true)] = [(fIdx j, true)] :=
    fun j => single_dart_face_word P (fIdx j) (j, true) ((bouquetGraph_φ hm A hA).1 j) (hfIdx_face j)
  have hword_gen : ∀ L : List (Fin m),
      Γ.loopToFaceWord (P.cycleToFinWalk (L.map fun j => (j, true))) =
        L.map fun j => (fIdx j, true) := fun L => by
    induction L with
    | nil => rfl
    | cons j rest ih =>
      change Γ.loopToFaceWord ([M.dartToFinStep (j, true)] ++
        P.cycleToFinWalk (rest.map fun k => (k, true))) = _
      rw [Γ.loopToFaceWord_append, hstep j, ih]; rfl
  have hword : Γ.loopToFaceWord (P.cycleToFinWalk C) = (List.finRange m).map fun j => (fIdx j, true) :=
    hword_gen (List.finRange m)
  have harea : ∀ j : Fin m, Γ.area (fIdx j) = A j := fun j => by
    change G.faceSignedArea (M.peeledFace (fIdx j)).1 = A j
    rw [hfIdx_face j, bouquetGraph_petal_faceSignedArea hm A hA j]
  have hno_rep : ∀ p q : Fin (((List.finRange m).map fun j => (fIdx j, true)).length),
      p < q → (((List.finRange m).map fun j => (fIdx j, true))[p]).1 ≠
        (((List.finRange m).map fun j => (fIdx j, true))[q]).1 := by
    intro p q hpq heq
    have hp_lt : p.1 < m := by simpa using p.isLt
    have hq_lt : q.1 < m := by simpa using q.isLt
    have hp_el : (((List.finRange m).map fun j => (fIdx j, true))[p]).1 = fIdx ⟨p.1, hp_lt⟩ := by
      simp [List.getElem_finRange]
    have hq_el : (((List.finRange m).map fun j => (fIdx j, true))[q]).1 = fIdx ⟨q.1, hq_lt⟩ := by
      simp [List.getElem_finRange]
    rw [hp_el, hq_el] at heq
    have : p.1 = q.1 := by simpa using congrArg Fin.val (hfIdx_inj heq)
    exact (ne_of_lt hpq) (Fin.ext this)
  have hsum_area : wordArea ((List.finRange m).map fun j => (fIdx j, true)) Γ.area = ∑ j : Fin m, A j := by
    unfold wordArea
    rw [List.map_map]
    have hcomp : ((fun l : Fin (M.numFaces - 1) × Bool => Γ.area l.1) ∘
        fun j : Fin m => (fIdx j, true)) = A := funext harea
    rw [hcomp]
    exact (Fin.sum_univ_def A).symm
  have hmf : P.masterField C = Real.exp (-(∑ j : Fin m, A j) / 2) := by
    unfold PlanarPiecewiseC1Map.masterField
    change levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk C)) Γ.area = _
    rw [hword, levyMasterField_no_repeat _ _ hno_rep, hsum_area]
  have hlim := (P.driver_reduction_and_levy_factorization [C]
    (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨PUnit.unit, bouquetWalk_isClosedCycle hm A hA⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmf] at hlim
  exact ⟨fun _ _ hne => bouquetFaceEnclosures_disjoint hm A hA hne,
    fun j => volume_petalRegion hm j (hA j), hmf, hlim.1, hlim.2⟩

/-- Concrete `m = 4` four-leaf transverse bouquet witness with arbitrary petal areas
`A₀, A₁, A₂, A₃ > 0`, `V = 1, E = 4, F = 5`, `4` pairwise-disjoint polar `FaceEnclosure`s, and
`U(N)`/`SU(N)` large-`N` limit `exp(-(A₀ + A₁ + A₂ + A₃) / 2)`. -/
theorem fourLeafBouquet_witness {A₀ A₁ A₂ A₃ : ℝ}
    (h0 : 0 < A₀) (h1 : 0 < A₁) (h2 : 0 < A₂) (h3 : 0 < A₃) :
    let A : Fin 4 → ℝ := ![A₀, A₁, A₂, A₃]
    have hA : ∀ j : Fin 4, 0 < A j := fun j => by fin_cases j <;> assumption
    let P := bouquetPlanarMap 4 (by norm_num) A hA
    P.masterField (bouquetWalk 4) = Real.exp (-(A₀ + A₁ + A₂ + A₃) / 2) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [bouquetWalk 4]) atTop
      (nhds (Real.exp (-(A₀ + A₁ + A₂ + A₃) / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [bouquetWalk 4] else 0) atTop
      (nhds (Real.exp (-(A₀ + A₁ + A₂ + A₃) / 2) : ℂ)) := by
  intro A hA P
  obtain ⟨_, _, hmf, hu, hsu⟩ := bouquet_masterField_limit 4 (by norm_num) A hA
  have hsum : ∑ j : Fin 4, A j = A₀ + A₁ + A₂ + A₃ := by
    rw [Fin.sum_univ_four]; simp [A]
  rw [hsum] at hmf hu hsu
  exact ⟨hmf, hu, hsu⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
