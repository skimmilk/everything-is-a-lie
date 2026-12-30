/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarGraphReduction.LevyAndSU2Bridge

/-!
# Concrete Multi-Face Planar-Graph Witnesses for Driver's Reduction & Lévy's Master Field

Instantiates `PlanarGraph V E F` on three concrete, non-vacuous finite planar graphs and verifies
edge-variable 2D Yang–Mills partition functions (`Z = 1`), `SU(2)` probability normalization,
derived face-word representations, and exact large-`N` convergence to closed-form Lévy master-field
formulas directly from edge variables `U : Fin E → U(N)` and `SU(N)`:

1. **Single-Face Square Polygon (`singleFaceSquare`, `V = 4, E = 4, F = 1`, 3 tree edges,
   1 non-tree edge):** proves exact edge-variable convergence of the `k`-times wound boundary loop
   to `bianeMoment k A` (and `exp(-A / 2)` for `k = 1`).
2. **Adjacent Two-Face Grid (`twoFaceGrid`, `V = 6, E = 7, F = 2`, 5 tree edges, 2 non-tree edges):**
   evaluates the disjoint figure-8 (`exp(-(A₁ + A₂) / 2)`), outer perimeter (`exp(-(A₁ + A₂) / 2)`),
   nested figure-8 (`(1 - A₁) * exp(-A₁ - A₂ / 2)`), and double-crossing commutator loop
   (`exp(-A₂) + exp(-A₁) - exp(-(A₁ + A₂))`) directly from edge variables `U : Fin 7 → U(N)` and
   `SU(N)`, plus explicit `O(1 / N²)` two-loop covariance decay.
3. **Non-Diagonal Shared-Chord Two-Face Grid (`twoFaceSharedChordGrid`, `V = 6, E = 7, F = 2`):**
   uses an alternative spanning tree whose first non-tree edge is the interior edge shared by both
   bounded faces (`faceSuffix 1 = [(0, false)]`), exercising genuine non-diagonal triangular
   inversion (`nonTreeToFaceWord 1 = [(1, true), (0, true)]`) and recovering the identical outer
   perimeter expectation `exp(-(A₁ + A₂) / 2)`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarGraphReduction

open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField

noncomputable section

/-! ### 1. Witness 1: Single-Face Square Polygon (`V = 4, E = 4, F = 1`) -/

/-- Counterclockwise boundary edge walk `0 → 1 → 2 → 3 → 0` of the single-face square. -/
def squareBoundaryWalk : List (Fin 4 × Bool) :=
  [(0, true), (1, true), (3, true), (2, false)]

/-- `k`-times wound boundary edge walk on the single-face square. -/
def squareWoundWalk (k : ℕ) : List (Fin 4 × Bool) :=
  (List.replicate k squareBoundaryWalk).flatten

/-- Concrete single-face square planar graph (`V = 4, E = 4, F = 1`, 3 tree edges `{0, 1, 2}`,
1 non-tree edge `{3}`) with positive face area `A > 0`. -/
def singleFaceSquare (A : ℝ) (hA : 0 < A) : PlanarGraph 4 4 1 where
  src := ![0, 1, 0, 2]
  tgt := ![1, 2, 3, 3]
  area := ![A]
  area_pos := fun f => by fin_cases f; exact hA
  faceBase := ![0]
  faceBoundary := ![squareBoundaryWalk]
  faceBoundary_closed := fun f => by
    fin_cases f; simp [IsClosedWalk, IsWalk, walkStepSrc, walkStepTgt, squareBoundaryWalk]
  root := 0
  isTreeEdge := ![true, true, true, false]
  treePath := ![[], [(0, true)], [(0, true), (1, true)], [(2, true)]]
  treePath_root := rfl
  treePath_valid := fun v => by fin_cases v <;> simp [IsWalk, walkStepSrc, walkStepTgt]
  treePath_in_tree := fun v s hs => by fin_cases v <;> simp at hs <;> rcases hs with rfl | rfl <;> rfl
  tree_edge_compat := fun e he => by fin_cases e <;> simp_all
  nonTreeEdge :=
    { toFun := fun _ => ⟨3, rfl⟩
      invFun := fun _ => 0
      left_inv := fun f => by fin_cases f; rfl
      right_inv := fun ⟨e, he⟩ => by fin_cases e <;> (first | rfl | exact absurd he (by decide)) }
  faceSign := ![true]
  facePrefix := ![[]]
  faceSuffix := ![[]]
  faceBoundary_nonTree := fun f => by fin_cases f; rfl
  facePrefix_lt := fun f s hs => by fin_cases f; simp at hs
  faceSuffix_lt := fun f s hs => by fin_cases f; simp at hs

lemma squareWoundWalk_closed (A : ℝ) (hA : 0 < A) (k : ℕ) :
    IsClosedWalk (singleFaceSquare A hA).src (singleFaceSquare A hA).tgt 0 (squareWoundWalk k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold squareWoundWalk at ih ⊢
    rw [List.replicate_succ, List.flatten_cons]
    exact isWalk_append ((singleFaceSquare A hA).faceBoundary_closed 0) ih

lemma singleFaceSquare_loopToFaceWord_boundary (A : ℝ) (hA : 0 < A) :
    (singleFaceSquare A hA).loopToFaceWord squareBoundaryWalk = [(0, true)] := by
  have h0 : (singleFaceSquare A hA).nonTreeToFaceWord 0 = [(0, true)] := by
    rw [PlanarGraph.nonTreeToFaceWord_eq]; rfl
  have hext : extractNonTree (singleFaceSquare A hA).isTreeEdge
      (singleFaceSquare A hA).nonTreeEdge squareBoundaryWalk = [(0, true)] := rfl
  rw [PlanarGraph.loopToFaceWord, hext, PlanarGraph.expandNonTreeWord]
  simp [h0]

lemma singleFaceSquare_loopToFaceWord_wound (A : ℝ) (hA : 0 < A) (k : ℕ) :
    (singleFaceSquare A hA).loopToFaceWord (squareWoundWalk k) = List.replicate k (0, true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold squareWoundWalk at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, PlanarGraph.loopToFaceWord_append,
      singleFaceSquare_loopToFaceWord_boundary, ih, List.replicate_succ]; rfl

/-- **Single-Face Square Witness Theorem:**
directly from edge variables `U : Fin 4 → U(N)` and `SU(N)`:
1. Unit partition function `Z = 1` for `U(N)` (`N ≥ 1`), `SU(N)` (`N ≥ 2`), and
   `IsProbabilityMeasure (ym2DMeasure (singleFaceSquare A hA).toPlanarGraphYM)`;
2. For every winding `k : ℕ`, both `U(N)` and `SU(N)` edge-variable expectations of
   `squareWoundWalk k` converge to `bianeMoment k A` (and `exp(-A / 2)` for `k = 1`). -/
theorem singleFaceSquare_witness {A : ℝ} (hA : 0 < A) :
    (∀ {N : ℕ}, 1 ≤ N → uNPlanarExpect N (singleFaceSquare A hA) (fun _ => 1) = 1) ∧
    (∀ {N : ℕ} (h2 : 2 ≤ N), suNPlanarExpect N h2 (singleFaceSquare A hA) (fun _ => 1) = 1) ∧
    IsProbabilityMeasure (ym2DMeasure (singleFaceSquare A hA).toPlanarGraphYM) ∧
    (∀ k : ℕ,
      Tendsto (fun N : ℕ => uNPlanarLoopExpect N (singleFaceSquare A hA) [squareWoundWalk k]) atTop
        (nhds (bianeMoment k A : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
          suNPlanarLoopExpect N h2 (singleFaceSquare A hA) [squareWoundWalk k] else 0) atTop
        (nhds (bianeMoment k A : ℂ))) ∧
    (Tendsto (fun N : ℕ => uNPlanarLoopExpect N (singleFaceSquare A hA) [squareBoundaryWalk]) atTop
        (nhds (Real.exp (-A / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
          suNPlanarLoopExpect N h2 (singleFaceSquare A hA) [squareBoundaryWalk] else 0) atTop
        (nhds (Real.exp (-A / 2) : ℂ))) := by
  let Γ := singleFaceSquare A hA
  refine ⟨fun hN => uNPlanarPartition_eq_one hN Γ,
    fun h2 => suNPlanarPartition_eq_one h2 Γ,
    isProbabilityMeasure_ym2DMeasure_of_planarGraph Γ,
    fun k => ?_, ?_⟩
  · have hc : ∀ γ ∈ [squareWoundWalk k], ∃ v₀, IsClosedWalk Γ.src Γ.tgt v₀ γ := fun γ h => by
      rw [List.mem_singleton.mp h]; exact ⟨0, squareWoundWalk_closed A hA k⟩
    have hT := tendsto_planarLoopExpect_factorization Γ [squareWoundWalk k] hc
    have hlim : ([squareWoundWalk k].map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod =
        (bianeMoment k A : ℂ) := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [show Γ.loopToFaceWord (squareWoundWalk k) = List.replicate k (0, true) from
        singleFaceSquare_loopToFaceWord_wound A hA k,
        levyMasterField_replicate_eq_bianeMoment (0 : Fin 1) true Γ.area k]; rfl
    rwa [hlim] at hT
  · have hc : ∀ γ ∈ [squareBoundaryWalk], ∃ v₀, IsClosedWalk Γ.src Γ.tgt v₀ γ := fun γ h => by
      rw [List.mem_singleton.mp h]; exact ⟨0, Γ.faceBoundary_closed 0⟩
    have hT := tendsto_planarLoopExpect_factorization Γ [squareBoundaryWalk] hc
    have hlim : ([squareBoundaryWalk].map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod =
        (Real.exp (-A / 2) : ℂ) := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [show Γ.loopToFaceWord squareBoundaryWalk = [(0, true)] from
        singleFaceSquare_loopToFaceWord_boundary A hA, levyMasterField_single]; rfl
    rwa [hlim] at hT

/-! ### 2. Witness 2: Adjacent Two-Face Grid (`V = 6, E = 7, F = 2`) -/

/-- Source vertices of the 7 edges of the 6-vertex adjacent two-face grid. -/
def twoFaceSrc : Fin 7 → Fin 6 := ![0, 1, 0, 1, 2, 4, 5]

/-- Target vertices of the 7 edges of the 6-vertex adjacent two-face grid. -/
def twoFaceTgt : Fin 7 → Fin 6 := ![1, 2, 3, 4, 5, 3, 4]

/-- Left face boundary based at shared vertex `1` (`1 → 4 → 3 → 0 → 1`). -/
def gridLoopF0 : List (Fin 7 × Bool) := [(3, true), (5, true), (2, false), (0, true)]

/-- Right face boundary based at shared vertex `1` (`1 → 2 → 5 → 4 → 1`). -/
def gridLoopF1 : List (Fin 7 × Bool) := [(1, true), (4, true), (6, true), (3, false)]

/-- Disjoint figure-8 edge walk based at vertex `1` traversing left then right face. -/
def gridDisjointFig8 : List (Fin 7 × Bool) := gridLoopF0 ++ gridLoopF1

/-- Outer perimeter edge walk `0 → 1 → 2 → 5 → 4 → 3 → 0` enclosing both faces. -/
def gridOuterPerimeter : List (Fin 7 × Bool) :=
  [(0, true), (1, true), (4, true), (6, true), (5, true), (2, false)]

/-- Nested figure-8 edge walk based at vertex `1` winding twice around face 0 then once around face 1. -/
def gridNestedFig8 : List (Fin 7 × Bool) := gridLoopF0 ++ gridLoopF0 ++ gridLoopF1

/-- Double-crossing commutator edge walk `[∂f₀, ∂f₁]` based at vertex `1`. -/
def gridCommutator : List (Fin 7 × Bool) :=
  gridLoopF0 ++ gridLoopF1 ++ walkInv gridLoopF0 ++ walkInv gridLoopF1

/-- Concrete adjacent two-face planar grid (`V = 6, E = 7, F = 2`, 5 tree edges `{0, 1, 2, 3, 4}`,
2 non-tree edges `{5, 6}`) with positive face areas `A₁, A₂ > 0`. -/
def twoFaceGrid (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) : PlanarGraph 6 7 2 where
  src := twoFaceSrc
  tgt := twoFaceTgt
  area := ![A₁, A₂]
  area_pos := fun f => by fin_cases f; exact hA₁; exact hA₂
  faceBase := ![0, 1]
  faceBoundary :=
    ![[(0, true), (3, true), (5, true), (2, false)],
      [(1, true), (4, true), (6, true), (3, false)]]
  faceBoundary_closed := fun f => by
    fin_cases f <;> simp [IsClosedWalk, IsWalk, walkStepSrc, walkStepTgt, twoFaceSrc, twoFaceTgt]
  root := 0
  isTreeEdge := ![true, true, true, true, true, false, false]
  treePath :=
    ![[], [(0, true)], [(0, true), (1, true)], [(2, true)],
      [(0, true), (3, true)], [(0, true), (1, true), (4, true)]]
  treePath_root := rfl
  treePath_valid := fun v => by
    fin_cases v <;> simp [IsWalk, walkStepSrc, walkStepTgt, twoFaceSrc, twoFaceTgt]
  treePath_in_tree := fun v s hs => by
    fin_cases v <;> simp at hs <;> rcases hs with rfl | rfl | rfl <;> rfl
  tree_edge_compat := fun e he => by fin_cases e <;> simp_all [twoFaceSrc, twoFaceTgt]
  nonTreeEdge :=
    { toFun := ![⟨5, rfl⟩, ⟨6, rfl⟩]
      invFun := fun ⟨e, _⟩ => if e = 5 then 0 else 1
      left_inv := fun f => by fin_cases f <;> rfl
      right_inv := fun ⟨e, he⟩ => by fin_cases e <;> (first | rfl | exact absurd he (by decide)) }
  faceSign := ![true, true]
  facePrefix := ![[], []]
  faceSuffix := ![[], []]
  faceBoundary_nonTree := fun f => by fin_cases f <;> rfl
  facePrefix_lt := fun f s hs => by fin_cases f <;> simp at hs
  faceSuffix_lt := fun f s hs => by fin_cases f <;> simp at hs

lemma gridLoopF0_closed : IsClosedWalk twoFaceSrc twoFaceTgt 1 gridLoopF0 := by
  simp [IsClosedWalk, IsWalk, walkStepSrc, walkStepTgt, twoFaceSrc, twoFaceTgt, gridLoopF0]

lemma gridLoopF1_closed : IsClosedWalk twoFaceSrc twoFaceTgt 1 gridLoopF1 := by
  simp [IsClosedWalk, IsWalk, walkStepSrc, walkStepTgt, twoFaceSrc, twoFaceTgt, gridLoopF1]

lemma gridOuterPerimeter_closed : IsClosedWalk twoFaceSrc twoFaceTgt 0 gridOuterPerimeter := by
  simp [IsClosedWalk, IsWalk, walkStepSrc, walkStepTgt, twoFaceSrc, twoFaceTgt, gridOuterPerimeter]

lemma twoFaceGrid_nonTreeToFaceWord (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    (twoFaceGrid A₁ A₂ hA₁ hA₂).nonTreeToFaceWord 0 = [(0, true)] ∧
    (twoFaceGrid A₁ A₂ hA₁ hA₂).nonTreeToFaceWord 1 = [(1, true)] := by
  constructor <;> (rw [PlanarGraph.nonTreeToFaceWord_eq]; rfl)

lemma twoFaceGrid_words (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    let Γ := twoFaceGrid A₁ A₂ hA₁ hA₂
    Γ.loopToFaceWord gridLoopF0 = [(0, true)] ∧
    Γ.loopToFaceWord gridLoopF1 = [(1, true)] ∧
    Γ.loopToFaceWord gridDisjointFig8 = [(0, true), (1, true)] ∧
    Γ.loopToFaceWord gridOuterPerimeter = [(1, true), (0, true)] ∧
    Γ.loopToFaceWord gridNestedFig8 = [(0, true), (0, true), (1, true)] ∧
    Γ.loopToFaceWord gridCommutator = [(0, true), (1, true), (0, false), (1, false)] := by
  intro Γ
  have h0 : Γ.nonTreeToFaceWord 0 = [(0, true)] := (twoFaceGrid_nonTreeToFaceWord A₁ A₂ hA₁ hA₂).1
  have h1 : Γ.nonTreeToFaceWord 1 = [(1, true)] := (twoFaceGrid_nonTreeToFaceWord A₁ A₂ hA₁ hA₂).2
  have hf0 : Γ.loopToFaceWord gridLoopF0 = [(0, true)] := by
    have hext : extractNonTree Γ.isTreeEdge Γ.nonTreeEdge gridLoopF0 = [(0, true)] := rfl
    rw [PlanarGraph.loopToFaceWord, hext, PlanarGraph.expandNonTreeWord]; simp [h0]
  have hf1 : Γ.loopToFaceWord gridLoopF1 = [(1, true)] := by
    have hext : extractNonTree Γ.isTreeEdge Γ.nonTreeEdge gridLoopF1 = [(1, true)] := rfl
    rw [PlanarGraph.loopToFaceWord, hext, PlanarGraph.expandNonTreeWord]; simp [h1]
  have hf0i : Γ.loopToFaceWord (walkInv gridLoopF0) = [(0, false)] := by
    have hext : extractNonTree Γ.isTreeEdge Γ.nonTreeEdge (walkInv gridLoopF0) = [(0, false)] := rfl
    rw [PlanarGraph.loopToFaceWord, hext, PlanarGraph.expandNonTreeWord]; simp [h0, wordInv]
  have hf1i : Γ.loopToFaceWord (walkInv gridLoopF1) = [(1, false)] := by
    have hext : extractNonTree Γ.isTreeEdge Γ.nonTreeEdge (walkInv gridLoopF1) = [(1, false)] := rfl
    rw [PlanarGraph.loopToFaceWord, hext, PlanarGraph.expandNonTreeWord]; simp [h1, wordInv]
  refine ⟨hf0, hf1, ?_, ?_, ?_, ?_⟩
  · rw [gridDisjointFig8, PlanarGraph.loopToFaceWord_append, hf0, hf1]; rfl
  · have hext : extractNonTree Γ.isTreeEdge Γ.nonTreeEdge gridOuterPerimeter = [(1, true), (0, true)] := rfl
    rw [PlanarGraph.loopToFaceWord, hext, PlanarGraph.expandNonTreeWord]; simp [h0, h1]
  · rw [gridNestedFig8, PlanarGraph.loopToFaceWord_append, PlanarGraph.loopToFaceWord_append,
      hf0, hf1]; rfl
  · rw [gridCommutator, PlanarGraph.loopToFaceWord_append, PlanarGraph.loopToFaceWord_append,
      PlanarGraph.loopToFaceWord_append, hf0, hf1, hf0i, hf1i]; rfl

private lemma levyMasterField_outer_twoFace (A₁ A₂ : ℝ) :
    levyMasterField ([(1, true), (0, true)] : FaceWord 2) ![A₁, A₂] =
      Real.exp (-(A₁ + A₂) / 2) := by
  rw [levyMasterField_no_repeat _ _ (fun p q hpq => by fin_cases p <;> fin_cases q <;> simp_all)]
  simp [wordArea, add_comm]

/-- **Adjacent Two-Face Grid Witness Theorem:**
directly from genuine edge variables `U : Fin 7 → U(N)` and `SU(N)` on the 6-vertex, 7-edge,
2-face planar grid (5 tree edges, 2 non-tree edges):
1. Disjoint figure-8 edge walk converges to `exp(-(A₁ + A₂) / 2)`;
2. Outer perimeter edge walk converges to `exp(-(A₁ + A₂) / 2)` (no exterior-face weight);
3. Nested figure-8 edge walk converges to `(1 - A₁) * exp(-A₁ - A₂ / 2)`;
4. Commutator double-crossing edge walk converges to `exp(-A₂) + exp(-A₁) - exp(-(A₁ + A₂))`;
5. Explicit `O(1 / N²)` two-loop covariance decay for both `U(N)` and `SU(N)`;
6. Unit partition function `Z = 1` and `IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM)`. -/
theorem twoFaceGrid_witness {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    let Γ := twoFaceGrid A₁ A₂ hA₁ hA₂
    (Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridDisjointFig8]) atTop
        (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
          suNPlanarLoopExpect N h2 Γ [gridDisjointFig8] else 0) atTop
        (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ))) ∧
    (Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridOuterPerimeter]) atTop
        (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
          suNPlanarLoopExpect N h2 Γ [gridOuterPerimeter] else 0) atTop
        (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ))) ∧
    (Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridNestedFig8]) atTop
        (nhds (((1 - A₁) * Real.exp (-A₁ - A₂ / 2) : ℝ) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
          suNPlanarLoopExpect N h2 Γ [gridNestedFig8] else 0) atTop
        (nhds (((1 - A₁) * Real.exp (-A₁ - A₂ / 2) : ℝ) : ℂ))) ∧
    (Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridCommutator]) atTop
        (nhds ((Real.exp (-A₂) + Real.exp (-A₁) - Real.exp (-(A₁ + A₂)) : ℝ) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
          suNPlanarLoopExpect N h2 Γ [gridCommutator] else 0) atTop
        (nhds ((Real.exp (-A₂) + Real.exp (-A₁) - Real.exp (-(A₁ + A₂)) : ℝ) : ℂ))) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
        ‖uNPlanarLoopExpect N Γ [gridLoopF0, gridDisjointFig8] -
          uNPlanarLoopExpect N Γ [gridLoopF0] * uNPlanarLoopExpect N Γ [gridDisjointFig8]‖ ≤
          C / (N : ℝ) ^ 2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (h2 : 2 ≤ N),
        ‖suNPlanarLoopExpect N h2 Γ [gridLoopF0, gridDisjointFig8] -
          suNPlanarLoopExpect N h2 Γ [gridLoopF0] * suNPlanarLoopExpect N h2 Γ [gridDisjointFig8]‖ ≤
          C / (N : ℝ) ^ 2)) ∧
    IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM) := by
  intro Γ
  have ⟨_, _, hDisjW, hOutW, hNestW, hCommW⟩ := twoFaceGrid_words A₁ A₂ hA₁ hA₂
  have hcDisj : IsClosedWalk Γ.src Γ.tgt 1 gridDisjointFig8 :=
    isWalk_append gridLoopF0_closed gridLoopF1_closed
  have hcNest : IsClosedWalk Γ.src Γ.tgt 1 gridNestedFig8 :=
    isWalk_append (isWalk_append gridLoopF0_closed gridLoopF0_closed) gridLoopF1_closed
  have hcComm : IsClosedWalk Γ.src Γ.tgt 1 gridCommutator :=
    isWalk_append (isWalk_append (isWalk_append gridLoopF0_closed gridLoopF1_closed)
      (isWalk_walkInv gridLoopF0_closed)) (isWalk_walkInv gridLoopF1_closed)
  have hsingle {v₀ : Fin 6} {γ : List (Fin 7 × Bool)} (hγ : IsClosedWalk Γ.src Γ.tgt v₀ γ) :
      ∀ u ∈ [γ], ∃ v, IsClosedWalk Γ.src Γ.tgt v u := fun u hu => by
    rw [List.mem_singleton.mp hu]; exact ⟨v₀, hγ⟩
  refine ⟨?_, ?_, ?_, ?_, planarLoop_twoLoop_cov_rate Γ gridLoopF0_closed hcDisj,
    isProbabilityMeasure_ym2DMeasure_of_planarGraph Γ⟩
  · have hT := tendsto_planarLoopExpect_factorization Γ [gridDisjointFig8] (hsingle hcDisj)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hT
    rw [hDisjW, show Γ.area = ![A₁, A₂] from rfl, levyMasterField_adjacent_twoFace] at hT
    exact hT
  · have hT := tendsto_planarLoopExpect_factorization Γ [gridOuterPerimeter]
      (hsingle gridOuterPerimeter_closed)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hT
    rw [hOutW, show Γ.area = ![A₁, A₂] from rfl, levyMasterField_outer_twoFace] at hT
    exact hT
  · have hT := tendsto_planarLoopExpect_factorization Γ [gridNestedFig8] (hsingle hcNest)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hT
    rw [hNestW, show Γ.area = ![A₁, A₂] from rfl, levyMasterField_nestedFig8] at hT
    exact hT
  · have hT := tendsto_planarLoopExpect_factorization Γ [gridCommutator] (hsingle hcComm)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hT
    rw [hCommW, show Γ.area = ![A₁, A₂] from rfl, levyMasterField_commutator] at hT
    exact hT

/-! ### 3. Witness 3: Non-Diagonal Triangular Two-Face Shared-Chord Grid (`V = 6, E = 7, F = 2`) -/

/-- Same 6-vertex, 7-edge two-face planar grid equipped with a non-diagonal spanning tree
`T = {e0, e1, e2, e4, e5}` so that the shared interior edge `e3` is non-tree edge `0` and
`e6` is non-tree edge `1`, producing a strictly triangular face incidence (`faceSuffix 1 = [(0, false)]`). -/
def twoFaceSharedChordGrid (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) : PlanarGraph 6 7 2 where
  src := twoFaceSrc
  tgt := twoFaceTgt
  area := ![A₁, A₂]
  area_pos := fun f => by fin_cases f; exact hA₁; exact hA₂
  faceBase := ![0, 1]
  faceBoundary :=
    ![[(0, true), (3, true), (5, true), (2, false)],
      [(1, true), (4, true), (6, true), (3, false)]]
  faceBoundary_closed := fun f => by
    fin_cases f <;> simp [IsClosedWalk, IsWalk, walkStepSrc, walkStepTgt, twoFaceSrc, twoFaceTgt]
  root := 0
  isTreeEdge := ![true, true, true, false, true, true, false]
  treePath :=
    ![[], [(0, true)], [(0, true), (1, true)], [(2, true)],
      [(2, true), (5, false)], [(0, true), (1, true), (4, true)]]
  treePath_root := rfl
  treePath_valid := fun v => by
    fin_cases v <;> simp [IsWalk, walkStepSrc, walkStepTgt, twoFaceSrc, twoFaceTgt]
  treePath_in_tree := fun v s hs => by
    fin_cases v <;> simp at hs <;> rcases hs with rfl | rfl | rfl <;> rfl
  tree_edge_compat := fun e he => by fin_cases e <;> simp_all [twoFaceSrc, twoFaceTgt]
  nonTreeEdge :=
    { toFun := ![⟨3, rfl⟩, ⟨6, rfl⟩]
      invFun := fun ⟨e, _⟩ => if e = 3 then 0 else 1
      left_inv := fun f => by fin_cases f <;> rfl
      right_inv := fun ⟨e, he⟩ => by fin_cases e <;> (first | rfl | exact absurd he (by decide)) }
  faceSign := ![true, true]
  facePrefix := ![[], []]
  faceSuffix := ![[], [(0, false)]]
  faceBoundary_nonTree := fun f => by fin_cases f <;> rfl
  facePrefix_lt := fun f s hs => by fin_cases f <;> simp at hs
  faceSuffix_lt := fun f s hs => by fin_cases f <;> simp at hs; rcases hs with rfl; decide

/-- **Non-Diagonal Shared-Chord Witness Theorem:**
verifies nontrivial length-2 triangular inversion `nonTreeToFaceWord 1 = [(1, true), (0, true)]`
and proves exact large-`N` convergence of `gridOuterPerimeter` to `exp(-(A₁ + A₂) / 2)` for both
`U(N)` and `SU(N)`, matching the diagonal axial-gauge spanning tree `twoFaceGrid`. -/
theorem twoFaceSharedChordGrid_witness {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    let Γ := twoFaceSharedChordGrid A₁ A₂ hA₁ hA₂
    Γ.nonTreeToFaceWord 1 = [(1, true), (0, true)] ∧
    Γ.loopToFaceWord gridOuterPerimeter = [(1, true), (0, true)] ∧
    Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridOuterPerimeter]) atTop
      (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
        suNPlanarLoopExpect N h2 Γ [gridOuterPerimeter] else 0) atTop
      (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ)) := by
  intro Γ
  have h0 : Γ.nonTreeToFaceWord 0 = [(0, true)] := by
    rw [PlanarGraph.nonTreeToFaceWord_eq]; rfl
  have h1 : Γ.nonTreeToFaceWord 1 = [(1, true), (0, true)] := by
    rw [PlanarGraph.nonTreeToFaceWord_eq]
    have hsign : Γ.faceSign 1 = true := rfl
    have hpre : Γ.facePrefix 1 = [] := rfl
    have hsuf : Γ.faceSuffix 1 = [(0, false)] := rfl
    rw [hsign, hpre, hsuf]
    simp [PlanarGraph.expandNonTreeWord, h0, wordInv]
  have hout : Γ.loopToFaceWord gridOuterPerimeter = [(1, true), (0, true)] := by
    have hext : extractNonTree Γ.isTreeEdge Γ.nonTreeEdge gridOuterPerimeter = [(1, true)] := rfl
    rw [PlanarGraph.loopToFaceWord, hext, PlanarGraph.expandNonTreeWord]; simp [h1]
  have hc : ∀ γ ∈ [gridOuterPerimeter], ∃ v₀, IsClosedWalk Γ.src Γ.tgt v₀ γ := fun γ h => by
    rw [List.mem_singleton.mp h]; exact ⟨0, gridOuterPerimeter_closed⟩
  have hT := tendsto_planarLoopExpect_factorization Γ [gridOuterPerimeter] hc
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hT
  rw [hout, show Γ.area = ![A₁, A₂] from rfl, levyMasterField_outer_twoFace] at hT
  exact ⟨h1, hout, hT.1, hT.2⟩

end

end SymmetryPhysics.YangMills2D.PlanarGraphReduction
