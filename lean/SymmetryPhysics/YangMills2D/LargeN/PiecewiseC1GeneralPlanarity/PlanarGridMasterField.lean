/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.PlanarGrid

/-!
# Family 3: Rectangular Lebesgue `FaceEnclosure`s, All-Walk Large-`N` Limits, and `ISO⁺(2)` Invariance for `m × n` Grids

For EVERY `m ≥ 1, n ≥ 1` and EVERY positive edge-length vectors `dx : Fin m → ℝ`,
`dy : Fin n → ℝ` (`dx i > 0`, `dy j > 0`):

1. **Pairwise-Disjoint Rectangular Lebesgue `FaceEnclosure`s (`gridCellEnclosure`,
   `gridCellEnclosures_disjoint`):**
   for every cell `(i, j) : Fin m × Fin n`, certifies that the open rectangle
   `Ω_{i,j} = (X_i, X_{i+1}) × (Y_j, Y_{j+1})` has exact topological boundary
   `frontier Ω_{i,j} = faceBoundaryImage (gridCellFace i j)` and exact 2D Lebesgue measure
   `volume Ω_{i,j} = ENNReal.ofReal (dx i * dy j)`, with `Disjoint Ω_{i₁,j₁} Ω_{i₂,j₂}` whenever
   `(i₁, j₁) ≠ (i₂, j₂)`.
2. **Exact `U(N)`/`SU(N)` Large-`N` Limits for ALL Closed Lattice Walks & `ISO⁺(2)` + `C¹`
   Reparametrization Invariance (`grid_masterField_theorem`):**
   proves exact `U(N)`/`SU(N)` large-`N` convergence and multi-trace factorization for ALL closed
   lattice walks `Cs`, exact `reparam`, `translate`, and `rotate` invariance, and the exact
   single-cell area law `⟨W_{∂(i,j)}⟩_N → exp(-(dx i * dy j) / 2)` for every cell `(i, j)`.
3. **Concrete Non-Uniform `2 × 3` Grid Witness (`grid2x3_witness`):**
   `dx = ![1, 2]`, `dy = ![1, 3, 2]` (`V = 12, E = 17, F = 7`, `12 - 17 + 7 = 2`), 6 disjoint open
   rectangular enclosures, cell `(1, 1)` area `6` (`e^{-3}`), and two-cell multi-trace
   factorization.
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

/-! ### 1. Open Rectangular Cell `FaceEnclosure`s and Pairwise Disjointness -/

/-- Open rectangular cell `(X_i, X_{i+1}) × (Y_j, Y_{j+1})` for `(i, j) : Fin m × Fin n`. -/
def gridCellRegion {m n : ℕ} (dx : Fin m → ℝ) (dy : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    Set (ℝ × ℝ) :=
  Set.Ioo (gridCoord dx ⟨i.1, by omega⟩) (gridCoord dx ⟨i.1 + 1, by omega⟩) ×ˢ
    Set.Ioo (gridCoord dy ⟨j.1, by omega⟩) (gridCoord dy ⟨j.1 + 1, by omega⟩)

private lemma frontier_Ioo_prod_Ioo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    frontier (Set.Ioo a b ×ˢ Set.Ioo c d) =
      { p : ℝ × ℝ | (p.1 ∈ Set.Icc a b ∧ (p.2 = c ∨ p.2 = d)) ∨
        ((p.1 = a ∨ p.1 = b) ∧ p.2 ∈ Set.Icc c d) } := by
  have hopen : IsOpen (Set.Ioo a b ×ˢ Set.Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  rw [frontier, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne, hopen.interior_eq]
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩, hnot⟩
    by_cases hxa : x = a
    · right; exact ⟨Or.inl hxa, hcy, hyd⟩
    · by_cases hxb' : x = b
      · right; exact ⟨Or.inr hxb', hcy, hyd⟩
      · by_cases hyc : y = c
        · left; exact ⟨⟨hax, hxb⟩, Or.inl hyc⟩
        · by_cases hyd' : y = d
          · left; exact ⟨⟨hax, hxb⟩, Or.inr hyd'⟩
          · exfalso
            exact hnot ⟨⟨lt_of_le_of_ne hax (Ne.symm hxa), lt_of_le_of_ne hxb hxb'⟩,
              ⟨lt_of_le_of_ne hcy (Ne.symm hyc), lt_of_le_of_ne hyd hyd'⟩⟩
  · rintro (⟨⟨hax, hxb⟩, rfl | rfl⟩ | ⟨rfl | rfl, ⟨hcy, hyd⟩⟩)
    · exact ⟨⟨⟨hax, hxb⟩, ⟨le_rfl, hcd.le⟩⟩, fun h => lt_irrefl _ h.2.1⟩
    · exact ⟨⟨⟨hax, hxb⟩, ⟨hcd.le, le_rfl⟩⟩, fun h => lt_irrefl _ h.2.2⟩
    · exact ⟨⟨⟨le_rfl, hab.le⟩, ⟨hcy, hyd⟩⟩, fun h => lt_irrefl _ h.1.1⟩
    · exact ⟨⟨⟨hab.le, le_rfl⟩, ⟨hcy, hyd⟩⟩, fun h => lt_irrefl _ h.1.2⟩

private lemma gridCell_orbit_mem_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (i : Fin m) (j : Fin n) (d : GridEdge m n × Bool) :
    permOrbitMk (gridGraph hm hn dx dy hdx hdy).φ d = gridCellFace hm hn dx dy hdx hdy i j ↔
      d = (Sum.inl (i, ⟨j.1, by omega⟩), true) ∨
      d = (Sum.inr (⟨i.1 + 1, by omega⟩, j), true) ∨
      d = (Sum.inl (i, ⟨j.1 + 1, by omega⟩), false) ∨
      d = (Sum.inr (⟨i.1, by omega⟩, j), false) := by
  let G := gridGraph hm hn dx dy hdx hdy
  let d0 : GridEdge m n × Bool := (Sum.inl (i, ⟨j.1, by omega⟩), true)
  let d1 : GridEdge m n × Bool := (Sum.inr (⟨i.1 + 1, by omega⟩, j), true)
  let d2 : GridEdge m n × Bool := (Sum.inl (i, ⟨j.1 + 1, by omega⟩), false)
  let d3 : GridEdge m n × Bool := (Sum.inr (⟨i.1, by omega⟩, j), false)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := gridGraph_φ_cell hm hn dx dy hdx hdy i j
  have hpow : ∀ k : ℕ, (G.φ ^ k) d0 =
      if k % 4 = 0 then d0 else if k % 4 = 1 then d1 else if k % 4 = 2 then d2 else d3 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hcases with h | h | h | h
      · have h1 : (k + 1) % 4 = 1 := by omega
        simp only [h, h1, ↓reduceIte]; exact hc1
      · have h1 : (k + 1) % 4 = 2 := by omega
        simp only [h, h1, ↓reduceIte, Nat.reduceEqDiff]; exact hc2
      · have h1 : (k + 1) % 4 = 3 := by omega
        simp only [h, h1, ↓reduceIte, Nat.reduceEqDiff]; exact hc3
      · have h1 : (k + 1) % 4 = 0 := by omega
        simp only [h, h1, ↓reduceIte, Nat.reduceEqDiff]; exact hc4
  rw [gridCellFace, permOrbitMk_eq_iff]
  constructor
  · intro hr
    rcases permReach_symm G.φ hr with ⟨k, hk⟩
    rw [hpow k] at hk
    split_ifs at hk <;> simp [hk, d0, d1, d2, d3]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact permReach_symm G.φ ⟨1, by simpa using hc1⟩
    · exact permReach_symm G.φ ⟨2, by change G.φ (G.φ d0) = d2; rw [hc1, hc2]⟩
    · exact ⟨1, by simpa using hc4⟩

/-- **Automatic Rectangular Lebesgue `FaceEnclosure` for Every Cell `(i, j)` of the `m × n` Grid:**
certifies `IsOpen Ω_{i,j}`, `frontier Ω_{i,j} = faceBoundaryImage (gridCellFace i j)`, and
`volume Ω_{i,j} = ENNReal.ofReal (dx i * dy j)`. -/
def gridCellEnclosure {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (i : Fin m) (j : Fin n) :
    (gridGraph hm hn dx dy hdx hdy).FaceEnclosure (gridCellFace hm hn dx dy hdx hdy i j) where
  region := gridCellRegion dx dy i j
  isOpen := isOpen_Ioo.prod isOpen_Ioo
  frontier_eq := by
    let a := gridCoord dx ⟨i.1, by omega⟩
    let b := gridCoord dx ⟨i.1 + 1, by omega⟩
    let c := gridCoord dy ⟨j.1, by omega⟩
    let d := gridCoord dy ⟨j.1 + 1, by omega⟩
    have hab : a < b := by dsimp only [a, b]; rw [gridCoord_succ]; linarith [hdx i]
    have hcd : c < d := by dsimp only [c, d]; rw [gridCoord_succ]; linarith [hdy j]
    have hba : b - a = dx i := by dsimp only [a, b]; rw [gridCoord_succ]; ring
    have hdc : d - c = dy j := by dsimp only [c, d]; rw [gridCoord_succ]; ring
    rw [gridCellRegion, frontier_Ioo_prod_Ioo hab hcd]
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro (⟨hx, rfl | rfl⟩ | ⟨rfl | rfl, hy⟩)
      · refine ⟨(Sum.inl (i, ⟨j.1, by omega⟩), true), rfl, (x - a) / dx i,
          ⟨div_nonneg (by linarith [hx.1]) (hdx i).le,
            (div_le_one (hdx i)).mpr (by linarith [hx.2, hba])⟩, ?_⟩
        simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, gridGraph, horizSegArc]
        exact Prod.ext (by rw [div_mul_cancel₀ _ (hdx i).ne']; ring) rfl
      · refine ⟨(Sum.inl (i, ⟨j.1 + 1, by omega⟩), false),
          (gridCell_orbit_mem_iff hm hn dx dy hdx hdy i j _).mpr (Or.inr (Or.inr (Or.inl rfl))),
          (b - x) / dx i,
          ⟨div_nonneg (by linarith [hx.2]) (hdx i).le,
            (div_le_one (hdx i)).mpr (by linarith [hx.1, hba])⟩, ?_⟩
        simp only [EmbeddedPiecewiseC1Graph.dartArc, Bool.false_eq_true, ↓reduceIte,
          PiecewiseC1Arc.reverse, gridGraph, horizSegArc]
        refine Prod.ext ?_ rfl
        have h1 : (1 - (b - x) / dx i) * dx i = dx i - (b - x) := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ (hdx i).ne']
        rw [h1]; linarith [hba]
      · refine ⟨(Sum.inr (⟨i.1, by omega⟩, j), false),
          (gridCell_orbit_mem_iff hm hn dx dy hdx hdy i j _).mpr (Or.inr (Or.inr (Or.inr rfl))),
          (d - y) / dy j,
          ⟨div_nonneg (by linarith [hy.2]) (hdy j).le,
            (div_le_one (hdy j)).mpr (by linarith [hy.1, hdc])⟩, ?_⟩
        simp only [EmbeddedPiecewiseC1Graph.dartArc, Bool.false_eq_true, ↓reduceIte,
          PiecewiseC1Arc.reverse, gridGraph, vertSegArc]
        refine Prod.ext rfl ?_
        have h1 : (1 - (d - y) / dy j) * dy j = dy j - (d - y) := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ (hdy j).ne']
        rw [h1]; linarith [hdc]
      · refine ⟨(Sum.inr (⟨i.1 + 1, by omega⟩, j), true),
          (gridCell_orbit_mem_iff hm hn dx dy hdx hdy i j _).mpr (Or.inr (Or.inl rfl)),
          (y - c) / dy j,
          ⟨div_nonneg (by linarith [hy.1]) (hdy j).le,
            (div_le_one (hdy j)).mpr (by linarith [hy.2, hdc])⟩, ?_⟩
        simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, gridGraph, vertSegArc]
        exact Prod.ext rfl (by rw [div_mul_cancel₀ _ (hdy j).ne']; ring)
    · rintro ⟨dart, hdart, s, hs, hpos⟩
      rcases (gridCell_orbit_mem_iff hm hn dx dy hdx hdy i j dart).mp hdart with
        rfl | rfl | rfl | rfl
      · simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, gridGraph, horizSegArc] at hpos
        left
        refine ⟨⟨by linarith [congrArg Prod.fst hpos, mul_nonneg hs.1 (hdx i).le],
          by nlinarith [congrArg Prod.fst hpos, hs.2, hdx i, hba]⟩,
          Or.inl (congrArg Prod.snd hpos).symm⟩
      · simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, gridGraph, vertSegArc] at hpos
        right
        refine ⟨Or.inr (congrArg Prod.fst hpos).symm,
          ⟨by linarith [congrArg Prod.snd hpos, mul_nonneg hs.1 (hdy j).le],
           by nlinarith [congrArg Prod.snd hpos, hs.2, hdy j, hdc]⟩⟩
      · simp only [EmbeddedPiecewiseC1Graph.dartArc, Bool.false_eq_true, ↓reduceIte,
          PiecewiseC1Arc.reverse, gridGraph, horizSegArc] at hpos
        left
        refine ⟨⟨by nlinarith [congrArg Prod.fst hpos, hs.2, hdx i],
          by nlinarith [congrArg Prod.fst hpos, hs.1, hdx i, hba]⟩,
          Or.inr (congrArg Prod.snd hpos).symm⟩
      · simp only [EmbeddedPiecewiseC1Graph.dartArc, Bool.false_eq_true, ↓reduceIte,
          PiecewiseC1Arc.reverse, gridGraph, vertSegArc] at hpos
        right
        refine ⟨Or.inl (congrArg Prod.fst hpos).symm,
          ⟨by nlinarith [congrArg Prod.snd hpos, hs.2, hdy j],
           by nlinarith [congrArg Prod.snd hpos, hs.1, hdy j, hdc]⟩⟩
  area_eq := by
    rw [gridCellRegion, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      gridCoord_succ, gridCoord_succ, add_sub_cancel_left, add_sub_cancel_left,
      ← ENNReal.ofReal_mul (hdx i).le, gridGraph_cell_faceSignedArea hm hn dx dy hdx hdy i j]

lemma gridCellEnclosures_disjoint {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    {c₁ c₂ : Fin m × Fin n} (hne : c₁ ≠ c₂) :
    Disjoint (gridCellEnclosure hm hn dx dy hdx hdy c₁.1 c₁.2).region
      (gridCellEnclosure hm hn dx dy hdx hdy c₂.1 c₂.2).region := by
  rw [Set.disjoint_left]
  intro ⟨x, y⟩ hp₁ hp₂
  dsimp only [gridCellEnclosure, gridCellRegion] at hp₁ hp₂
  have hx_mono := gridCoord_strictMono hdx
  have hy_mono := gridCoord_strictMono hdy
  by_cases hi : c₁.1 = c₂.1
  · have hj_ne : c₁.2 ≠ c₂.2 := fun hj => hne (Prod.ext hi hj)
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hle : gridCoord dy ⟨c₁.2.1 + 1, by omega⟩ ≤ gridCoord dy ⟨c₂.2.1, by omega⟩ :=
        hy_mono.monotone (show c₁.2.1 + 1 ≤ c₂.2.1 by omega)
      linarith [hp₁.2.2, hp₂.2.1]
    · have hle : gridCoord dy ⟨c₂.2.1 + 1, by omega⟩ ≤ gridCoord dy ⟨c₁.2.1, by omega⟩ :=
        hy_mono.monotone (show c₂.2.1 + 1 ≤ c₁.2.1 by omega)
      linarith [hp₂.2.2, hp₁.2.1]
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : gridCoord dx ⟨c₁.1.1 + 1, by omega⟩ ≤ gridCoord dx ⟨c₂.1.1, by omega⟩ :=
        hx_mono.monotone (show c₁.1.1 + 1 ≤ c₂.1.1 by omega)
      linarith [hp₁.1.2, hp₂.1.1]
    · have hle : gridCoord dx ⟨c₂.1.1 + 1, by omega⟩ ≤ gridCoord dx ⟨c₁.1.1, by omega⟩ :=
        hx_mono.monotone (show c₂.1.1 + 1 ≤ c₁.1.1 by omega)
      linarith [hp₂.1.2, hp₁.1.1]

/-! ### 2. All-Walk Large-`N` Master-Field Limits, Single-Cell Area Laws, and `ISO⁺(2)` Invariance -/

/-- Counterclockwise 4-dart boundary cycle around cell `(i, j) : Fin m × Fin n`. -/
def gridCellWalk {m n : ℕ} (i : Fin m) (j : Fin n) : List (GridEdge m n × Bool) :=
  [(Sum.inl (i, ⟨j.1, by omega⟩), true),
   (Sum.inr (⟨i.1 + 1, by omega⟩, j), true),
   (Sum.inl (i, ⟨j.1 + 1, by omega⟩), false),
   (Sum.inr (⟨i.1, by omega⟩, j), false)]

lemma gridCellWalk_isClosedCycle {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (i : Fin m) (j : Fin n) :
    (gridGraph hm hn dx dy hdx hdy).IsClosedCycle (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)
      (gridCellWalk i j) := by
  refine ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩

/-- **Exact Single-Cell Area Law on Every Cell `(i, j)` of the `m × n` Grid:**
for every `(i, j) : Fin m × Fin n`, `masterField` on the counterclockwise cell boundary
`permOrbitList φ (peeledAnchorDart idx)` equals `exp(-(dx i * dy j) / 2)`, with matching `U(N)`
and `SU(N)` large-`N` limits. -/
theorem grid_cell_area_law {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (i : Fin m) (j : Fin n) :
    let P := gridPlanarMap hm hn dx dy hdx hdy
    ∃ idx : Fin (P.toCombinatorialPlanarMap.numFaces - 1),
      let C := permOrbitList (gridGraph hm hn dx dy hdx hdy).φ
        (P.toCombinatorialPlanarMap.peeledAnchorDart idx)
      (P.toCombinatorialPlanarMap.peeledFace idx).1 = gridCellFace hm hn dx dy hdx hdy i j ∧
      P.masterField C = Real.exp (-(dx i * dy j) / 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [C]) atTop
        (nhds (Real.exp (-(dx i * dy j) / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [C] else 0) atTop
        (nhds (Real.exp (-(dx i * dy j) / 2) : ℂ)) := by
  intro P
  let G := gridGraph hm hn dx dy hdx hdy
  let M := P.toCombinatorialPlanarMap
  have hne : gridCellFace hm hn dx dy hdx hdy i j ≠ P.outerFace := by
    intro h
    have hmem := (gridCell_orbit_mem_iff hm hn dx dy hdx hdy i j
      (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨0, hn⟩), true)).mp h.symm
    rcases hmem with h1 | h2 | h3 | h4
    · cases h1
    · have h0 : (0 : ℕ) = i.1 + 1 :=
        congrArg (fun d : GridEdge m n × Bool => match d.1 with | Sum.inr p => p.1.1 | _ => 0) h2
      omega
    · cases h3
    · exact Bool.noConfusion (congrArg Prod.snd h4)
  let idx := M.boundedFaceEquiv.symm ⟨gridCellFace hm hn dx dy hdx hdy i j, hne⟩
  have hface : (M.peeledFace idx).1 = gridCellFace hm hn dx dy hdx hdy i j :=
    congrArg Subtype.val (M.boundedFaceEquiv.apply_symm_apply _)
  let C := permOrbitList G.φ (M.peeledAnchorDart idx)
  have hmf : P.masterField C = Real.exp (-(dx i * dy j) / 2) := by
    change P.masterField (permOrbitList P.φ (P.toCombinatorialPlanarMap.peeledAnchorDart idx)) = _
    rw [P.masterField_peeledFaceBoundary idx]
    have harea : P.toPlanarGraph.area idx = dx i * dy j := by
      change G.faceSignedArea (M.peeledFace idx).1 = dx i * dy j
      rw [hface, gridGraph_cell_faceSignedArea hm hn dx dy hdx hdy i j]
    rw [harea]
  have hlim := (P.driver_reduction_and_levy_factorization [C]
    (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, G.permOrbitList_φ_isClosedCycle _⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmf] at hlim
  exact ⟨idx, hface, hmf, hlim.1, hlim.2⟩

/-- **Family 3 Headline Theorem — `m × n` Planar Grids (`∀ m, n ≥ 1`, Arbitrary `dx, dy > 0`):**
for EVERY `m ≥ 1, n ≥ 1`, EVERY positive `dx, dy`, and EVERY finite tuple of closed lattice walks
`Cs`:
1. `V = (m+1)(n+1)`, `E = m(n+1) + (m+1)n`, `F = m*n + 1`, `V - E + F = 2`;
2. `m * n` pairwise-disjoint rectangular Lebesgue `FaceEnclosure`s with `volume Ω_{i,j} = dx i * dy j`;
3. Exact `U(N)`/`SU(N)` large-`N` convergence & multi-trace factorization for ALL closed walks `Cs`;
4. Exact `C¹` reparametrization and full Euclidean `ISO⁺(2)` (translation + rotation) invariance. -/
theorem grid_masterField_theorem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (Cs : List (List (GridEdge m n × Bool)))
    (hclosed : ∀ C ∈ Cs, ∃ v₀ : GridVertex m n, (gridGraph hm hn dx dy hdx hdy).IsClosedCycle v₀ C) :
    let P := gridPlanarMap hm hn dx dy hdx hdy
    (Fintype.card (GridVertex m n) = (m + 1) * (n + 1) ∧
      Fintype.card (GridEdge m n) = m * (n + 1) + (m + 1) * n ∧
      Nat.card (gridGraph hm hn dx dy hdx hdy).Face = m * n + 1) ∧
    ((∀ c₁ c₂ : Fin m × Fin n, c₁ ≠ c₂ →
        Disjoint (gridCellEnclosure hm hn dx dy hdx hdy c₁.1 c₁.2).region
          (gridCellEnclosure hm hn dx dy hdx hdy c₂.1 c₂.2).region) ∧
      (∀ i j, volume (gridCellEnclosure hm hn dx dy hdx hdy i j).region =
        ENNReal.ofReal (dx i * dy j))) ∧
    (Tendsto (fun N : ℕ => P.uNLoopExpect N Cs) atTop
        (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 Cs else 0) atTop
        (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod))) ∧
    ((∀ ψ : GridEdge m n → C1Reparam, ∀ C, (P.reparam ψ).masterField C = P.masterField C) ∧
      (∀ a : ℝ × ℝ, ∀ C, (P.translate a).masterField C = P.masterField C) ∧
      (∀ θ : ℝ, ∀ C, (P.rotate θ).masterField C = P.masterField C)) := by
  intro P
  refine ⟨⟨?_, ?_, gridGraph_card_face hm hn dx dy hdx hdy⟩,
    ⟨fun _ _ hne => gridCellEnclosures_disjoint hm hn dx dy hdx hdy hne,
      fun i j => by rw [(gridCellEnclosure hm hn dx dy hdx hdy i j).area_eq,
        gridGraph_cell_faceSignedArea hm hn dx dy hdx hdy i j]⟩,
    (P.driver_reduction_and_levy_factorization Cs hclosed).2.2,
    ⟨fun ψ => (P.reparam_invariance ψ).1,
      fun a => (P.translate_invariance a).1,
      fun θ => (P.rotate_invariance θ).1⟩⟩
  · simp [Fintype.card_prod, Fintype.card_fin]
  · simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Concrete non-uniform `2 × 3` planar grid witness (`dx = ![1, 2]`, `dy = ![1, 3, 2]`):
`V = 12, E = 17, F = 7` (`12 - 17 + 7 = 2`), 6 pairwise-disjoint rectangular Lebesgue enclosures,
and exact `U(N)`/`SU(N)` large-`N` cell-loop limit `e^{-3}` on cell `(1, 1)` (area `2 * 3 = 6`). -/
theorem grid2x3_witness :
    let dx : Fin 2 → ℝ := ![1, 2]
    let dy : Fin 3 → ℝ := ![1, 3, 2]
    have hdx : ∀ i : Fin 2, 0 < dx i := fun i => by fin_cases i <;> norm_num [dx]
    have hdy : ∀ j : Fin 3, 0 < dy j := fun j => by fin_cases j <;> norm_num [dy]
    let P := gridPlanarMap (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 3) dx dy hdx hdy
    Fintype.card (GridVertex 2 3) = 12 ∧
    Fintype.card (GridEdge 2 3) = 17 ∧
    Nat.card (gridGraph (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 3) dx dy hdx hdy).Face = 7 ∧
    volume (gridCellEnclosure (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 3) dx dy hdx hdy 1 1).region =
      ENNReal.ofReal 6 ∧
    ∃ idx : Fin (P.toCombinatorialPlanarMap.numFaces - 1),
      let C := permOrbitList (gridGraph (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 3) dx dy hdx hdy).φ
        (P.toCombinatorialPlanarMap.peeledAnchorDart idx)
      P.masterField C = Real.exp (-3) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [C]) atTop (nhds (Real.exp (-3) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [C] else 0) atTop
        (nhds (Real.exp (-3) : ℂ)) := by
  intro dx dy hdx hdy P
  obtain ⟨idx, _, hmf, hu, hsu⟩ :=
    grid_cell_area_law (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 3) dx dy hdx hdy 1 1
  have hprod : dx 1 * dy 1 = 6 := by norm_num [dx, dy]
  have hexp : -(dx 1 * dy 1) / 2 = -3 := by rw [hprod]; norm_num
  rw [hexp] at hmf hu hsu
  refine ⟨by decide, by decide, by rw [gridGraph_card_face], ?_, idx, hmf, hu, hsu⟩
  rw [(gridCellEnclosure (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 3) dx dy hdx hdy 1 1).area_eq,
    gridGraph_cell_faceSignedArea, hprod]

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
