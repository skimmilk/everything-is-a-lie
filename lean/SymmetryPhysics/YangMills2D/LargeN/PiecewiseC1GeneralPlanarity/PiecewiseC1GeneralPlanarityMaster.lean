/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.StarShapedWitnesses
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.OddRosePlanarity
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.PlanarGridMasterField

/-!
# Master Entry Point: Automatic Planarity, 2D Lebesgue Enclosures, and Master-Field Limits for Three Infinite Geometric Families

**Scope (stated up front):** Automatic Jordan–Schoenflies planarity for an arbitrary immersed
piecewise-`C¹` plane loop and Lévy's 2D Yang–Mills master-field theorem for arbitrary finite-length
rectifiable curves (`arXiv:1112.2452`) **remain open**. This directory closes the gap for **three
concrete infinite geometric families in `ℝ²`**, proving automatically (as universal theorems over
each entire infinite family) Euler's formula `|V| - |E| + |F| = 2`, outer-face identification,
positive bounded-face areas, pairwise-disjoint 2D Lebesgue `FaceEnclosure`s
(`frontier Ω_f = faceBoundaryImage f`, `volume Ω_f = ENNReal.ofReal (faceSignedArea f)`), and
exact `U(N)`/`SU(N)` large-`N` Lévy master-field limits:

1. **Family 1 — Arbitrary Star-Shaped Smooth Simple Closed `C¹` Loops (`StarShapedLoop.lean`,
   `StarShapedEnclosure.lean`, `StarShapedWitnesses.lean`):**
   for EVERY positive `2π`-periodic `C¹` radial profile `r : ℝ → ℝ` (`r > 0`), constructs
   `γ_r(s) = (r(2πs) cos(2πs), r(2πs) sin(2πs))` purely as an `ImmersedPiecewiseC1Loop` (zero
   graph or rotation-system input), proves `1 - 1 + 2 = 2`, `FaceEnclosure` for
   `Ω_r = {q | ‖q‖ < r(arg q)}` with `volume Ω_r = ENNReal.ofReal ((1 / 2) ∫₀^{2π} r²)` and
   `0 ∈ Ω_r`, exact `U(N)`/`SU(N)` large-`N` limit `⟨W_{γ_r}⟩_N → exp(-volume(Ω_r) / 2)`, and
   all-`k` Biane/Laguerre winding limits `⟨W_{γ_r^k}⟩_N → bianeMoment k (volume Ω_r)` (including
   explicit `k = 1, 2, 3` formulas `e^{-t/2}`, `e^{-t}(1 - t)`, `e^{-3t/2}(1 - 3t + (3/2) t²)`),
   instantiated on general ellipses (`area = π a b`, concrete `a = 2, b = 1`) and the wavy 3-fold
   deformed star `r(θ) = 2 + cos(3θ)` (`area = 9π / 2`).
2. **Family 2 — Arbitrary `m`-Petal Smooth Transverse Bouquets and Odd Rose Loops (`BouquetBase.lean`,
   `BouquetGraph.lean`, `OddRoseLoop.lean`, `OddRosePlanarity.lean`):**
   - For EVERY odd `m = 2k + 1 ≥ 1` and EVERY positive petal-area vector `A : Fin (2k + 1) → ℝ`:
     constructs the `(2k + 1)`-petal rose purely as a corner-free `ImmersedPiecewiseC1Loop`
     (zero graph or rotation-system input), derives `V = 1, E = 2k + 1, F = 2k + 2`
     (`1 - (2k + 1) + (2k + 2) = 2`), `2k + 1` pairwise-disjoint polar `FaceEnclosure`s, and
     `⟨W_γ⟩_N → exp(-(∑ j, A j) / 2)` for both `U(N)` and `SU(N)` (concrete `m = 3` clover witness).
   - For EVERY `m ≥ 1` (both odd and even) and EVERY positive `A : Fin m → ℝ`: constructs the
     `m`-petal transverse polar bouquet purely as a geometric plane graph
     `EmbeddedPiecewiseC1Graph` (tangent-angle rotation system derived automatically from
     `Complex.arg`), proves `1 - m + (m + 1) = 2`, `m` pairwise-disjoint polar `FaceEnclosure`s,
     and `⟨W_γ⟩_N → exp(-(∑ j, A j) / 2)` for both `U(N)` and `SU(N)` (concrete `m = 4` four-leaf
     witness).
   - **Combinatorial parity obstruction (`even_bouquet_antipodal_split`):** for even `m = 2q` with
     `q ≥ 2`, on `2m` cyclically ordered rays partitioned into `m` consecutive sector pairs
     `{2j, 2j + 1}`, the antipodal half-turn `r ↦ (r + m) mod 2m` pairs sector `j` exclusively with
     sector `(j + q) mod m`, so every straight-through orbit has size `2 < m` and cannot visit all
     `m` sectors in one cycle (proved in Lean below as `even_bouquet_antipodal_split`; the full
     topological reduction of an arbitrary corner-free immersed curve in disjoint sectors to this
     cyclic ray-order model is not formalized here). For `m = 2`, see `WitnessFigureEight.lean`.
3. **Family 3 — Arbitrary `m × n` Rectangular Piecewise-`C¹` Planar Grids (`PlanarGridBase.lean`,
   `PlanarGrid.lean`, `PlanarGridMasterField.lean`):**
   for EVERY `m, n ≥ 1` and EVERY positive `dx : Fin m → ℝ`, `dy : Fin n → ℝ`, constructs the
   `m × n` grid purely as a geometric plane graph `EmbeddedPiecewiseC1Graph` (not a single immersed
   loop, since boundary vertices have odd degree `3` whenever `m ≥ 2` or `n ≥ 2`), proves
   automatically `(m + 1)(n + 1) - (m(n + 1) + (m + 1)n) + (m n + 1) = 2`, `m * n` pairwise-disjoint
   rectangular Lebesgue `FaceEnclosure`s with `volume Ω_{i,j} = ENNReal.ofReal (dx i * dy j)`,
   exact `U(N)`/`SU(N)` large-`N` limits and multi-trace factorization for ALL closed lattice walks,
   single-cell area laws `exp(-(dx i * dy j) / 2)`, and exact `ISO⁺(2)` + `C¹`-reparametrization
   invariance (concrete non-uniform `2 × 3` witness).
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-- **Combinatorial Parity Obstruction for Even `m = 2q` (`q ≥ 2`):**
on `2m = 4q` cyclically ordered rays partitioned into `m` consecutive sector pairs `{2j, 2j + 1}`,
let `sectorSwap(r)` swap the two endpoints of the sector containing `r`, and let
`antipodal(r) = (r + m) mod 2m` be the half-turn. Then `step := antipodal ∘ sectorSwap` maps sector
`j` to sector `(j + q) mod m`, has period `2` on sectors (`(step^[n] 0) / 2 ∈ {0, q}` for all `n`),
and never reaches sector `1` when `q ≥ 2`. -/
theorem even_bouquet_antipodal_split (q : ℕ) (hq : 2 ≤ q) :
    let m := 2 * q
    let sectorSwap : ℕ → ℕ := fun r => if r % 2 = 0 then r + 1 else r - 1
    let step : ℕ → ℕ := fun r => (sectorSwap r + m) % (2 * m)
    (∀ r < 2 * m, step r / 2 = (r / 2 + q) % m) ∧
    (∀ n : ℕ, (step^[n] 0) / 2 = 0 ∨ (step^[n] 0) / 2 = q) ∧
    (∀ n : ℕ, (step^[n] 0) / 2 ≠ 1) := by
  intro m sectorSwap step
  have hstep_div : ∀ r < 2 * m, step r / 2 = (r / 2 + q) % m := by
    intro r hr
    dsimp only [step, sectorSwap, m]
    by_cases h0 : r % 2 = 0
    · rw [if_pos h0]
      have hlt_or : r + 1 + 2 * q < 2 * (2 * q) ∨ 2 * (2 * q) ≤ r + 1 + 2 * q := lt_or_ge _ _
      rcases hlt_or with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show r + 1 + 2 * q = (r + 1 - 2 * q) + 2 * (2 * q) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show r / 2 + q = (r / 2 - q) + 2 * q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · rw [if_neg h0]
      have hlt_or : r - 1 + 2 * q < 2 * (2 * q) ∨ 2 * (2 * q) ≤ r - 1 + 2 * q := lt_or_ge _ _
      rcases hlt_or with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show r - 1 + 2 * q = (r - 1 - 2 * q) + 2 * (2 * q) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show r / 2 + q = (r / 2 - q) + 2 * q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  have hlt_iter : ∀ n : ℕ, step^[n] 0 < 2 * m := fun n => by
    cases n with
    | zero => simp only [Function.iterate_zero, id_eq, m]; omega
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact Nat.mod_lt _ (by dsimp only [m]; omega)
  have horb : ∀ n : ℕ, (step^[n] 0) / 2 = 0 ∨ (step^[n] 0) / 2 = q := fun n => by
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep_div _ (hlt_iter n)]
      rcases ih with h0 | hq'
      · right; rw [h0, zero_add, Nat.mod_eq_of_lt (by dsimp only [m]; omega)]
      · left; rw [hq', show q + q = m by dsimp only [m]; ring, Nat.mod_self]
  refine ⟨hstep_div, horb, fun n => ?_⟩
  rcases horb n with h0 | hq' <;> omega

/-- **Unified Master Theorem for Automatic Planarity, 2D Lebesgue Enclosures, and Master-Field
Limits on Three Infinite Geometric Families in `ℝ²`:**
1. Arbitrary star-shaped positive `2π`-periodic `C¹` loops `γ_r` (with `1 - 1 + 2 = 2`, open
   Lebesgue `FaceEnclosure`, `e^{-A_r / 2}`, all-`k` Biane winding limits including `k = 3`, and
   concrete ellipse `a = 2, b = 1` and wavy star `2 + cos(3θ)` witnesses);
2. Arbitrary `m`-petal bouquets for all `m ≥ 1` (`EmbeddedPiecewiseC1Graph`, concrete `m = 4`
   four-leaf witness) and corner-free odd `(2k + 1)`-petal immersed rose loops for all `k : ℕ`
   (`ImmersedPiecewiseC1Loop`, concrete `m = 3` clover witness), with `1 - m + (m + 1) = 2`,
   disjoint polar `FaceEnclosure`s, and `U(N)`/`SU(N)` limits `e^{-(∑ A_j) / 2}`;
3. Arbitrary `m × n` rectangular planar grids for all `m, n ≥ 1`
   (`(m+1)(n+1) - (m(n+1)+(m+1)n) + (mn+1) = 2`, `m * n` disjoint rectangular `FaceEnclosure`s,
   all-walk `U(N)`/`SU(N)` limits, `ISO⁺(2)` + `C¹` reparametrization invariance, and concrete
   `2 × 3` witness). -/
theorem yang_mills_2d_piecewise_c1_general_planarity_master :
    -- (1) Family 1: Arbitrary star-shaped C¹ loops + all-k Biane/Laguerre windings + concrete witnesses
    (∀ p : StarShapedRadialProfile,
      let γ := p.toImmersedLoop
      let P := p.toPlanarMap
      ((0 : ℝ), (0 : ℝ)) ∈ p.toFaceEnclosure.region ∧
      volume p.toFaceEnclosure.region = ENNReal.ofReal p.area ∧
      P.masterField γ.canonicalWalk = Real.exp (-p.area / 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds (Real.exp (-p.area / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
        atTop (nhds (Real.exp (-p.area / 2) : ℂ)) ∧
      (∀ k : ℕ,
        P.masterField (p.kWindingWalk k) = bianeMoment k p.area ∧
        Tendsto (fun N : ℕ => P.uNLoopExpect N [p.kWindingWalk k]) atTop
          (nhds (bianeMoment k p.area : ℂ)) ∧
        Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [p.kWindingWalk k] else 0)
          atTop (nhds (bianeMoment k p.area : ℂ)))) ∧
    ((∀ a b : ℝ, (ha : 0 < a) → (hb : 0 < b) → (ellipseRadialProfile a b ha hb).area = Real.pi * a * b) ∧
      wavyStarRadialProfile.area = 9 * Real.pi / 2) ∧
    -- (2a) Family 2A: All m ≥ 1 transverse polar bouquets (arbitrary A : Fin m → ℝ > 0)
    (∀ (m : ℕ) (hm : 1 ≤ m) (A : Fin m → ℝ) (hA : ∀ j, 0 < A j),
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
        (nhds (Real.exp (-(∑ j : Fin m, A j) / 2) : ℂ))) ∧
    -- (2b) Family 2B: All odd m = 2k + 1 corner-free immersed rose loops
    (∀ (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j),
      let γ := oddRoseImmersedLoop k A hA
      let P := oddRosePlanarMap k A hA
      (∀ i₁ i₂ : γ.Edge, i₁ ≠ i₂ →
        Disjoint (oddRoseFaceEnclosure k A hA i₁).region (oddRoseFaceEnclosure k A hA i₂).region) ∧
      P.masterField γ.canonicalWalk = Real.exp (-(∑ j : Fin (2 * k + 1), A j) / 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds (Real.exp (-(∑ j : Fin (2 * k + 1), A j) / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0) atTop
        (nhds (Real.exp (-(∑ j : Fin (2 * k + 1), A j) / 2) : ℂ))) ∧
    -- (3) Family 3: All m × n planar grids (m, n ≥ 1, arbitrary dx, dy > 0) + all closed lattice walks
    (∀ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
        (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
        (Cs : List (List (GridEdge m n × Bool))),
      (∀ C ∈ Cs, ∃ v₀ : GridVertex m n, (gridGraph hm hn dx dy hdx hdy).IsClosedCycle v₀ C) →
      let P := gridPlanarMap hm hn dx dy hdx hdy
      (∀ c₁ c₂ : Fin m × Fin n, c₁ ≠ c₂ →
        Disjoint (gridCellEnclosure hm hn dx dy hdx hdy c₁.1 c₁.2).region
          (gridCellEnclosure hm hn dx dy hdx hdy c₂.1 c₂.2).region) ∧
      (∀ i j, volume (gridCellEnclosure hm hn dx dy hdx hdy i j).region =
        ENNReal.ofReal (dx i * dy j)) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N Cs) atTop
        (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 Cs else 0) atTop
        (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod)) ∧
      (∀ ψ : GridEdge m n → C1Reparam, ∀ C, (P.reparam ψ).masterField C = P.masterField C) ∧
      (∀ a : ℝ × ℝ, ∀ C, (P.translate a).masterField C = P.masterField C) ∧
      (∀ θ : ℝ, ∀ C, (P.rotate θ).masterField C = P.masterField C)) := by
  refine ⟨?_, ⟨fun a b ha hb => ellipseRadialProfile_area a b ha hb, wavyStarRadialProfile_area⟩,
    fun m hm A hA => bouquet_masterField_limit m hm A hA, ?_, ?_⟩
  · intro p
    obtain ⟨⟨_, h0, hvol⟩, ⟨hmf, hu, hsu⟩, _⟩ := p.masterField_limit
    exact ⟨h0, hvol, hmf, hu, hsu, fun k => p.kWinding_masterField_limit k⟩
  · intro k A hA
    obtain ⟨hdisj, _, hmf, hu, hsu⟩ := oddRose_masterField_limit k A hA
    exact ⟨hdisj, hmf, hu, hsu⟩
  · intro m n hm hn dx dy hdx hdy Cs hclosed
    obtain ⟨_, ⟨hdisj, hvol⟩, ⟨hu, hsu⟩, ⟨hrep, htr, hrot⟩⟩ :=
      grid_masterField_theorem hm hn dx dy hdx hdy Cs hclosed
    exact ⟨hdisj, hvol, hu, hsu, hrep, htr, hrot⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
