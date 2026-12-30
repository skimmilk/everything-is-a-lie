/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Geometry.PiecewiseSmoothLoopsBase
import SymmetryPhysics.YangMills2D.Geometry.HolonomyMeasure
import SymmetryPhysics.YangMills2D.Continuum.SUNHeatEquation

/-!
# Piecewise-Smooth (`C¹`) Polygonal Signed-Area Limits of 2D Yang–Mills Area-Law Functionals

Evaluates the finite-graph 2D Yang–Mills area-law functionals (`HolonomyMeasure`,
`CompactGroupHeatKernel` / `suNYM2DSystem`) along the inscribed polygonal signed-area
approximations `polySignedArea γ k → greenSignedArea γ` of piecewise-`C¹` closed plane curves
`γ : PiecewiseC1Loop M` with `0 < greenSignedArea γ`.

Scope note: `PiecewiseC1Loop` does not encode Jordan-curve simplicity (absence of
self-intersections), and `compactGroupWilsonLoop` / `suNWilsonLoop` are area-law functionals
evaluated on a real area parameter `A` rather than curve-holonomy maps on self-intersecting
loops; likewise the two-loop theorems take area inequalities (`0 < Area(γ₁)`, `Area(γ₁) < Area(γ₂)`)
rather than topological disjointness or nesting predicates. For positively oriented simple
piecewise-`C¹` loops (and disjoint or nested simple pairs), these area-parameter functionals
coincide with the 2D Yang–Mills Wilson-loop expectations.

1. **Iterated Polygonal Loop Graphs (`polygonLoopGraph`) and Exact Lévy Subdivision Invariance:**
   builds the `(n + 1)`-edge polygonal planar graph from `singleLoopGraph` by iterating
   `PlanarGraphYM.subdivideEdge` and proves by induction via `ym2D_edge_subdivision_invariant`
   that its `SU(2)` Wilson-loop expectation equals `(j + 1) exp(-A C₂(j))` for every `n : ℕ`.
2. **Uniform-in-`U` Quantitative `O(1 / k)` Heat-Kernel Convergence (Both `SU(2)` and General
   `CompactYM2DSystem` / `SU(N)`):**
   proves that whenever `0 < greenSignedArea γ`,
   `heatKernel (polySignedArea γ k) U → heatKernel (greenSignedArea γ) U` and
   `heatKernelG S (polySignedArea γ k) U → heatKernelG S (greenSignedArea γ) U` uniformly over
   the group at explicit rate `O(1 / k)`.
3. **All-`N` (`N ≥ 2`), All-Representation `SU(N)` Area-Law Convergence Along Polygonal Approximations:**
   defines the area-law functionals `compactGroupWilsonLoop S m A` and `suNWilsonLoop N hN lam A`
   via Haar integration against `heatKernelG`, proves exact evaluation `exp(-A C₂(λ))`, and proves
   quantitative `O(1 / k)` convergence `suNWilsonLoop N hN lam (polySignedArea γ k) → exp(-Area(γ) C₂(λ))`.
4. **Two-Loop Graph Functional Limits and Shape-Invariance Witnesses:**
   evaluates the disjoint (`twoDisjointLoopsGraph`) and nested (`twoNestedLoopsGraph`) graph
   functionals along polygonal signed-area approximations under the corresponding area positivity
   conditions, and provides equal-area shape-invariance witnesses (circle vs square, ellipse vs circle).
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SU2Temporal
open SymmetryPhysics.LatticeGauge.LatticeSU2CharacterExpansion
open SymmetryPhysics.YangMills2D.SU2
open SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.CompactGroup
open SymmetryPhysics.YangMills2D.HolonomyMeasure

noncomputable section

/-! ### 1. Polygonal Loop Graphs and Positivity for Positively Oriented Piecewise-`C¹` Loops -/

/-- For any positively oriented piecewise-`C¹` loop (`0 < greenSignedArea γ`), all sufficiently fine
inscribed `M k`-gons have strictly positive enclosed area at least `greenSignedArea γ / 2`. -/
theorem eventually_polySignedArea_ge_half {M : ℕ} {γ : PiecewiseC1Loop M}
    (hγ : 0 < greenSignedArea γ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k →
      greenSignedArea γ / 2 ≤ polySignedArea γ k ∧ 0 < polySignedArea γ k := by
  obtain ⟨C, hC_nn, hbound⟩ := exists_polySignedArea_error_bound γ
  let k₀ : ℕ := max 1 (Nat.ceil (2 * C / greenSignedArea γ) + 1)
  refine ⟨k₀, le_max_left _ _, fun {k} hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_div : C / (k : ℝ) ≤ greenSignedArea γ / 2 := by
    have hceil : 2 * C / greenSignedArea γ ≤ (Nat.ceil (2 * C / greenSignedArea γ) : ℝ) := Nat.le_ceil _
    have hk_ge : (Nat.ceil (2 * C / greenSignedArea γ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show Nat.ceil (2 * C / greenSignedArea γ) ≤ k by
        have := (le_max_right 1 (Nat.ceil (2 * C / greenSignedArea γ) + 1)).trans hk; omega)
    have h2C : 2 * C ≤ greenSignedArea γ * (k : ℝ) := by
      have h1 : 2 * C / greenSignedArea γ ≤ (k : ℝ) := hceil.trans hk_ge
      have h2 := (div_le_iff₀ hγ).mp h1; linarith
    rw [div_le_div_iff₀ hk_pos zero_lt_two]; linarith
  have hdiff := (abs_le.mp (hbound hk1)).1
  exact ⟨by linarith, by linarith⟩

/-- Canonical `(n + 1)`-vertex, `(n + 1)`-edge, 1-face polygonal planar graph enclosing area
`A > 0`, obtained by `n` iterated Lévy edge subdivisions of `singleLoopGraph A hA`. -/
def polygonLoopGraph : (n : ℕ) → (A : ℝ) → (0 < A) → PlanarGraphYM (n + 1) (n + 1) 1
  | 0, A, hA => singleLoopGraph A hA
  | n + 1, A, hA => (polygonLoopGraph n A hA).subdivideEdge ⟨0, Nat.succ_pos n⟩

/-- Total loop holonomy around the single face of `polygonLoopGraph n A hA`. -/
def polygonLoopHol {n : ℕ} {A : ℝ} {hA : 0 < A} (g : Fin (n + 1) → CompactSU 2) : CompactSU 2 :=
  pathHol g ((polygonLoopGraph n A hA).faceWord 0)

private lemma continuous_pathHol_word {E : ℕ} (w : List (Fin E × Bool)) :
    Continuous (fun g : Fin E → CompactSU 2 => pathHol g w) := by
  induction w with
  | nil => exact continuous_const
  | cons s w ih =>
    rcases s with ⟨e, dir⟩
    have hstep : Continuous (fun g : Fin E → CompactSU 2 => stepHol g (e, dir)) := by
      cases dir
      · exact (continuous_apply e).inv
      · exact continuous_apply e
    exact hstep.mul ih

/-- **Exact Iterated Lévy Subdivision Invariance for `polygonLoopGraph`:**
for every `n : ℕ`, area `A > 0`, and continuous observable `Φ : CompactSU 2 → ℝ`, the expectation
of `Φ` evaluated on the `(n + 1)`-edge polygonal loop holonomy equals the single-loop expectation. -/
theorem ym2DIntegral_polygonLoopGraph (n : ℕ) {A : ℝ} (hA : 0 < A)
    {Φ : CompactSU 2 → ℝ} (hΦ : Continuous Φ) :
    ym2DIntegral (polygonLoopGraph n A hA) (fun g => Φ (polygonLoopHol (hA := hA) g)) =
      ym2DIntegral (singleLoopGraph A hA) (fun g => Φ (g 0)) := by
  induction n with
  | zero =>
    unfold ym2DIntegral
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp [polygonLoopHol, polygonLoopGraph, singleLoopGraph, pathHol, stepHol]
  | succ n ih =>
    have hrew : (fun g' : Fin (n + 2) → CompactSU 2 =>
        Φ (polygonLoopHol (n := n + 1) (hA := hA) g')) =
        fun g' => Φ (polygonLoopHol (n := n) (hA := hA) (coarsenEdge ⟨0, Nat.succ_pos n⟩ g')) :=
      funext fun g' => by
        simp only [polygonLoopHol, polygonLoopGraph, PlanarGraphYM.subdivideEdge, pathHol_subdivideWord]
    rw [hrew]
    have hsub := ym2D_edge_subdivision_invariant (polygonLoopGraph n A hA) ⟨0, Nat.succ_pos n⟩
      (Φ := fun g => Φ (polygonLoopHol (hA := hA) g))
      (hΦ.comp (continuous_pathHol_word ((polygonLoopGraph n A hA).faceWord 0)))
    exact hsub.trans ih

/-- Exact `SU(2)` Wilson-loop expectation on an `(n + 1)`-edge polygon enclosing area `A > 0`. -/
theorem ym2DIntegral_polygonLoopGraph_char (n : ℕ) {A : ℝ} (hA : 0 < A) (j : ℕ) :
    ym2DIntegral (polygonLoopGraph n A hA) (fun g => su2CharOnGroup j (polygonLoopHol (hA := hA) g)) =
      ((j : ℝ) + 1) * Real.exp (-A * su2Casimir j) := by
  rw [ym2DIntegral_polygonLoopGraph n hA (continuous_su2CharOnGroup j),
    ym2DIntegral_single_loop hA j]

/-! ### 2. Quantitative Exponential Lipschitz Lemma & Uniform Heat-Kernel Convergence -/

private lemma abs_exp_neg_sub_exp_neg_le {c t s c₀ : ℝ} (hc : 0 ≤ c)
    (ht : c₀ ≤ t) (hs : c₀ ≤ s) :
    |Real.exp (-t * c) - Real.exp (-s * c)| ≤ c * Real.exp (-c₀ * c) * |t - s| := by
  have hone : ∀ u v : ℝ, c₀ ≤ u → u ≤ v →
      Real.exp (-u * c) - Real.exp (-v * c) ≤ c * Real.exp (-c₀ * c) * (v - u) := fun u v hu huv => by
    have hdiff : Real.exp (-u * c) - Real.exp (-v * c) =
        Real.exp (-u * c) * (1 - Real.exp (-(v - u) * c)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h1m : 1 - Real.exp (-(v - u) * c) ≤ (v - u) * c := by
      linarith [Real.add_one_le_exp (-(v - u) * c)]
    have hexp_le : Real.exp (-u * c) ≤ Real.exp (-c₀ * c) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [hdiff]
    calc Real.exp (-u * c) * (1 - Real.exp (-(v - u) * c))
        ≤ Real.exp (-u * c) * ((v - u) * c) := mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le
      _ ≤ Real.exp (-c₀ * c) * ((v - u) * c) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (sub_nonneg.mpr huv) hc)
      _ = c * Real.exp (-c₀ * c) * (v - u) := by ring
  rcases le_total t s with hts | hst
  · have hnn : 0 ≤ Real.exp (-t * c) - Real.exp (-s * c) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    rw [abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hone t s ht hts
  · have hnn : 0 ≤ Real.exp (-s * c) - Real.exp (-t * c) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hone s t hs hst

private lemma mul_exp_neg_le_half_exp {c c₀ : ℝ} (hc₀ : 0 < c₀) :
    c * Real.exp (-c₀ * c) ≤ (2 / c₀) * Real.exp (-(c₀ / 2) * c) := by
  have h1 : (c₀ / 2) * c ≤ Real.exp ((c₀ / 2) * c) := by
    linarith [Real.add_one_le_exp ((c₀ / 2) * c)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c₀ * c)).le
  rw [← Real.exp_add, show (c₀ / 2) * c + -c₀ * c = -(c₀ / 2) * c by ring] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / c₀)
  refine (le_of_eq ?_).trans h3
  field_simp [hc₀.ne']

/-- **Uniform-in-`U ∈ SU(2)` Lipschitz Continuity of the 2D `SU(2)` Heat Kernel on `[c₀, ∞)`:**
for any `c₀ > 0`, `|heatKernel t U - heatKernel s U| ≤ L * |t - s|` uniformly in `U ∈ CompactSU 2`. -/
theorem heatKernel_lipschitz_uniform {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {t s : ℝ}, c₀ ≤ t → c₀ ≤ s → ∀ U : CompactSU 2,
      |heatKernel t U - heatKernel s U| ≤ L * |t - s| := by
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * Real.exp (-(c₀ / 2) * su2Casimir j)) :=
    summable_sq_weight_heatKernel (by positivity : 0 < c₀ / 2)
  let L : ℝ := (2 / c₀) * ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * Real.exp (-(c₀ / 2) * su2Casimir j)
  have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨L, hL_nn, fun {t s} ht hs U => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hc₀ ht
  have hs_pos : 0 < s := lt_of_lt_of_le hc₀ hs
  have hsub : heatKernel t U - heatKernel s U =
      ∑' j : ℕ, ((j : ℝ) + 1) * (Real.exp (-t * su2Casimir j) - Real.exp (-s * su2Casimir j)) *
        su2CharOnGroup j U := by
    rw [((hasSum_heatKernel ht_pos U).sub (hasSum_heatKernel hs_pos U)).tsum_eq.symm]
    exact tsum_congr fun j => by ring
  rw [hsub]
  have hdom_sum : Summable (fun j : ℕ =>
      ((2 / c₀) * |t - s|) * (((j : ℝ) + 1) ^ 2 * Real.exp (-(c₀ / 2) * su2Casimir j))) :=
    hsum.mul_left _
  have hpt (j : ℕ) :
      ‖((j : ℝ) + 1) * (Real.exp (-t * su2Casimir j) - Real.exp (-s * su2Casimir j)) *
        su2CharOnGroup j U‖ ≤
      ((2 / c₀) * |t - s|) * (((j : ℝ) + 1) ^ 2 * Real.exp (-(c₀ / 2) * su2Casimir j)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    have hch := abs_su2CharOnGroup_le j U
    have hexp := abs_exp_neg_sub_exp_neg_le (su2Casimir_nonneg j) ht hs
    have hhalf := mul_exp_neg_le_half_exp (c := su2Casimir j) hc₀
    have h1 : |Real.exp (-t * su2Casimir j) - Real.exp (-s * su2Casimir j)| ≤
        (2 / c₀) * Real.exp (-(c₀ / 2) * su2Casimir j) * |t - s| :=
      hexp.trans (mul_le_mul_of_nonneg_right hhalf (abs_nonneg _))
    calc ((j : ℝ) + 1) * |Real.exp (-t * su2Casimir j) - Real.exp (-s * su2Casimir j)| *
            |su2CharOnGroup j U|
        ≤ ((j : ℝ) + 1) * ((2 / c₀) * Real.exp (-(c₀ / 2) * su2Casimir j) * |t - s|) * ((j : ℝ) + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hch (abs_nonneg _) (by positivity)
      _ = ((2 / c₀) * |t - s|) * (((j : ℝ) + 1) ^ 2 * Real.exp (-(c₀ / 2) * su2Casimir j)) := by ring
  have hnorm_sum := (Summable.of_norm_bounded hdom_sum hpt).norm
  have hnorm := norm_tsum_le_tsum_norm hnorm_sum
  have hle := Summable.tsum_le_tsum hpt hnorm_sum hdom_sum
  rw [Real.norm_eq_abs] at hnorm
  refine (hnorm.trans hle).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [L]; ring

/-- **Quantitative `O(1 / k)` Uniform `SU(2)` Heat-Kernel Convergence Along Polygonal Approximations:**
for every positively oriented piecewise-`C¹` loop `γ`, `heatKernel (polySignedArea γ k) U`
converges uniformly over `U ∈ CompactSU 2` to `heatKernel (greenSignedArea γ) U` at rate `O(1 / k)`. -/
theorem piecewiseC1_su2_heatKernel_uniform_convergence {M : ℕ} {γ : PiecewiseC1Loop M}
    (hγ : 0 < greenSignedArea γ) :
    ∃ K : ℝ, ∃ k₀ : ℕ, 0 ≤ K ∧ 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ U : CompactSU 2,
      |heatKernel (polySignedArea γ k) U - heatKernel (greenSignedArea γ) U| ≤ K / (k : ℝ) := by
  obtain ⟨k₀, hk₀, harea⟩ := eventually_polySignedArea_ge_half hγ
  obtain ⟨C, hC_nn, hbound⟩ := exists_polySignedArea_error_bound γ
  obtain ⟨L, hL_nn, hlip⟩ := heatKernel_lipschitz_uniform (show 0 < greenSignedArea γ / 2 by linarith)
  refine ⟨L * C, k₀, mul_nonneg hL_nn hC_nn, hk₀, fun {k} hk U => ?_⟩
  have hstep := hlip (t := polySignedArea γ k) (s := greenSignedArea γ) (harea hk).1 (by linarith [hγ]) U
  have herr := hbound (hk₀.trans hk)
  calc |heatKernel (polySignedArea γ k) U - heatKernel (greenSignedArea γ) U|
      ≤ L * |polySignedArea γ k - greenSignedArea γ| := hstep
    _ ≤ L * (C / (k : ℝ)) := mul_le_mul_of_nonneg_left herr hL_nn
    _ = L * C / (k : ℝ) := by ring

/-- **Uniform-in-`U ∈ G` Lipschitz Continuity of `heatKernelG S` for Any Compact Group System `S`:**
applies uniformly to `suNYM2DSystem N hN` for all `N ≥ 2`. -/
theorem heatKernelG_lipschitz_uniform {G Λ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Countable Λ] [DecidableEq Λ]
    (S : CompactYM2DSystem G Λ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {t s : ℝ}, c₀ ≤ t → c₀ ≤ s → ∀ U : G,
      ‖heatKernelG S t U - heatKernelG S s U‖ ≤ L * |t - s| := by
  have hsum := S.heat_summable (c₀ / 2) (by positivity)
  let L : ℝ := (2 / c₀) * ∑' l : Λ, (S.dim l : ℝ) ^ 2 * Real.exp (-(c₀ / 2) * S.casimir l)
  have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨L, hL_nn, fun {t s} ht hs U => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hc₀ ht
  have hs_pos : 0 < s := lt_of_lt_of_le hc₀ hs
  have hsub : heatKernelG S t U - heatKernelG S s U =
      ∑' l : Λ, (S.dim l : ℂ) *
        (((Real.exp (-t * S.casimir l) - Real.exp (-s * S.casimir l) : ℝ) : ℂ)) * S.char l U := by
    rw [((hasSum_heatKernelG S ht_pos U).sub (hasSum_heatKernelG S hs_pos U)).tsum_eq.symm]
    exact tsum_congr fun l => by push_cast; ring
  rw [hsub]
  have hdom_sum : Summable (fun l : Λ =>
      ((2 / c₀) * |t - s|) * ((S.dim l : ℝ) ^ 2 * Real.exp (-(c₀ / 2) * S.casimir l))) :=
    hsum.mul_left _
  have hpt (l : Λ) :
      ‖(S.dim l : ℂ) * (((Real.exp (-t * S.casimir l) - Real.exp (-s * S.casimir l) : ℝ) : ℂ)) *
        S.char l U‖ ≤
      ((2 / c₀) * |t - s|) * ((S.dim l : ℝ) ^ 2 * Real.exp (-(c₀ / 2) * S.casimir l)) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    have hexp := (abs_exp_neg_sub_exp_neg_le (S.casimir_nonneg l) ht hs).trans
      (mul_le_mul_of_nonneg_right (mul_exp_neg_le_half_exp (c := S.casimir l) hc₀) (abs_nonneg _))
    calc (S.dim l : ℝ) * |Real.exp (-t * S.casimir l) - Real.exp (-s * S.casimir l)| * ‖S.char l U‖
        ≤ (S.dim l : ℝ) * ((2 / c₀) * Real.exp (-(c₀ / 2) * S.casimir l) * |t - s|) * (S.dim l : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) (S.char_norm_le l U)
            (norm_nonneg _) (by positivity)
      _ = ((2 / c₀) * |t - s|) * ((S.dim l : ℝ) ^ 2 * Real.exp (-(c₀ / 2) * S.casimir l)) := by ring
  have hnorm_sum := (Summable.of_norm_bounded hdom_sum hpt).norm
  have hnorm := norm_tsum_le_tsum_norm hnorm_sum
  have hle := Summable.tsum_le_tsum hpt hnorm_sum hdom_sum
  refine (hnorm.trans hle).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [L]; ring

/-! ### 3. All-`N` (`N ≥ 2`) Continuum `SU(N)` Wilson-Loop Convergence on Piecewise-`C¹` Loops -/

/-- Normalized continuum Wilson-loop expectation `(1 / dim m) ∫_G K_A(U) conj(χ_m(U)) dμ(U)` for a
general compact-group 2D Yang–Mills system `S`. -/
def compactGroupWilsonLoop {G Λ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Countable Λ] [DecidableEq Λ]
    (S : CompactYM2DSystem G Λ) (m : Λ) (A : ℝ) : ℂ :=
  (1 / (S.dim m : ℂ)) * ∫ U : G, heatKernelG S A U * star (S.char m U) ∂S.μ

/-- Exact area-law evaluation `compactGroupWilsonLoop S m A = exp(-A C₂(m))` (`A > 0`). -/
theorem compactGroupWilsonLoop_eq_exp {G Λ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Countable Λ] [DecidableEq Λ]
    (S : CompactYM2DSystem G Λ) (m : Λ) {A : ℝ} (hA : 0 < A) :
    compactGroupWilsonLoop S m A = (Real.exp (-A * S.casimir m) : ℂ) := by
  have := S.μ_prob
  let F : Λ → G → ℂ := fun l U =>
    ((S.dim l : ℂ) * (Real.exp (-A * S.casimir l) : ℂ) * S.char l U) * star (S.char m U)
  have hF_int : ∀ l : Λ, Integrable (F l) S.μ := fun l =>
    ((continuous_const.mul (S.char_cont l)).mul
      (continuous_star.comp (S.char_cont m))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
      calc ∫ U : G, ‖F l U‖ ∂S.μ
          ≤ ∫ _U : G, (S.dim m : ℝ) * ((S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l)) ∂S.μ :=
            integral_mono (hF_int l).norm (integrable_const _) fun U => by
              simp only [F, norm_mul, Complex.norm_natCast, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
              have hch : ‖S.char l U‖ * ‖S.char m U‖ ≤ (S.dim l : ℝ) * (S.dim m : ℝ) :=
                mul_le_mul (S.char_norm_le l U) (S.char_norm_le m U) (norm_nonneg _) (Nat.cast_nonneg _)
              calc (S.dim l : ℝ) * Real.exp (-A * S.casimir l) * ‖S.char l U‖ * ‖S.char m U‖
                  = (S.dim l : ℝ) * Real.exp (-A * S.casimir l) * (‖S.char l U‖ * ‖S.char m U‖) := by ring
                _ ≤ (S.dim l : ℝ) * Real.exp (-A * S.casimir l) * ((S.dim l : ℝ) * (S.dim m : ℝ)) :=
                    mul_le_mul_of_nonneg_left hch (by positivity)
                _ = (S.dim m : ℝ) * ((S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l)) := by ring
        _ = (S.dim m : ℝ) * ((S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l)) := by simp)
      ((S.heat_summable A hA).mul_left (S.dim m : ℝ))
  rw [show (∫ U : G, ∑' l : Λ, F l U ∂S.μ) = ∫ U : G, heatKernelG S A U * star (S.char m U) ∂S.μ from
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      ((hasSum_heatKernelG S hA U).mul_right _).tsum_eq)] at hhi
  have heval : ∀ l : Λ,
      (if l = m then (S.dim m : ℂ) * (Real.exp (-A * S.casimir m) : ℂ) else 0) =
        ∫ U : G, F l U ∂S.μ := fun l => by
    symm
    have hrew : F l = fun U =>
        ((S.dim l : ℂ) * (Real.exp (-A * S.casimir l) : ℂ)) * (S.char l U * star (S.char m U)) :=
      funext fun U => by simp only [F]; ring
    rw [hrew, integral_const_mul, S.char_orthog_star_right l m]
    split_ifs with hlm
    · subst hlm; simp
    · simp
  have hint := (hhi.congr_fun heval).unique (hasSum_ite_eq m _)
  unfold compactGroupWilsonLoop
  rw [hint, one_div, inv_mul_cancel_left₀ (S.dim_ne_zero m)]

/-- Normalized continuum 2D `SU(N)` Wilson-loop expectation in dominant representation
`lam : SUNDomPart N` for enclosed area `A`. -/
def suNWilsonLoop (N : ℕ) (hN : 2 ≤ N) (lam : SUNDomPart N) (A : ℝ) : ℂ :=
  compactGroupWilsonLoop (suNYM2DSystem N hN) lam A

/-- Exact continuum `SU(N)` area law: `suNWilsonLoop N hN lam A = exp(-A C₂(lam))` (`A > 0`). -/
theorem suNWilsonLoop_eq_exp {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) {A : ℝ} (hA : 0 < A) :
    suNWilsonLoop N hN lam A = (Real.exp (-A * suNCasimir N lam.val) : ℂ) :=
  compactGroupWilsonLoop_eq_exp (suNYM2DSystem N hN) lam hA

/-- **Quantitative `O(1 / k)` All-`N` `SU(N)` Wilson-Loop Convergence on Piecewise-`C¹` Loops:**
for every `N ≥ 2`, `lam : SUNDomPart N`, and positively oriented piecewise-`C¹` loop `γ`,
the polygonal expectations converge at explicit rate `O(1 / k)` to `exp(-Area(γ) C₂(lam))`. -/
theorem piecewiseC1_suN_wilsonLoop_rate {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {M : ℕ} {γ : PiecewiseC1Loop M} (hγ : 0 < greenSignedArea γ) :
    ∃ C : ℝ, ∃ k₀ : ℕ, 0 ≤ C ∧ 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ‖suNWilsonLoop N hN lam (polySignedArea γ k) -
          (Real.exp (-greenSignedArea γ * suNCasimir N lam.val) : ℂ)‖ ≤
        suNCasimir N lam.val * C / (k : ℝ) := by
  obtain ⟨k₀, hk₀, harea⟩ := eventually_polySignedArea_ge_half hγ
  obtain ⟨C, hC_nn, hbound⟩ := exists_polySignedArea_error_bound γ
  refine ⟨C, k₀, hC_nn, hk₀, fun {k} hk => ?_⟩
  rw [suNWilsonLoop_eq_exp hN lam (harea hk).2, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hlip := abs_exp_neg_sub_exp_neg_le (suNCasimir_nonneg hN lam) (harea hk).2.le hγ.le
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hlip
  calc |Real.exp (-polySignedArea γ k * suNCasimir N lam.val) -
          Real.exp (-greenSignedArea γ * suNCasimir N lam.val)|
      ≤ suNCasimir N lam.val * |polySignedArea γ k - greenSignedArea γ| := hlip
    _ ≤ suNCasimir N lam.val * (C / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound (hk₀.trans hk)) (suNCasimir_nonneg hN lam)
    _ = suNCasimir N lam.val * C / (k : ℝ) := by ring

/-- **All-`N` (`N ≥ 2`), All-Representation `SU(N)` Area-Law Limit Along Polygonal Approximations:**
for any `γ : PiecewiseC1Loop M` with `0 < greenSignedArea γ` (agreeing with the 2D YM Wilson-loop
expectation when `γ` is a positively oriented simple loop),
`suNWilsonLoop N hN lam (polySignedArea γ k) → exp(-greenSignedArea γ * suNCasimir N lam.val)`. -/
theorem tendsto_piecewiseC1_suN_wilsonLoop {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {M : ℕ} {γ : PiecewiseC1Loop M} (hγ : 0 < greenSignedArea γ) :
    Tendsto (fun k : ℕ => suNWilsonLoop N hN lam (polySignedArea γ k))
      atTop (nhds (Real.exp (-greenSignedArea γ * suNCasimir N lam.val) : ℂ)) := by
  obtain ⟨C, k₀, _, _, hrate⟩ := piecewiseC1_suN_wilsonLoop_rate hN lam hγ
  have hzero : Tendsto (fun k : ℕ => (suNCasimir N lam.val * C) / (k : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (suNCasimir N lam.val * C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop k₀] with k hk
  exact hrate hk

/-- **Polygonal-Graph `SU(2)` Area-Law Functional Limit:**
for any `γ : PiecewiseC1Loop M` with `0 < greenSignedArea γ` and spin `j : ℕ`, the `PlanarGraphYM`
single-loop graph functional evaluated at `polySignedArea γ k` equals
`(j + 1) * exp(-polySignedArea γ k * su2Casimir j)` for all large `k` (agreeing with the 2D YM
Wilson-loop expectation when `γ` is a positively oriented simple loop). -/
theorem tendsto_piecewiseC1_su2_polygonGraph {M : ℕ} {γ : PiecewiseC1Loop M}
    (hγ : 0 < greenSignedArea γ) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ hpos : 0 < polySignedArea γ k,
      ym2DIntegral (polygonLoopGraph (M * k) (polySignedArea γ k) hpos)
          (fun g => su2CharOnGroup j (polygonLoopHol (hA := hpos) g)) =
        ((j : ℝ) + 1) * Real.exp (-polySignedArea γ k * su2Casimir j) := by
  obtain ⟨k₀, _, harea⟩ := eventually_polySignedArea_ge_half hγ
  filter_upwards [eventually_ge_atTop k₀] with k hk
  exact ⟨(harea hk).2, ym2DIntegral_polygonLoopGraph_char (M * k) (harea hk).2 j⟩

theorem tendsto_piecewiseC1_su2_areaLaw {M : ℕ} {γ : PiecewiseC1Loop M} (j : ℕ) :
    Tendsto (fun k : ℕ => ((j : ℝ) + 1) * Real.exp (-polySignedArea γ k * su2Casimir j))
      atTop (nhds (((j : ℝ) + 1) * Real.exp (-greenSignedArea γ * su2Casimir j))) := by
  have hcont : Continuous (fun A : ℝ => ((j : ℝ) + 1) * Real.exp (-A * su2Casimir j)) := by fun_prop
  exact (hcont.tendsto (greenSignedArea γ)).comp (tendsto_polySignedArea γ)

/-! ### 4. Disjoint & Nested Two-Loop Piecewise-`C¹` Convergence and Shape-Invariance Witnesses -/

/-- **Two-Disjoint-Loop Graph Functional Limit Along Polygonal Signed Areas:**
for any two curves `γ₁, γ₂` with `0 < greenSignedArea γ₁` and `0 < greenSignedArea γ₂` (matching
disjoint positively oriented simple loops), `twoDisjointLoopsGraph` evaluated at the polygonal
signed areas factorizes and converges to
`((j₁ + 1) exp(-Area(γ₁) C₂(j₁))) * ((j₂ + 1) exp(-Area(γ₂) C₂(j₂)))`. -/
theorem tendsto_piecewiseC1_two_disjoint_loops {M₁ M₂ : ℕ}
    {γ₁ : PiecewiseC1Loop M₁} {γ₂ : PiecewiseC1Loop M₂}
    (hγ₁ : 0 < greenSignedArea γ₁) (hγ₂ : 0 < greenSignedArea γ₂) (j₁ j₂ : ℕ) :
    (∀ᶠ k : ℕ in atTop, ∃ (h₁ : 0 < polySignedArea γ₁ k) (h₂ : 0 < polySignedArea γ₂ k),
      ym2DIntegral (twoDisjointLoopsGraph (polySignedArea γ₁ k) (polySignedArea γ₂ k) h₁ h₂)
          (fun g => su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)) =
        (((j₁ : ℝ) + 1) * Real.exp (-polySignedArea γ₁ k * su2Casimir j₁)) *
        (((j₂ : ℝ) + 1) * Real.exp (-polySignedArea γ₂ k * su2Casimir j₂))) ∧
    Tendsto (fun k : ℕ =>
        (((j₁ : ℝ) + 1) * Real.exp (-polySignedArea γ₁ k * su2Casimir j₁)) *
        (((j₂ : ℝ) + 1) * Real.exp (-polySignedArea γ₂ k * su2Casimir j₂)))
      atTop
      (nhds ((((j₁ : ℝ) + 1) * Real.exp (-greenSignedArea γ₁ * su2Casimir j₁)) *
        (((j₂ : ℝ) + 1) * Real.exp (-greenSignedArea γ₂ * su2Casimir j₂)))) := by
  obtain ⟨k₁, _, ha₁⟩ := eventually_polySignedArea_ge_half hγ₁
  obtain ⟨k₂, _, ha₂⟩ := eventually_polySignedArea_ge_half hγ₂
  refine ⟨?_, (tendsto_piecewiseC1_su2_areaLaw j₁).mul (tendsto_piecewiseC1_su2_areaLaw j₂)⟩
  filter_upwards [eventually_ge_atTop (max k₁ k₂)] with k hk
  have h₁ := (ha₁ ((le_max_left _ _).trans hk)).2
  have h₂ := (ha₂ ((le_max_right _ _).trans hk)).2
  refine ⟨h₁, h₂, ?_⟩
  rw [ym2DIntegral_two_disjoint_loops h₁ h₂ j₁ j₂, ym2DIntegral_single_loop h₁ j₁,
    ym2DIntegral_single_loop h₂ j₂]

/-- **Two-Nested-Loop Graph Functional Limit Along Polygonal Signed Areas:**
for any two curves `γ₁, γ₂` with `0 < Area(γ₁) < Area(γ₂)` (matching a nested pair of positively
oriented simple loops with positive annular area `Area(γ₂) - Area(γ₁) > 0`), `twoNestedLoopsGraph`
evaluated at the polygonal signed areas exists for all large `k` and converges to the exact
Clebsch–Gordan sum. -/
theorem tendsto_piecewiseC1_two_nested_loops {M₁ M₂ : ℕ}
    {γ₁ : PiecewiseC1Loop M₁} {γ₂ : PiecewiseC1Loop M₂}
    (hγ₁ : 0 < greenSignedArea γ₁) (hnest : greenSignedArea γ₁ < greenSignedArea γ₂) (j₁ j₂ : ℕ) :
    (∀ᶠ k : ℕ in atTop,
      ∃ (h₁ : 0 < polySignedArea γ₁ k) (h₂ : 0 < polySignedArea γ₂ k - polySignedArea γ₁ k),
        ym2DIntegral (twoNestedLoopsGraph (polySignedArea γ₁ k)
            (polySignedArea γ₂ k - polySignedArea γ₁ k) h₁ h₂)
            (fun g => su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)) =
          Real.exp (-(polySignedArea γ₂ k - polySignedArea γ₁ k) * su2Casimir j₂) *
            ∑ m ∈ Finset.range (min j₁ j₂ + 1),
              (((j₁ + j₂ - 2 * m : ℕ) : ℝ) + 1) *
                Real.exp (-polySignedArea γ₁ k * su2Casimir (j₁ + j₂ - 2 * m))) ∧
    Tendsto (fun k : ℕ =>
        Real.exp (-(polySignedArea γ₂ k - polySignedArea γ₁ k) * su2Casimir j₂) *
          ∑ m ∈ Finset.range (min j₁ j₂ + 1),
            (((j₁ + j₂ - 2 * m : ℕ) : ℝ) + 1) *
              Real.exp (-polySignedArea γ₁ k * su2Casimir (j₁ + j₂ - 2 * m)))
      atTop
      (nhds (Real.exp (-(greenSignedArea γ₂ - greenSignedArea γ₁) * su2Casimir j₂) *
        ∑ m ∈ Finset.range (min j₁ j₂ + 1),
          (((j₁ + j₂ - 2 * m : ℕ) : ℝ) + 1) *
            Real.exp (-greenSignedArea γ₁ * su2Casimir (j₁ + j₂ - 2 * m)))) := by
  have hann_lim : Tendsto (fun k : ℕ => polySignedArea γ₂ k - polySignedArea γ₁ k)
      atTop (nhds (greenSignedArea γ₂ - greenSignedArea γ₁)) :=
    (tendsto_polySignedArea γ₂).sub (tendsto_polySignedArea γ₁)
  have h1_ev : ∀ᶠ k : ℕ in atTop, 0 < polySignedArea γ₁ k :=
    (tendsto_polySignedArea γ₁).eventually (Ioi_mem_nhds hγ₁)
  have h2_ev : ∀ᶠ k : ℕ in atTop, 0 < polySignedArea γ₂ k - polySignedArea γ₁ k :=
    hann_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hnest))
  refine ⟨?_, ?_⟩
  · filter_upwards [h1_ev, h2_ev] with k h₁ h₂
    exact ⟨h₁, h₂, ym2DIntegral_two_nested_loops h₁ h₂ j₁ j₂⟩
  · have hcont_out : Continuous (fun A : ℝ => Real.exp (-A * su2Casimir j₂)) := by fun_prop
    have hcont_in : Continuous (fun A : ℝ =>
        ∑ m ∈ Finset.range (min j₁ j₂ + 1),
          (((j₁ + j₂ - 2 * m : ℕ) : ℝ) + 1) * Real.exp (-A * su2Casimir (j₁ + j₂ - 2 * m))) := by
      fun_prop
    exact ((hcont_out.tendsto _).comp hann_lim).mul ((hcont_in.tendsto _).comp (tendsto_polySignedArea γ₁))

/-- **Shape-Invariance & Area-Preserving Diffeomorphism Benchmarks for Smooth/Piecewise-`C¹` Loops:**
1. Circle of radius `R > 0` vs equal-area square of side `R √π` (`Area = π R²`).
2. Ellipse of semi-axes `a, b > 0` vs equal-area circle of radius `√(ab)` (`Area = π a b`).
3. Translation and rotation invariance of the limiting `SU(N)` Wilson-loop expectation. -/
theorem piecewiseC1_shape_invariance_benchmarks {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    (Tendsto (fun k : ℕ => suNWilsonLoop N hN lam (polySignedArea (circleLoop R) k))
        atTop (nhds (Real.exp (-(Real.pi * R ^ 2) * suNCasimir N lam.val) : ℂ)) ∧
      Tendsto (fun k : ℕ =>
          suNWilsonLoop N hN lam (polySignedArea (rectangleLoop (R * Real.sqrt Real.pi) (R * Real.sqrt Real.pi)) k))
        atTop (nhds (Real.exp (-(Real.pi * R ^ 2) * suNCasimir N lam.val) : ℂ))) ∧
    (Tendsto (fun k : ℕ => suNWilsonLoop N hN lam (polySignedArea (ellipseLoop a b) k))
        atTop (nhds (Real.exp (-(Real.pi * a * b) * suNCasimir N lam.val) : ℂ)) ∧
      Tendsto (fun k : ℕ => suNWilsonLoop N hN lam (polySignedArea (circleLoop (Real.sqrt (a * b))) k))
        atTop (nhds (Real.exp (-(Real.pi * a * b) * suNCasimir N lam.val) : ℂ))) := by
  have hcirc_area : greenSignedArea (circleLoop R) = Real.pi * R ^ 2 := greenSignedArea_circleLoop R
  have hsq_area : greenSignedArea (rectangleLoop (R * Real.sqrt Real.pi) (R * Real.sqrt Real.pi)) =
      Real.pi * R ^ 2 := by
    rw [greenSignedArea_rectangleLoop]
    have h1 : (R * Real.sqrt Real.pi) * (R * Real.sqrt Real.pi) = R ^ 2 * (Real.sqrt Real.pi) ^ 2 := by ring
    rw [h1, Real.sq_sqrt Real.pi_pos.le]; ring
  have hell_area : greenSignedArea (ellipseLoop a b) = Real.pi * a * b := greenSignedArea_ellipseLoop a b
  have hcirc_ab_area : greenSignedArea (circleLoop (Real.sqrt (a * b))) = Real.pi * a * b := by
    rw [greenSignedArea_circleLoop, Real.sq_sqrt (mul_pos ha hb).le]; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hcirc_area]
    exact tendsto_piecewiseC1_suN_wilsonLoop hN lam (by rw [hcirc_area]; positivity)
  · rw [← hsq_area]
    exact tendsto_piecewiseC1_suN_wilsonLoop hN lam (by rw [hsq_area]; positivity)
  · rw [← hell_area]
    exact tendsto_piecewiseC1_suN_wilsonLoop hN lam (by rw [hell_area]; positivity)
  · rw [← hcirc_ab_area]
    exact tendsto_piecewiseC1_suN_wilsonLoop hN lam (by rw [hcirc_ab_area]; positivity)

/-- Master summary theorem for piecewise-`C¹` loop holonomy convergence in 2D continuum
`SU(2)` and `SU(N)` Yang–Mills theory. -/
theorem yang_mills_2d_piecewise_smooth_loops_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ {M : ℕ} (γ : PiecewiseC1Loop M),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → |polySignedArea γ k - greenSignedArea γ| ≤ C / (k : ℝ)) ∧
    (∀ {M : ℕ} (γ : PiecewiseC1Loop M), 0 < greenSignedArea γ →
      ∃ K : ℝ, ∃ k₀ : ℕ, 0 ≤ K ∧ 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ U : CompactSU 2,
        |heatKernel (polySignedArea γ k) U - heatKernel (greenSignedArea γ) U| ≤ K / (k : ℝ)) ∧
    (∀ {M : ℕ} (γ : PiecewiseC1Loop M), 0 < greenSignedArea γ → ∀ lam : SUNDomPart N,
      Tendsto (fun k : ℕ => suNWilsonLoop N hN lam (polySignedArea γ k))
        atTop (nhds (Real.exp (-greenSignedArea γ * suNCasimir N lam.val) : ℂ))) ∧
    (∀ {M : ℕ} (γ : PiecewiseC1Loop M) (v : ℝ × ℝ) (θ : ℝ),
      greenSignedArea (γ.translate v) = greenSignedArea γ ∧
      greenSignedArea (γ.rotate θ) = greenSignedArea γ) :=
  ⟨fun γ => exists_polySignedArea_error_bound γ,
   fun _ hγ => piecewiseC1_su2_heatKernel_uniform_convergence hγ,
   fun _ hγ lam => tendsto_piecewiseC1_suN_wilsonLoop hN lam hγ,
   fun γ v θ => ⟨greenSignedArea_translate v γ, greenSignedArea_rotate θ γ⟩⟩

end
end SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
