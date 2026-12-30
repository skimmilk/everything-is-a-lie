/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-`C¹` Loops in `ℝ²`, Green's-Theorem Signed Area, and Polygonal Approximation

Establishes the analytic foundation for piecewise-smooth (`C¹`) loops in the plane:

1. **Piecewise-`C¹` loops (`C1Segment`, `PiecewiseC1Loop M`):**
   closed curves in `ℝ²` formed by `M ≥ 1` parametrized `C¹` segments `[0, 1] → ℝ²` joined head to
   tail.
2. **Green's-theorem signed area (`greenSignedArea`) and inscribed `M k`-gon shoelace area
   (`polySignedArea`):**
   proves the exact FTC chord-remainder identity on every subinterval `[a, b] ⊆ [0, 1]` and derives
   the quantitative `O(1 / k)` convergence bound
   `|polySignedArea γ k - greenSignedArea γ| ≤ C / k` (`k ≥ 1`), hence
   `Tendsto (polySignedArea γ) atTop (nhds (greenSignedArea γ))`.
3. **Euclidean invariance and exactness on polygons:**
   proves translation invariance (`greenSignedArea_translate`), rotation invariance
   (`greenSignedArea_rotate`), and exactness of `polySignedArea` for piecewise-affine polygons.
4. **Explicit geometric witnesses:**
   `circleLoop R` (`greenSignedArea = π R²`), `ellipseLoop a b` (`greenSignedArea = π a b`), and
   `rectangleLoop a b` (`greenSignedArea = a b` and `polySignedArea (rectangleLoop a b) k = a b`
   for every `k ≥ 1`).
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops

open scoped BigOperators Real
open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. `C¹` Segments and Piecewise-`C¹` Closed Loops -/

/-- A parametrized `C¹` curve segment `[0, 1] → ℝ²` with continuous velocity on `[0, 1]`. -/
structure C1Segment where
  pos : ℝ → ℝ × ℝ
  vel : ℝ → ℝ × ℝ
  hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s => (pos s).1) (vel t).1 t ∧
    HasDerivAt (fun s => (pos s).2) (vel t).2 t
  cont_vel : ContinuousOn vel (Set.Icc (0 : ℝ) 1)

/-- A closed piecewise-`C¹` loop in `ℝ²` consisting of `M ≥ 1` `C¹` segments joined head to tail. -/
structure PiecewiseC1Loop (M : ℕ) where
  hM : 0 < M
  seg : Fin M → C1Segment
  closed : ∀ i : Fin M,
    (seg i).pos 1 = (seg ⟨(i.1 + 1) % M, Nat.mod_lt _ hM⟩).pos 0

namespace C1Segment

lemma cont_x (s : C1Segment) : ContinuousOn (fun t => (s.pos t).1) (Set.Icc 0 1) :=
  fun t ht => (s.hasDeriv t ht).1.continuousAt.continuousWithinAt

lemma cont_y (s : C1Segment) : ContinuousOn (fun t => (s.pos t).2) (Set.Icc 0 1) :=
  fun t ht => (s.hasDeriv t ht).2.continuousAt.continuousWithinAt

lemma cont_vel_x (s : C1Segment) : ContinuousOn (fun t => (s.vel t).1) (Set.Icc 0 1) :=
  continuous_fst.comp_continuousOn s.cont_vel

lemma cont_vel_y (s : C1Segment) : ContinuousOn (fun t => (s.vel t).2) (Set.Icc 0 1) :=
  continuous_snd.comp_continuousOn s.cont_vel

lemma intervalIntegrable_vel_x (s : C1Segment) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => (s.vel t).1) volume a b :=
  (s.cont_vel_x.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma intervalIntegrable_vel_y (s : C1Segment) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => (s.vel t).2) volume a b :=
  (s.cont_vel_y.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma intervalIntegrable_green (s : C1Segment) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => (s.pos t).1 * (s.vel t).2 - (s.pos t).2 * (s.vel t).1) volume a b :=
  (((s.cont_x.mul s.cont_vel_y).sub (s.cont_y.mul s.cont_vel_x)).mono
    (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma integral_vel_x (s : C1Segment) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in a..b, (s.vel t).1 = (s.pos b).1 - (s.pos a).1 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (s.hasDeriv t (Set.uIcc_subset_Icc ha hb ht)).1)
    (s.intervalIntegrable_vel_x ha hb)

lemma integral_vel_y (s : C1Segment) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in a..b, (s.vel t).2 = (s.pos b).2 - (s.pos a).2 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (s.hasDeriv t (Set.uIcc_subset_Icc ha hb ht)).2)
    (s.intervalIntegrable_vel_y ha hb)

/-- Exact FTC chord-vs-Green remainder identity on any subinterval `[a, b] ⊆ [0, 1]`. -/
lemma chord_sub_green_eq (s : C1Segment) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ((s.pos a).1 * (s.pos b).2 - (s.pos a).2 * (s.pos b).1) -
        (∫ t in a..b, ((s.pos t).1 * (s.vel t).2 - (s.pos t).2 * (s.vel t).1)) =
      ∫ t in a..b, (((s.pos a).1 - (s.pos t).1) * (s.vel t).2 -
        ((s.pos a).2 - (s.pos t).2) * (s.vel t).1) := by
  have h1 : (s.pos a).1 * (s.pos b).2 - (s.pos a).2 * (s.pos b).1 =
      (s.pos a).1 * ((s.pos b).2 - (s.pos a).2) - (s.pos a).2 * ((s.pos b).1 - (s.pos a).1) := by ring
  rw [h1, ← s.integral_vel_y ha hb, ← s.integral_vel_x ha hb,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((s.intervalIntegrable_vel_y ha hb).const_mul _)
      ((s.intervalIntegrable_vel_x ha hb).const_mul _),
    ← intervalIntegral.integral_sub
      (((s.intervalIntegrable_vel_y ha hb).const_mul _).sub
        ((s.intervalIntegrable_vel_x ha hb).const_mul _))
      (s.intervalIntegrable_green ha hb)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- Uniform velocity bound on `[0, 1]` for a `C¹` segment. -/
lemma exists_vel_bound (s : C1Segment) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |(s.vel t).1| ≤ M ∧ |(s.vel t).2| ≤ M := by
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn s.cont_vel_x
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn s.cont_vel_y
  refine ⟨max 0 (max Mx My), le_max_left _ _, fun t ht => ⟨?_, ?_⟩⟩
  · exact (show |(s.vel t).1| ≤ Mx by simpa [Real.norm_eq_abs] using hMx t ht).trans
      ((le_max_left Mx My).trans (le_max_right 0 _))
  · exact (show |(s.vel t).2| ≤ My by simpa [Real.norm_eq_abs] using hMy t ht).trans
      ((le_max_right Mx My).trans (le_max_right 0 _))

/-- Quadratic `O((b - a)²)` chord-vs-Green error bound on any subinterval `[a, b] ⊆ [0, 1]`. -/
lemma abs_chord_sub_green_le (s : C1Segment) {M : ℝ} (hM : 0 ≤ M)
    (hvel : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(s.vel t).1| ≤ M ∧ |(s.vel t).2| ≤ M)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    |((s.pos a).1 * (s.pos b).2 - (s.pos a).2 * (s.pos b).1) -
        (∫ t in a..b, ((s.pos t).1 * (s.vel t).2 - (s.pos t).2 * (s.vel t).1))| ≤
      2 * M ^ 2 * (b - a) ^ 2 := by
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hab, hb1⟩
  rw [s.chord_sub_green_eq ha hb]
  have hpt : ∀ t ∈ Set.uIoc a b,
      ‖((s.pos a).1 - (s.pos t).1) * (s.vel t).2 - ((s.pos a).2 - (s.pos t).2) * (s.vel t).1‖ ≤
        2 * M ^ 2 * (b - a) := fun t ht => by
    rw [Set.uIoc_of_le hab] at ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1.le, ht.2.trans hb1⟩
    have hx_diff : |(s.pos a).1 - (s.pos t).1| ≤ M * (b - a) := by
      rw [abs_sub_comm, ← s.integral_vel_x ha htI]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
        (f := fun u => (s.vel u).1) (C := M) fun u hu => by
          rw [Set.uIoc_of_le ht.1.le] at hu
          simpa [Real.norm_eq_abs] using (hvel u ⟨ha0.trans hu.1.le, hu.2.trans (ht.2.trans hb1)⟩).1
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM)
    have hy_diff : |(s.pos a).2 - (s.pos t).2| ≤ M * (b - a) := by
      rw [abs_sub_comm, ← s.integral_vel_y ha htI]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
        (f := fun u => (s.vel u).2) (C := M) fun u hu => by
          rw [Set.uIoc_of_le ht.1.le] at hu
          simpa [Real.norm_eq_abs] using (hvel u ⟨ha0.trans hu.1.le, hu.2.trans (ht.2.trans hb1)⟩).2
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM)
    rw [Real.norm_eq_abs]
    calc |((s.pos a).1 - (s.pos t).1) * (s.vel t).2 - ((s.pos a).2 - (s.pos t).2) * (s.vel t).1|
        ≤ |((s.pos a).1 - (s.pos t).1) * (s.vel t).2| +
            |((s.pos a).2 - (s.pos t).2) * (s.vel t).1| := abs_sub _ _
      _ = |(s.pos a).1 - (s.pos t).1| * |(s.vel t).2| +
            |(s.pos a).2 - (s.pos t).2| * |(s.vel t).1| := by rw [abs_mul, abs_mul]
      _ ≤ (M * (b - a)) * M + (M * (b - a)) * M :=
          add_le_add (mul_le_mul hx_diff (hvel t htI).2 (abs_nonneg _) (mul_nonneg hM (sub_nonneg.mpr hab)))
            (mul_le_mul hy_diff (hvel t htI).1 (abs_nonneg _) (mul_nonneg hM (sub_nonneg.mpr hab)))
      _ = 2 * M ^ 2 * (b - a) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  exact hnorm.trans_eq (by ring)

end C1Segment

/-! ### 2. Green's-Theorem Signed Area and Quantitative `O(1/k)` Polygonal Convergence -/

/-- Green's-theorem signed enclosed area of a piecewise-`C¹` closed loop:
`Area(γ) = (1 / 2) ∑_i ∫_0^1 (x_i(t) y'_i(t) - y_i(t) x'_i(t)) dt`. -/
def greenSignedArea {M : ℕ} (γ : PiecewiseC1Loop M) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin M,
    ∫ t in (0 : ℝ)..1,
      (((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1)

/-- Inscribed `M k`-gon shoelace signed area obtained by subdividing each `C¹` segment into `k`
uniform parameter chords `[j / k, (j + 1) / k]`. -/
def polySignedArea {M : ℕ} (γ : PiecewiseC1Loop M) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.range k,
    (((γ.seg i).pos ((j : ℝ) / (k : ℝ))).1 * ((γ.seg i).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).2 -
     ((γ.seg i).pos ((j : ℝ) / (k : ℝ))).2 * ((γ.seg i).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).1)

/-- **Quantitative `O(1 / k)` Green's-Theorem Polygonal Area Approximation:**
for every piecewise-`C¹` loop `γ`, there exists `C ≥ 0` such that for every `k ≥ 1`,
`|polySignedArea γ k - greenSignedArea γ| ≤ C / k`. -/
theorem exists_polySignedArea_error_bound {M : ℕ} (γ : PiecewiseC1Loop M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k →
      |polySignedArea γ k - greenSignedArea γ| ≤ C / (k : ℝ) := by
  have hex : ∀ i : Fin M, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |((γ.seg i).vel t).1| ≤ B ∧ |((γ.seg i).vel t).2| ≤ B :=
    fun i => (γ.seg i).exists_vel_bound
  choose B hB_nn hB_vel using hex
  refine ⟨∑ i : Fin M, (B i) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _, fun {k} hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hseg (i : Fin M) :
      |(∑ j ∈ Finset.range k,
          (((γ.seg i).pos ((j : ℝ) / (k : ℝ))).1 * ((γ.seg i).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).2 -
           ((γ.seg i).pos ((j : ℝ) / (k : ℝ))).2 * ((γ.seg i).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).1)) -
        (∫ t in (0 : ℝ)..1,
          (((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1))| ≤
        2 * (B i) ^ 2 / (k : ℝ) := by
    let p : ℕ → ℝ := fun j => (j : ℝ) / (k : ℝ)
    have hp_mem : ∀ j ≤ k, p j ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
      ⟨div_nonneg (Nat.cast_nonneg j) hk_pos.le,
        (div_le_one hk_pos).mpr (by exact_mod_cast hj)⟩
    have hsplit : ∫ t in (0 : ℝ)..1,
        (((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1) =
        ∑ j ∈ Finset.range k, ∫ t in (p j)..(p (j + 1)),
          (((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1) := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := p)
        (f := fun t => ((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1)
        (n := k) fun j hj => (γ.seg i).intervalIntegrable_green (hp_mem j (by omega)) (hp_mem (j + 1) (by omega))
      rw [show p 0 = 0 by simp [p], show p k = 1 by simp [p, hk_pos.ne']] at hsum
      exact hsum.symm
    rw [hsplit, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range k,
            ((((γ.seg i).pos (p j)).1 * ((γ.seg i).pos (p (j + 1))).2 -
              ((γ.seg i).pos (p j)).2 * ((γ.seg i).pos (p (j + 1))).1) -
              ∫ t in (p j)..(p (j + 1)),
                (((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1))|
        ≤ ∑ j ∈ Finset.range k,
            |(((γ.seg i).pos (p j)).1 * ((γ.seg i).pos (p (j + 1))).2 -
              ((γ.seg i).pos (p j)).2 * ((γ.seg i).pos (p (j + 1))).1) -
              ∫ t in (p j)..(p (j + 1)),
                (((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, (2 * (B i) ^ 2 * (1 / (k : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hle := (γ.seg i).abs_chord_sub_green_le (hB_nn i) (hB_vel i)
            (hp_mem j (by omega)).1
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hk_pos.le)
            (hp_mem (j + 1) (by omega)).2
          have hwidth : p (j + 1) - p j = 1 / (k : ℝ) := by
            dsimp only [p]; push_cast; ring
          rwa [hwidth] at hle
      _ = 2 * (B i) ^ 2 / (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hk_pos.ne']
  unfold polySignedArea greenSignedArea
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |∑ i : Fin M, _|
      ≤ (1 / 2 : ℝ) * ∑ i : Fin M, (2 * (B i) ^ 2 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hseg i)) (by norm_num)
    _ = (∑ i : Fin M, (B i) ^ 2) / (k : ℝ) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **Polygonal Signed-Area Convergence (`k → ∞`):**
for every piecewise-`C¹` closed loop `γ`, `polySignedArea γ k → greenSignedArea γ`. -/
theorem tendsto_polySignedArea {M : ℕ} (γ : PiecewiseC1Loop M) :
    Tendsto (fun k : ℕ => polySignedArea γ k) atTop (nhds (greenSignedArea γ)) := by
  obtain ⟨C, hC_nn, hbound⟩ := exists_polySignedArea_error_bound γ
  have hzero : Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with k hk
  simpa [Real.norm_eq_abs] using hbound hk

/-! ### 3. Translation & Rotation Invariance and Exactness on Affine Polygons -/

/-- Translate a `C¹` segment by `v ∈ ℝ²`. -/
def C1Segment.translate (v : ℝ × ℝ) (s : C1Segment) : C1Segment where
  pos t := ((s.pos t).1 + v.1, (s.pos t).2 + v.2)
  vel := s.vel
  hasDeriv t ht := ⟨(s.hasDeriv t ht).1.add_const v.1, (s.hasDeriv t ht).2.add_const v.2⟩
  cont_vel := s.cont_vel

/-- Translate a piecewise-`C¹` closed loop by `v ∈ ℝ²`. -/
def PiecewiseC1Loop.translate {M : ℕ} (v : ℝ × ℝ) (γ : PiecewiseC1Loop M) : PiecewiseC1Loop M where
  hM := γ.hM
  seg i := (γ.seg i).translate v
  closed i := by
    have hc := γ.closed i
    exact Prod.ext (by simp [C1Segment.translate, congrArg Prod.fst hc])
      (by simp [C1Segment.translate, congrArg Prod.snd hc])

private lemma sum_closed_diff {M : ℕ} (hM : 0 < M) (f g : Fin M → ℝ)
    (hclosed : ∀ i : Fin M, f i = g ⟨(i.1 + 1) % M, Nat.mod_lt _ hM⟩) :
    ∑ i : Fin M, (f i - g i) = 0 := by
  let σ : Fin M ≃ Fin M :=
    { toFun := fun i => ⟨(i.1 + 1) % M, Nat.mod_lt _ hM⟩
      invFun := fun i => ⟨(i.1 + (M - 1)) % M, Nat.mod_lt _ hM⟩
      left_inv := fun i => Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show i.1 + 1 + (M - 1) = i.1 + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun i => Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show i.1 + (M - 1) + 1 = i.1 + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]) }
  rw [Finset.sum_sub_distrib, show ∑ i : Fin M, f i = ∑ i : Fin M, g (σ i) from
    Finset.sum_congr rfl fun i _ => hclosed i, Equiv.sum_comp σ g, sub_self]

/-- **Translation invariance of Green's-theorem signed area.** -/
theorem greenSignedArea_translate {M : ℕ} (v : ℝ × ℝ) (γ : PiecewiseC1Loop M) :
    greenSignedArea (γ.translate v) = greenSignedArea γ := by
  unfold greenSignedArea
  congr 1
  have hterm (i : Fin M) :
      ∫ t in (0 : ℝ)..1,
        ((((γ.seg i).pos t).1 + v.1) * ((γ.seg i).vel t).2 -
         (((γ.seg i).pos t).2 + v.2) * ((γ.seg i).vel t).1) =
      (∫ t in (0 : ℝ)..1,
        (((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 - ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1)) +
      (v.1 * (((γ.seg i).pos 1).2 - ((γ.seg i).pos 0).2) -
       v.2 * (((γ.seg i).pos 1).1 - ((γ.seg i).pos 0).1)) := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [← (γ.seg i).integral_vel_y h0 h1, ← (γ.seg i).integral_vel_x h0 h1,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (((γ.seg i).intervalIntegrable_vel_y h0 h1).const_mul _)
        (((γ.seg i).intervalIntegrable_vel_x h0 h1).const_mul _),
      ← intervalIntegral.integral_add
        ((γ.seg i).intervalIntegrable_green h0 h1)
        ((((γ.seg i).intervalIntegrable_vel_y h0 h1).const_mul _).sub
          (((γ.seg i).intervalIntegrable_vel_x h0 h1).const_mul _))]
    refine intervalIntegral.integral_congr fun t _ => by ring
  change ∑ i : Fin M, ∫ t in (0 : ℝ)..1,
      ((((γ.seg i).pos t).1 + v.1) * ((γ.seg i).vel t).2 -
       (((γ.seg i).pos t).2 + v.2) * ((γ.seg i).vel t).1) = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_closed_diff γ.hM _ _ fun i => congrArg Prod.snd (γ.closed i),
    sum_closed_diff γ.hM _ _ fun i => congrArg Prod.fst (γ.closed i)]
  ring

/-- Rotate a `C¹` segment counterclockwise by angle `θ`. -/
def C1Segment.rotate (θ : ℝ) (s : C1Segment) : C1Segment where
  pos t := ((s.pos t).1 * Real.cos θ - (s.pos t).2 * Real.sin θ,
            (s.pos t).1 * Real.sin θ + (s.pos t).2 * Real.cos θ)
  vel t := ((s.vel t).1 * Real.cos θ - (s.vel t).2 * Real.sin θ,
            (s.vel t).1 * Real.sin θ + (s.vel t).2 * Real.cos θ)
  hasDeriv t ht :=
    ⟨((s.hasDeriv t ht).1.mul_const (Real.cos θ)).sub ((s.hasDeriv t ht).2.mul_const (Real.sin θ)),
     ((s.hasDeriv t ht).1.mul_const (Real.sin θ)).add ((s.hasDeriv t ht).2.mul_const (Real.cos θ))⟩
  cont_vel :=
    ((s.cont_vel_x.mul continuousOn_const).sub (s.cont_vel_y.mul continuousOn_const)).prodMk
      ((s.cont_vel_x.mul continuousOn_const).add (s.cont_vel_y.mul continuousOn_const))

/-- Rotate a piecewise-`C¹` closed loop counterclockwise by angle `θ`. -/
def PiecewiseC1Loop.rotate {M : ℕ} (θ : ℝ) (γ : PiecewiseC1Loop M) : PiecewiseC1Loop M where
  hM := γ.hM
  seg i := (γ.seg i).rotate θ
  closed i := by
    have hc := γ.closed i
    exact Prod.ext
      (by simp [C1Segment.rotate, congrArg Prod.fst hc, congrArg Prod.snd hc])
      (by simp [C1Segment.rotate, congrArg Prod.fst hc, congrArg Prod.snd hc])

/-- **Rotation invariance of Green's-theorem signed area.** -/
theorem greenSignedArea_rotate {M : ℕ} (θ : ℝ) (γ : PiecewiseC1Loop M) :
    greenSignedArea (γ.rotate θ) = greenSignedArea γ := by
  unfold greenSignedArea
  congr 1
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t _ => ?_
  change (((γ.seg i).pos t).1 * Real.cos θ - ((γ.seg i).pos t).2 * Real.sin θ) *
      (((γ.seg i).vel t).1 * Real.sin θ + ((γ.seg i).vel t).2 * Real.cos θ) -
    (((γ.seg i).pos t).1 * Real.sin θ + ((γ.seg i).pos t).2 * Real.cos θ) *
      (((γ.seg i).vel t).1 * Real.cos θ - ((γ.seg i).vel t).2 * Real.sin θ) = _
  linear_combination ((((γ.seg i).pos t).1 * ((γ.seg i).vel t).2 -
    ((γ.seg i).pos t).2 * ((γ.seg i).vel t).1)) * Real.sin_sq_add_cos_sq θ

/-- Straight-line (affine) `C¹` segment from `p` to `q`. -/
def affineSegment (p q : ℝ × ℝ) : C1Segment where
  pos t := (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))
  vel _ := (q.1 - p.1, q.2 - p.2)
  hasDeriv t _ :=
    ⟨((hasDerivAt_id t).mul_const (q.1 - p.1)).const_add p.1 |>.congr_deriv (by ring),
     ((hasDerivAt_id t).mul_const (q.2 - p.2)).const_add p.2 |>.congr_deriv (by ring)⟩
  cont_vel := continuousOn_const

lemma affineSegment_green (p q : ℝ × ℝ) :
    ∫ t in (0 : ℝ)..1,
      (((affineSegment p q).pos t).1 * ((affineSegment p q).vel t).2 -
       ((affineSegment p q).pos t).2 * ((affineSegment p q).vel t).1) =
    p.1 * q.2 - p.2 * q.1 := by
  have hconst : ∀ t : ℝ,
      ((affineSegment p q).pos t).1 * ((affineSegment p q).vel t).2 -
      ((affineSegment p q).pos t).2 * ((affineSegment p q).vel t).1 = p.1 * q.2 - p.2 * q.1 :=
    fun t => by dsimp [affineSegment]; ring
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

lemma affineSegment_chord_sum (p q : ℝ × ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k,
      (((affineSegment p q).pos ((j : ℝ) / (k : ℝ))).1 *
        ((affineSegment p q).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).2 -
       ((affineSegment p q).pos ((j : ℝ) / (k : ℝ))).2 *
        ((affineSegment p q).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).1) =
    p.1 * q.2 - p.2 * q.1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (j : ℕ) :
      ((affineSegment p q).pos ((j : ℝ) / (k : ℝ))).1 *
        ((affineSegment p q).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).2 -
      ((affineSegment p q).pos ((j : ℝ) / (k : ℝ))).2 *
        ((affineSegment p q).pos (((j + 1 : ℕ) : ℝ) / (k : ℝ))).1 =
      (p.1 * q.2 - p.2 * q.1) / (k : ℝ) := by
    dsimp [affineSegment]; push_cast; field_simp [hk_ne]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hk_ne]

/-! ### 4. Explicit Smooth and Piecewise-Smooth Geometric Witnesses -/

/-- Counterclockwise ellipse of semi-axes `(a, b)` as a smooth (`M = 1`) `PiecewiseC1Loop 1`. -/
def ellipseLoop (a b : ℝ) : PiecewiseC1Loop 1 where
  hM := zero_lt_one
  seg _ :=
    { pos := fun t => (a * Real.cos (2 * Real.pi * t), b * Real.sin (2 * Real.pi * t))
      vel := fun t => (-(2 * Real.pi * a) * Real.sin (2 * Real.pi * t),
                        (2 * Real.pi * b) * Real.cos (2 * Real.pi * t))
      hasDeriv := fun t _ => by
        have harg : HasDerivAt (fun s => 2 * Real.pi * s) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        refine ⟨((Real.hasDerivAt_cos _).comp t harg).const_mul a |>.congr_deriv (by ring),
                ((Real.hasDerivAt_sin _).comp t harg).const_mul b |>.congr_deriv (by ring)⟩
      cont_vel := by fun_prop }
  closed _ := by
    simp [Real.cos_two_pi, Real.sin_two_pi]

/-- Exact Green's-theorem area of `ellipseLoop a b`: `Area = π a b`. -/
theorem greenSignedArea_ellipseLoop (a b : ℝ) :
    greenSignedArea (ellipseLoop a b) = Real.pi * a * b := by
  unfold greenSignedArea ellipseLoop
  simp only [Fin.sum_univ_one]
  have hconst : ∀ t : ℝ,
      (a * Real.cos (2 * Real.pi * t)) * ((2 * Real.pi * b) * Real.cos (2 * Real.pi * t)) -
      (b * Real.sin (2 * Real.pi * t)) * (-(2 * Real.pi * a) * Real.sin (2 * Real.pi * t)) =
      2 * Real.pi * a * b := fun t => by
    linear_combination (2 * Real.pi * a * b) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring

/-- Counterclockwise circle of radius `R` as `ellipseLoop R R`. -/
def circleLoop (R : ℝ) : PiecewiseC1Loop 1 := ellipseLoop R R

/-- Exact Green's-theorem area of `circleLoop R`: `Area = π R²`. -/
theorem greenSignedArea_circleLoop (R : ℝ) :
    greenSignedArea (circleLoop R) = Real.pi * R ^ 2 := by
  rw [circleLoop, greenSignedArea_ellipseLoop]; ring

/-- Counterclockwise rectangle `[0, a] × [0, b]` as a 4-segment `PiecewiseC1Loop 4`. -/
def rectangleLoop (a b : ℝ) : PiecewiseC1Loop 4 where
  hM := by norm_num
  seg i := match i with
    | ⟨0, _⟩ => affineSegment (0, 0) (a, 0)
    | ⟨1, _⟩ => affineSegment (a, 0) (a, b)
    | ⟨2, _⟩ => affineSegment (a, b) (0, b)
    | ⟨3, _⟩ => affineSegment (0, b) (0, 0)
  closed i := by
    fin_cases i <;> simp [affineSegment]

/-- Exact Green's-theorem area of `rectangleLoop a b`: `Area = a b`. -/
theorem greenSignedArea_rectangleLoop (a b : ℝ) :
    greenSignedArea (rectangleLoop a b) = a * b := by
  unfold greenSignedArea rectangleLoop
  rw [Fin.sum_univ_four]
  simp only [affineSegment_green]; ring

/-- Exactness of inscribed polygonal shoelace area on `rectangleLoop a b` for every `k ≥ 1`. -/
theorem polySignedArea_rectangleLoop (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    polySignedArea (rectangleLoop a b) k = a * b := by
  unfold polySignedArea rectangleLoop
  rw [Fin.sum_univ_four]
  simp only [affineSegment_chord_sum _ _ hk]; ring

end
end SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
