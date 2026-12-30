/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.UniformMoments
import Mathlib.Analysis.Convolution

/-!
# Smooth Cell-Mollified Bump and Uniform Riemann-Sum Approximation on `ℝ²`

Constructs the smooth compactly supported mollified unit-cell indicator
`cellMollifiedBump M hM : TestFnR2 := unitBumpR2 ⋆ cellBoxInd M` for any dyadic refinement
`M ≥ 1`, proves its basic properties (`≥ 0`, `∫ = 1`, `SupportedIn 2`, strictly positive at
`(1/(2M), 1/(2M))`), and proves a pointwise uniform `O(1/J)` sup-norm approximation on all of `ℝ²`
by finite convex combinations `cellRiemannApprox M J` of translates of `cellBoxInd M`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators ContDiff
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Unit-Cell Indicator `cellBoxInd M` and Its Convolution `cellMollifiedBump M hM` -/

/-- Normalized indicator of `[0, 1/M]²` with mass `1` on `ℝ²`. -/
def cellBoxInd (M : ℕ) : ℝ × ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹)) (fun _ => (M : ℝ) ^ 2)

theorem cellBoxInd_nonneg (M : ℕ) (x : ℝ × ℝ) : 0 ≤ cellBoxInd M x := by
  unfold cellBoxInd; by_cases h : x ∈ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹)
  · rw [Set.indicator_of_mem h]; positivity
  · rw [Set.indicator_of_notMem h]

theorem cellBoxInd_le (M : ℕ) (x : ℝ × ℝ) : cellBoxInd M x ≤ (M : ℝ) ^ 2 := by
  unfold cellBoxInd; by_cases h : x ∈ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; positivity

theorem measurable_cellBoxInd (M : ℕ) : Measurable (cellBoxInd M) :=
  measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)

theorem integrable_cellBoxInd (M : ℕ) : Integrable (cellBoxInd M) volume :=
  (integrableOn_const (hs := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).integrable_indicator
    (measurableSet_Icc.prod measurableSet_Icc)

theorem integral_cellBoxInd {M : ℕ} (hM : 1 ≤ M) : ∫ x : ℝ × ℝ, cellBoxInd M x = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  unfold cellBoxInd
  rw [integral_indicator_const _ (measurableSet_Icc.prod measurableSet_Icc), smul_eq_mul,
    Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp [hMpos.ne']

private lemma cellMollified_eq_zero_outside {M : ℕ} (hM : 1 ≤ M) {x : ℝ × ℝ}
    (hx : x ∉ Set.Icc (-(1 / 4 : ℝ)) (5 / 4) ×ˢ Set.Icc (-(1 / 4 : ℝ)) (5 / 4)) :
    MeasureTheory.convolution unitBumpR2.toFun (cellBoxInd M) (ContinuousLinearMap.mul ℝ ℝ) volume x = 0 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMinv : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  rw [MeasureTheory.convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  change unitBumpR2.toFun t * cellBoxInd M (x - t) = 0
  by_cases ht : 1 / 4 ≤ |t.1| ∨ 1 / 4 ≤ |t.2|
  · rw [unitBumpR2_eq_zero_of_abs ht, zero_mul]
  · push Not at ht
    have ht1 := abs_le.mp ht.1.le
    have ht2 := abs_le.mp ht.2.le
    have hnot : x - t ∉ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) := fun hmem => by
      simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_sub, Prod.snd_sub] at hmem
      exact hx ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    unfold cellBoxInd; rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Smooth compactly supported nonnegative unit-integral mollified cell indicator
`unitBumpR2 ⋆ cellBoxInd M` supported in `[-1/4, 5/4]² ⊂ [-2, 2]²`. -/
def cellMollifiedBump (M : ℕ) (hM : 1 ≤ M) : TestFnR2 where
  toFun := MeasureTheory.convolution unitBumpR2.toFun (cellBoxInd M) (ContinuousLinearMap.mul ℝ ℝ) volume
  contDiff := unitBumpR2.hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    unitBumpR2.contDiff (integrable_cellBoxInd M).locallyIntegrable
  hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-(1 / 4 : ℝ)) (5 / 4) ×ˢ Set.Icc (-(1 / 4 : ℝ)) (5 / 4)))
    fun x hx => by by_contra hnot; exact hx (cellMollified_eq_zero_outside hM hnot)

theorem cellMollifiedBump_nonneg {M : ℕ} (hM : 1 ≤ M) (x : ℝ × ℝ) :
    0 ≤ (cellMollifiedBump M hM).toFun x := by
  change 0 ≤ ∫ t : ℝ × ℝ, unitBumpR2.toFun t * cellBoxInd M (x - t)
  exact integral_nonneg fun t => mul_nonneg (unitBumpR2_nonneg t) (cellBoxInd_nonneg M (x - t))

theorem cellMollifiedBump_supportedIn {M : ℕ} (hM : 1 ≤ M) :
    (cellMollifiedBump M hM).SupportedIn 2 := fun x hx =>
  cellMollified_eq_zero_outside hM fun hm => by
    simp only [Set.mem_prod, Set.mem_Icc] at hm; simp only [Nat.cast_ofNat] at hx
    rcases hx with h | h | h | h <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2]

theorem cellMollifiedBump_integral {M : ℕ} (hM : 1 ≤ M) :
    ∫ x : ℝ × ℝ, (cellMollifiedBump M hM).toFun x = 1 := by
  change ∫ x : ℝ × ℝ, (MeasureTheory.convolution unitBumpR2.toFun (cellBoxInd M)
    (ContinuousLinearMap.mul ℝ ℝ) volume) x = 1
  rw [MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
    unitBumpR2.integrable (integrable_cellBoxInd M)]
  change (∫ x : ℝ × ℝ, unitBumpR2.toFun x) * (∫ x : ℝ × ℝ, cellBoxInd M x) = 1
  rw [unitBumpR2_integral, integral_cellBoxInd hM, one_mul]

theorem cellMollifiedBump_pos_at_center {M : ℕ} (hM : 1 ≤ M) :
    0 < (cellMollifiedBump M hM).toFun ((2 * (M : ℝ))⁻¹, (2 * (M : ℝ))⁻¹) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let c : ℝ × ℝ := ((2 * (M : ℝ))⁻¹, (2 * (M : ℝ))⁻¹)
  let F : ℝ × ℝ → ℝ := fun t => unitBumpR2.toFun t * cellBoxInd M (c - t)
  change 0 < ∫ t : ℝ × ℝ, F t
  have hF_int : Integrable F volume :=
    (unitBumpR2.integrable.const_mul ((M : ℝ) ^ 2)).mono'
      (unitBumpR2.continuous.measurable.mul ((measurable_cellBoxInd M).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (unitBumpR2_nonneg t) (cellBoxInd_nonneg M _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (cellBoxInd_le M _) (unitBumpR2_nonneg t))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp (unitBumpR2.continuous.continuousAt (x := (0, 0)))
    (unitBumpR2.toFun (0, 0) / 2) (half_pos unitBumpR2_zero_pos)
  let δ : ℝ := min (r / 2) ((4 * (M : ℝ))⁻¹)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by positivity)
  let B : Set (ℝ × ℝ) := Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ
  have hB_m : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hB_le : ∀ t ∈ B, (unitBumpR2.toFun (0, 0) / 2) * (M : ℝ) ^ 2 ≤ F t := fun t ht => by
    have hdist : dist t (0, 0) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : |t.1| ≤ δ := abs_le.mpr ht.1
      have h2 : |t.2| ≤ δ := abs_le.mpr ht.2
      have hδr : δ ≤ r / 2 := min_le_left _ _
      exact ⟨by simpa [Real.dist_eq] using h1.trans_lt (by linarith),
             by simpa [Real.dist_eq] using h2.trans_lt (by linarith)⟩
    have hnear := hr_ball hdist
    rw [Real.dist_eq, abs_lt] at hnear
    have hδM : δ ≤ (4 * (M : ℝ))⁻¹ := min_le_right _ _
    have hcmem : c - t ∈ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) := by
      have h1 : (2 * (M : ℝ))⁻¹ - (4 * (M : ℝ))⁻¹ = (4 * (M : ℝ))⁻¹ := by field_simp [hMpos.ne']; ring
      have h2 : (2 * (M : ℝ))⁻¹ + (4 * (M : ℝ))⁻¹ ≤ (M : ℝ)⁻¹ := by
        rw [show (2 * (M : ℝ))⁻¹ + (4 * (M : ℝ))⁻¹ = 3 / (4 * (M : ℝ)) by field_simp [hMpos.ne']; ring,
          show (M : ℝ)⁻¹ = 4 / (4 * (M : ℝ)) by field_simp [hMpos.ne']]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact ⟨⟨by change 0 ≤ (2 * (M : ℝ))⁻¹ - t.1; linarith [ht.1.2, hδM, h1],
              by change (2 * (M : ℝ))⁻¹ - t.1 ≤ (M : ℝ)⁻¹; linarith [ht.1.1, hδM, h2]⟩,
             ⟨by change 0 ≤ (2 * (M : ℝ))⁻¹ - t.2; linarith [ht.2.2, hδM, h1],
              by change (2 * (M : ℝ))⁻¹ - t.2 ≤ (M : ℝ)⁻¹; linarith [ht.2.1, hδM, h2]⟩⟩
    dsimp only [F, cellBoxInd]; rw [Set.indicator_of_mem hcmem]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hmono : ∫ t in B, (unitBumpR2.toFun (0, 0) / 2) * (M : ℝ) ^ 2 ≤ ∫ t, F t := by
    refine (setIntegral_mono_on (integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      hF_int.integrableOn hB_m hB_le).trans ?_
    exact setIntegral_le_integral hF_int (Eventually.of_forall fun t => mul_nonneg (unitBumpR2_nonneg t) (cellBoxInd_nonneg M _))
  have hval : ∫ t in B, (unitBumpR2.toFun (0, 0) / 2) * (M : ℝ) ^ 2 =
      (2 * δ) ^ 2 * ((unitBumpR2.toFun (0, 0) / 2) * (M : ℝ) ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), show δ - -δ = 2 * δ by ring]; ring
  have hpos : 0 < (2 * δ) ^ 2 * ((unitBumpR2.toFun (0, 0) / 2) * (M : ℝ) ^ 2) :=
    mul_pos (sq_pos_of_pos (by linarith)) (mul_pos (half_pos unitBumpR2_zero_pos) (sq_pos_of_pos hMpos))
  linarith

/-! ### 2. Uniform `O(1/J)` Sup-Norm Riemann-Sum Approximation -/

/-- `(i, j)`-th sub-square of the `J × J` partition of `[-1/4, 1/4)²`. -/
def riemannSubBox (J : ℕ) (p : Fin J × Fin J) : Set (ℝ × ℝ) :=
  Set.Ico (-(1 / 4 : ℝ) + (p.1.1 : ℝ) / (2 * (J : ℝ))) (-(1 / 4 : ℝ) + ((p.1.1 : ℝ) + 1) / (2 * (J : ℝ))) ×ˢ
  Set.Ico (-(1 / 4 : ℝ) + (p.2.1 : ℝ) / (2 * (J : ℝ))) (-(1 / 4 : ℝ) + ((p.2.1 : ℝ) + 1) / (2 * (J : ℝ)))

/-- Lower-left corner of `riemannSubBox J p`. -/
def riemannSubPt (J : ℕ) (p : Fin J × Fin J) : ℝ × ℝ :=
  (-(1 / 4 : ℝ) + (p.1.1 : ℝ) / (2 * (J : ℝ)), -(1 / 4 : ℝ) + (p.2.1 : ℝ) / (2 * (J : ℝ)))

/-- Exact probability weight `∫_{riemannSubBox J p} unitBumpR2`. -/
def riemannWeight (J : ℕ) (p : Fin J × Fin J) : ℝ :=
  ∫ t in riemannSubBox J p, unitBumpR2.toFun t

/-- Finite convex combination of translated cell indicators approximating `cellMollifiedBump M hM`. -/
def cellRiemannApprox (M J : ℕ) (x : ℝ × ℝ) : ℝ :=
  ∑ p : Fin J × Fin J, riemannWeight J p * cellBoxInd M (x - riemannSubPt J p)

theorem riemannSubPt_mem_box {J : ℕ} (hJ : 1 ≤ J) (p : Fin J × Fin J) :
    |(riemannSubPt J p).1| ≤ 1 / 4 ∧ |(riemannSubPt J p).2| ≤ 1 / 4 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have h1 : (p.1.1 : ℝ) / (2 * (J : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have : (p.1.1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast p.1.2.le
    linarith
  have h2 : (p.2.1 : ℝ) / (2 * (J : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have : (p.2.1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast p.2.2.le
    linarith
  have h1nn : 0 ≤ (p.1.1 : ℝ) / (2 * (J : ℝ)) := by positivity
  have h2nn : 0 ≤ (p.2.1 : ℝ) / (2 * (J : ℝ)) := by positivity
  exact ⟨abs_le.mpr ⟨by dsimp [riemannSubPt]; linarith, by dsimp [riemannSubPt]; linarith⟩,
         abs_le.mpr ⟨by dsimp [riemannSubPt]; linarith, by dsimp [riemannSubPt]; linarith⟩⟩

theorem riemannWeight_nonneg (J : ℕ) (p : Fin J × Fin J) : 0 ≤ riemannWeight J p :=
  setIntegral_nonneg (measurableSet_Ico.prod measurableSet_Ico) fun t _ => unitBumpR2_nonneg t

private lemma riemannSubBox_pairwiseDisjoint (J : ℕ) :
    (Set.univ : Set (Fin J × Fin J)).PairwiseDisjoint (riemannSubBox J) := by
  intro p _ q _ hpq
  change Disjoint (riemannSubBox J p) (riemannSubBox J q)
  rw [Set.disjoint_left]; intro t htp htq
  apply hpq
  have h1d : ∀ (a b : Fin J) (u : ℝ),
      -(1 / 4 : ℝ) + (a.1 : ℝ) / (2 * (J : ℝ)) ≤ u → u < -(1 / 4 : ℝ) + ((a.1 : ℝ) + 1) / (2 * (J : ℝ)) →
      -(1 / 4 : ℝ) + (b.1 : ℝ) / (2 * (J : ℝ)) ≤ u → u < -(1 / 4 : ℝ) + ((b.1 : ℝ) + 1) / (2 * (J : ℝ)) →
      a = b := fun a b u ha1 ha2 hb1 hb2 => by
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) a.2)
    have hlt1 : (a.1 : ℝ) < (b.1 : ℝ) + 1 := by
      have : (a.1 : ℝ) / (2 * (J : ℝ)) < ((b.1 : ℝ) + 1) / (2 * (J : ℝ)) := by linarith
      exact (div_lt_div_iff_of_pos_right (by positivity)).mp this
    have hlt2 : (b.1 : ℝ) < (a.1 : ℝ) + 1 := by
      have : (b.1 : ℝ) / (2 * (J : ℝ)) < ((a.1 : ℝ) + 1) / (2 * (J : ℝ)) := by linarith
      exact (div_lt_div_iff_of_pos_right (by positivity)).mp this
    have h1 : a.1 < b.1 + 1 := by exact_mod_cast hlt1
    have h2 : b.1 < a.1 + 1 := by exact_mod_cast hlt2
    exact Fin.ext (by omega)
  exact Prod.ext (h1d p.1 q.1 t.1 htp.1.1 htp.1.2 htq.1.1 htq.1.2)
    (h1d p.2 q.2 t.2 htp.2.1 htp.2.2 htq.2.1 htq.2.2)

private lemma iUnion_riemannSubBox {J : ℕ} (hJ : 1 ≤ J) :
    (⋃ p : Fin J × Fin J, riemannSubBox J p) = Set.Ico (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Ico (-(1 / 4 : ℝ)) (1 / 4) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have h1d : ∀ u : ℝ, u ∈ Set.Ico (-(1 / 4 : ℝ)) (1 / 4) ↔
      ∃ i : Fin J, -(1 / 4 : ℝ) + (i.1 : ℝ) / (2 * (J : ℝ)) ≤ u ∧ u < -(1 / 4 : ℝ) + ((i.1 : ℝ) + 1) / (2 * (J : ℝ)) := fun u => by
    constructor
    · intro hu
      let idx : ℕ := ⌊(u + 1 / 4) * (2 * (J : ℝ))⌋₊
      have hnn : 0 ≤ (u + 1 / 4) * (2 * (J : ℝ)) := mul_nonneg (by linarith [hu.1]) (by positivity)
      have hlt : (u + 1 / 4) * (2 * (J : ℝ)) < (J : ℝ) := by nlinarith [hu.2]
      have hidx_lt : idx < J := (Nat.floor_lt hnn).mpr hlt
      refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
      · have hfl : (idx : ℝ) ≤ (u + 1 / 4) * (2 * (J : ℝ)) := Nat.floor_le hnn
        have hdiv : (idx : ℝ) / (2 * (J : ℝ)) ≤ u + 1 / 4 := (div_le_iff₀ (by positivity)).mpr hfl
        linarith
      · have hfl : (u + 1 / 4) * (2 * (J : ℝ)) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdiv : u + 1 / 4 < ((idx : ℝ) + 1) / (2 * (J : ℝ)) := (lt_div_iff₀ (by positivity)).mpr hfl
        linarith
    · rintro ⟨i, hi1, hi2⟩
      have hi_le : (i.1 : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast i.2
      have hhi : ((i.1 : ℝ) + 1) / (2 * (J : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
      exact ⟨by linarith [show 0 ≤ (i.1 : ℝ) / (2 * (J : ℝ)) by positivity], by linarith⟩
  ext t; simp only [Set.mem_iUnion, riemannSubBox, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨p, h1, h2⟩; exact ⟨(h1d t.1).mpr ⟨p.1, h1⟩, (h1d t.2).mpr ⟨p.2, h2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := (h1d t.1).mp h1
    obtain ⟨j, hj⟩ := (h1d t.2).mp h2
    exact ⟨(i, j), hi, hj⟩

theorem sum_riemannWeight {J : ℕ} (hJ : 1 ≤ J) :
    ∑ p : Fin J × Fin J, riemannWeight J p = 1 := by
  have hun : (⋃ p ∈ (Finset.univ : Finset (Fin J × Fin J)), riemannSubBox J p) =
      Set.Ico (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Ico (-(1 / 4 : ℝ)) (1 / 4) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_riemannSubBox hJ
  have hsum := integral_biUnion_finset (s := riemannSubBox J) (Finset.univ : Finset (Fin J × Fin J))
    (fun p _ => measurableSet_Ico.prod measurableSet_Ico)
    (fun p _ q _ hpq => riemannSubBox_pairwiseDisjoint J trivial trivial hpq)
    (fun p _ => unitBumpR2.integrable.integrableOn)
  rw [hun] at hsum
  have hfull : ∫ t in Set.Ico (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Ico (-(1 / 4 : ℝ)) (1 / 4), unitBumpR2.toFun t =
      ∫ t : ℝ × ℝ, unitBumpR2.toFun t := by
    rw [← integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
    refine integral_congr_ae ?_
    have hz1 : volume {t : ℝ × ℝ | t.1 = 1 / 4} = 0 := by
      rw [show {t : ℝ × ℝ | t.1 = 1 / 4} = {(1 / 4 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hz2 : volume {t : ℝ × ℝ | t.2 = 1 / 4} = 0 := by
      rw [show {t : ℝ × ℝ | t.2 = 1 / 4} = (Set.univ : Set ℝ) ×ˢ {(1 / 4 : ℝ)} by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [(by rw [ae_iff]; simpa using hz1 : ∀ᵐ t : ℝ × ℝ, t.1 ≠ 1 / 4),
      (by rw [ae_iff]; simpa using hz2 : ∀ᵐ t : ℝ × ℝ, t.2 ≠ 1 / 4)] with t ht1 ht2
    by_cases hmem : t ∈ Set.Ico (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Ico (-(1 / 4 : ℝ)) (1 / 4)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      refine (unitBumpR2_eq_zero_of_abs ?_).symm
      simp only [Set.mem_prod, Set.mem_Ico] at hmem
      by_contra hnot; push Not at hnot
      have ha1 := abs_le.mp hnot.1.le; have ha2 := abs_le.mp hnot.2.le
      exact hmem ⟨⟨ha1.1, lt_of_le_of_ne ha1.2 ht1⟩, ⟨ha2.1, lt_of_le_of_ne ha2.2 ht2⟩⟩
  change ∑ p : Fin J × Fin J, ∫ t in riemannSubBox J p, unitBumpR2.toFun t = 1
  rw [← hsum, hfull, unitBumpR2_integral]

/-- **Uniform `O(1/J)` Sup-Norm Riemann-Sum Approximation:** for EVERY `x ∈ ℝ²`,
`|(cellMollifiedBump M hM).toFun x - cellRiemannApprox M J x| ≤ 2 * unitBumpR2.supNorm * M² / J`. -/
theorem abs_cellMollifiedBump_sub_riemann_le {M J : ℕ} (hM : 1 ≤ M) (hJ : 1 ≤ J) (x : ℝ × ℝ) :
    |(cellMollifiedBump M hM).toFun x - cellRiemannApprox M J x| ≤
      2 * unitBumpR2.supNorm * (M : ℝ) ^ 2 / (J : ℝ) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  let h := (2 * (J : ℝ))⁻¹
  have hh_pos : 0 < h := by positivity
  let S : Set (ℝ × ℝ) := Set.Ico (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Ico (-(1 / 4 : ℝ)) (1 / 4)
  have hconv_S : (cellMollifiedBump M hM).toFun x =
      ∑ p : Fin J × Fin J, ∫ t in riemannSubBox J p, unitBumpR2.toFun t * cellBoxInd M (x - t) := by
    have hF_int : Integrable (fun t : ℝ × ℝ => unitBumpR2.toFun t * cellBoxInd M (x - t)) volume :=
      (unitBumpR2.integrable.const_mul ((M : ℝ) ^ 2)).mono'
        (unitBumpR2.continuous.measurable.mul ((measurable_cellBoxInd M).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (unitBumpR2_nonneg t) (cellBoxInd_nonneg M _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (cellBoxInd_le M _) (unitBumpR2_nonneg t))
    have hun : (⋃ p ∈ (Finset.univ : Finset (Fin J × Fin J)), riemannSubBox J p) = S := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_riemannSubBox hJ
    have hsum := integral_biUnion_finset (s := riemannSubBox J) (Finset.univ : Finset (Fin J × Fin J))
      (fun p _ => measurableSet_Ico.prod measurableSet_Ico)
      (fun p _ q _ hpq => riemannSubBox_pairwiseDisjoint J trivial trivial hpq)
      (fun p _ => hF_int.integrableOn)
    rw [hun] at hsum; rw [← hsum]
    change ∫ t : ℝ × ℝ, unitBumpR2.toFun t * cellBoxInd M (x - t) = _
    rw [← integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
    refine integral_congr_ae ?_
    have hz1 : volume {t : ℝ × ℝ | t.1 = 1 / 4} = 0 := by
      rw [show {t : ℝ × ℝ | t.1 = 1 / 4} = {(1 / 4 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hz2 : volume {t : ℝ × ℝ | t.2 = 1 / 4} = 0 := by
      rw [show {t : ℝ × ℝ | t.2 = 1 / 4} = (Set.univ : Set ℝ) ×ˢ {(1 / 4 : ℝ)} by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [(by rw [ae_iff]; simpa using hz1 : ∀ᵐ t : ℝ × ℝ, t.1 ≠ 1 / 4),
      (by rw [ae_iff]; simpa using hz2 : ∀ᵐ t : ℝ × ℝ, t.2 ≠ 1 / 4)] with t ht1 ht2
    by_cases hmem : t ∈ S
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have h0 : unitBumpR2.toFun t = 0 := unitBumpR2_eq_zero_of_abs (by
        simp only [S, Set.mem_prod, Set.mem_Ico] at hmem
        by_contra hnot; push Not at hnot
        have ha1 := abs_le.mp hnot.1.le; have ha2 := abs_le.mp hnot.2.le
        exact hmem ⟨⟨ha1.1, lt_of_le_of_ne ha1.2 ht1⟩, ⟨ha2.1, lt_of_le_of_ne ha2.2 ht2⟩⟩)
      rw [h0, zero_mul]
  let stripA : Set (ℝ × ℝ) := Set.Icc (x.1 - h) (x.1 + h) ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
  let stripB : Set (ℝ × ℝ) := Set.Icc (x.1 - (M : ℝ)⁻¹ - h) (x.1 - (M : ℝ)⁻¹ + h) ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
  let stripC : Set (ℝ × ℝ) := Set.Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Icc (x.2 - h) (x.2 + h)
  let stripD : Set (ℝ × ℝ) := Set.Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Icc (x.2 - (M : ℝ)⁻¹ - h) (x.2 - (M : ℝ)⁻¹ + h)
  let Bad : Set (ℝ × ℝ) := stripA ∪ stripB ∪ stripC ∪ stripD
  have hBad_m : MeasurableSet Bad :=
    (((measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)).union
      (measurableSet_Icc.prod measurableSet_Icc)).union (measurableSet_Icc.prod measurableSet_Icc)
  have hBad_vol : volume Bad ≤ ENNReal.ofReal (2 / (J : ℝ)) := by
    have hvol_h : ∀ c : ℝ, volume (Set.Icc (c - h) (c + h) ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) = ENNReal.ofReal ((2 * (J : ℝ))⁻¹) := fun c => by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; dsimp only [h]; field_simp [hJpos.ne']; ring
    have hvol_v : ∀ c : ℝ, volume (Set.Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Icc (c - h) (c + h)) = ENNReal.ofReal ((2 * (J : ℝ))⁻¹) := fun c => by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; dsimp only [h]; field_simp [hJpos.ne']; ring
    calc volume Bad
        ≤ volume (stripA ∪ stripB ∪ stripC) + volume stripD := measure_union_le _ _
      _ ≤ (volume (stripA ∪ stripB) + volume stripC) + volume stripD := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((volume stripA + volume stripB) + volume stripC) + volume stripD :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ = ENNReal.ofReal (2 / (J : ℝ)) := by
          rw [hvol_h x.1, hvol_h (x.1 - (M : ℝ)⁻¹), hvol_v x.2, hvol_v (x.2 - (M : ℝ)⁻¹),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp [hJpos.ne']; ring
  have hBad_fin : volume Bad ≠ ⊤ := ne_of_lt (hBad_vol.trans_lt ENNReal.ofReal_lt_top)
  let C : ℝ := unitBumpR2.supNorm * (M : ℝ) ^ 2
  have hC_nn : 0 ≤ C := mul_nonneg unitBumpR2.supNorm_nonneg (sq_nonneg _)
  have hpt : ∀ (p : Fin J × Fin J) (t : ℝ × ℝ), t ∈ riemannSubBox J p →
      |unitBumpR2.toFun t * (cellBoxInd M (x - t) - cellBoxInd M (x - riemannSubPt J p))| ≤
        Bad.indicator (fun _ => C) t := fun p t ht => by
    have hdt1 : 0 ≤ t.1 - (riemannSubPt J p).1 ∧ t.1 - (riemannSubPt J p).1 ≤ h := by
      have h1 : (p.1.1 : ℝ) / (2 * (J : ℝ)) + h = ((p.1.1 : ℝ) + 1) / (2 * (J : ℝ)) := by dsimp [h]; ring
      exact ⟨by dsimp [riemannSubPt]; linarith [ht.1.1], by dsimp [riemannSubPt]; linarith [ht.1.2, h1]⟩
    have hdt2 : 0 ≤ t.2 - (riemannSubPt J p).2 ∧ t.2 - (riemannSubPt J p).2 ≤ h := by
      have h2 : (p.2.1 : ℝ) / (2 * (J : ℝ)) + h = ((p.2.1 : ℝ) + 1) / (2 * (J : ℝ)) := by dsimp [h]; ring
      exact ⟨by dsimp [riemannSubPt]; linarith [ht.2.1], by dsimp [riemannSubPt]; linarith [ht.2.2, h2]⟩
    by_cases heq : cellBoxInd M (x - t) = cellBoxInd M (x - riemannSubPt J p)
    · rw [heq, sub_self, mul_zero, abs_zero]
      by_cases hmb : t ∈ Bad
      · rw [Set.indicator_of_mem hmb]; exact hC_nn
      · rw [Set.indicator_of_notMem hmb]
    · have htS : t ∈ S := by
        dsimp only [S]; rw [← iUnion_riemannSubBox hJ]; exact Set.mem_iUnion.mpr ⟨p, ht⟩
      have ht_bad : t ∈ Bad := by
        have hbox_ne : (x - t ∈ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹)) ≠
            (x - riemannSubPt J p ∈ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹)) := by
          intro hsame; apply heq; unfold cellBoxInd
          by_cases h1 : x - t ∈ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹) ×ˢ Set.Icc (0 : ℝ) ((M : ℝ)⁻¹)
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsame ▸ h1)]
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (hsame ▸ h1)]
        have h1d_diff : ∀ {u v : ℝ}, 0 ≤ u - v → u - v ≤ h →
            (0 ≤ x.1 - u ∧ x.1 - u ≤ (M : ℝ)⁻¹) ≠ (0 ≤ x.1 - v ∧ x.1 - v ≤ (M : ℝ)⁻¹) →
            u ∈ Set.Icc (x.1 - h) (x.1 + h) ∨ u ∈ Set.Icc (x.1 - (M : ℝ)⁻¹ - h) (x.1 - (M : ℝ)⁻¹ + h) := fun {u v} h0 hh hne => by
          by_contra hnot; push Not at hnot
          apply hne; apply propext; constructor <;> rintro ⟨ha, hb⟩
          · refine ⟨by linarith, ?_⟩
            by_contra hgt; push Not at hgt
            exact hnot.2 ⟨by linarith, by linarith⟩
          · refine ⟨?_, by linarith⟩
            by_contra hlt; push Not at hlt
            exact hnot.1 ⟨by linarith, by linarith⟩
        have h2d_diff : ∀ {u v : ℝ}, 0 ≤ u - v → u - v ≤ h →
            (0 ≤ x.2 - u ∧ x.2 - u ≤ (M : ℝ)⁻¹) ≠ (0 ≤ x.2 - v ∧ x.2 - v ≤ (M : ℝ)⁻¹) →
            u ∈ Set.Icc (x.2 - h) (x.2 + h) ∨ u ∈ Set.Icc (x.2 - (M : ℝ)⁻¹ - h) (x.2 - (M : ℝ)⁻¹ + h) := fun {u v} h0 hh hne => by
          by_contra hnot; push Not at hnot
          apply hne; apply propext; constructor <;> rintro ⟨ha, hb⟩
          · refine ⟨by linarith, ?_⟩
            by_contra hgt; push Not at hgt
            exact hnot.2 ⟨by linarith, by linarith⟩
          · refine ⟨?_, by linarith⟩
            by_contra hlt; push Not at hlt
            exact hnot.1 ⟨by linarith, by linarith⟩
        have ht1_icc : t.1 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨htS.1.1, htS.1.2.le⟩
        have ht2_icc : t.2 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨htS.2.1, htS.2.2.le⟩
        by_cases hc1 : (0 ≤ x.1 - t.1 ∧ x.1 - t.1 ≤ (M : ℝ)⁻¹) = (0 ≤ x.1 - (riemannSubPt J p).1 ∧ x.1 - (riemannSubPt J p).1 ≤ (M : ℝ)⁻¹)
        · have hc2 : (0 ≤ x.2 - t.2 ∧ x.2 - t.2 ≤ (M : ℝ)⁻¹) ≠ (0 ≤ x.2 - (riemannSubPt J p).2 ∧ x.2 - (riemannSubPt J p).2 ≤ (M : ℝ)⁻¹) := fun h2 =>
            hbox_ne (by simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_sub, Prod.snd_sub]; rw [hc1, h2])
          rcases h2d_diff hdt2.1 hdt2.2 hc2 with hC | hD
          · exact Or.inl (Or.inr ⟨ht1_icc, hC⟩)
          · exact Or.inr ⟨ht1_icc, hD⟩
        · rcases h1d_diff hdt1.1 hdt1.2 hc1 with hA | hB
          · exact Or.inl (Or.inl (Or.inl ⟨hA, ht2_icc⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hB, ht2_icc⟩))
      rw [Set.indicator_of_mem ht_bad, abs_mul, abs_of_nonneg (unitBumpR2_nonneg t)]
      have hdiff_le : |cellBoxInd M (x - t) - cellBoxInd M (x - riemannSubPt J p)| ≤ (M : ℝ) ^ 2 := by
        rw [abs_le]; exact ⟨by linarith [cellBoxInd_nonneg M (x - t), cellBoxInd_le M (x - riemannSubPt J p)],
          by linarith [cellBoxInd_le M (x - t), cellBoxInd_nonneg M (x - riemannSubPt J p)]⟩
      exact mul_le_mul ((le_abs_self _).trans (unitBumpR2.abs_le_supNorm t)) hdiff_le (abs_nonneg _) unitBumpR2.supNorm_nonneg
  have hdiff_eq : (cellMollifiedBump M hM).toFun x - cellRiemannApprox M J x =
      ∑ p : Fin J × Fin J, ∫ t in riemannSubBox J p,
        unitBumpR2.toFun t * (cellBoxInd M (x - t) - cellBoxInd M (x - riemannSubPt J p)) := by
    rw [hconv_S]; unfold cellRiemannApprox riemannWeight; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hi1 : IntegrableOn (fun t : ℝ × ℝ => unitBumpR2.toFun t * cellBoxInd M (x - t)) (riemannSubBox J p) volume :=
      ((unitBumpR2.integrable.const_mul ((M : ℝ) ^ 2)).mono'
        (unitBumpR2.continuous.measurable.mul ((measurable_cellBoxInd M).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (unitBumpR2_nonneg t) (cellBoxInd_nonneg M _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (cellBoxInd_le M _) (unitBumpR2_nonneg t))).integrableOn
    have hi2 : IntegrableOn (fun t : ℝ × ℝ => unitBumpR2.toFun t * cellBoxInd M (x - riemannSubPt J p)) (riemannSubBox J p) volume :=
      (unitBumpR2.integrable.mul_const _).integrableOn
    rw [← integral_mul_const, ← integral_sub hi1 hi2]
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun t _ => by ring
  rw [hdiff_eq]
  have hBad_int : Integrable (Bad.indicator (fun _ => C)) volume :=
    (integrableOn_const (hs := hBad_fin)).integrable_indicator hBad_m
  have hterm_le : ∀ p : Fin J × Fin J,
      |∫ t in riemannSubBox J p, unitBumpR2.toFun t * (cellBoxInd M (x - t) - cellBoxInd M (x - riemannSubPt J p))| ≤
        ∫ t in riemannSubBox J p, Bad.indicator (fun _ => C) t := fun p =>
    (abs_integral_le_integral_abs).trans (setIntegral_mono_on
      (((unitBumpR2.integrable.const_mul (2 * (M : ℝ) ^ 2)).mono'
        ((unitBumpR2.continuous.measurable.mul (((measurable_cellBoxInd M).comp (measurable_const.sub measurable_id)).sub measurable_const)).abs).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq]
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (unitBumpR2_nonneg t), mul_comm]
          have hd : |cellBoxInd M (x - t) - cellBoxInd M (x - riemannSubPt J p)| ≤ 2 * (M : ℝ) ^ 2 :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg (cellBoxInd_nonneg _ _), abs_of_nonneg (cellBoxInd_nonneg _ _)]
              linarith [cellBoxInd_le M (x - t), cellBoxInd_le M (x - riemannSubPt J p)])
          exact mul_le_mul_of_nonneg_right hd (unitBumpR2_nonneg t))).integrableOn)
      hBad_int.integrableOn (measurableSet_Ico.prod measurableSet_Ico) (hpt p))
  calc |∑ p : Fin J × Fin J, ∫ t in riemannSubBox J p,
          unitBumpR2.toFun t * (cellBoxInd M (x - t) - cellBoxInd M (x - riemannSubPt J p))|
      ≤ ∑ p : Fin J × Fin J, |∫ t in riemannSubBox J p,
          unitBumpR2.toFun t * (cellBoxInd M (x - t) - cellBoxInd M (x - riemannSubPt J p))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin J × Fin J, ∫ t in riemannSubBox J p, Bad.indicator (fun _ => C) t := Finset.sum_le_sum fun p _ => hterm_le p
    _ = ∫ t in S, Bad.indicator (fun _ => C) t := by
        have hun : (⋃ p ∈ (Finset.univ : Finset (Fin J × Fin J)), riemannSubBox J p) = S := by
          simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_riemannSubBox hJ
        rw [← hun]
        exact (integral_biUnion_finset (Finset.univ : Finset (Fin J × Fin J))
          (fun p _ => measurableSet_Ico.prod measurableSet_Ico)
          (fun p _ q _ hpq => riemannSubBox_pairwiseDisjoint J trivial trivial hpq)
          (fun p _ => hBad_int.integrableOn)).symm
    _ ≤ ∫ t : ℝ × ℝ, Bad.indicator (fun _ => C) t :=
        setIntegral_le_integral hBad_int (Eventually.of_forall fun t => by by_cases h : t ∈ Bad <;> simp [Set.indicator, h, hC_nn])
    _ = volume.real Bad * C := by rw [integral_indicator_const _ hBad_m, smul_eq_mul]
    _ ≤ (2 / (J : ℝ)) * C := by
        refine mul_le_mul_of_nonneg_right ?_ hC_nn
        rw [Measure.real_def, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 / (J : ℝ))]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_vol
    _ = 2 * unitBumpR2.supNorm * (M : ℝ) ^ 2 / (J : ℝ) := by dsimp [C]; ring

end
