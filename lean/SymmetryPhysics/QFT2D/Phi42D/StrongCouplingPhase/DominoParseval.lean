/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellMeasure
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessTile

/-!
# Unit-Cell Averages, Domino Jumps, and Deterministic FTC + Parseval Bound

Defines the continuum unit-cell averages and horizontal `2 × 1` domino gradient jumps on
periodic tori `T²_{2h}`, and establishes the deterministic FTC + Cauchy–Schwarz + Parseval
kinetic energy bound:

1. **Unit-Cell & Domino Observables (`cellInd`, `cellAvgRep`, `dominoDiffInd`,
   `dominoJumpRep`, `dominoJumpRep_ae_eq_sub`):** continuum unit-cell averages `φ̄_{i, j}`
   and adjacent domino differences `ξ_{i, j} = φ̄_{2i+1, j} - φ̄_{2i, j}`.
2. **Deterministic FTC + Parseval Bound (`sum_dominoJumpCutoff_sq_le`):** proves
   `∑_{d : Fin h × Fin (2h)} (ξ_{d, K} ω)² ≤ ∑_{k ∈ box2D K} gffEig m k * (ω k)²` for
   every `h ≥ 1`, `m : ℝ`, `K : ℕ`, and `ω : GFFSample`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Unit-Cell Indicator, Cell Average, and Domino Jump Observables -/

/-- Normalized indicator `N² · 1_{[i/N, (i+1)/N] × [j/N, (j+1)/N]}` of unit cell `(i, j)` on `T²_N`. -/
def cellInd (N i j : ℕ) (y : ℝ × ℝ) : ℝ :=
  let w : ℝ := (N : ℝ)⁻¹
  if (i : ℝ) * w ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * w ∧
     (j : ℝ) * w ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * w then (N : ℝ) ^ 2 else 0

theorem measurable_cellInd (N i j : ℕ) : Measurable (cellInd N i j) := by
  unfold cellInd
  have hs : MeasurableSet {y : ℝ × ℝ | (i : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * (N : ℝ)⁻¹ ∧
      (j : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * (N : ℝ)⁻¹} :=
    (measurableSet_Ici.preimage measurable_fst).inter
      ((measurableSet_Iic.preimage measurable_fst).inter
        ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iic.preimage measurable_snd)))
  exact Measurable.ite hs measurable_const measurable_const

theorem abs_cellInd_le (N i j : ℕ) (y : ℝ × ℝ) : |cellInd N i j y| ≤ (N : ℝ) ^ 2 := by
  unfold cellInd; dsimp only; split_ifs
  · rw [abs_of_nonneg (sq_nonneg _)]
  · rw [abs_zero]; exact sq_nonneg _

/-- Continuum unit-cell field average `φ̄_{i, j}` on `T²_N` at mass `m₀ > 0`. -/
def cellAvgRep (N : ℕ) (hN : 1 ≤ N) (m₀ : ℝ) (hm₀ : 0 < m₀) (i j : ℕ) : GFFSample → ℝ :=
  wickLimitRep (torusMass N m₀) (torusMass_pos hN hm₀) le_rfl (measurable_cellInd N i j)
    (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N i j y)

theorem measurable_cellAvgRep (N : ℕ) (hN : 1 ≤ N) (m₀ : ℝ) (hm₀ : 0 < m₀) (i j : ℕ) :
    Measurable (cellAvgRep N hN m₀ hm₀ i j) :=
  measurable_wickLimitRep _ _ _ _ _ _

/-- Horizontal `2 × 1` domino difference test function `cellInd (2h) (2i+1) j - cellInd (2h) (2i) j`. -/
def dominoDiffInd (h i j : ℕ) (y : ℝ × ℝ) : ℝ :=
  cellInd (2 * h) (2 * i + 1) j y - cellInd (2 * h) (2 * i) j y

theorem measurable_dominoDiffInd (h i j : ℕ) : Measurable (dominoDiffInd h i j) :=
  (measurable_cellInd (2 * h) (2 * i + 1) j).sub (measurable_cellInd (2 * h) (2 * i) j)

theorem abs_dominoDiffInd_le (h i j : ℕ) (y : ℝ × ℝ) :
    |dominoDiffInd h i j y| ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2 := by
  unfold dominoDiffInd
  calc |cellInd (2 * h) (2 * i + 1) j y - cellInd (2 * h) (2 * i) j y|
      ≤ |cellInd (2 * h) (2 * i + 1) j y| + |cellInd (2 * h) (2 * i) j y| := abs_sub _ _
    _ ≤ ((2 * h : ℕ) : ℝ) ^ 2 + ((2 * h : ℕ) : ℝ) ^ 2 := add_le_add (abs_cellInd_le _ _ _ _) (abs_cellInd_le _ _ _ _)
    _ = 2 * ((2 * h : ℕ) : ℝ) ^ 2 := by ring

/-- Continuum horizontal domino gradient jump `ξ_{i, j} = φ̄_{2i+1, j} - φ̄_{2i, j}` on `T²_{2h}`. -/
def dominoJumpRep (h : ℕ) (hh : 1 ≤ h) (m₀ : ℝ) (hm₀ : 0 < m₀) (i j : ℕ) : GFFSample → ℝ :=
  wickLimitRep (torusMass (2 * h) m₀) (torusMass_pos (by omega) hm₀) le_rfl
    (measurable_dominoDiffInd h i j) (by positivity) (fun y _ => abs_dominoDiffInd_le h i j y)

theorem measurable_dominoJumpRep (h : ℕ) (hh : 1 ≤ h) (m₀ : ℝ) (hm₀ : 0 < m₀) (i j : ℕ) :
    Measurable (dominoJumpRep h hh m₀ hm₀ i j) :=
  measurable_wickLimitRep _ _ _ _ _ _

theorem dominoJumpRep_ae_eq_sub (h : ℕ) (hh : 1 ≤ h) (m₀ : ℝ) (hm₀ : 0 < m₀) (i j : ℕ) :
    dominoJumpRep h hh m₀ hm₀ i j =ᵐ[torusGFFMeasure (2 * h) (by omega) m₀ hm₀]
      fun ω => cellAvgRep (2 * h) (by omega) m₀ hm₀ (2 * i + 1) j ω -
        cellAvgRep (2 * h) (by omega) m₀ hm₀ (2 * i) j ω := by
  have hLm := torusMass_pos (L := 2 * h) (by omega) hm₀
  let L_neg := wickSmearedLimit (torusMass (2 * h) m₀) hLm le_rfl (measurable_cellInd (2 * h) (2 * i) j).neg
    (sq_nonneg _) (fun y _ => by simpa using abs_cellInd_le (2 * h) (2 * i) j y)
  let L_pos := wickSmearedLimit (torusMass (2 * h) m₀) hLm le_rfl (measurable_cellInd (2 * h) (2 * i) j)
    (sq_nonneg _) (fun y _ => abs_cellInd_le _ _ _ y)
  have h1 := wickSmearedLimit_add_ae hLm le_rfl (measurable_cellInd (2 * h) (2 * i + 1) j)
    (measurable_cellInd (2 * h) (2 * i) j).neg (sq_nonneg _) (sq_nonneg _)
    (fun y _ => abs_cellInd_le _ _ _ y) (fun y _ => by simpa using abs_cellInd_le (2 * h) (2 * i) j y)
  have hneg : (L_neg : GFFSample → ℝ) =ᵐ[gffMeasure (torusMass (2 * h) m₀) hLm]
      fun ω => -(L_pos : GFFSample → ℝ) ω := by
    have hLp : L_neg = -L_pos := by
      refine tendsto_nhds_unique (tendsto_wickSmearedLp _ hLm le_rfl _ _ _)
        (((tendsto_wickSmearedLp _ hLm le_rfl (measurable_cellInd (2 * h) (2 * i) j) (sq_nonneg _)
          (fun y _ => abs_cellInd_le _ _ _ y)).neg).congr fun K => Lp.ext ?_)
      filter_upwards [Lp.coeFn_neg (wickSmearedLp (torusMass (2 * h) m₀) hLm K 1 (measurable_cellInd (2 * h) (2 * i) j) (sq_nonneg _) (fun y _ => abs_cellInd_le _ _ _ y)),
        (memLp_wickSmeared _ hLm K 1 (measurable_cellInd (2 * h) (2 * i) j) (sq_nonneg _) (fun y _ => abs_cellInd_le _ _ _ y) 2 (by simp)).coeFn_toLp,
        (memLp_wickSmeared _ hLm K 1 (measurable_cellInd (2 * h) (2 * i) j).neg (sq_nonneg _) (fun y _ => by simpa using abs_cellInd_le (2 * h) (2 * i) j y) 2 (by simp)).coeFn_toLp]
        with ω hn ha hb
      dsimp only [wickSmearedLp] at hn ⊢
      rw [hn, Pi.neg_apply, ha, hb]; unfold wickSmeared; simp [wickPoly_one, integral_neg]
    rw [hLp]; exact Lp.coeFn_neg L_pos
  have heq_t : wickSmearedLimit (torusMass (2 * h) m₀) hLm le_rfl (measurable_dominoDiffInd h i j)
      (by positivity) (fun y _ => abs_dominoDiffInd_le h i j y) =
      wickSmearedLimit (torusMass (2 * h) m₀) hLm le_rfl
        ((measurable_cellInd (2 * h) (2 * i + 1) j).add (measurable_cellInd (2 * h) (2 * i) j).neg)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun y _ => (abs_add_le _ _).trans (add_le_add (abs_cellInd_le _ _ _ y) (by simpa using abs_cellInd_le (2 * h) (2 * i) j y))) :=
    wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl _ _ _ _ _ _ (Eventually.of_forall fun y => by
      dsimp only [dominoDiffInd, Pi.add_apply, Pi.neg_apply]; ring)
  filter_upwards [wickLimitRep_ae_eq (torusMass (2 * h) m₀) hLm le_rfl (measurable_dominoDiffInd h i j) (by positivity) (fun y _ => abs_dominoDiffInd_le h i j y),
    wickLimitRep_ae_eq (torusMass (2 * h) m₀) hLm le_rfl (measurable_cellInd (2 * h) (2 * i + 1) j) (sq_nonneg _) (fun y _ => abs_cellInd_le _ _ _ y),
    wickLimitRep_ae_eq (torusMass (2 * h) m₀) hLm le_rfl (measurable_cellInd (2 * h) (2 * i) j) (sq_nonneg _) (fun y _ => abs_cellInd_le _ _ _ y),
    h1, hneg] with ω hd hR hL ha1 hng
  dsimp only [dominoJumpRep, cellAvgRep] at hd hR hL ⊢
  rw [hd, heq_t, ha1, hng, hR, hL]; ring

/-! ### 2. Partial Derivative, 1D FTC + Cauchy–Schwarz, and Parseval Bound -/

private def d1FourierBasis2D (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ :=
  if isPosMode2D k then
    -(2 * Real.pi * (k.1 : ℝ)) * (Real.sqrt 2 * Real.sin (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)))
  else if isPosMode2D (-k) then
    (2 * Real.pi * ((-k).1 : ℝ)) * (Real.sqrt 2 * Real.cos (2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2)))
  else 0

private lemma continuous_d1FourierBasis2D (k : ℤ × ℤ) : Continuous (d1FourierBasis2D k) := by
  unfold d1FourierBasis2D; split_ifs <;> fun_prop

private lemma hasDerivAt_fourierBasis2D_fst (k : ℤ × ℤ) (t y : ℝ) :
    HasDerivAt (fun s => fourierBasis2D k (s, y)) (d1FourierBasis2D k (t, y)) t := by
  unfold fourierBasis2D d1FourierBasis2D; split_ifs with h1 h2
  · have hlin : HasDerivAt (fun s => 2 * Real.pi * ((k.1 : ℝ) * s + (k.2 : ℝ) * y)) (2 * Real.pi * (k.1 : ℝ)) t := by
      simpa [mul_one, add_zero] using ((hasDerivAt_id t).const_mul (k.1 : ℝ) |>.add_const ((k.2 : ℝ) * y)).const_mul (2 * Real.pi)
    have hcos := ((Real.hasDerivAt_cos _).comp t hlin).const_mul (Real.sqrt 2)
    rw [show Real.sqrt 2 * (-Real.sin (2 * Real.pi * ((k.1 : ℝ) * t + (k.2 : ℝ) * y)) * (2 * Real.pi * (k.1 : ℝ))) =
        -(2 * Real.pi * (k.1 : ℝ)) * (Real.sqrt 2 * Real.sin (2 * Real.pi * ((k.1 : ℝ) * t + (k.2 : ℝ) * y))) by ring] at hcos
    exact hcos
  · have hlin : HasDerivAt (fun s => 2 * Real.pi * (((-k).1 : ℝ) * s + ((-k).2 : ℝ) * y)) (2 * Real.pi * ((-k).1 : ℝ)) t := by
      simpa [mul_one, add_zero] using ((hasDerivAt_id t).const_mul ((-k).1 : ℝ) |>.add_const (((-k).2 : ℝ) * y)).const_mul (2 * Real.pi)
    have hsin := ((Real.hasDerivAt_sin _).comp t hlin).const_mul (Real.sqrt 2)
    rw [show Real.sqrt 2 * (Real.cos (2 * Real.pi * (((-k).1 : ℝ) * t + ((-k).2 : ℝ) * y)) * (2 * Real.pi * ((-k).1 : ℝ))) =
        (2 * Real.pi * ((-k).1 : ℝ)) * (Real.sqrt 2 * Real.cos (2 * Real.pi * (((-k).1 : ℝ) * t + ((-k).2 : ℝ) * y))) by ring] at hsin
    exact hsin
  · exact hasDerivAt_const t (1 : ℝ)

private lemma d1FourierBasis2D_eq_mode (k : ℤ × ℤ) (x : ℝ × ℝ) :
    d1FourierBasis2D k x =
      if isPosMode2D k then -(2 * Real.pi * (k.1 : ℝ)) * fourierBasis2D (-k) x
      else if isPosMode2D (-k) then (2 * Real.pi * ((-k).1 : ℝ)) * fourierBasis2D (-k) x
      else 0 := by
  rcases isPosMode2D_trichotomy k with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [d1FourierBasis2D, h1]
  · have hnn : - -k = k := neg_neg k
    simp only [d1FourierBasis2D, fourierBasis2D, h1, h2, hnn, ↓reduceIte]
  · simp only [d1FourierBasis2D, fourierBasis2D, h1, h2, ↓reduceIte]

private def d1GffCutoff (K : ℕ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D K, ω k * d1FourierBasis2D k x

private lemma integral_unitSquare_d1GffCutoff_sq (K : ℕ) (ω : GFFSample) :
    ∫ x in unitSquare, (d1GffCutoff K ω x) ^ 2 = ∑ k ∈ box2D K, (2 * Real.pi * (k.1 : ℝ)) ^ 2 * (ω k) ^ 2 := by
  let coeff : ℤ × ℤ → ℝ := fun k =>
    if isPosMode2D k then (2 * Real.pi * (k.1 : ℝ)) * ω (-k)
    else if isPosMode2D (-k) then -(2 * Real.pi * ((-k).1 : ℝ)) * ω (-k)
    else 0
  have hrew : ∀ x, d1GffCutoff K ω x = ∑ k ∈ box2D K, coeff k * fourierBasis2D k x := fun x => by
    unfold d1GffCutoff
    refine Finset.sum_nbij (fun k => -k) (fun _ hk => neg_mem_box2D hk)
      (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) fun k _ => ?_
    rw [d1FourierBasis2D_eq_mode]
    rcases isPosMode2D_trichotomy k with ⟨rfl, h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [coeff, h1]
    · have hnn : - -k = k := neg_neg k
      simp only [coeff, h1, h2, hnn, ↓reduceIte]; ring
    · have hnn : - -k = k := neg_neg k
      simp only [coeff, h1, h2, hnn, ↓reduceIte]; ring
  have hsq_rew : (fun x : ℝ × ℝ => (d1GffCutoff K ω x) ^ 2) = fun x =>
      ∑ k ∈ box2D K, ∑ l ∈ box2D K, (coeff k * coeff l) * (fourierBasis2D k x * fourierBasis2D l x) := funext fun x => by
    rw [hrew x, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hint_kl : ∀ k l, IntegrableOn (fun x => (coeff k * coeff l) * (fourierBasis2D k x * fourierBasis2D l x)) unitSquare volume := fun k l =>
    (continuous_const.mul ((continuous_fourierBasis2D k).mul (continuous_fourierBasis2D l))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [hsq_rew, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_kl k l]
  have hparseval : ∑ k ∈ box2D K, ∫ x in unitSquare, ∑ l ∈ box2D K, (coeff k * coeff l) * (fourierBasis2D k x * fourierBasis2D l x) =
      ∑ k ∈ box2D K, (coeff k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun l _ => hint_kl k l]
    simp_rw [integral_const_mul, integral_unitSquare_fourierBasis2D_mul]
    rw [Finset.sum_eq_single k (fun l _ hlk => by rw [if_neg (Ne.symm hlk), mul_zero]) (fun h => absurd hk h),
      if_pos rfl, mul_one, sq]
  rw [hparseval]
  refine Finset.sum_nbij (fun k => -k) (fun _ hk => neg_mem_box2D hk)
    (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) fun k _ => ?_
  rcases isPosMode2D_trichotomy k with ⟨rfl, h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [coeff, h1]
  · simp only [coeff, h1, ↓reduceIte, Prod.fst_neg, Int.cast_neg]; ring
  · simp only [coeff, h1, h2, ↓reduceIte, Prod.fst_neg, Int.cast_neg]; ring

private lemma cs_Icc_sq (a b : ℝ) (hab : a ≤ b) (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ s in Set.Icc a b, F s) ^ 2 ≤ (b - a) * ∫ s in Set.Icc a b, (F s) ^ 2 := by
  have h2 := ((hF.pow 2).continuousOn.integrableOn_compact isCompact_Icc : IntegrableOn (fun s => (F s) ^ 2) (Set.Icc a b) volume)
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a b) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hL2_1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Icc a b)) :=
    (memLp_two_iff_integrable_sq measurable_const.aestronglyMeasurable).mpr (by simp)
  have hL2_F : MemLp F 2 (volume.restrict (Set.Icc a b)) :=
    (memLp_two_iff_integrable_sq hF.measurable.aestronglyMeasurable).mpr h2
  have hcs := abs_real_inner_le_norm (hL2_1.toLp _) (hL2_F.toLp _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq
  have hLHS : inner ℝ (hL2_1.toLp _) (hL2_F.toLp _) = ∫ s in Set.Icc a b, F s := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hL2_1.coeFn_toLp, hL2_F.coeFn_toLp] with s h1s h2s; rw [h1s, h2s, RCLike.inner_apply, conj_trivial, mul_one]
  have hR1 : inner ℝ (hL2_1.toLp _) (hL2_1.toLp _) = b - a := by
    rw [L2.inner_def]
    have heq : ∫ s in Set.Icc a b, inner ℝ ((hL2_1.toLp _) s) ((hL2_1.toLp _) s) = ∫ _s in Set.Icc a b, (1 : ℝ) :=
      integral_congr_ae (hL2_1.coeFn_toLp.mono fun s hs => by dsimp only; rw [hs, RCLike.inner_apply, conj_trivial, mul_one])
    rw [heq, setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  have hR2 : inner ℝ (hL2_F.toLp _) (hL2_F.toLp _) = ∫ s in Set.Icc a b, (F s) ^ 2 := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hL2_F.coeFn_toLp] with s hs; rw [hs, RCLike.inner_apply, conj_trivial, sq]
  rwa [hLHS, hR1, hR2] at hsq

private lemma integral_Icc_shift (a w : ℝ) (F : ℝ → ℝ) :
    ∫ t in Set.Icc a (a + w), F t = ∫ u in Set.Icc 0 w, F (a + u) := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_add_left_eq_self (fun t => (Set.Icc a (a + w)).indicator F t) a]
  congr 1; ext u; by_cases hu : u ∈ Set.Icc 0 w
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show a + u ∈ Set.Icc a (a + w) from ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem]; intro h'; exact hu ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- Deterministic FTC + Cauchy–Schwarz + Parseval bound on the sum of squared UV-cutoff domino jumps. -/
theorem sum_dominoJumpCutoff_sq_le {h : ℕ} (hh : 1 ≤ h) (m : ℝ) (K : ℕ) (ω : GFFSample) :
    ∑ d : Fin h × Fin (2 * h), (wickSmeared m K 1 (dominoDiffInd h d.1.1 d.2.1) ω) ^ 2 ≤
      ∑ k ∈ box2D K, gffEig m k * (ω k) ^ 2 := by
  let N := 2 * h
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let w : ℝ := (N : ℝ)⁻¹
  have hwpos : 0 < w := inv_pos.mpr hNpos
  have hcont_d1 : Continuous (d1GffCutoff K ω) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_d1FourierBasis2D k)
  have hcont_φ : Continuous (gffCutoff K ω) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
  have hdomino : ∀ (i : Fin h) (j : Fin N),
      (wickSmeared m K 1 (dominoDiffInd h i.1 j.1) ω) ^ 2 ≤
        ∫ x in Set.Icc ((2 * i.1 : ℕ) * w) (((2 * i.1 + 2 : ℕ) : ℝ) * w) ×ˢ
               Set.Icc ((j.1 : ℝ) * w) (((j.1 : ℝ) + 1) * w), (d1GffCutoff K ω x) ^ 2 := fun i j => by
    let x0 : ℝ := (2 * i.1 : ℕ) * w
    let y0 : ℝ := (j.1 : ℝ) * w
    have hcell_int : ∀ r : ℕ, r < N →
        ∫ x in unitSquare, gffCutoff K ω x * cellInd N r j.1 x =
          (N : ℝ) ^ 2 * ∫ u in Set.Icc 0 w, ∫ v in Set.Icc 0 w, gffCutoff K ω ((r : ℝ) * w + u, y0 + v) := fun r hr => by
      let Rr : Set (ℝ × ℝ) := Set.Icc ((r : ℝ) * w) (((r : ℝ) + 1) * w) ×ˢ Set.Icc y0 (y0 + w)
      have hsub : Rr ⊆ unitSquare := fun x hx => by
        have hr1 : ((r : ℝ) + 1) * w ≤ 1 := by
          dsimp [w]; rw [← div_eq_mul_inv, div_le_one hNpos]; exact_mod_cast (by omega : r + 1 ≤ N)
        have hj1 : y0 + w ≤ 1 := by
          dsimp [y0, w]; rw [show (j.1 : ℝ) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ = ((j.1 : ℝ) + 1) / (N : ℝ) by ring, div_le_one hNpos]
          exact_mod_cast (by omega : j.1 + 1 ≤ N)
        exact ⟨⟨le_trans (by positivity) hx.1.1, hx.1.2.trans hr1⟩, ⟨le_trans (by positivity) hx.2.1, hx.2.2.trans hj1⟩⟩
      have hrew : ∫ x in unitSquare, gffCutoff K ω x * cellInd N r j.1 x =
          (N : ℝ) ^ 2 * ∫ x in Rr, gffCutoff K ω x := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_unitSquare,
          ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
        congr 1; ext x; by_cases hx : x ∈ Rr
        · have hc : (r : ℝ) * w ≤ x.1 ∧ x.1 ≤ ((r : ℝ) + 1) * w ∧ (j.1 : ℝ) * w ≤ x.2 ∧ x.2 ≤ ((j.1 : ℝ) + 1) * w := by
            refine ⟨hx.1.1, hx.1.2, hx.2.1, ?_⟩; have hy0 : y0 = (j.1 : ℝ) * w := rfl; linarith [hx.2.2]
          rw [Set.indicator_of_mem (hsub hx), Set.indicator_of_mem hx]; unfold cellInd; rw [if_pos hc]; ring
        · by_cases hxu : x ∈ unitSquare
          · rw [Set.indicator_of_mem hxu, Set.indicator_of_notMem hx]
            have hneg : cellInd N r j.1 x = 0 := by
              unfold cellInd; rw [if_neg]; intro hc; exact hx ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, by dsimp [y0]; linarith [hc.2.2.2]⟩⟩
            simp [hneg]
          · rw [Set.indicator_of_notMem hxu, Set.indicator_of_notMem hx]
      rw [hrew]; congr 1
      have hint_Rr : Integrable (gffCutoff K ω) ((volume.restrict (Set.Icc ((r : ℝ) * w) (((r : ℝ) + 1) * w))).prod (volume.restrict (Set.Icc y0 (y0 + w)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hcont_φ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint_Rr,
        show ((r : ℝ) + 1) * w = (r : ℝ) * w + w by ring, integral_Icc_shift ((r : ℝ) * w)]
      exact setIntegral_congr_fun measurableSet_Icc fun u _ => integral_Icc_shift y0 w _
    have hxi_eq : wickSmeared m K 1 (dominoDiffInd h i.1 j.1) ω =
        (N : ℝ) ^ 2 * ∫ u in Set.Icc 0 w, ∫ v in Set.Icc 0 w,
          ∫ t in Set.Icc (x0 + u) (x0 + u + w), d1GffCutoff K ω (t, y0 + v) := by
      have hi_cell : ∀ r : ℕ, IntegrableOn (fun x => gffCutoff K ω x * cellInd N r j.1 x) unitSquare volume := fun r => by
        obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont_φ.continuousOn
        exact (integrableOn_const (C := max C 0 * (N : ℝ) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hcont_φ.measurable.mul (measurable_cellInd _ _ _)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
              (abs_cellInd_le _ _ _ x) (abs_nonneg _) (le_max_right _ _))
      unfold wickSmeared; simp_rw [wickPoly_one, dominoDiffInd, mul_sub]
      rw [integral_sub (hi_cell (2 * i.1 + 1)) (hi_cell (2 * i.1)), hcell_int (2 * i.1 + 1) (by omega),
        hcell_int (2 * i.1) (by omega), ← mul_sub]
      congr 1
      have hint_uv : ∀ a : ℝ, IntegrableOn (fun u : ℝ => ∫ v in Set.Icc 0 w, gffCutoff K ω (a + u, y0 + v)) (Set.Icc 0 w) volume := fun a => by
        have hc : Continuous fun p : ℝ × ℝ => gffCutoff K ω (a + p.1, y0 + p.2) :=
          hcont_φ.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
        have hi2 : Integrable (fun p : ℝ × ℝ => gffCutoff K ω (a + p.1, y0 + p.2))
            ((volume.restrict (Set.Icc 0 w)).prod (volume.restrict (Set.Icc 0 w))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        exact hi2.integral_prod_left
      rw [← integral_sub (hint_uv (((2 * i.1 + 1 : ℕ) : ℝ) * w)) (hint_uv (((2 * i.1 : ℕ) : ℝ) * w))]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      have hint_v : ∀ a : ℝ, IntegrableOn (fun v : ℝ => gffCutoff K ω (a + u, y0 + v)) (Set.Icc 0 w) volume := fun a =>
        (hcont_φ.comp (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
      rw [← integral_sub (hint_v (((2 * i.1 + 1 : ℕ) : ℝ) * w)) (hint_v (((2 * i.1 : ℕ) : ℝ) * w))]
      refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
      have hderiv : ∀ t ∈ Set.uIcc (x0 + u) (x0 + u + w),
          HasDerivAt (fun s => gffCutoff K ω (s, y0 + v)) (d1GffCutoff K ω (t, y0 + v)) t := fun t _ => by
        unfold gffCutoff d1GffCutoff
        exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_fourierBasis2D_fst k t (y0 + v)).const_mul (ω k)
      have hint_d1 : IntervalIntegrable (fun t => d1GffCutoff K ω (t, y0 + v)) volume (x0 + u) (x0 + u + w) :=
        (hcont_d1.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_d1
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo] at hftc
      have hpt1 : ((2 * i.1 + 1 : ℕ) : ℝ) * w + u = x0 + u + w := by dsimp [x0]; push_cast; ring
      have hpt0 : ((2 * i.1 : ℕ) : ℝ) * w + u = x0 + u := rfl
      rw [hpt1, hpt0]; exact hftc.symm
    let G : ℝ → ℝ → ℝ := fun u v => ∫ t in Set.Icc (x0 + u) (x0 + u + w), d1GffCutoff K ω (t, y0 + v)
    have hG_eq : ∀ u v, G u v = ∫ r in Set.Icc 0 w, d1GffCutoff K ω (x0 + u + r, y0 + v) := fun u v =>
      integral_Icc_shift (x0 + u) w (fun t => d1GffCutoff K ω (t, y0 + v))
    have hG_cont_v : ∀ u, Continuous (G u) := fun u => by
      have heq : G u = fun v => ∫ r in Set.Icc 0 w, d1GffCutoff K ω (x0 + u + r, y0 + v) := funext (hG_eq u)
      rw [heq]
      have hcv : Continuous (Function.uncurry fun v r : ℝ => d1GffCutoff K ω (x0 + u + r, y0 + v)) := by
        show Continuous fun p : ℝ × ℝ => d1GffCutoff K ω (x0 + u + p.2, y0 + p.1)
        exact hcont_d1.comp (by fun_prop)
      exact continuous_parametric_integral_of_continuous hcv isCompact_Icc
    have hG_cont_u : Continuous (fun u => ∫ v in Set.Icc 0 w, G u v) := by
      have hG2 : Continuous (Function.uncurry G) := by
        have heq : Function.uncurry G = fun p : ℝ × ℝ => ∫ r in Set.Icc 0 w, d1GffCutoff K ω (x0 + p.1 + r, y0 + p.2) :=
          funext fun p => hG_eq p.1 p.2
        rw [heq]
        have hc2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) => d1GffCutoff K ω (x0 + p.1 + r, y0 + p.2)) := by
          show Continuous fun q : (ℝ × ℝ) × ℝ => d1GffCutoff K ω (x0 + q.1.1 + q.2, y0 + q.1.2)
          exact hcont_d1.comp (by fun_prop)
        exact continuous_parametric_integral_of_continuous hc2 isCompact_Icc
      exact continuous_parametric_integral_of_continuous hG2 isCompact_Icc
    have h1 := cs_Icc_sq 0 w hwpos.le (fun u => ∫ v in Set.Icc 0 w, G u v) hG_cont_u
    rw [sub_zero] at h1
    have h2 : ∀ u ∈ Set.Icc 0 w, (∫ v in Set.Icc 0 w, G u v) ^ 2 ≤
        w ^ 2 * ∫ v in Set.Icc 0 w, ∫ t in Set.Icc x0 (x0 + 2 * w), (d1GffCutoff K ω (t, y0 + v)) ^ 2 := fun u hu => by
      have hcs_v := cs_Icc_sq 0 w hwpos.le (G u) (hG_cont_v u)
      rw [sub_zero] at hcs_v
      refine hcs_v.trans ?_
      rw [sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hwpos.le
      rw [← integral_const_mul]
      have hG_sq_int : IntegrableOn (fun v => (G u v) ^ 2) (Set.Icc 0 w) volume :=
        ((hG_cont_v u).pow 2).continuousOn.integrableOn_compact isCompact_Icc
      have hR_int : IntegrableOn (fun v => w * ∫ t in Set.Icc x0 (x0 + 2 * w), (d1GffCutoff K ω (t, y0 + v)) ^ 2) (Set.Icc 0 w) volume := by
        have hc : Continuous fun v => ∫ t in Set.Icc x0 (x0 + 2 * w), (d1GffCutoff K ω (t, y0 + v)) ^ 2 :=
          continuous_parametric_integral_of_continuous
            ((hcont_d1.comp (continuous_snd.prodMk (continuous_const.add continuous_fst))).pow 2) isCompact_Icc
        exact (continuous_const.mul hc).continuousOn.integrableOn_compact isCompact_Icc
      refine setIntegral_mono_on hG_sq_int hR_int measurableSet_Icc fun v _ => ?_
      have hcs_t := cs_Icc_sq (x0 + u) (x0 + u + w) (by linarith) (fun t => d1GffCutoff K ω (t, y0 + v))
        (hcont_d1.comp (continuous_id.prodMk continuous_const))
      rw [show x0 + u + w - (x0 + u) = w by ring] at hcs_t
      refine hcs_t.trans (mul_le_mul_of_nonneg_left ?_ hwpos.le)
      exact setIntegral_mono_set (((hcont_d1.comp (continuous_id.prodMk continuous_const)).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun t ht => ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩)
    have h3 : ∫ u in Set.Icc 0 w, (∫ v in Set.Icc 0 w, G u v) ^ 2 ≤
        w ^ 3 * ∫ v in Set.Icc 0 w, ∫ t in Set.Icc x0 (x0 + 2 * w), (d1GffCutoff K ω (t, y0 + v)) ^ 2 := by
      refine (setIntegral_mono_on ((hG_cont_u.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc h2).trans_eq ?_
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hwpos.le, smul_eq_mul]; ring
    have h4 : ∫ v in Set.Icc 0 w, ∫ t in Set.Icc x0 (x0 + 2 * w), (d1GffCutoff K ω (t, y0 + v)) ^ 2 =
        ∫ x in Set.Icc ((2 * i.1 : ℕ) * w) (((2 * i.1 + 2 : ℕ) : ℝ) * w) ×ˢ
               Set.Icc ((j.1 : ℝ) * w) (((j.1 : ℝ) + 1) * w), (d1GffCutoff K ω x) ^ 2 := by
      have hx2 : ((2 * i.1 + 2 : ℕ) : ℝ) * w = x0 + 2 * w := by dsimp [x0]; push_cast; ring
      have hy1 : ((j.1 : ℝ) + 1) * w = y0 + w := by dsimp [y0]; ring
      have hint_dom : Integrable (fun x : ℝ × ℝ => (d1GffCutoff K ω x) ^ 2)
          ((volume.restrict (Set.Icc x0 (x0 + 2 * w))).prod (volume.restrict (Set.Icc y0 (y0 + w)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hcont_d1.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [hx2, hy1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_dom,
        ← integral_Icc_shift y0 w (fun y => ∫ t in Set.Icc x0 (x0 + 2 * w), (d1GffCutoff K ω (t, y)) ^ 2)]
    rw [hxi_eq, mul_pow]
    calc ((N : ℝ) ^ 2) ^ 2 * (∫ u in Set.Icc 0 w, ∫ v in Set.Icc 0 w, G u v) ^ 2
        ≤ ((N : ℝ) ^ 2) ^ 2 * (w * ∫ u in Set.Icc 0 w, (∫ v in Set.Icc 0 w, G u v) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((N : ℝ) ^ 2) ^ 2 * (w * (w ^ 3 * ∫ v in Set.Icc 0 w, ∫ t in Set.Icc x0 (x0 + 2 * w), (d1GffCutoff K ω (t, y0 + v)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hwpos.le) (by positivity)
      _ = ∫ x in Set.Icc ((2 * i.1 : ℕ) * w) (((2 * i.1 + 2 : ℕ) : ℝ) * w) ×ˢ
               Set.Icc ((j.1 : ℝ) * w) (((j.1 : ℝ) + 1) * w), (d1GffCutoff K ω x) ^ 2 := by
          rw [h4]; dsimp [w]; field_simp [hNpos.ne']
  have htile_sum : ∑ d : Fin h × Fin N,
      ∫ x in Set.Icc ((2 * d.1.1 : ℕ) * w) (((2 * d.1.1 + 2 : ℕ) : ℝ) * w) ×ˢ
             Set.Icc ((d.2.1 : ℝ) * w) (((d.2.1 : ℝ) + 1) * w), (d1GffCutoff K ω x) ^ 2 =
      ∫ x in unitSquare, (d1GffCutoff K ω x) ^ 2 := by
    have hIcc_Ico : ∀ (a b c d' : ℝ),
        ∫ x in Set.Icc a b ×ˢ Set.Icc c d', (d1GffCutoff K ω x) ^ 2 =
        ∫ x in Set.Ico a b ×ˢ Set.Ico c d', (d1GffCutoff K ω x) ^ 2 := fun a b c d' => by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        Measure.restrict_congr_set Ico_ae_eq_Icc.symm, Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
    simp_rw [hIcc_Ico]
    rw [show ∫ x in unitSquare, (d1GffCutoff K ω x) ^ 2 =
        ∫ x in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, (d1GffCutoff K ω x) ^ 2 from hIcc_Ico 0 1 0 1]
    let Dset : Fin h × Fin N → Set (ℝ × ℝ) := fun d =>
      Set.Ico ((2 * d.1.1 : ℕ) * w) (((2 * d.1.1 + 2 : ℕ) : ℝ) * w) ×ˢ
      Set.Ico ((d.2.1 : ℝ) * w) (((d.2.1 : ℝ) + 1) * w)
    have hunion : (⋃ d : Fin h × Fin N, Dset d) = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
      ext ⟨x, y⟩; simp only [Set.mem_iUnion, Dset, Set.mem_prod, Set.mem_Ico]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        have hi2 : ((2 * i.1 + 2 : ℕ) : ℝ) * w ≤ 1 := by
          dsimp [w]; rw [← div_eq_mul_inv, div_le_one hNpos]; exact_mod_cast (by omega : 2 * i.1 + 2 ≤ N)
        have hj1 : ((j.1 : ℝ) + 1) * w ≤ 1 := by
          dsimp [w]; rw [← div_eq_mul_inv, div_le_one hNpos]; exact_mod_cast (by omega : j.1 + 1 ≤ N)
        exact ⟨⟨le_trans (by positivity) hx1, lt_of_lt_of_le hx2 hi2⟩,
          ⟨le_trans (by positivity) hy1, lt_of_lt_of_le hy2 hj1⟩⟩
      · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        let i0 := ⌊x * (h : ℝ)⌋₊; let j0 := ⌊y * (N : ℝ)⌋₊
        have hi0 : i0 < h := (Nat.floor_lt (by positivity)).mpr (by nlinarith [show (0 : ℝ) < (h : ℝ) by positivity])
        have hj0 : j0 < N := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
        refine ⟨(⟨i0, hi0⟩, ⟨j0, hj0⟩), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have := Nat.floor_le (show 0 ≤ x * (h : ℝ) by positivity)
          dsimp only [i0, w, N] at this ⊢; push_cast; field_simp [hNpos.ne', (show (h : ℝ) ≠ 0 by positivity)]; linarith
        · have := Nat.lt_floor_add_one (x * (h : ℝ))
          dsimp only [i0, w, N] at this ⊢; push_cast; field_simp [hNpos.ne', (show (h : ℝ) ≠ 0 by positivity)]; linarith
        · have := Nat.floor_le (show 0 ≤ y * (N : ℝ) by positivity)
          dsimp only [j0, w] at this ⊢; rwa [mul_inv_le_iff₀ hNpos]
        · have := Nat.lt_floor_add_one (y * (N : ℝ))
          dsimp only [j0, w] at this ⊢; rwa [lt_mul_inv_iff₀ hNpos]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin h × Fin N)) Dset := by
      intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨⟨hax1, hax2⟩, ⟨hay1, hay2⟩⟩ ⟨⟨hbx1, hbx2⟩, ⟨hby1, hby2⟩⟩
      have hx_eq : a.1 = b.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne fun h' => hne (Fin.ext h') with h1 | h1
        · have : ((2 * a.1.1 + 2 : ℕ) : ℝ) ≤ (2 * b.1.1 : ℕ) := by exact_mod_cast (by omega : 2 * a.1.1 + 2 ≤ 2 * b.1.1)
          nlinarith
        · have : ((2 * b.1.1 + 2 : ℕ) : ℝ) ≤ (2 * a.1.1 : ℕ) := by exact_mod_cast (by omega : 2 * b.1.1 + 2 ≤ 2 * a.1.1)
          nlinarith
      have hy_eq : a.2 = b.2 := by
        by_contra hne
        rcases lt_or_gt_of_ne fun h' => hne (Fin.ext h') with h1 | h1
        · have : (a.2.1 : ℝ) + 1 ≤ (b.2.1 : ℝ) := by exact_mod_cast (by omega : a.2.1 + 1 ≤ b.2.1)
          nlinarith
        · have : (b.2.1 : ℝ) + 1 ≤ (a.2.1 : ℝ) := by exact_mod_cast (by omega : b.2.1 + 1 ≤ a.2.1)
          nlinarith
      exact hab (Prod.ext hx_eq hy_eq)
    rw [← hunion, show (⋃ d : Fin h × Fin N, Dset d) = ⋃ d ∈ (Finset.univ : Finset (Fin h × Fin N)), Dset d by simp]
    exact (integral_biUnion_finset Finset.univ (fun _ _ => measurableSet_Ico.prod measurableSet_Ico) hdisj
      fun d _ => ((hcont_d1.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)).symm
  calc ∑ d : Fin h × Fin N, (wickSmeared m K 1 (dominoDiffInd h d.1.1 d.2.1) ω) ^ 2
      ≤ ∑ d : Fin h × Fin N, ∫ x in Set.Icc ((2 * d.1.1 : ℕ) * w) (((2 * d.1.1 + 2 : ℕ) : ℝ) * w) ×ˢ
          Set.Icc ((d.2.1 : ℝ) * w) (((d.2.1 : ℝ) + 1) * w), (d1GffCutoff K ω x) ^ 2 :=
        Finset.sum_le_sum fun d _ => hdomino d.1 d.2
    _ = ∫ x in unitSquare, (d1GffCutoff K ω x) ^ 2 := htile_sum
    _ = ∑ k ∈ box2D K, (2 * Real.pi * (k.1 : ℝ)) ^ 2 * (ω k) ^ 2 := integral_unitSquare_d1GffCutoff_sq K ω
    _ ≤ ∑ k ∈ box2D K, gffEig m k * (ω k) ^ 2 := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (by unfold gffEig; nlinarith [sq_nonneg m, sq_nonneg (2 * Real.pi * (k.2 : ℝ))]) (sq_nonneg _)

end

end SymmetryPhysics.QFT2D.Phi42D
