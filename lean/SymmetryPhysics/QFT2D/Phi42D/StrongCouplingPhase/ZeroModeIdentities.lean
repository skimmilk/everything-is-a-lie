/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PurePhaseMeasures
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.TileEquivariance

/-!
# Zero-Mode Cell-Average Identity and Sign-Conditioned Expectation Formulas

Proves the exact identities connecting unit-cell averages, smeared continuum fields, and the
zero-mode coordinate `ω (0, 0)` under `dwMeasure` and the positive-zero-mode sign-conditioned
measure `dwMeasurePlus`:

1. `cellAvgRep_sum_ae_eq_zeroMode`: `(1 / N²) ∑_p cellAvgRep N p ω =ᵐ ω (0, 0)`.
2. `integral_phiSmeared_dwMeasurePlus_eq`:
   `∫ phiSmeared g ∂dwMeasurePlus = (∫_{unitSquare} g) * ∫ ω (0, 0) ∂dwMeasurePlus`.
3. `integral_cellAvg0_dwMeasurePlus_eq`:
   `∫ cellAvgRep N 0 0 ∂dwMeasurePlus = ∫ ω (0, 0) ∂dwMeasurePlus`.
4. `integral_phiTorusFn_dwPlus_eq`:
   `∫ phiTorusFn k hm f ∂doubleWellMeasurePlus = (∫_{ℝ²} f) * ∫ ω (0, 0) ∂doubleWellMeasurePlus`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma fourierBasis2D_zero_mode (y : ℝ × ℝ) : fourierBasis2D (0, 0) y = 1 := by
  have h0 : ¬ isPosMode2D (0, 0) := by simp [isPosMode2D]
  have hneg : -(0, 0) = ((0 : ℤ), (0 : ℤ)) := by simp
  simp [fourierBasis2D, h0, hneg]

private lemma abs_fourierBasis2D_le_two (k : ℤ × ℤ) (y : ℝ × ℝ) : |fourierBasis2D k y| ≤ 2 := by
  unfold fourierBasis2D; split_ifs
  · exact ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))).trans
      (by rw [mul_one, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  · exact ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))).trans
      (by rw [mul_one, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  · norm_num

private lemma wickSmeared_one_eq_zeroMode (m : ℝ) (K : ℕ) (ω : GFFSample) :
    wickSmeared m K 1 (fun _ => (1 : ℝ)) ω = ω (0, 0) := by
  unfold wickSmeared gffCutoff
  simp only [wickPoly_one, mul_one]
  rw [integral_finsetSum (box2D K) (f := fun k y => ω k * fourierBasis2D k y) fun k _ => by
    change IntegrableOn _ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume
    exact (continuous_const.mul (continuous_fourierBasis2D k)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)]
  have hmem : ((0 : ℤ), (0 : ℤ)) ∈ box2D K := by simp [box2D]
  rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ)) (fun k _ hk => by
    rw [integral_const_mul]
    have h0 := integral_unitSquare_fourierBasis2D_mul k (0, 0)
    simp only [fourierBasis2D_zero_mode, mul_one, if_neg hk] at h0
    rw [h0, mul_zero]) (fun h => absurd hmem h)]
  rw [integral_const_mul]; simp_rw [fourierBasis2D_zero_mode]
  have h1 := integral_unitSquare_fourierBasis2D_mul (0, 0) (0, 0)
  simp only [fourierBasis2D_zero_mode, mul_one, ↓reduceIte] at h1
  rw [h1, mul_one]

/-- The average of `cellAvgRep N p` over all `N²` cells `p ∈ Fin N × Fin N` equals `ω (0, 0)` a.e. -/
theorem cellAvgRep_sum_ae_eq_zeroMode {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    (fun ω => ((N : ℝ) ^ 2)⁻¹ * ∑ p : Fin N × Fin N, cellAvgRep N hN m₀ hm₀ p.1.1 p.2.1 ω) =ᵐ[torusGFFMeasure N hN m₀ hm₀]
      fun ω => ω (0, 0) := by
  have hNm : 0 < torusMass N m₀ := torusMass_pos hN hm₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1m : Measurable (fun _ : ℝ × ℝ => (1 : ℝ)) := measurable_const
  have h1b : ∀ y ∈ unitSquare, |(1 : ℝ)| ≤ 1 := fun _ _ => by norm_num
  have hconst_lim : (wickSmearedLimit (torusMass N m₀) hNm le_rfl h1m zero_le_one h1b : GFFSample → ℝ) =ᵐ[gffMeasure (torusMass N m₀) hNm]
      fun ω => ω (0, 0) := by
    have hlp : MemLp (fun ω : GFFSample => ω (0, 0)) 2 (gffMeasure (torusMass N m₀) hNm) :=
      (memLp_wickSmeared (torusMass N m₀) hNm 0 1 h1m zero_le_one h1b 2 (by simp)).ae_eq
        (Eventually.of_forall fun ω => wickSmeared_one_eq_zeroMode (torusMass N m₀) 0 ω)
    have hconst : ∀ K, wickSmearedLp (torusMass N m₀) hNm K 1 h1m zero_le_one h1b =
        hlp.toLp (fun ω => ω (0, 0)) := fun K => Lp.ext <| by
      filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared (torusMass N m₀) hNm K 1 h1m zero_le_one h1b 2 (by simp)),
        hlp.coeFn_toLp] with ω a1 a2
      dsimp only [wickSmearedLp]; rw [a1, a2, wickSmeared_one_eq_zeroMode]
    have heq : wickSmearedLimit (torusMass N m₀) hNm le_rfl h1m zero_le_one h1b =
        hlp.toLp (fun ω => ω (0, 0)) :=
      tendsto_nhds_unique (tendsto_wickSmearedLp _ hNm le_rfl h1m zero_le_one h1b)
        (by simp_rw [hconst]; exact tendsto_const_nhds)
    rw [heq]; exact hlp.coeFn_toLp
  have hsum_test : (fun y : ℝ × ℝ => ∑ p : Fin N × Fin N, ((N : ℝ) ^ 2)⁻¹ * cellInd N p.1.1 p.2.1 y) =ᵐ[volume.restrict unitSquare]
      fun _ => (1 : ℝ) := by
    have hgrid1 : ∀ j : Fin (N + 1), volume {y : ℝ × ℝ | y.1 = (j.1 : ℝ) / (N : ℝ)} = 0 := fun j => by
      rw [show {y : ℝ × ℝ | y.1 = (j.1 : ℝ) / (N : ℝ)} = {(j.1 : ℝ) / (N : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hgrid2 : ∀ j : Fin (N + 1), volume {y : ℝ × ℝ | y.2 = (j.1 : ℝ) / (N : ℝ)} = 0 := fun j => by
      rw [show {y : ℝ × ℝ | y.2 = (j.1 : ℝ) / (N : ℝ)} = (Set.univ : Set ℝ) ×ˢ {(j.1 : ℝ) / (N : ℝ)} by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [ae_restrict_mem measurableSet_unitSquare,
      ae_restrict_of_ae (ae_all_iff.mpr fun j : Fin (N + 1) => by rw [ae_iff]; simpa using hgrid1 j : ∀ᵐ y : ℝ × ℝ, ∀ j : Fin (N + 1), y.1 ≠ (j.1 : ℝ) / (N : ℝ)),
      ae_restrict_of_ae (ae_all_iff.mpr fun j : Fin (N + 1) => by rw [ae_iff]; simpa using hgrid2 j : ∀ᵐ y : ℝ × ℝ, ∀ j : Fin (N + 1), y.2 ≠ (j.1 : ℝ) / (N : ℝ))] with y hy hne1 hne2
    have hy1_lt : y.1 < 1 := lt_of_le_of_ne hy.1.2 (by simpa [div_self hNpos.ne'] using hne1 ⟨N, Nat.lt_succ_self N⟩)
    have hy2_lt : y.2 < 1 := lt_of_le_of_ne hy.2.2 (by simpa [div_self hNpos.ne'] using hne2 ⟨N, Nat.lt_succ_self N⟩)
    have hi_nn : 0 ≤ ⌊(N : ℝ) * y.1⌋ := Int.floor_nonneg.mpr (mul_nonneg hNpos.le hy.1.1)
    have hj_nn : 0 ≤ ⌊(N : ℝ) * y.2⌋ := Int.floor_nonneg.mpr (mul_nonneg hNpos.le hy.2.1)
    have hi_lt : ⌊(N : ℝ) * y.1⌋.toNat < N := by
      have h1 : (⌊(N : ℝ) * y.1⌋ : ℝ) < (N : ℝ) := (Int.floor_le _).trans_lt (by nlinarith)
      have h2 : ⌊(N : ℝ) * y.1⌋ < (N : ℤ) := by exact_mod_cast h1
      omega
    have hj_lt : ⌊(N : ℝ) * y.2⌋.toNat < N := by
      have h1 : (⌊(N : ℝ) * y.2⌋ : ℝ) < (N : ℝ) := (Int.floor_le _).trans_lt (by nlinarith)
      have h2 : ⌊(N : ℝ) * y.2⌋ < (N : ℤ) := by exact_mod_cast h1
      omega
    let p₀ : Fin N × Fin N := (⟨⌊(N : ℝ) * y.1⌋.toNat, hi_lt⟩, ⟨⌊(N : ℝ) * y.2⌋.toNat, hj_lt⟩)
    have hp1 : (p₀.1.1 : ℝ) = (⌊(N : ℝ) * y.1⌋ : ℝ) := by dsimp [p₀]; exact_mod_cast Int.toNat_of_nonneg hi_nn
    have hp2 : (p₀.2.1 : ℝ) = (⌊(N : ℝ) * y.2⌋ : ℝ) := by dsimp [p₀]; exact_mod_cast Int.toNat_of_nonneg hj_nn
    have hmem0 : (p₀.1.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((p₀.1.1 : ℝ) + 1) * (N : ℝ)⁻¹ ∧
        (p₀.2.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((p₀.2.1 : ℝ) + 1) * (N : ℝ)⁻¹ := by
      rw [hp1, hp2]
      refine ⟨(mul_inv_le_iff₀ hNpos).mpr (by linarith [Int.floor_le ((N : ℝ) * y.1)]),
              (le_mul_inv_iff₀ hNpos).mpr (by linarith [Int.lt_floor_add_one ((N : ℝ) * y.1)]),
              (mul_inv_le_iff₀ hNpos).mpr (by linarith [Int.floor_le ((N : ℝ) * y.2)]),
              (le_mul_inv_iff₀ hNpos).mpr (by linarith [Int.lt_floor_add_one ((N : ℝ) * y.2)])⟩
    rw [Finset.sum_eq_single p₀ (fun p _ hp => by
      unfold cellInd
      have hnot : ¬ ((p.1.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((p.1.1 : ℝ) + 1) * (N : ℝ)⁻¹ ∧
          (p.2.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((p.2.1 : ℝ) + 1) * (N : ℝ)⁻¹) := by
        intro hm; apply hp; ext
        · have hne_l := hne1 ⟨p.1.1, by omega⟩; have hne_r := hne1 ⟨p.1.1 + 1, by omega⟩
          rw [div_eq_mul_inv] at hne_l hne_r
          have hlt1 : (p.1.1 : ℝ) * (N : ℝ)⁻¹ < y.1 := lt_of_le_of_ne hm.1 (Ne.symm hne_l)
          have hlt2 : y.1 < ((p.1.1 : ℝ) + 1) * (N : ℝ)⁻¹ := lt_of_le_of_ne hm.2.1 (by simpa [Nat.cast_add, Nat.cast_one] using hne_r)
          have ha : (p.1.1 : ℤ) < (p₀.1.1 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hmem0.2.1, mul_lt_mul_of_pos_right hlt1 hNpos, inv_mul_cancel₀ hNpos.ne'] : (p.1.1 : ℝ) < (p₀.1.1 : ℝ) + 1)
          have hb : (p₀.1.1 : ℤ) < (p.1.1 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hmem0.1, mul_lt_mul_of_pos_right hlt2 hNpos, inv_mul_cancel₀ hNpos.ne'] : (p₀.1.1 : ℝ) < (p.1.1 : ℝ) + 1)
          omega
        · have hne_l := hne2 ⟨p.2.1, by omega⟩; have hne_r := hne2 ⟨p.2.1 + 1, by omega⟩
          rw [div_eq_mul_inv] at hne_l hne_r
          have hlt1 : (p.2.1 : ℝ) * (N : ℝ)⁻¹ < y.2 := lt_of_le_of_ne hm.2.2.1 (Ne.symm hne_l)
          have hlt2 : y.2 < ((p.2.1 : ℝ) + 1) * (N : ℝ)⁻¹ := lt_of_le_of_ne hm.2.2.2 (by simpa [Nat.cast_add, Nat.cast_one] using hne_r)
          have ha : (p.2.1 : ℤ) < (p₀.2.1 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hmem0.2.2.2, mul_lt_mul_of_pos_right hlt1 hNpos, inv_mul_cancel₀ hNpos.ne'] : (p.2.1 : ℝ) < (p₀.2.1 : ℝ) + 1)
          have hb : (p₀.2.1 : ℤ) < (p.2.1 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hmem0.2.2.1, mul_lt_mul_of_pos_right hlt2 hNpos, inv_mul_cancel₀ hNpos.ne'] : (p₀.2.1 : ℝ) < (p.2.1 : ℝ) + 1)
          omega
      rw [if_neg hnot, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    unfold cellInd; rw [if_pos hmem0, inv_mul_cancel₀ (by positivity)]
  have hLp_sum : ((N : ℝ) ^ 2)⁻¹ • (∑ p : Fin N × Fin N, wickSmearedLimit (torusMass N m₀) hNm le_rfl
        (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)) =
      wickSmearedLimit (torusMass N m₀) hNm le_rfl h1m zero_le_one h1b := by
    have hsum_lim : Tendsto (fun K => ((N : ℝ) ^ 2)⁻¹ • ∑ p : Fin N × Fin N, wickSmearedLp (torusMass N m₀) hNm K 1
        (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)) atTop
        (nhds (((N : ℝ) ^ 2)⁻¹ • ∑ p : Fin N × Fin N, wickSmearedLimit (torusMass N m₀) hNm le_rfl
          (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y))) :=
      (tendsto_finsetSum Finset.univ fun p _ => tendsto_wickSmearedLp _ hNm le_rfl _ _ _).const_smul _
    refine tendsto_nhds_unique hsum_lim ((tendsto_wickSmearedLp _ hNm le_rfl h1m zero_le_one h1b).congr fun K => Lp.ext ?_)
    filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared _ hNm K 1 h1m zero_le_one h1b 2 (by simp)),
      Lp.coeFn_smul (((N : ℝ) ^ 2)⁻¹) (∑ p : Fin N × Fin N, wickSmearedLp (torusMass N m₀) hNm K 1
        (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)),
      lp_coeFn_finset_sum Finset.univ (fun p : Fin N × Fin N => wickSmearedLp (torusMass N m₀) hNm K 1
        (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)),
      ae_all_iff.mpr fun p : Fin N × Fin N => MemLp.coeFn_toLp (memLp_wickSmeared _ hNm K 1
        (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y) 2 (by simp))] with ω a1 a2 a3 a4
    dsimp only [wickSmearedLp] at a1 a2 a3 a4 ⊢
    rw [a1, a2, Pi.smul_apply, smul_eq_mul, a3]; simp_rw [a4]; unfold wickSmeared
    have hcont : Continuous fun x : ℝ × ℝ => wickPoly 1 (gffVar (torusMass N m₀) K) (gffCutoff K ω x) :=
      (continuous_wickPoly 1 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_fourierBasis2D _))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
    rw [Finset.mul_sum]; simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun p _ =>
      (integrableOn_const (C := ((N : ℝ) ^ 2)⁻¹ * (max C 0 * (N : ℝ) ^ 2)) (hs := by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((hcont.measurable.mul (measurable_cellInd N p.1.1 p.2.1)).const_mul _).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹), abs_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
            (abs_cellInd_le N p.1.1 p.2.1 y) (abs_nonneg _) (le_max_right _ _)) (by positivity))]
    refine integral_congr_ae (hsum_test.mono fun y hy => ?_)
    dsimp only at hy ⊢; rw [← hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  filter_upwards [hconst_lim,
    Lp.coeFn_smul (((N : ℝ) ^ 2)⁻¹) (∑ p : Fin N × Fin N, wickSmearedLimit (torusMass N m₀) hNm le_rfl
      (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)),
    lp_coeFn_finset_sum Finset.univ (fun p : Fin N × Fin N => wickSmearedLimit (torusMass N m₀) hNm le_rfl
      (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)),
    ae_all_iff.mpr fun p : Fin N × Fin N => wickLimitRep_ae_eq (torusMass N m₀) hNm le_rfl
      (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)] with ω h1 h2 h3 h4
  dsimp only [cellAvgRep]
  rw [← h1, ← hLp_sum, h2, Pi.smul_apply, smul_eq_mul, h3]
  congr 1; exact Finset.sum_congr rfl fun p _ => h4 p

private lemma integrable_of_memLp_gff {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {F : GFFSample → ℝ} (hF : MemLp F 2 (gffMeasure m hm)) :
    Integrable F (dwMeasure m hm lam hlam b c) ∧ Integrable F (dwMeasurePlus m hm lam hlam b c) := by
  let ν := gffMeasure m hm
  have hG2 : Integrable (fun ω => (Real.exp (-dwAction m hm lam b c ω)) ^ 2) ν :=
    (integrable_exp_neg_dwAction m hm hlam b c (by norm_num : (0 : ℝ) ≤ 2)).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hG_lp : MemLp (fun ω => Real.exp (-dwAction m hm lam b c ω)) 2 ν :=
    (memLp_two_iff_integrable_sq (Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c).neg).aestronglyMeasurable).mpr hG2
  have hprod : Integrable (fun ω => Real.exp (-dwAction m hm lam b c ω) * F ω) ν := hG_lp.integrable_mul hF
  have hi_dw : Integrable F (dwMeasure m hm lam hlam b c) := by
    unfold dwMeasure
    refine ((integrable_withDensity_iff_integrable_smul₀
      (f := fun ω => Real.toNNReal (Real.exp (-dwAction m hm lam b c ω)))
      (Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c).neg).real_toNNReal.aemeasurable).mpr
      (hprod.congr (Eventually.of_forall fun ω => by simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]))).smul_measure ENNReal.ofReal_ne_top
  exact ⟨hi_dw, (hi_dw.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure (dwMeasurePlus_le_two_smul hm hlam b c)⟩

/-- **Exact Sign-Conditioned Translation-Averaging Identity:**
for every bounded measurable `g` on `unitSquare`,
`∫ phiSmeared g ∂dwMeasurePlus = (∫_{unitSquare} g) * ∫ ω (0, 0) ∂dwMeasurePlus`. -/
theorem integral_phiSmeared_dwMeasurePlus_eq {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) :
    ∫ ω, phiSmeared m hm hg_meas hM hg_bd ω ∂dwMeasurePlus m hm lam hlam b c =
      (∫ y in unitSquare, g y) * ∫ ω, ω (0, 0) ∂dwMeasurePlus m hm lam hlam b c := by
  let μp := dwMeasurePlus m hm lam hlam b c
  let ν := gffMeasure m hm
  have hmode_lp : ∀ k : ℤ × ℤ, MemLp (fun ω : GFFSample => ω k) 2 ν := fun k => by
    have h1 := memLp_wickSmeared m hm (max k.1.natAbs k.2.natAbs) 1 (continuous_fourierBasis2D k).measurable
      (by norm_num : (0 : ℝ) ≤ 2) (fun y _ => abs_fourierBasis2D_le_two k y) 2 (by simp)
    refine h1.ae_eq (Eventually.of_forall fun ω => ?_)
    unfold wickSmeared gffCutoff; simp only [wickPoly_one]
    rw [setIntegral_congr_fun measurableSet_unitSquare fun y _ => Finset.sum_mul (box2D _) _ (fourierBasis2D k y),
      integral_finsetSum (box2D _) fun l _ => by
        change IntegrableOn _ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume
        exact ((continuous_const.mul (continuous_fourierBasis2D l)).mul (continuous_fourierBasis2D k)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)]
    have hk_mem : k ∈ box2D (max k.1.natAbs k.2.natAbs) := by
      simp only [box2D, Finset.mem_product, Finset.mem_Icc]
      have h1 : k.1.natAbs ≤ max k.1.natAbs k.2.natAbs := le_max_left _ _
      have h2 : k.2.natAbs ≤ max k.1.natAbs k.2.natAbs := le_max_right _ _
      omega
    rw [Finset.sum_eq_single k (fun l _ hlk => by
      have : (fun y => ω l * fourierBasis2D l y * fourierBasis2D k y) = fun y => ω l * (fourierBasis2D l y * fourierBasis2D k y) :=
        funext fun _ => mul_assoc _ _ _
      rw [this, integral_const_mul, integral_unitSquare_fourierBasis2D_mul, if_neg hlk, mul_zero])
      (fun h => absurd hk_mem h)]
    have : (fun y => ω k * fourierBasis2D k y * fourierBasis2D k y) = fun y => ω k * (fourierBasis2D k y * fourierBasis2D k y) :=
      funext fun _ => mul_assoc _ _ _
    rw [this, integral_const_mul, integral_unitSquare_fourierBasis2D_mul, if_pos rfl, mul_one]
  have hmode_zero : ∀ k : ℤ × ℤ, k ≠ (0, 0) → ∫ ω, ω k ∂μp = 0 := fun k hk => by
    let a : ℝ × ℝ := if k.1 ≠ 0 then ((2 * (k.1 : ℝ))⁻¹, 0) else (0, (2 * (k.2 : ℝ))⁻¹)
    have hphase : 2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2) = Real.pi := by
      dsimp only [a]; split_ifs with h1
      · have h1r : (k.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1; field_simp [h1r]; ring
      · push Not at h1
        have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
        have h2r : (k.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2; field_simp [h2r]; ring
    have hflip : ∀ ω : GFFSample, gffTranslate a ω k = -ω k := fun ω => by
      rcases isPosMode2D_trichotomy k with ⟨rfl, _, _⟩ | ⟨hpos, _⟩ | ⟨hneg, hpos⟩
      · exact absurd rfl hk
      · simp only [gffTranslate, hpos, ↓reduceIte, hphase, Real.cos_pi, Real.sin_pi]; ring
      · have hph_neg : 2 * Real.pi * (((-k).1 : ℝ) * a.1 + ((-k).2 : ℝ) * a.2) = -Real.pi := by
          simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; linarith
        simp only [gffTranslate, hneg, hpos, ↓reduceIte, hph_neg, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]; ring
    have heq := (measurePreserving_gffTranslate_dwPlus hm hlam b c a).integral_comp
      (gffTranslateEquiv a).measurableEmbedding (fun ω => ω k)
    have hneg_int : ∫ ω, gffTranslate a ω k ∂μp = -∫ ω, ω k ∂μp := by
      simp_rw [hflip]; exact integral_neg _
    linarith
  have hK_eq : ∀ K : ℕ, ∫ ω, wickSmeared m K 1 g ω ∂μp = (∫ y in unitSquare, g y) * ∫ ω, ω (0, 0) ∂μp := fun K => by
    have hrew : ∀ ω : GFFSample, wickSmeared m K 1 g ω =
        ∑ k ∈ box2D K, (∫ y in unitSquare, fourierBasis2D k y * g y) * ω k := fun ω => by
      unfold wickSmeared gffCutoff; simp only [wickPoly_one]
      have hsub : ∀ k : ℤ × ℤ, IntegrableOn (fun y => ω k * fourierBasis2D k y * g y) unitSquare volume := fun k =>
        (integrableOn_const (C := |ω k| * 2 * M) (hs := by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (((continuous_const.mul (continuous_fourierBasis2D k)).measurable).mul hg_meas).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le_two k y) (abs_nonneg _))
              (hg_bd y hy) (abs_nonneg _) (by positivity))
      rw [setIntegral_congr_fun measurableSet_unitSquare fun y _ => Finset.sum_mul (box2D K) _ (g y),
        integral_finsetSum (box2D K) fun k _ => hsub k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (fun y => ω k * fourierBasis2D k y * g y) = fun y => ω k * (fourierBasis2D k y * g y) := funext fun _ => mul_assoc _ _ _
      rw [this, integral_const_mul, mul_comm]
    simp_rw [hrew]
    rw [integral_finsetSum (box2D K) fun k _ => (integrable_of_memLp_gff hm hlam b c (hmode_lp k)).2.const_mul _]
    have h0mem : ((0 : ℤ), (0 : ℤ)) ∈ box2D K := by simp [box2D]
    rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ)) (fun k _ hk => by
      rw [integral_const_mul, hmode_zero k hk, mul_zero]) (fun h => absurd h0mem h)]
    rw [integral_const_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_unitSquare fun y _ => by simp [fourierBasis2D_zero_mode]
  have hG2 : Integrable (fun ω => (Real.exp (-dwAction m hm lam b c ω)) ^ 2) ν :=
    (integrable_exp_neg_dwAction m hm hlam b c (by norm_num : (0 : ℝ) ≤ 2)).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hZpos : 0 < dwPartition m hm lam b c := dwPartition_pos m hm hlam b c
  have hlim_int : Tendsto (fun K => ∫ ω, wickSmeared m K 1 g ω ∂μp) atTop
      (nhds (∫ ω, phiSmeared m hm hg_meas hM hg_bd ω ∂μp)) := by
    have hnorm0 : Tendsto (fun K => ‖wickSmearedLp m hm K 1 hg_meas hM hg_bd - wickSmearedLimit m hm le_rfl hg_meas hM hg_bd‖) atTop (nhds 0) := by
      have := (tendsto_wickSmearedLp m hm le_rfl hg_meas hM hg_bd).sub (tendsto_const_nhds (x := wickSmearedLimit m hm le_rfl hg_meas hM hg_bd))
      rw [sub_self] at this; exact this.norm.trans_eq (by rw [norm_zero])
    let C_cs : ℝ := 2 * (dwPartition m hm lam b c)⁻¹ * Real.sqrt (∫ ω, (Real.exp (-dwAction m hm lam b c ω)) ^ 2 ∂ν)
    have hbound : ∀ K, |∫ ω, wickSmeared m K 1 g ω ∂μp - ∫ ω, phiSmeared m hm hg_meas hM hg_bd ω ∂μp| ≤
        C_cs * ‖wickSmearedLp m hm K 1 hg_meas hM hg_bd - wickSmearedLimit m hm le_rfl hg_meas hM hg_bd‖ := fun K => by
      have hK_lp := memLp_wickSmeared m hm K 1 hg_meas hM hg_bd 2 (by simp)
      have hL_lp : MemLp (phiSmeared m hm hg_meas hM hg_bd) 2 ν :=
        (Lp.memLp (wickSmearedLimit m hm le_rfl hg_meas hM hg_bd)).ae_eq (phiSmeared_ae_eq m hm hg_meas hM hg_bd).symm
      have hi1 := (integrable_of_memLp_gff hm hlam b c hK_lp).2
      have hi2 := (integrable_of_memLp_gff hm hlam b c hL_lp).2
      have hi_diff := (integrable_of_memLp_gff hm hlam b c (hK_lp.sub hL_lp)).1
      rw [← integral_sub hi1 hi2]
      refine abs_integral_le_integral_abs.trans ?_
      have hle2 : ∫ ω, |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω| ∂μp ≤
          2 * ∫ ω, |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω| ∂dwMeasure m hm lam hlam b c := by
        have hlin : ∫⁻ ω, ENNReal.ofReal |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω| ∂μp ≤
            (2 : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω| ∂dwMeasure m hm lam hlam b c :=
          (lintegral_mono' (dwMeasurePlus_le_two_smul hm hlam b c) le_rfl).trans_eq (lintegral_smul_measure _ _)
        have hhi1 : Integrable (fun ω => |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω|) μp := (hi1.sub hi2).abs
        have hhi2 : Integrable (fun ω => |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω|) (dwMeasure m hm lam hlam b c) := hi_diff.abs
        rw [← ofReal_integral_eq_lintegral_ofReal hhi1 (Eventually.of_forall fun _ => abs_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hhi2 (Eventually.of_forall fun _ => abs_nonneg _),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hlin
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))).mp hlin
      refine hle2.trans ?_
      rw [integral_dwMeasure_eq m hm hlam b c, ← mul_assoc]
      have hsq_eq : ∫ ω, (wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω) ^ 2 ∂ν =
          ‖wickSmearedLp m hm K 1 hg_meas hM hg_bd - wickSmearedLimit m hm le_rfl hg_meas hM hg_bd‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hK_lp, phiSmeared_ae_eq m hm hg_meas hM hg_bd,
          Lp.coeFn_sub (wickSmearedLp m hm K 1 hg_meas hM hg_bd) (wickSmearedLimit m hm le_rfl hg_meas hM hg_bd)] with ω a1 a2 a3
        rw [RCLike.inner_apply, conj_trivial, a3, Pi.sub_apply]
        dsimp only [wickSmearedLp]; rw [a1, ← a2, sq]
      have hint_cs : ∫ ω, Real.exp (-dwAction m hm lam b c ω) * |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω| ∂ν ≤
          Real.sqrt (∫ ω, (Real.exp (-dwAction m hm lam b c ω)) ^ 2 ∂ν) *
            ‖wickSmearedLp m hm K 1 hg_meas hM hg_bd - wickSmearedLimit m hm le_rfl hg_meas hM hg_bd‖ := by
        have hG_lp : MemLp (fun ω => Real.exp (-dwAction m hm lam b c ω)) 2 ν :=
          (memLp_two_iff_integrable_sq (Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c).neg).aestronglyMeasurable).mpr hG2
        have hD_lp : MemLp (fun ω => |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω|) 2 ν := (hK_lp.sub hL_lp).abs
        have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (hG_lp.toLp _) (hD_lp.toLp _))
        have hin : inner ℝ (hG_lp.toLp _) (hD_lp.toLp _) =
            ∫ ω, Real.exp (-dwAction m hm lam b c ω) * |wickSmeared m K 1 g ω - phiSmeared m hm hg_meas hM hg_bd ω| ∂ν := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hG_lp.coeFn_toLp, hD_lp.coeFn_toLp] with ω ha hb
          rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
        have hn1 : ‖hG_lp.toLp _‖ = Real.sqrt (∫ ω, (Real.exp (-dwAction m hm lam b c ω)) ^ 2 ∂ν) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; exact integral_congr_ae (hG_lp.coeFn_toLp.mono fun ω hω => by dsimp only; rw [hω, RCLike.inner_apply, conj_trivial, sq])
        have hn2 : ‖hD_lp.toLp _‖ = ‖wickSmearedLp m hm K 1 hg_meas hM hg_bd - wickSmearedLimit m hm le_rfl hg_meas hM hg_bd‖ := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (wickSmearedLp _ _ _ _ _ _ _ - _)),
            ← hsq_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; exact integral_congr_ae (hD_lp.coeFn_toLp.mono fun ω hω => by dsimp only; rw [hω, RCLike.inner_apply, conj_trivial, ← sq, sq_abs])
        rw [hin, hn1, hn2] at h1; exact h1
      dsimp only [C_cs]; rw [mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_cs (inv_nonneg.mpr hZpos.le)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    have hdiff0 : Tendsto (fun K => ∫ ω, wickSmeared m K 1 g ω ∂μp - ∫ ω, phiSmeared m hm hg_meas hM hg_bd ω ∂μp) atTop (nhds 0) :=
      squeeze_zero_norm (fun K => by simpa only [Real.norm_eq_abs] using hbound K)
        (by simpa [mul_zero] using hnorm0.const_mul C_cs)
    simpa only [sub_add_cancel, zero_add] using hdiff0.add (tendsto_const_nhds (x := ∫ ω, phiSmeared m hm hg_meas hM hg_bd ω ∂μp))
  exact tendsto_nhds_unique hlim_int (tendsto_const_nhds.congr fun K => (hK_eq K).symm)

/-- The pure `+`-phase expectation of `cellAvgRep N 0 0` equals `∫ ω (0, 0) ∂dwMeasurePlus`. -/
theorem integral_cellAvg0_dwMeasurePlus_eq {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    ∫ ω, cellAvgRep N hN m₀ hm₀ 0 0 ω ∂dwMeasurePlus (torusMass N m₀) (torusMass_pos hN hm₀) lam hlam b c =
      ∫ ω, ω (0, 0) ∂dwMeasurePlus (torusMass N m₀) (torusMass_pos hN hm₀) lam hlam b c := by
  have hNm := torusMass_pos hN hm₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let Φ0 := phiSmeared (torusMass N m₀) hNm (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y)
  have hμp_ae : cellAvgRep N hN m₀ hm₀ 0 0 =ᵐ[dwMeasurePlus (torusMass N m₀) hNm lam hlam b c] Φ0 := by
    have h1 : cellAvgRep N hN m₀ hm₀ 0 0 =ᵐ[gffMeasure (torusMass N m₀) hNm] Φ0 := by
      filter_upwards [wickLimitRep_ae_eq _ hNm le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y),
        phiSmeared_ae_eq _ hNm (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y)] with ω a1 a2
      dsimp only [cellAvgRep, Φ0]; rw [a1, ← a2]
    have hdw := ae_dw_of_ae_gff hNm hlam (b := b) (c := c) h1
    change ∀ᵐ ω ∂dwMeasurePlus (torusMass N m₀) hNm lam hlam b c, cellAvgRep N hN m₀ hm₀ 0 0 ω = Φ0 ω
    rw [ae_iff] at hdw ⊢
    have hle := dwMeasurePlus_le_two_smul hNm hlam b c {ω | ¬ cellAvgRep N hN m₀ hm₀ 0 0 ω = Φ0 ω}
    rw [Measure.smul_apply, smul_eq_mul, hdw, mul_zero] at hle
    exact le_antisymm hle zero_le
  rw [integral_congr_ae hμp_ae, integral_phiSmeared_dwMeasurePlus_eq hNm hlam b c]
  have hint_cell : ∫ y in unitSquare, cellInd N 0 0 y = 1 := by
    have hsub : Set.Icc (0 : ℝ) (N : ℝ)⁻¹ ×ˢ Set.Icc (0 : ℝ) (N : ℝ)⁻¹ ⊆ unitSquare := by
      have h1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
      exact Set.prod_mono (Set.Icc_subset_Icc_right h1) (Set.Icc_subset_Icc_right h1)
    have heq : cellInd N 0 0 = (Set.Icc (0 : ℝ) (N : ℝ)⁻¹ ×ˢ Set.Icc (0 : ℝ) (N : ℝ)⁻¹).indicator (fun _ => (N : ℝ) ^ 2) :=
      funext fun y => by
        unfold cellInd; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Set.indicator, Set.mem_prod, Set.mem_Icc]
        by_cases h : (0 : ℝ) ≤ y.1 ∧ y.1 ≤ (N : ℝ)⁻¹ ∧ (0 : ℝ) ≤ y.2 ∧ y.2 ≤ (N : ℝ)⁻¹
        · rw [if_pos h, if_pos ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩]
        · rw [if_neg h, if_neg fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => h ⟨h1, h2, h3, h4⟩]
    rw [heq, setIntegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
      Set.inter_eq_right.mpr hsub, setIntegral_const, Measure.real_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hNpos.le), smul_eq_mul, ← sq, inv_pow, inv_mul_cancel₀ (by positivity)]
  rw [hint_cell, one_mul]

/-- The pure `+`-phase expectation of `phiTorusFn k hm f` equals `(∫_{ℝ²} f) * ∫ ω (0, 0) ∂doubleWellMeasurePlus`
whenever `f.SupportedIn R` and `2 * R + 2 ≤ 2^k`. -/
theorem integral_phiTorusFn_dwPlus_eq {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (f : TestFnR2) (hf : f.SupportedIn R) :
    ∫ ω, phiTorusFn k hm f ω ∂doubleWellMeasurePlus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ =
      (∫ x : ℝ × ℝ, f.toFun x) * ∫ ω, ω (0, 0) ∂doubleWellMeasurePlus (2 ^ k) (pow2_ge_one k) m hm lam hlam σ := by
  unfold doubleWellMeasurePlus phiTorusFn phiTorus
  rw [integral_phiSmeared_dwMeasurePlus_eq]
  congr 1
  let L : ℕ := 2 ^ k
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have h2R : 2 * (R : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hk
  rw [integral_const_mul]
  have hsplit : ∫ y in unitSquare, torusEmbed L f.toFun y = ((L : ℝ) ^ 2)⁻¹ * ∫ x : ℝ × ℝ, f.toFun x := by
    have h1d : ∀ (g : ℝ → ℝ), Integrable g volume → (∀ t, t ∉ Set.Ioc (-(L : ℝ) / 2) ((L : ℝ) / 2) → g t = 0) →
        ∫ u in Set.Icc (0 : ℝ) 1, g (if u ≤ 1 / 2 then (L : ℝ) * u else (L : ℝ) * (u - 1)) = (L : ℝ)⁻¹ * ∫ t, g t := fun g hg hsupp => by
      have hIcc : ∫ u in Set.Icc (0 : ℝ) 1, g (if u ≤ 1 / 2 then (L : ℝ) * u else (L : ℝ) * (u - 1)) =
          (∫ u in Set.Ioc (0 : ℝ) (1 / 2), g ((L : ℝ) * u)) +
          (∫ u in Set.Ioc (1 / 2 : ℝ) 1, g ((L : ℝ) * (u - 1))) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))]
        · rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
            intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          congr 1
          · exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [if_pos hu.2]
          · exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [if_neg (not_le.mpr hu.1)]
        · have hi1 : IntegrableOn (fun u => g ((L : ℝ) * u)) (Set.Ioc 0 (1 / 2)) volume :=
            (hg.comp_mul_left' hLpos.ne').integrableOn
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
            (hi1.congr_fun (fun u hu => by rw [if_pos hu.2]) measurableSet_Ioc)
        · have hi2 : IntegrableOn (fun u => g ((L : ℝ) * (u - 1))) (Set.Ioc (1 / 2) 1) volume :=
            ((hg.comp_mul_left' hLpos.ne').comp_sub_right 1).integrableOn
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
            (hi2.congr_fun (fun u hu => by rw [if_neg (not_le.mpr hu.1)]) measurableSet_Ioc)
      rw [hIcc]
      have ha : ∫ u in Set.Ioc (0 : ℝ) (1 / 2), g ((L : ℝ) * u) = (L : ℝ)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) ((L : ℝ) / 2), g t := by
        rw [← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_of_le (by positivity),
          intervalIntegral.integral_comp_mul_left g hLpos.ne']
        simp [div_eq_inv_mul, mul_comm (L : ℝ)]
      have hb : ∫ u in Set.Ioc (1 / 2 : ℝ) 1, g ((L : ℝ) * (u - 1)) = (L : ℝ)⁻¹ * ∫ t in Set.Ioc (-(L : ℝ) / 2) (0 : ℝ), g t := by
        rw [← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_comp_sub_right (fun w => g ((L : ℝ) * w)) 1,
          intervalIntegral.integral_comp_mul_left g hLpos.ne']
        congr 2 <;> ring
      rw [ha, hb, ← mul_add, ← intervalIntegral.integral_of_le (by linarith : -(L : ℝ) / 2 ≤ 0),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2),
        add_comm, intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable,
        intervalIntegral.integral_of_le (by linarith : -(L : ℝ) / 2 ≤ (L : ℝ) / 2),
        setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hprod_int : IntegrableOn (torusEmbed L f.toFun) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      (integrableOn_const (C := f.supNorm) (hs := by rw [← unitSquare, volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (measurable_torusEmbed L f.measurable).aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_torusEmbed_le L f.abs_le_supNorm y)
    change ∫ y in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, torusEmbed L f.toFun y = _
    rw [Measure.volume_eq_prod, setIntegral_prod _ hprod_int]
    have hinner : ∀ y1 ∈ Set.Icc (0 : ℝ) 1,
        ∫ y2 in Set.Icc (0 : ℝ) 1, torusEmbed L f.toFun (y1, y2) =
          (L : ℝ)⁻¹ * ∫ x2 : ℝ, f.toFun (if y1 ≤ 1 / 2 then (L : ℝ) * y1 else (L : ℝ) * (y1 - 1), x2) := fun y1 _ => by
      let x1 := if y1 ≤ 1 / 2 then (L : ℝ) * y1 else (L : ℝ) * (y1 - 1)
      have hg_int : Integrable (fun x2 => f.toFun (x1, x2)) volume :=
        (f.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R : ℝ)) (b := (R : ℝ))) fun t ht => by
            by_contra hnot; simp only [Set.mem_Icc] at hnot; push Not at hnot
            exact ht (hf (x1, t) (by
              by_cases hlt : t < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl hlt))
              · push Not at hlt; exact Or.inr (Or.inr (Or.inr (hnot hlt).le)))))
      exact h1d (fun x2 => f.toFun (x1, x2)) hg_int fun x2 hx2 => hf (x1, x2) (by
        simp only [Set.mem_Ioc] at hx2; push Not at hx2
        by_cases hlt : x2 < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl hlt))
        · push Not at hlt; exact Or.inr (Or.inr (Or.inr (by linarith [hx2 (by linarith)]))))
    rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_const_mul]
    have hout_int : Integrable (fun x1 : ℝ => ∫ x2 : ℝ, f.toFun (x1, x2)) volume := f.integrable.integral_prod_left
    rw [h1d (fun x1 => ∫ x2 : ℝ, f.toFun (x1, x2)) hout_int fun x1 hx1 => by
      simp only [Set.mem_Ioc] at hx1; push Not at hx1
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x2 => hf (x1, x2) ?_)
      by_cases hlt : x1 < -(R : ℝ); · exact Or.inl hlt
      · push Not at hlt; exact Or.inr (Or.inl (by linarith [hx1 (by linarith)]))]
    rw [← mul_assoc, ← mul_inv, ← sq, ← integral_prod f.toFun f.integrable]
  rw [hsplit, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end

end SymmetryPhysics.QFT2D.Phi42D
