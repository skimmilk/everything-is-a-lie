/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.SubcriticalGaussianJensen
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.HadamardSubadditive

/-!
# Uniform Exponential Integrability for the Subcritical (`β² < 4π`) 2D Massive Sine-Gordon Action

Passes the finite-box neutral-gas bound of `SubcriticalGaussianJensen` to `N → ∞` at fixed `δ > 0`
(`exists_unitGreenHeat_neutralGas_bound`) and deduces the uniform exponential moment bound
(`exists_uniform_exp_bound_sineGordonHeatAction`): for every mass `m > 0`, subcritical coupling
`β` with `β² < 4π`, coupling `g ∈ ℝ`, and vacuum angle `θ ∈ ℝ`, there exists `M > 0` independent
of `δ > 0` such that
`Integrable (fun ω => Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω)) (gffMeasure m hm)`
and `∫ ω, Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) ∂gffMeasure m hm ≤ M`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

lemma tendsto_integral_exp_neutralPairEnergy {K_seq : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ}
    {K_lim : ℝ × ℝ → ℝ × ℝ → ℝ} (n : ℕ) (β : ℝ)
    (hcont : ∀ N, Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) => K_seq N r.1 r.2))
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ N x y, |K_seq N x y| ≤ M)
    (hunif : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ x y, |K_seq N x y - K_lim x y| < ε) :
    Tendsto (fun N : ℕ => ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (K_seq N) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)))
      atTop (nhds (∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf K_lim p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)))) := by
  obtain ⟨M, hM_nn, hM_bd⟩ := hM
  have hE_bd : ∀ N (p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)),
      |neutralPairEnergyOf (K_seq N) p.1 p.2| ≤ 3 * (n : ℝ) ^ 2 * M := fun N p => by
    unfold neutralPairEnergyOf
    have h1 : |∑ i : Fin n, ∑ j : Fin n, K_seq N (p.1 i) (p.2 j)| ≤ (n : ℝ) ^ 2 * M := by
      calc |∑ i : Fin n, ∑ j : Fin n, K_seq N (p.1 i) (p.2 j)|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |K_seq N (p.1 i) (p.2 j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hM_bd _ _ _
        _ = (n : ℝ) ^ 2 * M := by simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
    have h2 : |∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (K_seq N (p.1 i) (p.1 j) + K_seq N (p.2 i) (p.2 j))| ≤ 2 * (n : ℝ) ^ 2 * M := by
      calc |∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (K_seq N (p.1 i) (p.1 j) + K_seq N (p.2 i) (p.2 j))|
          ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (|K_seq N (p.1 i) (p.1 j)| + |K_seq N (p.2 i) (p.2 j)|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_add_le _ _))
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (M + M) :=
            Finset.sum_le_sum fun i _ =>
              (Finset.sum_le_sum fun j _ => add_le_add (hM_bd _ _ _) (hM_bd _ _ _)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by linarith)
        _ = 2 * (n : ℝ) ^ 2 * M := by simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
    exact (abs_sub _ _).trans (by linarith)
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (β ^ 2 * (3 * (n : ℝ) ^ 2 * M))) ?_
    (integrable_const _) ?_ ?_
  · intro N
    have hE_cont : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
        neutralPairEnergyOf (K_seq N) p.1 p.2) := by
      unfold neutralPairEnergyOf
      exact (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
        (hcont N).comp (Continuous.prodMk ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_snd))).sub
        (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum _ fun j _ =>
          ((hcont N).comp (Continuous.prodMk ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst))).add
          ((hcont N).comp (Continuous.prodMk ((continuous_apply i).comp continuous_snd) ((continuous_apply j).comp continuous_snd))))
    exact (Real.continuous_exp.comp (continuous_const.mul hE_cont)).aestronglyMeasurable
  · intro N; refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hE_bd N p)) (sq_nonneg β))
  · refine Eventually.of_forall fun p => ?_
    have hpt : ∀ x y : ℝ × ℝ, Tendsto (fun N : ℕ => K_seq N x y) atTop (nhds (K_lim x y)) := fun x y => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hunif ε hε
      exact ⟨N₀, fun N hN => by simpa [Real.dist_eq] using hN₀ N hN x y⟩
    refine (Real.continuous_exp.tendsto _).comp (Tendsto.const_mul (β ^ 2) ?_)
    unfold neutralPairEnergyOf
    exact (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      hpt (p.1 i) (p.2 j)).sub (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum _ fun j _ => (hpt (p.1 i) (p.1 j)).add (hpt (p.2 i) (p.2 j)))

private lemma tendsto_integral_exp_heatCov {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (n : ℕ) (β : ℝ) :
    Tendsto (fun N : ℕ => ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (heatCov m δ N) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)))
      atTop (nhds (∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)))) := by
  refine tendsto_integral_exp_neutralPairEnergy n β (fun N => ?_) ?_ ?_
  · unfold heatCov
    exact continuous_finsetSum _ fun k _ =>
      (continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
        ((continuous_fourierBasis2D k).comp continuous_snd)
  · have hsum := summable_exp_neg_mul_gffEig_inv hm hδ
    refine ⟨2 * ∑' k : ℤ × ℤ, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹,
      mul_nonneg zero_le_two (tsum_nonneg fun k => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)),
      fun N x y => ?_⟩
    unfold heatCov
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc |∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y|
        ≤ ∑ k ∈ box2D N, |Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ box2D N, 2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) :=
          Finset.sum_le_sum fun k _ => by
            have hc := mul_nonneg (Real.exp_pos (-δ * gffEig m k)).le (inv_nonneg.mpr (gffEig_pos hm k).le)
            rw [abs_mul, abs_mul, abs_of_nonneg hc]
            have h1 := mul_le_mul (abs_fourierBasis2D_le k x) (abs_fourierBasis2D_le k y) (abs_nonneg _) (Real.sqrt_nonneg _)
            rw [hsq] at h1; linarith [mul_le_mul_of_nonneg_left h1 hc]
      _ = 2 * ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑' k : ℤ × ℤ, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ :=
          mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (box2D N) fun k _ =>
            mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)) zero_le_two
  · intro ε hε
    obtain ⟨N₀, hN₀⟩ := tendsto_unitGreenHeat_box2D_uniform hm hδ ε hε
    exact ⟨N₀, fun N hN x y => by simpa [heatCov] using hN₀ N hN x y⟩

/-- **Uniform-in-`δ` Neutral-Gas Bound for `unitGreenHeat m δ` (`0 < β² < 4π`):**
for every `m > 0` and `β² < 4π`, there exist `K₀ > 0` and `C ≥ 0` independent of `δ > 0` and `n : ℕ`
such that
`∫_{(T²)^{2n}} exp(β² E_{unitGreenHeat m δ}(x; y)) ≤ K₀ * C^n * n^n`. -/
theorem exists_unitGreenHeat_neutralGas_bound {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) :
    ∃ K₀ > 0, ∃ C ≥ 0, ∀ {δ : ℝ} (_hδ : 0 < δ) (n : ℕ),
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
          Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
        K₀ * C ^ n * (n : ℝ) ^ n := by
  obtain ⟨K₀, C_gas, hK₀_pos, hCgas_nn, hgas⟩ := exists_torusCoulombGas_rpow_bound hβ
  refine ⟨K₀, hK₀_pos, Real.exp (β ^ 2 / m ^ 2) * C_gas, mul_nonneg (Real.exp_pos _).le hCgas_nn,
    fun {δ} hδ n => ?_⟩
  have hlim_0 : Tendsto (fun N : ℕ => ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
      Real.exp (β ^ 2 * neutralPairEnergyOf (masslessHeatCov δ N) p.1 p.2)
      ∂((torusPowUnit n).prod (torusPowUnit n)))
    atTop (nhds (∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
      Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2)
      ∂((torusPowUnit n).prod (torusPowUnit n)))) := by
    refine tendsto_integral_exp_neutralPairEnergy n β (fun N => ?_) ?_ (tendsto_masslessHeatCov_uniform hδ)
    · unfold masslessHeatCov
      exact continuous_finsetSum _ fun k _ =>
        (continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
          ((continuous_fourierBasis2D k).comp continuous_snd)
    · have hsum := summable_masslessHeat_weight hδ
      refine ⟨2 * ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹,
        mul_nonneg zero_le_two (tsum_nonneg fun k => by
          by_cases hk : k = (0, 0)
          · simp [hk]
          · simp only [hk, ↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le)),
        fun N x y => ?_⟩
      unfold masslessHeatCov
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc |∑ k ∈ (box2D N).erase (0, 0), Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y|
          ≤ ∑ k ∈ (box2D N).erase (0, 0), |Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ (box2D N).erase (0, 0), 2 * (if k = (0, 0) then (0 : ℝ) else Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) :=
            Finset.sum_le_sum fun k hk => by
              have hk0 : k ≠ (0, 0) := (Finset.mem_erase.mp hk).1
              simp only [hk0, ↓reduceIte]
              have hc := mul_nonneg (Real.exp_pos (-δ * lapEigRect 1 1 k)).le (inv_nonneg.mpr (lapEigRect_one_pos hk0).le)
              rw [abs_mul, abs_mul, abs_of_nonneg hc]
              have h1 := mul_le_mul (abs_fourierBasis2D_le k x) (abs_fourierBasis2D_le k y) (abs_nonneg _) (Real.sqrt_nonneg _)
              rw [hsq] at h1; linarith [mul_le_mul_of_nonneg_left h1 hc]
        _ = 2 * ∑ k ∈ (box2D N).erase (0, 0), (if k = (0, 0) then (0 : ℝ) else Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑' k : ℤ × ℤ, (if k = (0, 0) then (0 : ℝ) else Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) :=
            mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun k _ => by
              by_cases hk : k = (0, 0)
              · simp [hk]
              · simp only [hk, ↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le)) zero_le_two
  have hle_lim : ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
      ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
      Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) *
        ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n)) :=
    le_of_tendsto_of_tendsto' (tendsto_integral_exp_heatCov hm hδ n β) (hlim_0.const_mul _) fun N =>
      integral_exp_heatCov_le_massless hm hδ N n β
  calc ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n))
      ≤ Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) *
        ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n)) := hle_lim
    _ ≤ Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) *
        ∫ p, (torusCoulombGasWeight 1 1 p.1 p.2) ^ (β ^ 2 / (4 * Real.pi))
          ∂((torusPowUnit n).prod (torusPowUnit n)) :=
        mul_le_mul_of_nonneg_left (integral_exp_torusMasslessGreenHeat_le hδ n hβ) (Real.exp_pos _).le
    _ ≤ Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) * (K₀ * C_gas ^ n * (n : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (hgas n).2 (Real.exp_pos _).le
    _ = K₀ * (Real.exp (β ^ 2 / m ^ 2) * C_gas) ^ n * (n : ℝ) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul, show (n : ℝ) * (β ^ 2 / m ^ 2) = (n : ℝ) * β ^ 2 / m ^ 2 by ring]; ring

/-- Complex Wick-ordered exponential vertex integral whose real part is `sineGordonHeatCutoff`. -/
def wickExpHeatCutoff (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) : ℂ :=
  ∫ x in unitSquare, ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ))

lemma wickExpHeatCutoff_re (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    (wickExpHeatCutoff m δ N β θ ω).re = sineGordonHeatCutoff m δ N β θ ω := by
  unfold wickExpHeatCutoff sineGordonHeatCutoff wickCosineHeat
  have hcont : Continuous (fun x : ℝ × ℝ =>
      ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ))) := by
    refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul ?_).add continuous_const))))
    unfold heatFieldCutoff
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
  have hint : IntegrableOn (fun x : ℝ × ℝ =>
      ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ))) unitSquare volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

lemma abs_sineGordonHeatCutoff_le_norm_wickExp (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    |sineGordonHeatCutoff m δ N β θ ω| ≤ ‖wickExpHeatCutoff m δ N β θ ω‖ := by
  rw [← wickExpHeatCutoff_re]; exact Complex.abs_re_le_norm _

lemma norm_wickExpHeatCutoff_le (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    ‖wickExpHeatCutoff m δ N β θ ω‖ ≤ Real.exp (β ^ 2 / 2 * heatVar m δ N) := by
  unfold wickExpHeatCutoff
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (s := unitSquare)
    (f := fun x : ℝ × ℝ => ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ)))
    (C := Real.exp (β ^ 2 / 2 * heatVar m δ N))
    (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)
    (fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
  simpa [Measure.real_def, volume_unitSquare] using hle

lemma measurable_wickExpHeatCutoff (m δ : ℝ) (N : ℕ) (β θ : ℝ) :
    Measurable (wickExpHeatCutoff m δ N β θ) := by
  let proj : GFFSample → (box2D N → ℝ) := fun ω k => ω k.1
  have hproj : Measurable proj := measurable_pi_lambda _ fun k => measurable_pi_apply k.1
  let F : (box2D N → ℝ) × (ℝ × ℝ) → ℂ := fun p =>
    ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((β * (∑ k : box2D N, Real.exp (-δ * gffEig m k.1 / 2) * p.1 k * fourierBasis2D k.1 p.2) + θ : ℝ) : ℂ))
  have hcont : Continuous F := by
    refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul ?_).add continuous_const))))
    exact continuous_finsetSum _ fun k _ =>
      (continuous_const.mul ((continuous_apply k).comp continuous_fst)).mul
        ((continuous_fourierBasis2D k.1).comp continuous_snd)
  have hmeas_int : Measurable fun v : box2D N → ℝ => ∫ x in unitSquare, F (v, x) :=
    hcont.stronglyMeasurable.integral_prod_right.measurable
  have hfac : wickExpHeatCutoff m δ N β θ = (fun v => ∫ x in unitSquare, F (v, x)) ∘ proj := by
    ext ω; dsimp only [Function.comp_apply, F, proj, wickExpHeatCutoff, heatFieldCutoff]
    refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach (box2D N)
      (fun k => Real.exp (-δ * gffEig m k / 2) * ω k * fourierBasis2D k x)]
  rw [hfac]; exact hmeas_int.comp hproj

/-- Exact `2n`-th neutral moment of `wickExpHeatCutoff` under `gffMeasure m hm` (independent of `θ`). -/
theorem integral_norm_sq_pow_wickExpHeatCutoff {m : ℝ} (hm : 0 < m) (δ : ℝ) (N n : ℕ) (β θ : ℝ) :
    ∫ ω : GFFSample, (‖wickExpHeatCutoff m δ N β θ ω‖ ^ 2) ^ n ∂gffMeasure m hm =
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (heatCov m δ N) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) := by
  have hnorm_expand : ∀ ω : GFFSample,
      (((‖wickExpHeatCutoff m δ N β θ ω‖ ^ 2) ^ n : ℝ) : ℂ) =
        ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
          ((Real.exp ((n : ℝ) * β ^ 2 * heatVar m δ N) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ k ∈ box2D N,
              (β * Real.exp (-δ * gffEig m k / 2) *
                ∑ r : Fin n, (fourierBasis2D k (p.1 r) - fourierBasis2D k (p.2 r))) * ω k : ℝ) : ℂ))
          ∂((torusPowUnit n).prod (torusPowUnit n)) := fun ω => by
    have hsq_c : (((‖wickExpHeatCutoff m δ N β θ ω‖ ^ 2) ^ n : ℝ) : ℂ) =
        (wickExpHeatCutoff m δ N β θ ω) ^ n * (star (wickExpHeatCutoff m δ N β θ ω)) ^ n := by
      push_cast; rw [← mul_pow]; congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hstar : star (wickExpHeatCutoff m δ N β θ ω) =
        ∫ y in unitSquare, ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ((β * heatFieldCutoff m δ N ω y + θ : ℝ) : ℂ))) := by
      rw [Complex.star_def, wickExpHeatCutoff, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_unitSquare fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
    let g₁ : ℝ × ℝ → ℂ := fun x => ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ))
    let g₂ : ℝ × ℝ → ℂ := fun y => ((Real.exp (β ^ 2 / 2 * heatVar m δ N) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * ((β * heatFieldCutoff m δ N ω y + θ : ℝ) : ℂ)))
    have hp1 : (wickExpHeatCutoff m δ N β θ ω) ^ n = ∫ x : Fin n → ℝ × ℝ, (∏ r : Fin n, g₁ (x r)) ∂torusPowUnit n := by
      unfold torusPowUnit
      rw [integral_pi_prod_complex (fun _ : Fin n => volume.restrict unitSquare) (fun _ => g₁)]
      simp [g₁, wickExpHeatCutoff]
    have hp2 : (star (wickExpHeatCutoff m δ N β θ ω)) ^ n = ∫ y : Fin n → ℝ × ℝ, (∏ r : Fin n, g₂ (y r)) ∂torusPowUnit n := by
      unfold torusPowUnit
      rw [integral_pi_prod_complex (fun _ : Fin n => volume.restrict unitSquare) (fun _ => g₂)]
      simp [g₂, hstar]
    rw [hsq_c, hp1, hp2, ← integral_prod_mul (μ := torusPowUnit n) (ν := torusPowUnit n)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [g₁, g₂]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
    rw [mul_mul_mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.exp_nat_mul, ← Real.exp_add, ← Complex.exp_add]
    congr 2
    · congr 1; ring
    · rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      have hpt : ∀ r : Fin n, Complex.I * ((β * heatFieldCutoff m δ N ω (p.1 r) + θ : ℝ) : ℂ) -
          Complex.I * ((β * heatFieldCutoff m δ N ω (p.2 r) + θ : ℝ) : ℂ) =
          Complex.I * ((β * (heatFieldCutoff m δ N ω (p.1 r) - heatFieldCutoff m δ N ω (p.2 r)) : ℝ) : ℂ) := fun r => by
        rw [← mul_sub, ← Complex.ofReal_sub]; congr 2; ring
      simp_rw [hpt, ← Finset.mul_sum, ← Complex.ofReal_sum]
      congr 2; unfold heatFieldCutoff
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
  let Φ : GFFSample → ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) → ℂ := fun ω p =>
    ((Real.exp ((n : ℝ) * β ^ 2 * heatVar m δ N) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ k ∈ box2D N,
        (β * Real.exp (-δ * gffEig m k / 2) *
          ∑ r : Fin n, (fourierBasis2D k (p.1 r) - fourierBasis2D k (p.2 r))) * ω k : ℝ) : ℂ))
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    refine measurable_const.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum (box2D N) fun k _ => ?_))))
    refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)).mul
      ((measurable_pi_apply k).comp measurable_fst)
    exact ((continuous_fourierBasis2D k).measurable.comp ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))).sub
      ((continuous_fourierBasis2D k).measurable.comp ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)))
  have hΦ_int : Integrable (Function.uncurry Φ) ((gffMeasure m hm).prod ((torusPowUnit n).prod (torusPowUnit n))) :=
    (integrable_const (Real.exp ((n : ℝ) * β ^ 2 * heatVar m δ N))).mono' hΦ_meas.aestronglyMeasurable
      (Eventually.of_forall fun ⟨ω, p⟩ => by
        dsimp only [Function.uncurry, Φ]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex, ← integral_ofReal_complex]
  simp_rw [hnorm_expand]
  change ∫ ω, (∫ p, Φ ω p ∂((torusPowUnit n).prod (torusPowUnit n))) ∂gffMeasure m hm = _
  rw [integral_integral_swap hΦ_int]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [Φ]
  let c : (ℤ × ℤ) → ℝ := fun k =>
    β * Real.exp (-δ * gffEig m k / 2) * ∑ r : Fin n, (fourierBasis2D k (p.1 r) - fourierBasis2D k (p.2 r))
  rw [integral_const_mul, integral_cexp_linear_gff m hm N c, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  let w : (ℤ × ℤ) → ℝ := fun k => Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹
  have hw_eq : ∑ k ∈ box2D N, (c k) ^ 2 * (gffEig m k)⁻¹ =
      β ^ 2 * ∑ k ∈ box2D N, w k * (∑ r : Fin n, (fourierBasis2D k (p.1 r) - fourierBasis2D k (p.2 r))) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c, w]
    have hexp : (Real.exp (-δ * gffEig m k / 2)) ^ 2 = Real.exp (-δ * gffEig m k) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linear_combination (β ^ 2 * (∑ r : Fin n, (fourierBasis2D k (p.1 r) - fourierBasis2D k (p.2 r))) ^ 2 *
      (gffEig m k)⁻¹) * hexp
  have hmode := sum_sq_mode_diff_eq (box2D N) (fun _ hk => neg_mem_box2D hk) w
    (fun k _ => by dsimp [w]; rw [gffEig_neg]) p.1 p.2
  have hvar : modeVarOf (box2D N) w = heatVar m δ N := rfl
  have hcov : modeCovOf (box2D N) w = heatCov m δ N := rfl
  rw [hw_eq, hmode, hvar, hcov]; ring

private lemma sum_range_two_mul_even_odd (u : ℝ) :
    ∀ K : ℕ, (∑ k ∈ Finset.range (2 * K), (u ^ k + (-u) ^ k) / (k.factorial : ℝ)) =
      2 * ∑ n ∈ Finset.range K, u ^ (2 * n) / ((2 * n).factorial : ℝ)
  | 0 => by simp
  | K + 1 => by
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul_even_odd u K, Finset.sum_range_succ, mul_add]
    have hodd : (-u) ^ (2 * K + 1) = -(u ^ (2 * K + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have heven : (-u) ^ (2 * K) = u ^ (2 * K) := by rw [pow_mul, neg_sq, ← pow_mul]
    rw [hodd, heven]; ring

private lemma tendsto_two_mul_even_exp_sum (u : ℝ) :
    Tendsto (fun K : ℕ => 2 * ∑ n ∈ Finset.range K, u ^ (2 * n) / ((2 * n).factorial : ℝ))
      atTop (nhds (Real.exp u + Real.exp (-u))) := by
  have h1 : HasSum (fun k : ℕ => u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have h2 : HasSum (fun k : ℕ => (-u) ^ k / (k.factorial : ℝ)) (Real.exp (-u)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-u)
  have hadd := h1.add h2
  simp_rw [← add_div] at hadd
  have h2K : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun K hK => by omega⟩
  exact (hadd.tendsto_sum_nat.comp h2K).congr fun K => sum_range_two_mul_even_odd u K

private lemma exp_le_even_partial_sum_add_tail {g v r B : ℝ} (hvr : |v| ≤ r) (hrB : r ≤ B) (K : ℕ) :
    Real.exp (g * v) ≤
      2 * (∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) * (r ^ 2) ^ n) +
        (Real.exp (|g| * B) + Real.exp (-(|g| * B)) -
          2 * ∑ n ∈ Finset.range K, (|g| * B) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  have hr_nn : 0 ≤ r := (abs_nonneg v).trans hvr
  set u : ℝ := |g| * r
  set U : ℝ := |g| * B
  have hu_nn : 0 ≤ u := mul_nonneg (abs_nonneg g) hr_nn
  have huU : u ≤ U := mul_le_mul_of_nonneg_left hrB (abs_nonneg g)
  have hgv : g * v ≤ u := (le_abs_self (g * v)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvr (abs_nonneg g))
  have hlim_u := (tendsto_two_mul_even_exp_sum u).sub
    (tendsto_const_nhds (x := 2 * ∑ n ∈ Finset.range K, u ^ (2 * n) / ((2 * n).factorial : ℝ)))
  have hlim_U := (tendsto_two_mul_even_exp_sum U).sub
    (tendsto_const_nhds (x := 2 * ∑ n ∈ Finset.range K, U ^ (2 * n) / ((2 * n).factorial : ℝ)))
  have hdiff_le : Real.exp u + Real.exp (-u) - 2 * ∑ n ∈ Finset.range K, u ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
      Real.exp U + Real.exp (-U) - 2 * ∑ n ∈ Finset.range K, U ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    refine le_of_tendsto_of_tendsto hlim_u hlim_U (eventually_ge_atTop K |>.mono fun M hKM => ?_)
    have hsplit : ∀ x : ℝ, (2 * ∑ n ∈ Finset.range M, x ^ (2 * n) / ((2 * n).factorial : ℝ)) -
        (2 * ∑ n ∈ Finset.range K, x ^ (2 * n) / ((2 * n).factorial : ℝ)) =
        2 * ∑ n ∈ Finset.Ico K M, x ^ (2 * n) / ((2 * n).factorial : ℝ) := fun x => by
      rw [← mul_sub, ← Finset.sum_Ico_eq_sub _ hKM]
    dsimp only; rw [hsplit u, hsplit U]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) zero_le_two
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_nn huU (2 * n)) (Nat.cast_nonneg _)
  have hpart : ∑ n ∈ Finset.range K, u ^ (2 * n) / ((2 * n).factorial : ℝ) =
      ∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) * (r ^ 2) ^ n :=
    Finset.sum_congr rfl fun n _ => by dsimp only [u]; rw [mul_pow, ← pow_mul]; ring
  have hexp1 : Real.exp (g * v) ≤ Real.exp u + Real.exp (-u) :=
    (Real.exp_le_exp.mpr hgv).trans (le_add_of_nonneg_right (Real.exp_pos (-u)).le)
  linarith [hdiff_le, hpart, hexp1]

/-- **Uniform Exponential Integrability for Subcritical (`β² < 4π`) 2D Massive Sine-Gordon on `T²`:**
for every `m > 0`, `β² < 4π`, `g ∈ ℝ`, and `θ ∈ ℝ`, there exists `M > 0` independent of `δ > 0`
such that `exp(g V_δ)` is integrable and `∫ exp(g V_δ) ∂gffMeasure m hm ≤ M` for all `δ > 0`. -/
theorem exists_uniform_exp_bound_sineGordonHeatAction {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ} (hδ : 0 < δ),
      Integrable (fun ω : GFFSample => Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω)) (gffMeasure m hm) ∧
      ∫ ω : GFFSample, Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) ∂gffMeasure m hm ≤ M := by
  obtain ⟨K₀, hK₀_pos, C, hC_nn, hgas⟩ := exists_unitGreenHeat_neutralGas_bound hm hβ
  refine ⟨2 * K₀ * Real.exp (|g| ^ 2 * C * Real.exp 1), by positivity, fun {δ} hδ => ?_⟩
  let μ := gffMeasure m hm
  let B_δ : ℝ := Real.exp (β ^ 2 / 2 * ∑' k : ℤ × ℤ, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹)
  have hsum := summable_exp_neg_mul_gffEig_inv hm hδ
  have hvar_le : ∀ N : ℕ, heatVar m δ N ≤ ∑' k : ℤ × ℤ, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ := fun N =>
    hsum.sum_le_tsum (box2D N) fun k _ => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
  have hW_le_B : ∀ N ω, ‖wickExpHeatCutoff m δ N β θ ω‖ ≤ B_δ := fun N ω =>
    (norm_wickExpHeatCutoff_le m δ N β θ ω).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hvar_le N) (by positivity)))
  have hV_le_B : ∀ N ω, |sineGordonHeatCutoff m δ N β θ ω| ≤ B_δ := fun N ω =>
    (abs_sineGordonHeatCutoff_le_norm_wickExp m δ N β θ ω).trans (hW_le_B N ω)
  have hL2 := tendsto_sineGordonHeatCutoff_toLp hm hδ β θ
  have hmeas_conv : TendstoInMeasure μ (fun N => sineGordonHeatCutoff m δ N β θ) atTop
      (sineGordonHeatAction m hm δ hδ β θ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun N => (measurable_sineGordonHeatCutoff m δ N β θ).aestronglyMeasurable)
      (Lp.aestronglyMeasurable _) ?_
    have hd := hL2.dist (tendsto_const_nhds (x := sineGordonHeatAction m hm δ hδ β θ))
    rw [dist_self] at hd
    have hnorm : Tendsto (fun N : ℕ => ENNReal.ofReal ‖(memLp_sineGordonHeatCutoff hm δ N β θ).toLp
        (sineGordonHeatCutoff m δ N β θ) - sineGordonHeatAction m hm δ hδ β θ‖) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [dist_eq_norm] using hd)
    refine hnorm.congr fun N => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ))
      (sineGordonHeatAction m hm δ hδ β θ), (memLp_sineGordonHeatCutoff hm δ N β θ).coeFn_toLp] with ω hsub hto
    simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, hto]
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas_conv.exists_seq_tendsto_ae
  have hVδ_le_B : ∀ᵐ ω ∂μ, |sineGordonHeatAction m hm δ hδ β θ ω| ≤ B_δ :=
    hφ_ae.mono fun ω hω => le_of_tendsto ((continuous_abs.tendsto _).comp hω) (Eventually.of_forall fun k => hV_le_B (φ k) ω)
  have hexp_δ_int : Integrable (fun ω => Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω)) μ :=
    (integrable_const (Real.exp (|g| * B_δ))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).const_mul g))
      (hVδ_le_B.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg g))))
  have hlim_exp : Tendsto (fun k : ℕ => ∫ ω, Real.exp (g * sineGordonHeatCutoff m δ (φ k) β θ ω) ∂μ)
      atTop (nhds (∫ ω, Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|g| * B_δ))
      (fun k => (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_sineGordonHeatCutoff m δ (φ k) β θ))).aestronglyMeasurable)
      (integrable_const _)
      (fun k => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV_le_B (φ k) ω) (abs_nonneg g))))
      (hφ_ae.mono fun ω hω => (Real.continuous_exp.tendsto _).comp (hω.const_mul g))
  set U : ℝ := |g| * B_δ
  let tail : ℕ → ℝ := fun K => Real.exp U + Real.exp (-U) -
    2 * ∑ n ∈ Finset.range K, U ^ (2 * n) / ((2 * n).factorial : ℝ)
  have hbound_K : ∀ K : ℕ, ∫ ω, Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) ∂μ ≤
      2 * K₀ * Real.exp (|g| ^ 2 * C * Real.exp 1) + tail K := fun K => by
    have hN_le : ∀ N : ℕ, ∫ ω, Real.exp (g * sineGordonHeatCutoff m δ N β θ ω) ∂μ ≤
        2 * (∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
            Real.exp (β ^ 2 * neutralPairEnergyOf (heatCov m δ N) p.1 p.2)
            ∂((torusPowUnit n).prod (torusPowUnit n))) + tail K := fun N => by
      have hint_L : Integrable (fun ω => Real.exp (g * sineGordonHeatCutoff m δ N β θ ω)) μ :=
        (integrable_const (Real.exp (|g| * B_δ))).mono'
          (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_sineGordonHeatCutoff m δ N β θ))).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV_le_B N ω) (abs_nonneg g))))
      have hint_term : ∀ n : ℕ, Integrable (fun ω =>
          (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) * (‖wickExpHeatCutoff m δ N β θ ω‖ ^ 2) ^ n) μ := fun n =>
        ((integrable_const ((B_δ ^ 2) ^ n)).mono'
          (((continuous_norm.pow 2).pow n).measurable.comp (measurable_wickExpHeatCutoff m δ N β θ)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
            exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hW_le_B N ω) 2) n)).const_mul _
      have hint_R : Integrable (fun ω =>
          2 * (∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) * (‖wickExpHeatCutoff m δ N β θ ω‖ ^ 2) ^ n) +
            tail K) μ :=
        ((integrable_finsetSum (Finset.range K) fun n _ => hint_term n).const_mul 2).add (integrable_const _)
      have hmono := integral_mono hint_L hint_R fun ω =>
        exp_le_even_partial_sum_add_tail (abs_sineGordonHeatCutoff_le_norm_wickExp m δ N β θ ω) (hW_le_B N ω) K
      rw [integral_add ((integrable_finsetSum (Finset.range K) fun n _ => hint_term n).const_mul 2) (integrable_const _),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, integral_finsetSum (Finset.range K) fun n _ => hint_term n] at hmono
      refine hmono.trans_eq ?_; congr 2; refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, integral_norm_sq_pow_wickExpHeatCutoff hm δ N n β θ]
    have hlim_rhs : Tendsto (fun N : ℕ =>
        2 * (∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
            Real.exp (β ^ 2 * neutralPairEnergyOf (heatCov m δ N) p.1 p.2)
            ∂((torusPowUnit n).prod (torusPowUnit n))) + tail K)
      atTop (nhds (2 * (∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
        ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
          Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n))) + tail K)) :=
      ((tendsto_finsetSum (Finset.range K) fun n _ =>
        Tendsto.const_mul _ (tendsto_integral_exp_heatCov hm hδ n β)).const_mul 2).add tendsto_const_nhds
    have hle_lim := le_of_tendsto_of_tendsto' hlim_exp (hlim_rhs.comp hφ_mono.tendsto_atTop) fun k => hN_le (φ k)
    have hsum_bd : ∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
        ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
          Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
        K₀ * Real.exp (|g| ^ 2 * C * Real.exp 1) := by
      have hterm : ∀ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
            Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
            ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
          K₀ * ((|g| ^ 2 * C * Real.exp 1) ^ n / (n.factorial : ℝ)) := fun n _ => by
        have hg := hgas hδ n
        have hfac := pow_div_two_mul_factorial_le n
        have hpow_g : |g| ^ (2 * n) = (|g| ^ 2) ^ n := by rw [pow_mul]
        have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
        calc (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
              ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
                ∂((torusPowUnit n).prod (torusPowUnit n))
            ≤ (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) * (K₀ * C ^ n * (n : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hg (by positivity)
          _ = K₀ * (|g| ^ 2) ^ n * C ^ n * ((n : ℝ) ^ n / ((2 * n).factorial : ℝ)) := by rw [hpow_g]; ring
          _ ≤ K₀ * (|g| ^ 2) ^ n * C ^ n * (Real.exp (n : ℝ) / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = K₀ * ((|g| ^ 2 * C * Real.exp 1) ^ n / (n.factorial : ℝ)) := by
              rw [hexp_n, mul_pow, mul_pow]; ring
      calc ∑ n ∈ Finset.range K, (|g| ^ (2 * n) / ((2 * n).factorial : ℝ)) *
              ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (unitGreenHeat m δ) p.1 p.2)
                ∂((torusPowUnit n).prod (torusPowUnit n))
          ≤ ∑ n ∈ Finset.range K, K₀ * ((|g| ^ 2 * C * Real.exp 1) ^ n / (n.factorial : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = K₀ * ∑ n ∈ Finset.range K, (|g| ^ 2 * C * Real.exp 1) ^ n / (n.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ K₀ * Real.exp (|g| ^ 2 * C * Real.exp 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hK₀_pos.le
            have hhas : HasSum (fun n : ℕ => (|g| ^ 2 * C * Real.exp 1) ^ n / (n.factorial : ℝ))
                (Real.exp (|g| ^ 2 * C * Real.exp 1)) := by
              rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
            exact hhas.summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity) |>.trans_eq hhas.tsum_eq
    linarith
  have htail_zero : Tendsto tail atTop (nhds 0) := by
    rw [← sub_self (Real.exp U + Real.exp (-U))]
    exact tendsto_const_nhds.sub (tendsto_two_mul_even_exp_sum U)
  refine ⟨hexp_δ_int, ?_⟩
  have hlim_R : Tendsto (fun K : ℕ => 2 * K₀ * Real.exp (|g| ^ 2 * C * Real.exp 1) + tail K)
      atTop (nhds (2 * K₀ * Real.exp (|g| ^ 2 * C * Real.exp 1))) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail_zero
  exact ge_of_tendsto hlim_R (Eventually.of_forall hbound_K)

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
