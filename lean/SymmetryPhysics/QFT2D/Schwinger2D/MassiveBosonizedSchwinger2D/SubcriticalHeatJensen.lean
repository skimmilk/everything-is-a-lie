/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.SubcriticalContinuumGasBound
import Mathlib.Analysis.Convex.Integral

/-!
# Heat-Semigroup Jensen Inequality for Neutral Coulomb Gases on `T²`

Defines the generic neutral pair energy `neutralPairEnergyOf` and proves the heat-semigroup
Jensen inequality (`integral_exp_torusMasslessGreenHeat_le`): for every `δ > 0`, `n : ℕ`, and
`β² < 4π`,
`∫_{(T²)^n × (T²)^n} exp(β² E_{G_{0, δ}}(x; y)) ≤ ∫_{(T²)^n × (T²)^n} (Z_gas^{T²}(x, y))^{β² / (4π)}`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-- Neutral `n`-pair interaction energy with opposite-minus-like sign convention for a kernel `K`:
`E_K(x; y) = ∑_{i, j} K(x_i, y_j) - ∑_{i < j} (K(x_i, x_j) + K(y_i, y_j))`. -/
def neutralPairEnergyOf (K : ℝ × ℝ → ℝ × ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ × ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, K (x i) (y j)) -
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (K (x i) (x j) + K (y i) (y j))

lemma exp_beta_sq_neutralPairEnergy_massless_eq (β : ℝ) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    Real.exp (β ^ 2 * neutralPairEnergyOf (fun u v => torusMasslessGreen 1 1 (u - v)) x y) =
      (torusCoulombGasWeight 1 1 x y) ^ (β ^ 2 / (4 * Real.pi)) := by
  unfold torusCoulombGasWeight torusNeutralCoulombEnergy neutralPairEnergyOf
  rw [← Real.exp_mul]; congr 1; field_simp [Real.pi_ne_zero]; ring

lemma neutralPairEnergyOf_add (K₁ K₂ : ℝ × ℝ → ℝ × ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    neutralPairEnergyOf (fun u v => K₁ u v + K₂ u v) x y =
      neutralPairEnergyOf K₁ x y + neutralPairEnergyOf K₂ x y := by
  unfold neutralPairEnergyOf
  simp only [Finset.sum_add_distrib]; ring

lemma neutralPairEnergyOf_const (c : ℝ) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    neutralPairEnergyOf (fun _ _ => c) x y = (n : ℝ) * c := by
  unfold neutralPairEnergyOf
  have h1 : (∑ _i : Fin n, ∑ _j : Fin n, c) = (n : ℝ) * ((n : ℝ) * c) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (c + c)) =
      (n : ℝ) * ((n : ℝ) - 1) * c := by
    have hcard : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n => i < j).card = n - 1 - i.1 := fun i => by
      have hbij : (Finset.univ.filter fun j : Fin n => i < j).card = (Finset.Ioo i.1 n).card :=
        Finset.card_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ioo]; omega
    have hnat : ∀ m : ℕ, 2 * ∑ i : Fin m, (m - 1 - i.1) = m * (m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_succ]
        have hstep : ∑ i : Fin k, (k + 1 - 1 - i.succ.1) = ∑ i : Fin k, (k - 1 - i.1) :=
          Finset.sum_congr rfl fun i _ => by simp; omega
        rw [hstep, show k + 1 - 1 - (0 : Fin (k + 1)).1 = k by simp, mul_add, ih]
        cases k with
        | zero => simp
        | succ r => simp; ring
    have hsum : ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (c + c) =
        ((2 * ∑ i : Fin n, (n - 1 - i.1) : ℕ) : ℝ) * c := by
      simp_rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hnat n]
    cases n with
    | zero => simp
    | succ m => push_cast; ring
  rw [h1, h2]; ring

private def heatTiltMeasure (δ : ℝ) (x : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict unitSquare).withDensity (fun u => ENNReal.ofReal (torusHeatKernel 1 1 (x - u) (δ / 2)))

private lemma isProbabilityMeasure_heatTilt {δ : ℝ} (hδ : 0 < δ) (x : ℝ × ℝ) :
    IsProbabilityMeasure (heatTiltMeasure δ x) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine ⟨?_⟩; unfold heatTiltMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (fun u : ℝ × ℝ => torusHeatKernel 1 1 (x - u) (δ / 2)) unitSquare volume :=
    ((continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2),
    integral_torusHeatKernel_one x hδ2, ENNReal.ofReal_one]

private lemma lintegral_pi_prod_general :
    ∀ {m : ℕ} (ν : Fin m → Measure (ℝ × ℝ)) [∀ i, SigmaFinite (ν i)]
      (g : Fin m → ℝ × ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ u : Fin m → ℝ × ℝ, (∏ i : Fin m, g i (u i)) ∂Measure.pi ν = ∏ i : Fin m, ∫⁻ x, g i x ∂ν i
  | 0, _, _, _, _ => by simp
  | m + 1, ν, _, g, hg => by
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (fun u => ∏ i, g i (u i))]
    have hcon : (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        ∏ i : Fin (m + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) 0).symm q i)) =
        fun q => g 0 q.1 * ∏ i : Fin m, g i.succ (q.2 i) := funext fun q => by
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
    have hμeq : (fun j : Fin m => ν (Fin.succAbove 0 j)) = fun j : Fin m => ν j.succ :=
      funext fun j => by simp
    have hmul := MeasureTheory.lintegral_prod_mul
      (μ := ν 0) (ν := Measure.pi fun j : Fin m => ν j.succ)
      (f := g 0) (g := fun x : Fin m → ℝ × ℝ => ∏ i : Fin m, g i.succ (x i))
      (hg 0).aemeasurable
      (Finset.measurable_prod Finset.univ fun i _ => (hg i.succ).comp (measurable_pi_apply i)).aemeasurable
    rw [hcon, hμeq, hmul,
      lintegral_pi_prod_general (fun i => ν i.succ) (fun i => g i.succ) (fun i => hg i.succ), Fin.prod_univ_succ]

private lemma integral_pi_prod_real :
    ∀ {m : ℕ} (ν : Fin m → Measure (ℝ × ℝ)) [∀ i, SigmaFinite (ν i)]
      (g : Fin m → ℝ × ℝ → ℝ),
      ∫ u : Fin m → ℝ × ℝ, (∏ i : Fin m, g i (u i)) ∂Measure.pi ν = ∏ i : Fin m, ∫ x, g i x ∂ν i
  | 0, ν, _, _ => by simp [Measure.real_def]
  | m + 1, ν, _, g => by
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).symm
    rw [← hmp.integral_comp' (g := fun u => ∏ i, g i (u i))]
    have hcon : (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        ∏ i : Fin (m + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) 0).symm q i)) =
        fun q => g 0 q.1 * ∏ i : Fin m, g i.succ (q.2 i) := funext fun q => by
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
    have hμeq : (fun j : Fin m => ν (Fin.succAbove 0 j)) = fun j : Fin m => ν j.succ :=
      funext fun j => by simp
    have hmul := integral_prod_mul
      (μ := ν 0) (ν := Measure.pi fun j : Fin m => ν j.succ)
      (f := g 0) (g := fun x : Fin m → ℝ × ℝ => ∏ i : Fin m, g i.succ (x i))
    rw [hcon, hμeq, hmul,
      integral_pi_prod_real (fun i => ν i.succ) (fun i => g i.succ), Fin.prod_univ_succ]

private lemma exists_torusHeatKernel_one_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z u : ℝ × ℝ, torusHeatKernel 1 1 (z - u) (δ / 2) ≤ M := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have htsum_nn : (0 : ℝ) ≤ ∑' k : ℤ × ℤ, Real.exp (-lapEigRect 1 1 k * (δ / 2)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(∑' k : ℤ × ℤ, Real.exp (-lapEigRect 1 1 k * (δ / 2))) + 1, by linarith, fun z u => ?_⟩
  unfold torusHeatKernel; simp only [mul_one, div_one, one_mul]
  have hle := Summable.tsum_le_tsum
    (fun k : ℤ × ℤ => mul_le_of_le_one_right (Real.exp_pos (-lapEigRect 1 1 k * (δ / 2))).le
      ((le_abs_self _).trans (Real.abs_cos_le_one _)))
    (summable_torusHeatKernel_one_terms (z - u) hδ2)
    (summable_exp_neg_lapEigRect_one hδ2)
  simp only [div_one] at hle; linarith

private lemma pi_heatTiltMeasure_eq_withDensity {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (z : Fin n → ℝ × ℝ) :
    Measure.pi (fun i : Fin n => heatTiltMeasure δ (z i)) =
      (torusPowUnit n).withDensity (fun u => ENNReal.ofReal (∏ i : Fin n, torusHeatKernel 1 1 (z i - u i) (δ / 2))) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hK_cont : ∀ w : ℝ × ℝ, Continuous (fun u : ℝ × ℝ => torusHeatKernel 1 1 (w - u) (δ / 2)) := fun w =>
    (continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_id)
  have _ : ∀ i : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (z i)) := fun i => isProbabilityMeasure_heatTilt hδ (z i)
  refine Measure.pi_eq fun s hs => ?_
  unfold torusPowUnit heatTiltMeasure
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (fun u : Fin n → ℝ × ℝ => ENNReal.ofReal (∏ i : Fin n, torusHeatKernel 1 1 (z i - u i) (δ / 2))) =
      fun u => ∏ i : Fin n, ENNReal.ofReal (torusHeatKernel 1 1 (z i - u i) (δ / 2)) := funext fun u =>
    ENNReal.ofReal_prod_of_nonneg fun i _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2
  have hres : (Measure.pi fun _ : Fin n => volume.restrict unitSquare).restrict (Set.univ.pi s) =
      Measure.pi fun i : Fin n => (volume.restrict unitSquare).restrict (s i) := by
    symm; refine Measure.pi_eq fun t ht => ?_
    have hint_pi : Set.univ.pi t ∩ Set.univ.pi s = Set.univ.pi (fun i : Fin n => t i ∩ s i) := by
      ext x; simp [forall_and]
    rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), hint_pi, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => (Measure.restrict_apply (ht i)).symm
  have hprod_eval := lintegral_pi_prod_general (m := n)
    (fun i : Fin n => (volume.restrict unitSquare).restrict (s i))
    (fun i u => ENNReal.ofReal (torusHeatKernel 1 1 (z i - u) (δ / 2)))
    (fun i => ENNReal.measurable_ofReal.comp (hK_cont (z i)).measurable)
  rw [hres, hind, hprod_eval]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

private lemma prod_pi_heatTiltMeasure_eq_withDensity {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (x y : Fin n → ℝ × ℝ) :
    (Measure.pi fun i : Fin n => heatTiltMeasure δ (x i)).prod
        (Measure.pi fun j : Fin n => heatTiltMeasure δ (y j)) =
      ((torusPowUnit n).prod (torusPowUnit n)).withDensity (fun q =>
        ENNReal.ofReal ((∏ i : Fin n, torusHeatKernel 1 1 (x i - q.1 i) (δ / 2)) *
          (∏ j : Fin n, torusHeatKernel 1 1 (y j - q.2 j) (δ / 2)))) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hK_cont : ∀ w : ℝ × ℝ, Continuous (fun u : ℝ × ℝ => torusHeatKernel 1 1 (w - u) (δ / 2)) := fun w =>
    (continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_id)
  have _ : ∀ i : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (x i)) := fun i => isProbabilityMeasure_heatTilt hδ (x i)
  have _ : ∀ j : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (y j)) := fun j => isProbabilityMeasure_heatTilt hδ (y j)
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [pi_heatTiltMeasure_eq_withDensity hδ x, pi_heatTiltMeasure_eq_withDensity hδ y,
    withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht]
  have hW_split : (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      ENNReal.ofReal ((∏ i : Fin n, torusHeatKernel 1 1 (x i - q.1 i) (δ / 2)) *
        (∏ j : Fin n, torusHeatKernel 1 1 (y j - q.2 j) (δ / 2)))) =
      fun q => ENNReal.ofReal (∏ i : Fin n, torusHeatKernel 1 1 (x i - q.1 i) (δ / 2)) *
               ENNReal.ofReal (∏ j : Fin n, torusHeatKernel 1 1 (y j - q.2 j) (δ / 2)) := funext fun q =>
    ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
  have hmul := MeasureTheory.lintegral_prod_mul
    (μ := (torusPowUnit n).restrict s) (ν := (torusPowUnit n).restrict t)
    (f := fun u : Fin n → ℝ × ℝ => ENNReal.ofReal (∏ i : Fin n, torusHeatKernel 1 1 (x i - u i) (δ / 2)))
    (g := fun v : Fin n → ℝ × ℝ => ENNReal.ofReal (∏ j : Fin n, torusHeatKernel 1 1 (y j - v j) (δ / 2)))
    (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun i _ =>
      (hK_cont (x i)).measurable.comp (measurable_pi_apply i))).aemeasurable
    (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun j _ =>
      (hK_cont (y j)).measurable.comp (measurable_pi_apply j))).aemeasurable
  rw [← Measure.prod_restrict, hW_split, hmul]

private lemma heatTiltMeasure_prod_eq_withDensity {δ : ℝ} (hδ : 0 < δ) (z₁ z₂ : ℝ × ℝ) :
    (heatTiltMeasure δ z₁).prod (heatTiltMeasure δ z₂) =
      (volume.restrict (unitSquare ×ˢ unitSquare)).withDensity (fun r =>
        ENNReal.ofReal (torusHeatKernel 1 1 (z₁ - r.1) (δ / 2) * torusHeatKernel 1 1 (z₂ - r.2) (δ / 2))) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hK_cont : ∀ w : ℝ × ℝ, Continuous (fun u : ℝ × ℝ => torusHeatKernel 1 1 (w - u) (δ / 2)) := fun w =>
    (continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_id)
  have _ : IsProbabilityMeasure (heatTiltMeasure δ z₁) := isProbabilityMeasure_heatTilt hδ z₁
  have _ : IsProbabilityMeasure (heatTiltMeasure δ z₂) := isProbabilityMeasure_heatTilt hδ z₂
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict]
  unfold heatTiltMeasure
  rw [withDensity_apply _ hs, withDensity_apply _ ht]
  have hsp : (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (torusHeatKernel 1 1 (z₁ - r.1) (δ / 2) * torusHeatKernel 1 1 (z₂ - r.2) (δ / 2))) =
      fun r => ENNReal.ofReal (torusHeatKernel 1 1 (z₁ - r.1) (δ / 2)) *
               ENNReal.ofReal (torusHeatKernel 1 1 (z₂ - r.2) (δ / 2)) := funext fun r =>
    ENNReal.ofReal_mul (torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
  have hmul := MeasureTheory.lintegral_prod_mul
    (μ := (volume.restrict unitSquare).restrict s) (ν := (volume.restrict unitSquare).restrict t)
    (f := fun u : ℝ × ℝ => ENNReal.ofReal (torusHeatKernel 1 1 (z₁ - u) (δ / 2)))
    (g := fun v : ℝ × ℝ => ENNReal.ofReal (torusHeatKernel 1 1 (z₂ - v) (δ / 2)))
    (ENNReal.measurable_ofReal.comp (hK_cont z₁).measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp (hK_cont z₂).measurable).aemeasurable
  rw [hsp, hmul]

private lemma integral_torusMasslessGreen_heatTiltProd {δ : ℝ} (hδ : 0 < δ) (z₁ z₂ : ℝ × ℝ) :
    Integrable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => torusMasslessGreen 1 1 (r.1 - r.2))
        ((heatTiltMeasure δ z₁).prod (heatTiltMeasure δ z₂)) ∧
      ∫ r : (ℝ × ℝ) × (ℝ × ℝ), torusMasslessGreen 1 1 (r.1 - r.2)
        ∂((heatTiltMeasure δ z₁).prod (heatTiltMeasure δ z₂)) = torusMasslessGreenHeat δ z₁ z₂ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hK_cont : ∀ w : ℝ × ℝ, Continuous (fun u : ℝ × ℝ => torusHeatKernel 1 1 (w - u) (δ / 2)) := fun w =>
    (continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_id)
  obtain ⟨M_K, hMK_pos, hMK⟩ := exists_torusHeatKernel_one_bound hδ
  let dens : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r =>
    torusHeatKernel 1 1 (z₁ - r.1) (δ / 2) * torusHeatKernel 1 1 (z₂ - r.2) (δ / 2)
  have hdens_nn : ∀ r, 0 ≤ dens r := fun r =>
    mul_nonneg (torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
      (torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
  have hdens_cont : Continuous dens := ((hK_cont z₁).comp continuous_fst).mul ((hK_cont z₂).comp continuous_snd)
  have hint_base : Integrable (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
      dens r * torusMasslessGreen 1 1 (r.1 - r.2)) (volume.restrict (unitSquare ×ˢ unitSquare)) := by
    refine (integrableOn_torusMasslessGreen.norm.const_mul (M_K * M_K)).mono'
      (hdens_cont.measurable.mul (measurable_torusMasslessGreen_one.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdens_nn r), Real.norm_eq_abs]
    have hb := mul_le_mul (hMK z₁ r.1) (hMK z₂ r.2) (torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) hMK_pos.le
    nlinarith [abs_nonneg (torusMasslessGreen 1 1 (r.1 - r.2))]
  rw [heatTiltMeasure_prod_eq_withDensity hδ z₁ z₂]
  have hwd_eq : (fun r => ENNReal.ofReal (dens r)) = fun r => ((Real.toNNReal (dens r) : ℝ≥0) : ℝ≥0∞) := rfl
  refine ⟨?_, ?_⟩
  · rw [hwd_eq, integrable_withDensity_iff_integrable_smul₀ (hdens_cont.measurable.real_toNNReal).aemeasurable]
    exact hint_base.congr (Eventually.of_forall fun r => by simp [NNReal.smul_def, Real.coe_toNNReal _ (hdens_nn r)])
  · rw [integral_withDensity_eq_integral_toReal_smul (f := fun r => ENNReal.ofReal (dens r))
      (ENNReal.measurable_ofReal.comp hdens_cont.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [dens, ENNReal.toReal_ofReal (hdens_nn _), smul_eq_mul, mul_comm] using
      integral_torusMasslessGreen_heatConv hδ z₁ z₂

private lemma measurePreserving_pair_heatTilt {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (z : Fin n → ℝ × ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun u : Fin n → ℝ × ℝ => (u i, u j))
      (Measure.pi fun k : Fin n => heatTiltMeasure δ (z k))
      ((heatTiltMeasure δ (z i)).prod (heatTiltMeasure δ (z j))) := by
  have _ : ∀ k : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (z k)) := fun k => isProbabilityMeasure_heatTilt hδ (z k)
  have hm : Measurable (fun u : Fin n → ℝ × ℝ => (u i, u j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hm, ?_⟩; symm; refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun u : Fin n → ℝ × ℝ => (u i, u j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun k : Fin n => if k = i then s else if k = j then t else Set.univ) := by
    ext u; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hki : k = i
      · subst hki; simpa using h1
      · by_cases hkj : k = j
        · subst hkj; simpa [hki] using h2
        · simp [hki, hkj]
    · intro h; refine ⟨by simpa using h i, ?_⟩
      have hj := h j; simp only [if_neg hij.symm, ↓reduceIte] at hj; exact hj
  rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    if_neg hij.symm, if_pos rfl]
  have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
      heatTiltMeasure δ (z k) (if k = i then s else if k = j then t else Set.univ)) = 1 :=
    Finset.prod_eq_one fun k hk => by
      rw [if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, if_neg (Finset.mem_erase.mp hk).1, measure_univ]
  rw [hrest, mul_one]

private lemma integrable_and_integral_E0_heatTilt {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (β : ℝ)
    (p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :
    let P : Measure ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
      (Measure.pi fun i : Fin n => heatTiltMeasure δ (p.1 i)).prod
        (Measure.pi fun j : Fin n => heatTiltMeasure δ (p.2 j))
    Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      β ^ 2 * neutralPairEnergyOf (fun u v => torusMasslessGreen 1 1 (u - v)) q.1 q.2) P ∧
    ∫ q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
      β ^ 2 * neutralPairEnergyOf (fun u v => torusMasslessGreen 1 1 (u - v)) q.1 q.2 ∂P =
      β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2 := by
  intro P
  have _ : ∀ i : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (p.1 i)) := fun i => isProbabilityMeasure_heatTilt hδ (p.1 i)
  have _ : ∀ j : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (p.2 j)) := fun j => isProbabilityMeasure_heatTilt hδ (p.2 j)
  have hpair_P : ∀ (z₁ z₂ : ℝ × ℝ) (proj : ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ)),
      MeasurePreserving proj P ((heatTiltMeasure δ z₁).prod (heatTiltMeasure δ z₂)) →
      Integrable (fun q => torusMasslessGreen 1 1 ((proj q).1 - (proj q).2)) P ∧
      ∫ q, torusMasslessGreen 1 1 ((proj q).1 - (proj q).2) ∂P = torusMasslessGreenHeat δ z₁ z₂ := by
    intro z₁ z₂ proj hmp
    obtain ⟨hint_t, hval_t⟩ := integral_torusMasslessGreen_heatTiltProd hδ z₁ z₂
    have hint_map : Integrable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => torusMasslessGreen 1 1 (r.1 - r.2)) (P.map proj) := by
      rw [hmp.map_eq]; exact hint_t
    refine ⟨(integrable_map_measure hint_map.aestronglyMeasurable hmp.measurable.aemeasurable).mp hint_map, ?_⟩
    rw [← integral_map hmp.measurable.aemeasurable hint_map.aestronglyMeasurable, hmp.map_eq, hval_t]
  have hxy : ∀ i j : Fin n,
      Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => torusMasslessGreen 1 1 (q.1 i - q.2 j)) P ∧
      ∫ q, torusMasslessGreen 1 1 (q.1 i - q.2 j) ∂P = torusMasslessGreenHeat δ (p.1 i) (p.2 j) := fun i j =>
    hpair_P (p.1 i) (p.2 j) (fun q => (q.1 i, q.2 j))
      ((MeasureTheory.measurePreserving_eval (fun k => heatTiltMeasure δ (p.1 k)) i).prod
        (MeasureTheory.measurePreserving_eval (fun k => heatTiltMeasure δ (p.2 k)) j))
  have hxx : ∀ (i j : Fin n), i ≠ j →
      Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => torusMasslessGreen 1 1 (q.1 i - q.1 j)) P ∧
      ∫ q, torusMasslessGreen 1 1 (q.1 i - q.1 j) ∂P = torusMasslessGreenHeat δ (p.1 i) (p.1 j) := fun i j hij =>
    hpair_P (p.1 i) (p.1 j) (fun q => (q.1 i, q.1 j))
      ((measurePreserving_pair_heatTilt hδ p.1 hij).comp MeasureTheory.measurePreserving_fst)
  have hyy : ∀ (i j : Fin n), i ≠ j →
      Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => torusMasslessGreen 1 1 (q.2 i - q.2 j)) P ∧
      ∫ q, torusMasslessGreen 1 1 (q.2 i - q.2 j) ∂P = torusMasslessGreenHeat δ (p.2 i) (p.2 j) := fun i j hij =>
    hpair_P (p.2 i) (p.2 j) (fun q => (q.2 i, q.2 j))
      ((measurePreserving_pair_heatTilt hδ p.2 hij).comp MeasureTheory.measurePreserving_snd)
  have hS1_int : Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      ∑ i : Fin n, ∑ j : Fin n, torusMasslessGreen 1 1 (q.1 i - q.2 j)) P :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hxy i j).1
  have hS2_int : Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (torusMasslessGreen 1 1 (q.1 i - q.1 j) + torusMasslessGreen 1 1 (q.2 i - q.2 j))) P :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum _ fun j hj =>
      (hxx i j (Finset.mem_filter.mp hj).2.ne).1.add (hyy i j (Finset.mem_filter.mp hj).2.ne).1
  refine ⟨by unfold neutralPairEnergyOf; exact (hS1_int.sub hS2_int).const_mul (β ^ 2), ?_⟩
  unfold neutralPairEnergyOf
  rw [integral_const_mul, integral_sub hS1_int hS2_int]; congr 1
  congr 1
  · rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hxy i j).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => (hxy i j).1]
    exact Finset.sum_congr rfl fun j _ => (hxy i j).2
  · have hpair_add_int : ∀ (i : Fin n) (j : Fin n), j ∈ Finset.univ.filter (fun j => i < j) →
        Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
          torusMasslessGreen 1 1 (q.1 i - q.1 j) + torusMasslessGreen 1 1 (q.2 i - q.2 j)) P :=
      fun i j hj => (hxx i j (Finset.mem_filter.mp hj).2.ne).1.add (hyy i j (Finset.mem_filter.mp hj).2.ne).1
    rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum _ (hpair_add_int i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (hpair_add_int i)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_add (hxx i j (Finset.mem_filter.mp hj).2.ne).1 (hyy i j (Finset.mem_filter.mp hj).2.ne).1,
      (hxx i j (Finset.mem_filter.mp hj).2.ne).2, (hyy i j (Finset.mem_filter.mp hj).2.ne).2]

private lemma exp_torusMasslessGreenHeat_le_integral {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :
    Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2) ≤
      ∫ q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        (torusCoulombGasWeight 1 1 q.1 q.2) ^ (β ^ 2 / (4 * Real.pi)) *
          ((∏ i : Fin n, torusHeatKernel 1 1 (p.1 i - q.1 i) (δ / 2)) *
           (∏ j : Fin n, torusHeatKernel 1 1 (p.2 j - q.2 j) (δ / 2)))
        ∂((torusPowUnit n).prod (torusPowUnit n)) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  set γ : ℝ := β ^ 2 / (4 * Real.pi)
  have hK_cont : ∀ z : ℝ × ℝ, Continuous (fun u : ℝ × ℝ => torusHeatKernel 1 1 (z - u) (δ / 2)) := fun z =>
    (continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_id)
  obtain ⟨M_K, hMK_pos, hMK⟩ := exists_torusHeatKernel_one_bound hδ
  obtain ⟨_, _, _, _, hgas_all⟩ := exists_torusCoulombGas_rpow_bound hβ
  have hgas_int : Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ) ((torusPowUnit n).prod (torusPowUnit n)) := (hgas_all n).1
  have _ : ∀ i : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (p.1 i)) := fun i => isProbabilityMeasure_heatTilt hδ (p.1 i)
  have _ : ∀ j : Fin n, IsProbabilityMeasure (heatTiltMeasure δ (p.2 j)) := fun j => isProbabilityMeasure_heatTilt hδ (p.2 j)
  set P : Measure ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
    (Measure.pi fun i : Fin n => heatTiltMeasure δ (p.1 i)).prod
      (Measure.pi fun j : Fin n => heatTiltMeasure δ (p.2 j))
  have hP_eq : P = ((torusPowUnit n).prod (torusPowUnit n)).withDensity (fun q =>
      ENNReal.ofReal ((∏ i : Fin n, torusHeatKernel 1 1 (p.1 i - q.1 i) (δ / 2)) *
        (∏ j : Fin n, torusHeatKernel 1 1 (p.2 j - q.2 j) (δ / 2)))) :=
    prod_pi_heatTiltMeasure_eq_withDensity hδ p.1 p.2
  obtain ⟨hE0_int, hE0_val⟩ := integrable_and_integral_E0_heatTilt hδ β p
  set Wp : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ := fun q =>
    (∏ i : Fin n, torusHeatKernel 1 1 (p.1 i - q.1 i) (δ / 2)) *
    (∏ j : Fin n, torusHeatKernel 1 1 (p.2 j - q.2 j) (δ / 2))
  have hW_nn : ∀ q, 0 ≤ Wp q := fun q =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
      (Finset.prod_nonneg fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
  have hW_le : ∀ q, Wp q ≤ M_K ^ (2 * n) := fun q => by
    have h1 : ∏ i : Fin n, torusHeatKernel 1 1 (p.1 i - q.1 i) (δ / 2) ≤ M_K ^ n :=
      (Finset.prod_le_prod (fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) fun i _ => hMK _ _).trans_eq (by simp)
    have h2 : ∏ j : Fin n, torusHeatKernel 1 1 (p.2 j - q.2 j) (δ / 2) ≤ M_K ^ n :=
      (Finset.prod_le_prod (fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) fun j _ => hMK _ _).trans_eq (by simp)
    calc Wp q ≤ M_K ^ n * M_K ^ n := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ =>
          torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) (pow_nonneg hMK_pos.le n)
      _ = M_K ^ (2 * n) := by rw [← pow_add, two_mul]
  have hW_meas : Measurable Wp :=
    (Finset.measurable_prod Finset.univ fun i _ => (hK_cont (p.1 i)).measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      (Finset.measurable_prod Finset.univ fun j _ => (hK_cont (p.2 j)).measurable.comp ((measurable_pi_apply j).comp measurable_snd))
  have hgasW_int : Integrable (fun q => Wp q * (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ)
      ((torusPowUnit n).prod (torusPowUnit n)) :=
    (hgas_int.norm.const_mul (M_K ^ (2 * n))).mono' (hW_meas.aestronglyMeasurable.mul hgas_int.aestronglyMeasurable)
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn q), Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_right (hW_le q) (abs_nonneg ((torusCoulombGasWeight 1 1 q.1 q.2) ^ γ))])
  have hexp_E0_eq : (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      Real.exp (β ^ 2 * neutralPairEnergyOf (fun u v => torusMasslessGreen 1 1 (u - v)) q.1 q.2)) =
      fun q => (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ :=
    funext fun q => exp_beta_sq_neutralPairEnergy_massless_eq β q.1 q.2
  have hexp_E0_int : Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      Real.exp (β ^ 2 * neutralPairEnergyOf (fun u v => torusMasslessGreen 1 1 (u - v)) q.1 q.2)) P := by
    rw [hexp_E0_eq, hP_eq, show (fun q => ENNReal.ofReal (Wp q)) = fun q => ((Real.toNNReal (Wp q) : ℝ≥0) : ℝ≥0∞) from rfl,
      integrable_withDensity_iff_integrable_smul₀ (hW_meas.real_toNNReal).aemeasurable]
    exact hgasW_int.congr (Eventually.of_forall fun q => by simp [NNReal.smul_def, Real.coe_toNNReal _ (hW_nn q)])
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hE0_int hexp_E0_int
  rw [hE0_val, hexp_E0_eq] at hj
  change Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2) ≤
      ∫ q, (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ ∂P at hj
  rw [hP_eq, integral_withDensity_eq_integral_toReal_smul (f := fun q => ENNReal.ofReal (Wp q))
    (ENNReal.measurable_ofReal.comp hW_meas) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hj
  exact hj.trans_eq (integral_congr_ae (Eventually.of_forall fun q => by simp [Wp, ENNReal.toReal_ofReal (hW_nn q), mul_comm]))

private lemma continuous_torusMasslessGreenHeat_uncurry {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) => torusMasslessGreenHeat δ r.1 r.2) := by
  rw [show (fun r : (ℝ × ℝ) × (ℝ × ℝ) => torusMasslessGreenHeat δ r.1 r.2) = fun r => ∑' k : ℤ × ℤ,
      if k = (0, 0) then (0 : ℝ) else Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * (r.1.1 - r.2.1) + (k.2 : ℝ) * (r.1.2 - r.2.2))) from
    funext fun r => torusMasslessGreenHeat_eq_tsum hδ r.1 r.2]
  refine continuous_tsum (fun k => by
      by_cases hk : k = (0, 0)
      · simp only [hk, ↓reduceIte]; exact continuous_const
      · simp only [hk, ↓reduceIte]; fun_prop)
    (summable_masslessHeat_weight hδ) fun k r => ?_
  by_cases hk : k = (0, 0)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hw := mul_nonneg (Real.exp_pos (-δ * lapEigRect 1 1 k)).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]; exact mul_le_of_le_one_right hw (Real.abs_cos_le_one _)

private lemma continuous_exp_neutralPairEnergy_masslessHeat {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (β : ℝ) :
    Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2)) := by
  have hG := continuous_torusMasslessGreenHeat_uncurry hδ
  have h1 : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      ∑ i : Fin n, ∑ j : Fin n, torusMasslessGreenHeat δ (p.1 i) (p.2 j)) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      hG.comp (f := fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => (p.1 i, p.2 j))
        (Continuous.prodMk ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_snd))
  have h2 : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (torusMasslessGreenHeat δ (p.1 i) (p.1 j) + torusMasslessGreenHeat δ (p.2 i) (p.2 j))) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum _ fun j _ =>
      (hG.comp (f := fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => (p.1 i, p.1 j))
        (Continuous.prodMk ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst))).add
      (hG.comp (f := fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => (p.2 i, p.2 j))
        (Continuous.prodMk ((continuous_apply i).comp continuous_snd) ((continuous_apply j).comp continuous_snd)))
  exact Real.continuous_exp.comp (continuous_const.mul (h1.sub h2))

/-- **Heat-Semigroup Jensen Inequality on `(T²)^n × (T²)^n`:**
for every `δ > 0`, `n : ℕ`, and `β² < 4π`,
`∫ exp(β² E_{G_{0, δ}}(x; y)) ≤ ∫ (Z_gas^{T²}(x, y))^{β² / (4π)}`. -/
theorem integral_exp_torusMasslessGreenHeat_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) :
    ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        (torusCoulombGasWeight 1 1 p.1 p.2) ^ (β ^ 2 / (4 * Real.pi))
        ∂((torusPowUnit n).prod (torusPowUnit n)) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  set γ : ℝ := β ^ 2 / (4 * Real.pi)
  obtain ⟨M_K, hMK_pos, hMK⟩ := exists_torusHeatKernel_one_bound hδ
  obtain ⟨_, _, _, _, hgas_all⟩ := exists_torusCoulombGas_rpow_bound hβ
  have hgas_int : Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ) ((torusPowUnit n).prod (torusPowUnit n)) := (hgas_all n).1
  let W : ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) → ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) → ℝ :=
    fun p q => (∏ i : Fin n, torusHeatKernel 1 1 (p.1 i - q.1 i) (δ / 2)) *
               (∏ j : Fin n, torusHeatKernel 1 1 (p.2 j - q.2 j) (δ / 2))
  have hW_nn : ∀ p q, 0 ≤ W p q := fun p q =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
      (Finset.prod_nonneg fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
  have hW_le : ∀ p q, W p q ≤ M_K ^ (2 * n) := fun p q => by
    have h1 : ∏ i : Fin n, torusHeatKernel 1 1 (p.1 i - q.1 i) (δ / 2) ≤ M_K ^ n :=
      (Finset.prod_le_prod (fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) fun i _ => hMK _ _).trans_eq (by simp)
    have h2 : ∏ j : Fin n, torusHeatKernel 1 1 (p.2 j - q.2 j) (δ / 2) ≤ M_K ^ n :=
      (Finset.prod_le_prod (fun _ _ => torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) fun j _ => hMK _ _).trans_eq (by simp)
    calc W p q ≤ M_K ^ n * M_K ^ n := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ =>
          torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) (pow_nonneg hMK_pos.le n)
      _ = M_K ^ (2 * n) := by rw [← pow_add, two_mul]
  have hL_cont : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2)) :=
    continuous_exp_neutralPairEnergy_masslessHeat hδ n β
  have hL_int : Integrable (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2))
      ((torusPowUnit n).prod (torusPowUnit n)) := by
    have hcomp : IsCompact ((Set.univ.pi fun _ : Fin n => (unitSquare : Set (ℝ × ℝ))) ×ˢ
        (Set.univ.pi fun _ : Fin n => (unitSquare : Set (ℝ × ℝ)))) :=
      (isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc)
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hL_cont.continuousOn
    refine (integrable_const B).mono' hL_cont.aestronglyMeasurable ?_
    have hae_sq : ∀ᵐ x : Fin n → ℝ × ℝ ∂torusPowUnit n, x ∈ Set.univ.pi fun _ : Fin n => (unitSquare : Set (ℝ × ℝ)) := by
      have hall : ∀ i : Fin n, ∀ᵐ x : Fin n → ℝ × ℝ ∂torusPowUnit n, x i ∈ unitSquare := fun i =>
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => volume.restrict unitSquare) i).quasiMeasurePreserving.ae
          (ae_restrict_mem measurableSet_unitSquare)
      rw [← ae_all_iff] at hall; exact hall.mono fun x hx => Set.mem_univ_pi.mpr hx
    filter_upwards [MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae hae_sq,
      MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hae_sq] with p hp1 hp2
    exact hB p ⟨hp1, hp2⟩
  have hW_joint_cont : Continuous (Function.uncurry W) :=
    (continuous_finsetProd Finset.univ fun i _ =>
      (continuous_torusHeatKernel_one hδ2).comp (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).mul
    (continuous_finsetProd Finset.univ fun j _ =>
      (continuous_torusHeatKernel_one hδ2).comp (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).sub
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))))
  have hF_int : Integrable (fun pq : ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) × ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) =>
      (torusCoulombGasWeight 1 1 pq.2.1 pq.2.2) ^ γ * W pq.1 pq.2)
      (((torusPowUnit n).prod (torusPowUnit n)).prod ((torusPowUnit n).prod (torusPowUnit n))) := by
    have hmp_snd : MeasurePreserving Prod.snd
        (((torusPowUnit n).prod (torusPowUnit n)).prod ((torusPowUnit n).prod (torusPowUnit n)))
        ((torusPowUnit n).prod (torusPowUnit n)) := MeasureTheory.measurePreserving_snd
    have hdom_map : Integrable (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
        M_K ^ (2 * n) * (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ)
        ((((torusPowUnit n).prod (torusPowUnit n)).prod ((torusPowUnit n).prod (torusPowUnit n))).map Prod.snd) := by
      rw [hmp_snd.map_eq]; exact hgas_int.const_mul (M_K ^ (2 * n))
    have hdom := (integrable_map_measure hdom_map.aestronglyMeasurable hmp_snd.measurable.aemeasurable).mp hdom_map
    refine hdom.mono' ((hgas_int.aestronglyMeasurable.comp_quasiMeasurePreserving hmp_snd.quasiMeasurePreserving).mul
      hW_joint_cont.aestronglyMeasurable) (Eventually.of_forall fun ⟨p, q⟩ => ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn p q),
      abs_of_nonneg (Real.rpow_nonneg (torusCoulombGasWeight_pos 1 1 q.1 q.2).le _), mul_comm (M_K ^ (2 * n))]
    exact mul_le_mul_of_nonneg_left (hW_le p q) (Real.rpow_nonneg (torusCoulombGasWeight_pos 1 1 q.1 q.2).le _)
  have hWp_one : ∀ q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
      ∫ p, W p q ∂((torusPowUnit n).prod (torusPowUnit n)) = 1 := fun q => by
    have hpm := integral_prod_mul (μ := torusPowUnit n) (ν := torusPowUnit n)
      (f := fun x : Fin n → ℝ × ℝ => ∏ i : Fin n, torusHeatKernel 1 1 (x i - q.1 i) (δ / 2))
      (g := fun y : Fin n → ℝ × ℝ => ∏ j : Fin n, torusHeatKernel 1 1 (y j - q.2 j) (δ / 2))
    rw [hpm]
    have h1 : ∀ z : Fin n → ℝ × ℝ,
        ∫ x, (∏ i : Fin n, torusHeatKernel 1 1 (x i - z i) (δ / 2)) ∂torusPowUnit n = 1 := fun z => by
      unfold torusPowUnit
      rw [integral_pi_prod_real (fun _ : Fin n => volume.restrict unitSquare)
        (fun i u => torusHeatKernel 1 1 (u - z i) (δ / 2))]
      refine Finset.prod_eq_one fun i _ => ?_
      have hsym : (fun u : ℝ × ℝ => torusHeatKernel 1 1 (u - z i) (δ / 2)) =
          fun u => torusHeatKernel 1 1 (z i - u) (δ / 2) := funext fun u => by
        rw [show u - z i = -(z i - u) by abel]
        unfold torusHeatKernel; congr 1; refine tsum_congr fun k => ?_; congr 1
        rw [show 2 * Real.pi * ((k.1 : ℝ) * (-(z i - u)).1 / 1 + (k.2 : ℝ) * (-(z i - u)).2 / 1) =
          -(2 * Real.pi * ((k.1 : ℝ) * (z i - u).1 / 1 + (k.2 : ℝ) * (z i - u).2 / 1)) by
            simp only [Prod.fst_neg, Prod.snd_neg]; ring, Real.cos_neg]
      rw [hsym]; exact integral_torusHeatKernel_one (z i) hδ2
    rw [h1 q.1, h1 q.2, one_mul]
  calc ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (torusMasslessGreenHeat δ) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n))
      ≤ ∫ p, (∫ q, (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ * W p q ∂((torusPowUnit n).prod (torusPowUnit n)))
          ∂((torusPowUnit n).prod (torusPowUnit n)) :=
        integral_mono hL_int hF_int.integral_prod_left (exp_torusMasslessGreenHeat_le_integral hδ hβ)
    _ = ∫ q, (∫ p, (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ * W p q ∂((torusPowUnit n).prod (torusPowUnit n)))
          ∂((torusPowUnit n).prod (torusPowUnit n)) :=
        integral_integral_swap hF_int
    _ = ∫ q, (torusCoulombGasWeight 1 1 q.1 q.2) ^ γ ∂((torusPowUnit n).prod (torusPowUnit n)) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only; rw [integral_const_mul, hWp_one q, mul_one]

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
