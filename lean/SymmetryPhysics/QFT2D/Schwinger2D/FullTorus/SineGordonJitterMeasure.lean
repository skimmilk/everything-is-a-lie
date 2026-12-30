/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonPairKernel

/-!
# Gaussian Jitter Probability Measure & Pair Convolution Identity on `ℝ²`

Constructs the independent `2n`-particle Gaussian jitter measure `jitterProb δ n` on
`(Fin n → ℝ²) × (Fin n → ℝ²)` with per-particle density `gauss2D (δ / 2)`, proves its exact
pair convolution expectation identity
`E_{u, v}[g((a + u) - (b + v))] = ∫ gauss2D δ w · g(a - w - b) dw`,
and proves the measure-preserving coordinate-pair and permutation-zipping projections used in
the subcritical Cauchy–Jensen stability bound.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- 2D Gaussian probability measure with density `gauss2D δ` (`δ > 0`). -/
def gauss2DProb (δ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun w => ENNReal.ofReal (gauss2D δ w)

/-- `2n`-particle independent Gaussian jitter probability measure with variance parameter `δ / 2`. -/
def jitterProb (δ : ℝ) (n : ℕ) : Measure ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
  (Measure.pi fun _ : Fin n => gauss2DProb (δ / 2)).prod
    (Measure.pi fun _ : Fin n => gauss2DProb (δ / 2))

lemma measurable_gauss2D_fn (δ : ℝ) : Measurable (gauss2D δ) :=
  (by unfold gauss2D gauss1D; fun_prop : Continuous (gauss2D δ)).measurable

theorem isProbabilityMeasure_gauss2DProb {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (gauss2DProb δ) := by
  constructor
  unfold gauss2DProb
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gauss2D hδ)
      (Eventually.of_forall fun w => gauss2D_nonneg δ w),
    integral_gauss2D hδ, ENNReal.ofReal_one]

theorem integral_gauss2DProb {δ : ℝ} (f : ℝ × ℝ → ℝ) :
    ∫ w, f w ∂gauss2DProb δ = ∫ w, gauss2D δ w * f w := by
  unfold gauss2DProb
  have hm : Measurable (fun w : ℝ × ℝ => ENNReal.ofReal (gauss2D δ w)) :=
    ENNReal.measurable_ofReal.comp (measurable_gauss2D_fn δ)
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun w => by
    dsimp only; rw [ENNReal.toReal_ofReal (gauss2D_nonneg δ w), smul_eq_mul])

private lemma gauss2D_neg (δ : ℝ) (w : ℝ × ℝ) : gauss2D δ (-w) = gauss2D δ w := by
  unfold gauss2D gauss1D; simp

private lemma gauss2DProb_prod_eq_withDensity {δ : ℝ} (hδ : 0 < δ) :
    (gauss2DProb δ).prod (gauss2DProb δ) =
      (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).withDensity
        fun p => ENNReal.ofReal (gauss2D δ p.1 * gauss2D δ p.2) := by
  have : IsProbabilityMeasure (gauss2DProb δ) := isProbabilityMeasure_gauss2DProb hδ
  have hm1 : Measurable (fun u : ℝ × ℝ => ENNReal.ofReal (gauss2D δ u)) :=
    ENNReal.measurable_ofReal.comp (measurable_gauss2D_fn δ)
  refine (Measure.prod_eq (μ := gauss2DProb δ) (ν := gauss2DProb δ) fun A B hA hB => ?_)
  rw [withDensity_apply _ (hA.prod hB), Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmul : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      ENNReal.ofReal (gauss2D δ p.1 * gauss2D δ p.2) =
      ENNReal.ofReal (gauss2D δ p.1) * ENNReal.ofReal (gauss2D δ p.2) := fun p =>
    ENNReal.ofReal_mul (gauss2D_nonneg δ p.1)
  rw [lintegral_congr hmul, lintegral_prod_mul hm1.aemeasurable hm1.aemeasurable]
  unfold gauss2DProb
  rw [withDensity_apply _ hA, withDensity_apply _ hB]

/-- Convolution expectation identity for two independent `gauss2D (δ/2)` jitters:
`E_{u, v}[g((a + u) - (b + v))] = ∫ gauss2D δ w · g(a - w - b) dw`. -/
theorem integral_gauss2DProb_prod_sub {δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) (a b : ℝ × ℝ)
    (hint : Integrable (fun w : ℝ × ℝ => gauss2D δ w * g (a - w - b)) volume) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g ((a + p.1) - (b + p.2)))
      ((gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) ∧
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ), g ((a + p.1) - (b + p.2))
        ∂(gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2)) =
      ∫ w : ℝ × ℝ, gauss2D δ w * g (a - w - b) := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hprod_wd := gauss2DProb_prod_eq_withDensity hδ2
  have hm_dens : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2)) :=
    ENNReal.measurable_ofReal.comp (((measurable_gauss2D_fn _).comp measurable_fst).mul
      ((measurable_gauss2D_fn _).comp measurable_snd))
  have hconv : ∀ w : ℝ × ℝ,
      ∫ u : ℝ × ℝ, gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u) = gauss2D δ w := fun w => by
    have heq : (fun u : ℝ × ℝ => gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u)) =
        fun u => gauss2D (δ / 2) u * gauss2D (δ / 2) ((-w) - u) := funext fun u => by
      rw [show (-w) - u = -(w + u) by abel, gauss2D_neg]
    rw [heq, integral_gauss2D_mul_sub hδ2 hδ2 (-w), show δ / 2 + δ / 2 = δ by ring, gauss2D_neg]
  have hconv_lin : ∀ w : ℝ × ℝ,
      ∫⁻ u : ℝ × ℝ, ENNReal.ofReal (gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u)) =
        ENNReal.ofReal (gauss2D δ w) := fun w => by
    have hi_u : Integrable (fun u : ℝ × ℝ => gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u)) volume := by
      have hbd : ∀ u, gauss2D (δ / 2) (w + u) ≤ (4 * Real.pi * (δ / 2))⁻¹ := fun u => by
        rw [gauss2D_eq hδ2]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (w + u).1, sq_nonneg (w + u).2]) (by positivity)))
      exact ((integrable_gauss2D hδ2).const_mul (4 * Real.pi * (δ / 2))⁻¹).mono'
        ((measurable_gauss2D_fn _).mul ((measurable_gauss2D_fn _).comp (measurable_const.add measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hbd u) (gauss2D_nonneg _ _))
    rw [← ofReal_integral_eq_lintegral_ofReal hi_u
      (Eventually.of_forall fun u => mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _)), hconv w]
  have hF_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2 * g ((a + p.1) - (b + p.2))) :=
    (((measurable_gauss2D_fn _).comp measurable_fst).mul ((measurable_gauss2D_fn _).comp measurable_snd)).mul
      (hg_meas.comp ((measurable_const.add measurable_fst).sub (measurable_const.add measurable_snd)))
  have hF_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2 * g ((a + p.1) - (b + p.2))) volume := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, Measure.volume_eq_prod]
    have hm_abs : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2 * |g ((a + p.1) - (b + p.2))|)) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_gauss2D_fn _).comp measurable_fst).mul ((measurable_gauss2D_fn _).comp measurable_snd)).mul
          (hg_meas.abs.comp ((measurable_const.add measurable_fst).sub (measurable_const.add measurable_snd))))
    have heq_n : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
        ENNReal.ofReal ‖gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2 * g ((a + p.1) - (b + p.2))‖ =
        ENNReal.ofReal (gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2 * |g ((a + p.1) - (b + p.2))|) := fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _))]
    rw [lintegral_congr heq_n, lintegral_prod _ hm_abs.aemeasurable]
    have hshift : ∀ u : ℝ × ℝ,
        ∫⁻ v : ℝ × ℝ, ENNReal.ofReal (gauss2D (δ / 2) u * gauss2D (δ / 2) v * |g ((a + u) - (b + v))|) =
        ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u) * |g (a - w - b)|) := fun u => by
      rw [← MeasureTheory.lintegral_add_right_eq_self _ u]
      refine lintegral_congr fun w => ?_; congr 2; abel_nf
    rw [lintegral_congr hshift]
    have hm_sw : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (gauss2D (δ / 2) q.1 * gauss2D (δ / 2) (q.2 + q.1) * |g (a - q.2 - b)|)) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_gauss2D_fn _).comp measurable_fst).mul
          ((measurable_gauss2D_fn _).comp (measurable_snd.add measurable_fst))).mul
          (hg_meas.abs.comp ((measurable_const.sub measurable_snd).sub measurable_const)))
    have hswap := (MeasureTheory.lintegral_prod (μ := (volume : Measure (ℝ × ℝ))) (ν := volume)
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (gauss2D (δ / 2) q.1 * gauss2D (δ / 2) (q.2 + q.1) * |g (a - q.2 - b)|))
      hm_sw.aemeasurable).symm.trans
      (MeasureTheory.lintegral_prod_symm (μ := (volume : Measure (ℝ × ℝ))) (ν := volume)
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (gauss2D (δ / 2) q.1 * gauss2D (δ / 2) (q.2 + q.1) * |g (a - q.2 - b)|))
      hm_sw.aemeasurable)
    rw [hswap]
    have hinner : ∀ w : ℝ × ℝ,
        ∫⁻ u : ℝ × ℝ, ENNReal.ofReal (gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u) * |g (a - w - b)|) =
        ENNReal.ofReal (gauss2D δ w * |g (a - w - b)|) := fun w => by
      have hmul : ∀ u, ENNReal.ofReal (gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u) * |g (a - w - b)|) =
          ENNReal.ofReal (gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u)) * ENNReal.ofReal |g (a - w - b)| := fun u =>
        ENNReal.ofReal_mul (mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _))
      rw [lintegral_congr hmul, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hconv_lin w,
        ← ENNReal.ofReal_mul (gauss2D_nonneg _ _)]
    rw [lintegral_congr hinner]
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun w => ?_; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss2D_nonneg _ _)]
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g ((a + p.1) - (b + p.2)))
      ((gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) := by
    rw [hprod_wd, integrable_withDensity_iff_integrable_smul₀' hm_dens.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hF_int.congr (Eventually.of_forall fun p => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _)), smul_eq_mul]
  refine ⟨hint_prod, ?_⟩
  rw [hprod_wd, integral_withDensity_eq_integral_toReal_smul hm_dens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hstep1 : ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      (ENNReal.ofReal (gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2)).toReal • g ((a + p.1) - (b + p.2)) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), gauss2D (δ / 2) p.1 * gauss2D (δ / 2) p.2 * g ((a + p.1) - (b + p.2)) :=
    integral_congr_ae (Eventually.of_forall fun p => by
      dsimp only; rw [ENNReal.toReal_ofReal (mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _)), smul_eq_mul])
  rw [hstep1, Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hF_int)]
  have hshift_int : ∀ u : ℝ × ℝ,
      ∫ v : ℝ × ℝ, gauss2D (δ / 2) u * gauss2D (δ / 2) v * g ((a + u) - (b + v)) =
      ∫ w : ℝ × ℝ, gauss2D (δ / 2) u * gauss2D (δ / 2) (w + u) * g (a - w - b) := fun u => by
    rw [← MeasureTheory.integral_add_right_eq_self _ u]
    congr 1; ext w; congr 2; abel
  simp_rw [hshift_int]
  have hF_shift_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      gauss2D (δ / 2) p.1 * gauss2D (δ / 2) (p.2 + p.1) * g (a - p.2 - b)) (volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.2 + p.1))
        (volume.prod volume) (volume.prod volume) := by
      have hm_sh : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.2 + p.1)) :=
        measurable_fst.prodMk (measurable_snd.add measurable_fst)
      refine ⟨hm_sh, ?_⟩
      symm; refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply hm_sh (hs.prod ht), Measure.prod_apply (hm_sh (hs.prod ht))]
      have hsec : ∀ u : ℝ × ℝ,
          volume (Prod.mk u ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.2 + p.1)) ⁻¹' (s ×ˢ t))) =
            s.indicator (fun _ => volume t) u := fun u => by
        by_cases hu : u ∈ s
        · rw [Set.indicator_of_mem hu,
            show Prod.mk u ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.2 + p.1)) ⁻¹' (s ×ˢ t)) =
              (fun w => w + u) ⁻¹' t by ext w; simp [hu],
            MeasureTheory.measure_preimage_add_right]
        · rw [Set.indicator_of_notMem hu,
            show Prod.mk u ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.2 + p.1)) ⁻¹' (s ×ˢ t)) = ∅ by ext w; simp [hu],
            measure_empty]
      simp_rw [hsec]; rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
    have hcomp := hmp.integrable_comp_of_integrable (by simpa [Measure.volume_eq_prod] using hF_int)
    refine hcomp.congr (Eventually.of_forall fun p => ?_)
    have : a + p.1 - (b + (p.2 + p.1)) = a - p.2 - b := by abel
    simp only [Function.comp_apply, this]
  rw [MeasureTheory.integral_integral_swap hF_shift_int]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only; rw [integral_mul_const, hconv w]

/-- Distinct-coordinate projection `u ↦ (u i, u j)` (`i ≠ j`) is measure-preserving on `Measure.pi`. -/
theorem measurePreserving_pi_pair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun u : Fin n → α => (u i, u j)) (Measure.pi fun _ : Fin n => μ) (μ.prod μ) := by
  have hm : Measurable (fun u : Fin n → α => (u i, u j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hm, ?_⟩
  symm; refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht)]
  let S : Fin n → Set α := fun k => if k = i then s else if k = j then t else Set.univ
  have hpre : (fun u : Fin n → α => (u i, u j)) ⁻¹' (s ×ˢ t) = Set.univ.pi S := by
    ext u; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun ⟨hi, hj⟩ k => by dsimp [S]; split_ifs with h1 h2; rwa [h1]; rwa [h2]; trivial, fun h => ⟨?_, ?_⟩⟩
    · have := h i; simp [S] at this; exact this
    · have := h j; simp [S, hij.symm] at this; exact this
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, μ (S k) = 1 :=
    Finset.prod_eq_one fun k hk => by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [S, hki, hkj, measure_univ]
  simp [S, hij.symm, hrest]

/-- Permutation-zipping projection `(u, v) ↦ (fun i => (u i, v (σ i)))` is measure-preserving. -/
theorem measurePreserving_prod_pi_zip {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun q : (Fin n → α) × (Fin n → α) => fun i : Fin n => (q.1 i, q.2 (σ i)))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin n => μ.prod μ) := by
  let f : (Fin n → α) × (Fin n → α) → (Fin n → α × α) := fun q i => (q.1 i, q.2 (σ i))
  have hm : Measurable f := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply (σ i)).comp measurable_snd)
  refine ⟨hm, ?_⟩
  symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hstep1_raw : MeasurePreserving (Prod.map id (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) σ.symm))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) :=
    (MeasurePreserving.id _).prod
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm)
  have hstep1_eq : (Prod.map id (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) σ.symm) :
      (Fin n → α) × (Fin n → α) → (Fin n → α) × (Fin n → α)) = fun q => (q.1, fun i => q.2 (σ i)) := by
    funext q; exact Prod.ext rfl (funext fun i => by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft])
  have hstep1 : MeasurePreserving (fun q : (Fin n → α) × (Fin n → α) => (q.1, fun i => q.2 (σ i)))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) := by
    rwa [← hstep1_eq]
  let g : (Fin n → α) × (Fin n → α) → (Fin n → α × α) := fun q i => (q.1 i, q.2 i)
  have hgm : Measurable g := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hpre1 : f ⁻¹' (Set.univ.pi s) =
      (fun q : (Fin n → α) × (Fin n → α) => (q.1, fun i => q.2 (σ i))) ⁻¹' (g ⁻¹' (Set.univ.pi s)) := rfl
  rw [hpre1, ← Measure.map_apply hstep1.measurable (hgm (MeasurableSet.univ_pi hs)), hstep1.map_eq]
  have hgen : Measure.map g ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) =
      Measure.pi fun _ : Fin n => μ.prod μ := by
    let e : (Fin n → α × α) → (Fin n → α) × (Fin n → α) := fun h => (fun i => (h i).1, fun i => (h i).2)
    have hem : Measurable e :=
      (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
    have hinv : MeasurePreserving e (Measure.pi fun _ : Fin n => μ.prod μ)
        ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) := by
      refine ⟨hem, ?_⟩
      let ν₁ := Measure.map e (Measure.pi fun _ : Fin n => μ.prod μ)
      let μn := Measure.pi fun _ : Fin n => μ
      have hrect : ∀ (s t : Fin n → Set α), (∀ i, MeasurableSet (s i)) → (∀ i, MeasurableSet (t i)) →
          ν₁ ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) = (∏ i : Fin n, μ (s i)) * ∏ i : Fin n, μ (t i) := fun s t hs ht => by
        dsimp [ν₁]
        rw [Measure.map_apply hem ((MeasurableSet.univ_pi hs).prod (MeasurableSet.univ_pi ht))]
        have hpre : e ⁻¹' ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) = Set.univ.pi fun i => s i ×ˢ t i := by
          ext h; simp only [e, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
          exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
        rw [hpre, Measure.pi_pi]; simp_rw [Measure.prod_prod, Finset.prod_mul_distrib]
      have hslice_s : ∀ (s : Fin n → Set α), (∀ i, MeasurableSet (s i)) →
          ∀ (B : Set (Fin n → α)), MeasurableSet B →
            ν₁ ((Set.univ.pi s) ×ˢ B) = (∏ i : Fin n, μ (s i)) * μn B := fun s hs B hB => by
        let c : ℝ≥0∞ := ∏ i : Fin n, μ (s i)
        have hc_ne_top : c ≠ ∞ := ENNReal.prod_ne_top fun i _ => measure_ne_top μ (s i)
        let lam : Measure (Fin n → α) := (ν₁.restrict ((Set.univ.pi s) ×ˢ Set.univ)).map Prod.snd
        have hlam_apply : ∀ E : Set (Fin n → α), MeasurableSet E → lam E = ν₁ ((Set.univ.pi s) ×ˢ E) := fun E hE => by
          dsimp [lam]; rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE)]
          congr 1; ext q; simp [and_comm]
        by_cases hc0 : c = 0
        · have htot : lam Set.univ = 0 := by
            rw [hlam_apply Set.univ MeasurableSet.univ,
              show (Set.univ : Set (Fin n → α)) = Set.univ.pi fun _ => Set.univ by simp,
              hrect s (fun _ => Set.univ) hs (fun _ => MeasurableSet.univ)]
            simp [c, hc0]
          rw [← hlam_apply B hB, Measure.measure_univ_eq_zero.mp htot]; simp [c, hc0]
        · have hlam_eq : c⁻¹ • lam = μn := by
            symm; refine Measure.pi_eq fun t ht => ?_
            simp only [Measure.smul_apply, smul_eq_mul, hlam_apply _ (MeasurableSet.univ_pi ht), hrect s t hs ht]
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_ne_top, one_mul]
          have hB_eq := congrArg (fun m : Measure (Fin n → α) => c * m B) hlam_eq
          simp only [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_ne_top, one_mul,
            hlam_apply B hB] at hB_eq
          exact hB_eq
      symm; refine Measure.prod_eq fun A B hA hB => ?_
      let d : ℝ≥0∞ := μn B
      have hd_ne_top : d ≠ ∞ := measure_ne_top μn B
      let rho : Measure (Fin n → α) := (ν₁.restrict (Set.univ ×ˢ B)).map Prod.fst
      have hrho_apply : ∀ E : Set (Fin n → α), MeasurableSet E → rho E = ν₁ (E ×ˢ B) := fun E hE => by
        dsimp [rho]; rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
        congr 1; ext q; simp
      by_cases hd0 : d = 0
      · have htot : rho Set.univ = 0 := by
          rw [hrho_apply Set.univ MeasurableSet.univ,
            show (Set.univ : Set (Fin n → α)) = Set.univ.pi fun _ => Set.univ by simp,
            hslice_s (fun _ => Set.univ) (fun _ => MeasurableSet.univ) B hB]
          simp [d, hd0]
        rw [← hrho_apply A hA, Measure.measure_univ_eq_zero.mp htot]; exact (mul_eq_zero.mpr (Or.inr hd0)).symm
      · have hrho_eq : d⁻¹ • rho = μn := by
          symm; refine Measure.pi_eq fun s hs => ?_
          simp only [Measure.smul_apply, smul_eq_mul, hrho_apply _ (MeasurableSet.univ_pi hs), hslice_s s hs B hB]
          rw [mul_comm (∏ i, μ (s i)), ← mul_assoc, ENNReal.inv_mul_cancel hd0 hd_ne_top, one_mul]
        have hA_eq := congrArg (fun m : Measure (Fin n → α) => d * m A) hrho_eq
        simp only [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hd0 hd_ne_top, one_mul,
          hrho_apply A hA] at hA_eq
        rw [hA_eq, mul_comm]
    have hcomp : g ∘ e = id := by ext h i <;> rfl
    rw [← hinv.map_eq, Measure.map_map hgm hinv.measurable, hcomp, Measure.map_id]
  rw [← Measure.map_apply hgm (MeasurableSet.univ_pi hs), hgen, Measure.pi_pi]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
