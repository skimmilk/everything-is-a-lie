/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDDirL2
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCutoff

/-!
# Continuum `L⁴([0, 1]² × [0, 1]²)` Dirichlet Covariance Convergence

Builds on `LatticeToContinuumHDDirL2.lean` to prove:

1. **`L⁴` Quartic Difference Bound & Convergence (`integral_dirCov_sub_pow4_le`,
   `tendsto_dirCov_L4`):** combines `tendsto_dirCov_L2` with the exact `O((K + 1)⁻¹)` quartic
   difference bound via Fatou's lemma.
2. **Quartic and Wick-Shift Integral Convergence (`tendsto_integral_dirCov_pow4`,
   `tendsto_integral_dirWickShift_dirCov_sq`):** proves convergence of `∬ (dirCov m K)⁴` and
   `∬ (dirCov m K)² δC(x) δC(y)` to their continuum `dirGreenKernelUnit m` limits.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. `L⁴` Convergence of `dirCov m K → dirGreenKernelUnit m` -/

/-- Exact `O((K₁ + 1)⁻¹)` quartic difference bound `∬ (dirCov m K₂ - dirCov m K₁)⁴`. -/
theorem integral_dirCov_sub_pow4_le {m : ℝ} (hm : 0 < m) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₂ z.1 z.2 - dirCov m K₁ z.1 z.2) ^ 4 ≤
      (24 : ℝ)⁻¹ * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K₁ : ℝ) + 1)⁻¹) := by
  have h2m : 0 < 2 * m := by positivity
  let D : Finset (ℤ × ℤ) := box2D K₂ \ box2D K₁
  have hsub : box2D K₁ ⊆ box2D K₂ := box2D_mono hK
  have hdiff_sin : ∀ x y : ℝ × ℝ, dirCov m K₂ x y - dirCov m K₁ x y =
      ∑ k ∈ D, 4 * (gffEig (2 * m) k)⁻¹ *
        (Real.sin (Real.pi * (k.1 : ℝ) * x.1) * Real.sin (Real.pi * (k.2 : ℝ) * x.2)) *
        (Real.sin (Real.pi * (k.1 : ℝ) * y.1) * Real.sin (Real.pi * (k.2 : ℝ) * y.2)) := fun x y => by
    rw [dirCov_eq_box_sin, dirCov_eq_box_sin, ← Finset.sum_sdiff hsub]; ring
  let J : (Fin 4 → ℤ × ℤ) → ℝ := fun p =>
    ∫ x in unitSquare, ∏ i : Fin 4, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * x.2)
  have hI_box : ∀ S : Finset (ℤ × ℤ),
      ∫ z in unitSquare ×ˢ unitSquare,
        (∑ k ∈ S, 4 * (gffEig (2 * m) k)⁻¹ *
          (Real.sin (Real.pi * (k.1 : ℝ) * z.1.1) * Real.sin (Real.pi * (k.2 : ℝ) * z.1.2)) *
          (Real.sin (Real.pi * (k.1 : ℝ) * z.2.1) * Real.sin (Real.pi * (k.2 : ℝ) * z.2.2))) ^ 4 =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => S), (∏ i : Fin 4, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 := fun S => by
    have hrew : (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (∑ k ∈ S, 4 * (gffEig (2 * m) k)⁻¹ *
          (Real.sin (Real.pi * (k.1 : ℝ) * z.1.1) * Real.sin (Real.pi * (k.2 : ℝ) * z.1.2)) *
          (Real.sin (Real.pi * (k.1 : ℝ) * z.2.1) * Real.sin (Real.pi * (k.2 : ℝ) * z.2.2))) ^ 4) =
      fun z => ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => S),
        (∏ i : Fin 4, 4 * (gffEig (2 * m) (p i))⁻¹) *
        ((∏ i : Fin 4, Real.sin (Real.pi * ((p i).1 : ℝ) * z.1.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * z.1.2)) *
         (∏ i : Fin 4, Real.sin (Real.pi * ((p i).1 : ℝ) * z.2.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * z.2.2))) := funext fun z => by
      rw [Finset.sum_pow']; refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.prod_mul_distrib]; ring
    have hint_p : ∀ p : Fin 4 → ℤ × ℤ, IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (∏ i : Fin 4, 4 * (gffEig (2 * m) (p i))⁻¹) *
        ((∏ i : Fin 4, Real.sin (Real.pi * ((p i).1 : ℝ) * z.1.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * z.1.2)) *
         (∏ i : Fin 4, Real.sin (Real.pi * ((p i).1 : ℝ) * z.2.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * z.2.2))))
        (unitSquare ×ˢ unitSquare) volume := fun p =>
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    rw [hrew, integral_finsetSum _ fun p _ => hint_p p]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hprod_mul := integral_prod_mul
      (μ := volume.restrict unitSquare) (ν := volume.restrict unitSquare)
      (f := fun x : ℝ × ℝ => ∏ i : Fin 4, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * x.2))
      (g := fun y : ℝ × ℝ => ∏ i : Fin 4, Real.sin (Real.pi * ((p i).1 : ℝ) * y.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * y.2))
    rw [hprod_mul, sq]
  have hD_eq : ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₂ z.1 z.2 - dirCov m K₁ z.1 z.2) ^ 4 =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => D), (∏ i : Fin 4, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 := by
    simp_rw [hdiff_sin]; exact hI_box D
  have hP_sub : Fintype.piFinset (fun _ : Fin 4 => D) ⊆
      Fintype.piFinset (fun _ : Fin 4 => box2D K₂) \ Fintype.piFinset (fun _ : Fin 4 => box2D K₁) := fun p hp => by
    rw [Fintype.mem_piFinset] at hp
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun i => (Finset.mem_sdiff.mp (hp i)).1, fun h1 => (Finset.mem_sdiff.mp (hp 0)).2 (h1 0)⟩
  have hP12 : Fintype.piFinset (fun _ : Fin 4 => box2D K₁) ⊆ Fintype.piFinset (fun _ : Fin 4 => box2D K₂) := fun p hp =>
    Fintype.mem_piFinset.mpr fun i => hsub (Fintype.mem_piFinset.mp hp i)
  have hle_diff : ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₂ z.1 z.2 - dirCov m K₁ z.1 z.2) ^ 4 ≤
      (∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₂ z.1 z.2) ^ 4) -
        ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₁ z.1 z.2) ^ 4 := by
    rw [hD_eq]
    have hK2 : ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₂ z.1 z.2) ^ 4 =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => box2D K₂), (∏ i : Fin 4, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 := by
      simp_rw [dirCov_eq_box_sin]; exact hI_box (box2D K₂)
    have hK1 : ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₁ z.1 z.2) ^ 4 =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => box2D K₁), (∏ i : Fin 4, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 := by
      simp_rw [dirCov_eq_box_sin]; exact hI_box (box2D K₁)
    rw [hK2, hK1, ← Finset.sum_sdiff hP12, add_sub_cancel_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun p _ _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => by positivity [gffEig_pos h2m (p i)]) (sq_nonneg _)
  have hone : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hsq1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hwick_eq : (24 : ℝ) * ((∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₂ z.1 z.2) ^ 4) -
        ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K₁ z.1 z.2) ^ 4) =
      ∫ ω, (dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) ^ 2 ∂gffMeasure (2 * m) h2m := by
    have hm1 := memLp_dirWick m hm K₁ 4 hone 2 (by simp)
    have hm2 := memLp_dirWick m hm K₂ 4 hone 2 (by simp)
    have h22 : Integrable (fun ω => dirWick m K₂ 4 (fun _ => 1) ω * dirWick m K₂ 4 (fun _ => 1) ω) (gffMeasure (2 * m) h2m) :=
      hm2.integrable_mul hm2
    have h12 : Integrable (fun ω => 2 * (dirWick m K₁ 4 (fun _ => 1) ω * dirWick m K₂ 4 (fun _ => 1) ω)) (gffMeasure (2 * m) h2m) :=
      (hm1.integrable_mul hm2).const_mul 2
    have h11 : Integrable (fun ω => dirWick m K₁ 4 (fun _ => 1) ω * dirWick m K₁ 4 (fun _ => 1) ω) (gffMeasure (2 * m) h2m) :=
      hm1.integrable_mul hm1
    have hiter : ∀ K : ℕ, ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K z.1 z.2) ^ 4 =
        ∫ x in unitSquare, ∫ y in unitSquare, (dirCov m K x y) ^ 4 * (1 * 1) := fun K => by
      simp_rw [mul_one]
      have hint_K : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2) ^ 4) (unitSquare ×ˢ unitSquare) volume :=
        ((continuous_finsetSum _ fun _ _ => (((continuous_const.mul ((continuous_sin2D _).comp continuous_fst)).mul
          (continuous_const.mul ((continuous_sin2D _).comp continuous_snd))).mul continuous_const)).pow 4).continuousOn.integrableOn_compact
          ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
      unfold IntegrableOn at hint_K
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_K ⊢
      exact integral_prod _ hint_K
    have h2212 : Integrable (fun ω => dirWick m K₂ 4 (fun _ => 1) ω * dirWick m K₂ 4 (fun _ => 1) ω -
        2 * (dirWick m K₁ 4 (fun _ => 1) ω * dirWick m K₂ 4 (fun _ => 1) ω)) (gffMeasure (2 * m) h2m) := h22.sub h12
    rw [show (fun ω => (dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) ^ 2) =
        fun ω => (dirWick m K₂ 4 (fun _ => 1) ω * dirWick m K₂ 4 (fun _ => 1) ω -
          2 * (dirWick m K₁ 4 (fun _ => 1) ω * dirWick m K₂ 4 (fun _ => 1) ω)) +
          dirWick m K₁ 4 (fun _ => 1) ω * dirWick m K₁ 4 (fun _ => 1) ω from funext fun _ => by ring,
      integral_add h2212 h11, integral_sub h22 h12, integral_const_mul,
      integral_dirWick_mul_eq m hm le_rfl 4 measurable_const hone,
      integral_dirWick_mul_eq m hm hK 4 measurable_const hone,
      integral_dirWick_mul_eq m hm le_rfl 4 measurable_const hone, hiter K₂, hiter K₁]
    norm_num [Nat.factorial]; ring
  have hwick_le : ∫ ω, (dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
      (4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K₁ : ℝ) + 1)⁻¹ := by
    simpa [Measure.real_def] using integral_dirWick_sub_sq_le m hm hK (by omega : 1 ≤ 4) measurable_const hone hsq1
  linarith

/-- **`L⁴([0, 1]² × [0, 1]²)` Convergence of `dirCov m K → dirGreenKernelUnit m`** with explicit
`O((K + 1)⁻¹)` quartic rate, `L⁴` integrability of `dirGreenKernelUnit m`, and convergence to `0`. -/
theorem tendsto_dirCov_L4 {m : ℝ} (hm : 0 < m) :
    (∀ K : ℕ, IntegrableOn (fun z => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4) (unitSquare ×ˢ unitSquare) volume ∧
      ∫ z in unitSquare ×ˢ unitSquare, |dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2| ^ 4 ≤
        (24 : ℝ)⁻¹ * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K : ℝ) + 1)⁻¹)) ∧
    IntegrableOn (fun z => (dirGreenKernelUnit m z.1 z.2) ^ 4) (unitSquare ×ˢ unitSquare) volume ∧
    Tendsto (fun K : ℕ => ∫ z in unitSquare ×ˢ unitSquare,
        |dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2| ^ 4) atTop (nhds 0) := by
  let U2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := unitSquare ×ˢ unitSquare
  let μU : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := volume.restrict U2
  have hcont_cov : ∀ K, Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2) := fun K =>
    continuous_finsetSum _ fun _ _ => (((continuous_const.mul ((continuous_sin2D _).comp continuous_fst)).mul
      (continuous_const.mul ((continuous_sin2D _).comp continuous_snd))).mul continuous_const)
  have hL2 := tendsto_dirCov_L2 hm
  have him : TendstoInMeasure μU (fun K z => dirCov m K z.1 z.2) atTop (fun z => dirGreenKernelUnit m z.1 z.2) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hmarkov : ∀ K, μU {z : (ℝ × ℝ) × (ℝ × ℝ) | ε ≤ ‖dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2‖} ≤
        ENNReal.ofReal ((ε ^ 2)⁻¹ * ∫ z in U2, (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) := fun K => by
      have hset : {z : (ℝ × ℝ) × (ℝ × ℝ) | ε ≤ ‖dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2‖} ⊆
          {z : (ℝ × ℝ) × (ℝ × ℝ) | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2)} := fun z hz => by
        change ε ≤ ‖dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2‖ at hz
        rw [Real.norm_eq_abs] at hz
        exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hε.le hz 2).trans_eq (sq_abs _))
      have hbd := mul_meas_ge_le_lintegral₀ (μ := μU)
        (show Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2)) from
          ENNReal.measurable_ofReal.comp (((hcont_cov K).measurable.sub (measurable_dirGreenKernelUnit m)).pow_const 2)).aemeasurable
        (ENNReal.ofReal (ε ^ 2))
      rw [← ofReal_integral_eq_lintegral_ofReal (hL2.1 K) (Eventually.of_forall fun _ => sq_nonneg _)] at hbd
      have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
      have hmul : (ENNReal.ofReal (ε ^ 2))⁻¹ * (ENNReal.ofReal (ε ^ 2) * μU {z | ε ≤ ‖dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2‖}) ≤
          (ENNReal.ofReal (ε ^ 2))⁻¹ * ENNReal.ofReal (∫ z in U2, (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) :=
        mul_le_mul_right ((mul_le_mul_right (measure_mono hset) _).trans hbd) _
      rw [← mul_assoc, ENNReal.inv_mul_cancel hε2_pos.ne' ENNReal.ofReal_ne_top, one_mul,
        ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hε), ← ENNReal.ofReal_mul (by positivity)] at hmul
      exact hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL2.2.const_mul (ε ^ 2)⁻¹))
      (fun _ => bot_le) hmarkov
  obtain ⟨ns, hns_mono, hns_ae⟩ := him.exists_seq_tendsto_ae
  have hK_all : ∀ K : ℕ, IntegrableOn (fun z => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4) U2 volume ∧
      ∫ z in U2, |dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2| ^ 4 ≤
        (24 : ℝ)⁻¹ * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K : ℝ) + 1)⁻¹) := fun K => by
    set B : ℝ := (24 : ℝ)⁻¹ * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K : ℝ) + 1)⁻¹)
    have hB_nn : 0 ≤ B := by dsimp [B]; exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity)
      (wickConvConst_nonneg (2 * m) (by positivity) 4)) (by positivity))
    have hlint_le : ∫⁻ z in U2, ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4) ≤ ENNReal.ofReal B := by
      have hae_eq : (fun z => ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4)) =ᵐ[μU]
          fun z => liminf (fun r => ENNReal.ofReal ((dirCov m (ns r) z.1 z.2 - dirCov m K z.1 z.2) ^ 4)) atTop :=
        hns_ae.mono fun z hz => by
          have hpow : Tendsto (fun r => (dirCov m (ns r) z.1 z.2 - dirCov m K z.1 z.2) ^ 4) atTop
              (nhds ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4)) := by
            have := (hz.sub_const (dirCov m K z.1 z.2)).pow 4
            rwa [show (dirGreenKernelUnit m z.1 z.2 - dirCov m K z.1 z.2) ^ 4 =
              (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4 by ring] at this
          exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow).liminf_eq).symm
      rw [lintegral_congr_ae hae_eq]
      refine (lintegral_liminf_le' fun r =>
        (show Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal ((dirCov m (ns r) z.1 z.2 - dirCov m K z.1 z.2) ^ 4)) from
          ENNReal.measurable_ofReal.comp ((((hcont_cov (ns r)).sub (hcont_cov K)).pow 4).measurable)).aemeasurable).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [hns_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop K)] with r hr
      have hint_r : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m (ns r) z.1 z.2 - dirCov m K z.1 z.2) ^ 4) U2 volume :=
        (((hcont_cov (ns r)).sub (hcont_cov K)).pow 4).continuousOn.integrableOn_compact
          ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (integral_dirCov_sub_pow4_le hm hr)
    have hint : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4) U2 volume := by
      refine ⟨(((hcont_cov K).measurable.sub (measurable_dirGreenKernelUnit m)).pow_const 4).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, show (∫⁻ z in U2, ‖(dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4‖ₑ) =
          ∫⁻ z in U2, ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4) from
        lintegral_congr fun _ => Real.enorm_eq_ofReal (by positivity)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)] at hlint_le
    refine ⟨hint, ?_⟩
    have heq_abs : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), |dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2| ^ 4 =
        (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 4 := fun z => by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    simp_rw [heq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hlint_le
  have hG4_int : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirGreenKernelUnit m z.1 z.2) ^ 4) U2 volume := by
    have h0_int : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m 0 z.1 z.2) ^ 4) U2 volume :=
      ((hcont_cov 0).pow 4).continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    refine ((h0_int.add (hK_all 0).1).const_mul 8).mono'
      (((measurable_dirGreenKernelUnit m).pow_const 4).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ∀ a b : ℝ, (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
      have hsq : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      have h4 : (a - b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    simpa [sub_sub_cancel] using h1 (dirCov m 0 z.1 z.2) (dirCov m 0 z.1 z.2 - dirGreenKernelUnit m z.1 z.2)
  refine ⟨hK_all, hG4_int, squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) (fun K => (hK_all K).2) ?_⟩
  simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul
    ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4)).const_mul (24 : ℝ)⁻¹

/-- Convergence of `∬ (dirCov m K)⁴ → ∬ (dirGreenKernelUnit m)⁴`. -/
theorem tendsto_integral_dirCov_pow4 {m : ℝ} (hm : 0 < m) :
    Tendsto (fun K : ℕ => ∫ z in unitSquare ×ˢ unitSquare, (dirCov m K z.1 z.2) ^ 4)
      atTop (nhds (∫ z in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit m z.1 z.2) ^ 4)) := by
  let U2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := unitSquare ×ˢ unitSquare
  let μU : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := volume.restrict U2
  have hL4 := tendsto_dirCov_L4 hm
  have hcont_cov : ∀ K, Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2) := fun K =>
    continuous_finsetSum _ fun _ _ => (((continuous_const.mul ((continuous_sin2D _).comp continuous_fst)).mul
      (continuous_const.mul ((continuous_sin2D _).comp continuous_snd))).mul continuous_const)
  have heLp_G : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2) 4 μU := by
    refine ⟨(measurable_dirGreenKernelUnit m).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    simp_rw [h4, Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _),
      show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
    rw [← ofReal_integral_eq_lintegral_ofReal hL4.2.1 (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_lt_top
  have heLp_K : ∀ K, MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2) 4 μU := fun K => by
    have h4i : IntegrableOn (fun z => (dirCov m K z.1 z.2) ^ 4) U2 volume :=
      ((hcont_cov K).pow 4).continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    refine ⟨(hcont_cov K).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    simp_rw [h4, Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _),
      show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
    rw [← ofReal_integral_eq_lintegral_ofReal h4i (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_lt_top
  have hnorm_eq : ∀ {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}, MemLp f 4 μU →
      (eLpNorm f 4 μU).toReal ^ 4 = ∫ z in U2, |f z| ^ 4 := fun {f} hf => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [h4, one_div, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    have hint4 : Integrable (fun z => |f z| ^ 4) μU := by
      have := hf.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [Real.norm_eq_abs] using this
    have heq : ∫⁻ z, ‖f z‖ₑ ^ (4 : ℕ) ∂μU = ENNReal.ofReal (∫ z, |f z| ^ 4 ∂μU) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun _ => by positivity)]
      exact lintegral_congr fun z => by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact (congrArg ENNReal.toReal heq).trans (ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity))
  have hnorm_diff : Tendsto (fun K => (eLpNorm (fun z => dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) 4 μU).toReal)
      atTop (nhds 0) := by
    have hpow4 : Tendsto (fun K => (eLpNorm (fun z => dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) 4 μU).toReal ^ 4)
        atTop (nhds 0) := by
      refine hL4.2.2.congr fun K => (hnorm_eq ((heLp_K K).sub heLp_G)).symm
    have hlim := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp hpow4
    simp only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hlim
    exact hlim.congr fun K => by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
  have hnorm_lim : Tendsto (fun K => (eLpNorm (fun z => dirCov m K z.1 z.2) 4 μU).toReal)
      atTop (nhds (eLpNorm (fun z => dirGreenKernelUnit m z.1 z.2) 4 μU).toReal) := by
    rw [Metric.tendsto_atTop] at hnorm_diff ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hnorm_diff ε hε
    refine ⟨N, fun K hK => ?_⟩
    have h1 := hN K hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
    rw [Real.dist_eq]
    have hsub1 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) 4 μU :=
      (heLp_K K).sub heLp_G
    have hsub2 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2 - dirCov m K z.1 z.2) 4 μU :=
      heLp_G.sub (heLp_K K)
    have hle1 : (eLpNorm (fun z => dirCov m K z.1 z.2) 4 μU).toReal ≤
        (eLpNorm (fun z => dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) 4 μU).toReal +
          (eLpNorm (fun z => dirGreenKernelUnit m z.1 z.2) 4 μU).toReal := by
      have htri := eLpNorm_add_le hsub1.1 heLp_G.1 (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      have hrew : (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) +
          (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2) =
          fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2 := funext fun _ => by simp
      rw [hrew] at htri
      have hfin := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub1.2.ne, heLp_G.2.ne⟩) htri
      rwa [ENNReal.toReal_add hsub1.2.ne heLp_G.2.ne] at hfin
    have hle2 : (eLpNorm (fun z => dirGreenKernelUnit m z.1 z.2) 4 μU).toReal ≤
        (eLpNorm (fun z => dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) 4 μU).toReal +
          (eLpNorm (fun z => dirCov m K z.1 z.2) 4 μU).toReal := by
      have htri := eLpNorm_add_le hsub2.1 (heLp_K K).1 (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      have hrew : (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2 - dirCov m K z.1 z.2) +
          (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2) =
          fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2 := funext fun _ => by simp
      rw [hrew, show (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2 - dirCov m K z.1 z.2) =
        -(fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) from funext fun _ => by simp,
        eLpNorm_neg] at htri
      have hfin := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub1.2.ne, (heLp_K K).2.ne⟩) htri
      rwa [ENNReal.toReal_add hsub1.2.ne (heLp_K K).2.ne] at hfin
    rw [abs_lt]; constructor <;> linarith
  have hlim4 := hnorm_lim.pow 4
  have habs4 : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hnorm_eq heLp_G] at hlim4
  simp_rw [habs4] at hlim4
  exact hlim4.congr fun K => by rw [hnorm_eq (heLp_K K)]; simp_rw [habs4]; rfl

/-- Convergence of `∬ (dirCov m K)² δC(x) δC(y) → ∬ (dirGreenKernelUnit m)² δC(x) δC(y)`. -/
theorem tendsto_integral_dirWickShift_dirCov_sq {m : ℝ} (hm : 0 < m) :
    Tendsto (fun K : ℕ => ∫ z in unitSquare ×ˢ unitSquare,
        (dirCov m K z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2))
      atTop (nhds (∫ z in unitSquare ×ˢ unitSquare,
        (dirGreenKernelUnit m z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2))) := by
  let U2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := unitSquare ×ˢ unitSquare
  let μU : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := volume.restrict U2
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hL4 := tendsto_dirCov_L4 hm
  have hcont_cov : ∀ K, Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2) := fun K =>
    continuous_finsetSum _ fun _ _ => (((continuous_const.mul ((continuous_sin2D _).comp continuous_fst)).mul
      (continuous_const.mul ((continuous_sin2D _).comp continuous_snd))).mul continuous_const)
  have hδ2_mem : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2) 2 μU := by
    refine (memLp_two_iff_integrable_sq ((hδ.1.comp measurable_fst).mul (hδ.1.comp measurable_snd)).aestronglyMeasurable).mpr ?_
    have hprod : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirWickShiftUnit m z.1) ^ 2 * (dirWickShiftUnit m z.2) ^ 2)
        ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := hδ.2.2.mul_prod hδ.2.2
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    exact hprod.congr (Eventually.of_forall fun z => by dsimp only [Pi.mul_apply, Function.comp_apply]; ring)
  have hG2_mem : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirGreenKernelUnit m z.1 z.2) ^ 2) 2 μU := by
    refine (memLp_two_iff_integrable_sq ((measurable_dirGreenKernelUnit m).pow_const 2).aestronglyMeasurable).mpr ?_
    exact hL4.2.1.congr (Eventually.of_forall fun z => by dsimp only; ring)
  have hK2_mem : ∀ K, MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2) ^ 2) 2 μU := fun K =>
    (memLp_two_iff_integrable_sq (((hcont_cov K).pow 2).aestronglyMeasurable)).mpr
      (((hcont_cov K).pow 4).continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)) |>.congr
          (Eventually.of_forall fun z => by dsimp only [Pi.pow_apply]; ring))
  have hdiff_bound : ∀ K : ℕ,
      |(∫ z in U2, (dirCov m K z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2)) -
        ∫ z in U2, (dirGreenKernelUnit m z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2)| ≤
      Real.sqrt (∫ z in U2, ((dirCov m K z.1 z.2) ^ 2 - (dirGreenKernelUnit m z.1 z.2) ^ 2) ^ 2) *
        Real.sqrt (∫ z in U2, (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2) ^ 2) := fun K => by
    have hKδ : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (dirCov m K z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2)) μU :=
      (hK2_mem K).integrable_mul hδ2_mem
    have hGδ : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (dirGreenKernelUnit m z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2)) μU :=
      hG2_mem.integrable_mul hδ2_mem
    rw [← integral_sub hKδ hGδ]
    have hrew : (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (dirCov m K z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2) -
        (dirGreenKernelUnit m z.1 z.2) ^ 2 * (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2)) =
      fun z => ((dirCov m K z.1 z.2) ^ 2 - (dirGreenKernelUnit m z.1 z.2) ^ 2) *
        (dirWickShiftUnit m z.1 * dirWickShiftUnit m z.2) := funext fun _ => by ring
    rw [hrew]
    have hsub_mem : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2) ^ 2 - (dirGreenKernelUnit m z.1 z.2) ^ 2) 2 μU :=
      (hK2_mem K).sub hG2_mem
    exact abs_integral_mul_le_sqrt_mul_sqrt hsub_mem hδ2_mem
  have hsq_diff_zero : Tendsto (fun K : ℕ => ∫ z in U2, ((dirCov m K z.1 z.2) ^ 2 - (dirGreenKernelUnit m z.1 z.2) ^ 2) ^ 2)
      atTop (nhds 0) := by
    have hbd : ∀ K : ℕ, ∫ z in U2, ((dirCov m K z.1 z.2) ^ 2 - (dirGreenKernelUnit m z.1 z.2) ^ 2) ^ 2 ≤
        Real.sqrt (∫ z in U2, |dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2| ^ 4) *
          Real.sqrt (8 * ((∫ z in U2, (dirCov m K z.1 z.2) ^ 4) + ∫ z in U2, (dirGreenKernelUnit m z.1 z.2) ^ 4)) := fun K => by
      have hm_sub : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) 2 μU := by
        refine (memLp_two_iff_integrable_sq ((((hcont_cov K).measurable.sub (measurable_dirGreenKernelUnit m)).pow_const 2).aestronglyMeasurable)).mpr ?_
        exact (hL4.1 K).1.congr (Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)
      have hm_add : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2 + dirGreenKernelUnit m z.1 z.2) ^ 2) 2 μU := by
        refine (memLp_two_iff_integrable_sq ((((hcont_cov K).measurable.add (measurable_dirGreenKernelUnit m)).pow_const 2).aestronglyMeasurable)).mpr ?_
        have hK4 : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2) ^ 4) U2 volume :=
          ((hcont_cov K).pow 4).continuousOn.integrableOn_compact
            ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
        refine ((hK4.add hL4.2.1).const_mul 8).mono' ((((hcont_cov K).measurable.add (measurable_dirGreenKernelUnit m)).pow_const 2).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have : ∀ a b : ℝ, ((a + b) ^ 2) ^ 2 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
              have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
              have h2 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
              nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
            exact this _ _)
      have hrew : (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((dirCov m K z.1 z.2) ^ 2 - (dirGreenKernelUnit m z.1 z.2) ^ 2) ^ 2) =
          fun z => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2 *
            (dirCov m K z.1 z.2 + dirGreenKernelUnit m z.1 z.2) ^ 2 := funext fun _ => by ring
      rw [hrew]
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hm_sub hm_add)
      have h1_eq : ∫ z in U2, ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) ^ 2 =
          ∫ z in U2, |dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2| ^ 4 :=
        integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs])
      have hK4 : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m K z.1 z.2) ^ 4) U2 volume :=
        ((hcont_cov K).pow 4).continuousOn.integrableOn_compact
          ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
      have h2_le : ∫ z in U2, ((dirCov m K z.1 z.2 + dirGreenKernelUnit m z.1 z.2) ^ 2) ^ 2 ≤
          8 * ((∫ z in U2, (dirCov m K z.1 z.2) ^ 4) + ∫ z in U2, (dirGreenKernelUnit m z.1 z.2) ^ 4) := by
        rw [← integral_add hK4 hL4.2.1, ← integral_const_mul]
        refine integral_mono hm_add.integrable_sq ((hK4.add hL4.2.1).const_mul 8) fun z => ?_
        have h1 : (dirCov m K z.1 z.2 + dirGreenKernelUnit m z.1 z.2) ^ 2 ≤
            2 * ((dirCov m K z.1 z.2) ^ 2 + (dirGreenKernelUnit m z.1 z.2) ^ 2) := by
          nlinarith [sq_nonneg (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2)]
        have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        nlinarith [sq_nonneg ((dirCov m K z.1 z.2) ^ 2 - (dirGreenKernelUnit m z.1 z.2) ^ 2)]
      rw [h1_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2_le) (Real.sqrt_nonneg _))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
    simpa using (hL4.2.2.sqrt).mul (((tendsto_integral_dirCov_pow4 hm).add tendsto_const_nhds).const_mul 8 |>.sqrt)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => by simpa [Real.norm_eq_abs] using hdiff_bound K) ?_
  simpa using (hsq_diff_zero.sqrt).mul_const _


end

end SymmetryPhysics.QFT2D.Phi42D
