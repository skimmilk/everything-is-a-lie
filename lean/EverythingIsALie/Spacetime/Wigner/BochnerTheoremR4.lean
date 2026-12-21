/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.BochnerMollificationR4
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Bochner's Theorem and Fourier Uniqueness on Minkowski Momentum Space

Using the nonnegative mollified Fourier densities from `BochnerMollificationR4.lean`,
we complete Bochner's theorem and Fourier uniqueness on Minkowski 4-momentum space
`Momentum = Fin 4 → ℝ`:

1. `exists_probMeasure_mollified`: monotone convergence + Gaussian Fourier inversion yields
   `Integrable (𝓕 φ_ε)` and a probability measure `μ_ε` with `charFun μ_ε = φ_ε`.
2. `bochner_euc4`: Lévy's tightness lemma (`isTightMeasureSet_of_tendsto_charFun`) and
   Prokhorov's theorem (`isCompact_closure_of_isTightMeasureSet`) extract a limit finite Borel
   measure `μ` on `EuclideanSpace ℝ (Fin 4)` with `charFun μ = φ`.
3. `measure_eq_of_minkFourier_eq` & `bochner_momentum`: pushing forward by `minkReflect`
   transfers existence and `Measure.ext_of_charFun` uniqueness to `minkDot` on `Momentum`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open Complex MeasureTheory Filter Topology BoundedContinuousFunction
open scoped FourierTransform RealInnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Fourier Inversion & Euclidean Bochner Theorem -/

/-- For a continuous positive-definite function `φ` on `Euc4` with `φ 0 = 1` and `ε > 0`, the
Gaussian-mollified function `φ_ε` is the characteristic function of a Borel probability measure. -/
private lemma exists_probMeasure_mollified {φ : Euc4 → ℂ} (hcont : Continuous φ)
    (hφ : IsPosDefEuc φ) (hφ0 : φ 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure Euc4, IsProbabilityMeasure μ ∧
      ∀ x : Euc4, charFun μ x = ((Real.exp (-ε * ‖x‖ ^ 2) : ℝ) : ℂ) * φ x := by
  let φε : Euc4 → ℂ := fun x => ((Real.exp (-ε * ‖x‖ ^ 2) : ℝ) : ℂ) * φ x
  have hφε_cont : Continuous φε := by dsimp only [φε]; fun_prop
  have hφε_int : Integrable φε := by
    refine ((integrable_rexp_neg_mul_sq_euc hε).const_mul (φ 0).re).mono'
      hφε_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    dsimp only [φε]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (isPosDefEuc_norm_le hφ x) (Real.exp_pos _).le
  have hF_nn : ∀ w, (𝓕 φε w).im = 0 ∧ 0 ≤ (𝓕 φε w).re := fourier_mollified_nonneg hcont hφ hε
  let g : Euc4 → ℝ := fun w => (𝓕 φε w).re
  have hg_cont : Continuous g := Complex.continuous_re.comp
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hφε_int)
  have hg_nn : ∀ w, 0 ≤ g w := fun w => (hF_nn w).2
  have hF_eq_g : ∀ w, 𝓕 φε w = (g w : ℂ) := fun w =>
    Complex.ext rfl (by simp [(hF_nn w).1])
  have hg_bd : ∀ w, g w ≤ ∫ x, ‖φε x‖ := fun w => by
    have hF_bd : ‖𝓕 φε w‖ ≤ ∫ x, ‖φε x‖ := by
      rw [Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext x; exact Circle.norm_smul _ _
    calc g w = ‖(g w : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (hg_nn w)]
      _ = ‖𝓕 φε w‖ := by rw [← hF_eq_g]
      _ ≤ ∫ x, ‖φε x‖ := hF_bd
  have hint_cut (k : ℕ) :
      Integrable (fun w : Euc4 => Real.exp (-((k + 1 : ℕ) : ℝ)⁻¹ * ‖w‖ ^ 2) * g w) := by
    refine ((integrable_rexp_neg_mul_sq_euc (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹)).const_mul
      (∫ x, ‖φε x‖)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn w)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bd w) (Real.exp_pos _).le
  have hflip (c : ℝ) (hc : 0 < c) :
      (∫ w : Euc4, Real.exp (-c⁻¹ * ‖w‖ ^ 2) * g w) =
        (∫ w : Euc4, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ Euc4 / 2 : ℂ) *
          Complex.exp (-Real.pi ^ 2 * c * ‖(0 : Euc4) - w‖ ^ 2)) • φε w).re := by
    have J : Integrable (fun w : Euc4 =>
        Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 + 2 * Real.pi * I * (⟪(0 : Euc4), w⟫ : ℂ))) :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using inv_pos.mpr hc) _ _
    have hsym : (innerₗ Euc4).flip = innerₗ Euc4 := LinearMap.ext₂ fun x y => by
      change ⟪y, x⟫ = ⟪x, y⟫; exact real_inner_comm x y
    have hfl := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Euc4)
      Real.continuous_fourierChar continuous_inner J hφε_int).symm
    rw [hsym] at hfl
    have hfl' : ∫ w : Euc4, Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2) * 𝓕 φε w =
        ∫ w : Euc4, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ Euc4 / 2 : ℂ) *
          Complex.exp (-Real.pi ^ 2 * c * ‖(0 : Euc4) - w‖ ^ 2)) • φε w := by
      have hL : (∫ w : Euc4, Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2) * 𝓕 φε w) =
          ∫ w : Euc4, Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 +
            2 * Real.pi * I * (⟪(0 : Euc4), w⟫ : ℂ)) • 𝓕 φε w := by
        congr 1; ext w; simp [smul_eq_mul]
      rw [hL, show (∫ w : Euc4, Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 +
          2 * Real.pi * I * (⟪(0 : Euc4), w⟫ : ℂ)) • 𝓕 φε w) =
          ∫ ξ : Euc4, VectorFourier.fourierIntegral 𝐞 volume (innerₗ Euc4)
            (fun w => Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 +
              2 * Real.pi * I * (⟪(0 : Euc4), w⟫ : ℂ))) ξ • φε ξ from hfl]
      congr 1; ext w
      change 𝓕 (fun u : Euc4 => Complex.exp (-(c : ℂ)⁻¹ * (‖u‖ : ℂ) ^ 2 +
        2 * Real.pi * I * (⟪(0 : Euc4), u⟫ : ℂ))) w • φε w = _
      rw [fourier_gaussian_innerProductSpace' (by simpa using inv_pos.mpr hc)]
      congr 1; congr 1
      · simp
      · congr 1; simp; ring
    have hre := congr_arg Complex.re hfl'
    have hint_c : Integrable (fun w : Euc4 => Real.exp (-c⁻¹ * ‖w‖ ^ 2) * g w) := by
      refine ((integrable_rexp_neg_mul_sq_euc (inv_pos.mpr hc)).const_mul
        (∫ x, ‖φε x‖)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn w)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bd w) (Real.exp_pos _).le
    have hL_eq : (∫ w : Euc4, Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2) * 𝓕 φε w) =
        ((∫ w : Euc4, Real.exp (-c⁻¹ * ‖w‖ ^ 2) * g w : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM (∫ w : Euc4, Real.exp (-c⁻¹ * ‖w‖ ^ 2) * g w)
      rw [← Complex.ofRealCLM.integral_comp_comm hint_c]
      congr 1; ext w
      change Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2) * 𝓕 φε w =
        ((Real.exp (-c⁻¹ * ‖w‖ ^ 2) * g w : ℝ) : ℂ)
      rw [hF_eq_g w, Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast; ring
    rw [hL_eq, Complex.ofReal_re] at hre
    exact hre
  have htend0 : Tendsto (fun c : ℝ => ∫ w : Euc4, Real.exp (-c⁻¹ * ‖w‖ ^ 2) * g w)
      atTop (𝓝 1) := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp
      (Real.tendsto_integral_gaussian_smul' hφε_int hφε_cont.continuousAt (v := 0))
    have hφε0 : (φε 0).re = 1 := by simp [φε, hφ0]
    rw [hφε0] at ht
    exact ht.congr' (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc; exact (hflip c hc).symm)
  have hmono_int : ∀ n : ℕ, ∫ w : Euc4, Real.exp (-((n + 1 : ℕ) : ℝ)⁻¹ * ‖w‖ ^ 2) * g w ≤ 1 := by
    have hseq_mono : Monotone (fun n : ℕ =>
        ∫ w : Euc4, Real.exp (-((n + 1 : ℕ) : ℝ)⁻¹ * ‖w‖ ^ 2) * g w) := by
      intro m n hmn
      refine integral_mono (hint_cut m) (hint_cut n) fun w =>
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hg_nn w)
      have hinv : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (((m + 1 : ℕ) : ℝ)⁻¹) :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
      nlinarith [sq_nonneg ‖w‖]
    exact fun n => hseq_mono.ge_of_tendsto
      (htend0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))) n
  have hlint_le : ∫⁻ w : Euc4, ENNReal.ofReal (g w) ≤ 1 := by
    have hsup : (fun w : Euc4 => ENNReal.ofReal (g w)) =
        fun w => ⨆ n : ℕ, ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ)⁻¹ * ‖w‖ ^ 2) * g w) := by
      ext w
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (hg_nn w) (Real.exp_le_one_iff.mpr (by
          have hinv : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
          nlinarith [sq_nonneg ‖w‖]))))
      have htw : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ)⁻¹ * ‖w‖ ^ 2) * g w))
          atTop (𝓝 (ENNReal.ofReal (g w))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        simpa using ((Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            (tendsto_add_atTop_nat 1))).neg.mul_const (‖w‖ ^ 2))).mul_const (g w))
      exact le_of_tendsto htw (Eventually.of_forall fun n => le_iSup
        (fun k : ℕ => ENNReal.ofReal (Real.exp (-((k + 1 : ℕ) : ℝ)⁻¹ * ‖w‖ ^ 2) * g w)) n)
    rw [hsup, lintegral_iSup (fun n => by fun_prop) (fun m n hmn w => ENNReal.ofReal_le_ofReal (by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hg_nn w)
      have hinv : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (((m + 1 : ℕ) : ℝ)⁻¹) :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
      nlinarith [sq_nonneg ‖w‖]))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_cut n)
      (ae_of_all _ fun w => mul_nonneg (Real.exp_pos _).le (hg_nn w))]
    exact ENNReal.ofReal_le_one.mpr (hmono_int n)
  have hg_int : Integrable g := ⟨hg_cont.aestronglyMeasurable, by
    rw [HasFiniteIntegral]
    have heq : (fun w : Euc4 => ‖g w‖ₑ) = fun w => ENNReal.ofReal (g w) := funext fun w => by
      rw [Real.enorm_eq_ofReal (hg_nn w)]
    rw [heq]; exact hlint_le.trans_lt ENNReal.one_lt_top⟩
  have hF_int : Integrable (𝓕 φε) := by
    have : 𝓕 φε = fun w => (g w : ℂ) := funext hF_eq_g
    rw [this]; exact hg_int.ofReal
  have hinv : ∀ x : Euc4, 𝓕⁻ (𝓕 φε) x = φε x := fun x =>
    congr_fun (hφε_cont.fourierInv_fourier_eq hφε_int hF_int) x
  let ν : Measure Euc4 := volume.withDensity (fun w => ENNReal.ofReal (g w))
  let scale : Euc4 → Euc4 := fun w => (2 * Real.pi : ℝ) • w
  let μ : Measure Euc4 := ν.map scale
  have hscale_m : Measurable scale := by dsimp only [scale]; fun_prop
  have hchar (x : Euc4) : charFun μ x = φε x := by
    rw [charFun_apply, integral_map hscale_m.aemeasurable
      (by fun_prop : Continuous fun p : Euc4 => Complex.exp ((⟪p, x⟫ : ℂ) * I)).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hg_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [← hinv x, Real.fourierInv_eq]
    congr 1; ext w
    rw [ENNReal.toReal_ofReal (hg_nn w), hF_eq_g w, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, Complex.real_smul]
    dsimp only [scale]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    have : ((2 * Real.pi * ⟪w, x⟫ : ℝ) : ℂ) * I = 2 * Real.pi * (⟪w, x⟫ : ℂ) * I := by
      push_cast; ring
    rw [this, mul_comm]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hfin : IsFiniteMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hlint_le.trans_lt ENNReal.one_lt_top⟩
    have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν scale
    have hreal : μ.real Set.univ = 1 := by
      have h0 := congr_arg Complex.re (hchar 0)
      rw [charFun_zero, Complex.ofReal_re] at h0
      simpa [φε, hφ0] using h0
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← Measure.real, hreal,
      ENNReal.ofReal_one]
  exact ⟨μ, hprob, hchar⟩

/-- **Euclidean Bochner Theorem on `ℝ⁴`**: every continuous positive-definite function on
`EuclideanSpace ℝ (Fin 4)` is the characteristic function of a finite Borel measure. -/
private theorem bochner_euc4 {φ : Euc4 → ℂ} (hcont : Continuous φ) (hφ : IsPosDefEuc φ) :
    ∃ μ : Measure Euc4, IsFiniteMeasure μ ∧ ∀ x : Euc4, φ x = charFun μ x := by
  by_cases h0 : (φ 0).re = 0
  · refine ⟨0, inferInstance, fun x => ?_⟩
    rw [charFun_zero_measure]
    exact norm_le_zero_iff.mp (h0 ▸ isPosDefEuc_norm_le hφ x)
  · have hpos : 0 < (φ 0).re := lt_of_le_of_ne (isPosDefEuc_zero hφ).2 (Ne.symm h0)
    let c : ℝ := (φ 0).re
    let φ₁ : Euc4 → ℂ := fun x => ((c⁻¹ : ℝ) : ℂ) * φ x
    have hφ₁_cont : Continuous φ₁ := continuous_const.mul hcont
    have hφ₁_pd : IsPosDefEuc φ₁ := isPosDefEuc_of_nonneg_mul hφ (inv_nonneg.mpr hpos.le)
    have hφ₁_0 : φ₁ 0 = 1 := by
      dsimp only [φ₁]
      rw [show φ 0 = (c : ℂ) from Complex.ext rfl (isPosDefEuc_zero hφ).1]
      exact_mod_cast inv_mul_cancel₀ hpos.ne'
    have hex : ∀ n : ℕ, ∃ μ : Measure Euc4, IsProbabilityMeasure μ ∧
        ∀ x : Euc4, charFun μ x = ((Real.exp (-((n + 1 : ℕ) : ℝ)⁻¹ * ‖x‖ ^ 2) : ℝ) : ℂ) * φ₁ x :=
      fun n => exists_probMeasure_mollified hφ₁_cont hφ₁_pd hφ₁_0 (by positivity)
    choose μs hprob hchar using hex
    have htend (x : Euc4) : Tendsto (fun n => charFun (μs n) x) atTop (𝓝 (φ₁ x)) := by
      simp_rw [hchar]
      have hreal : Tendsto (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ)⁻¹ * ‖x‖ ^ 2))
          atTop (𝓝 1) := by
        have h0' : Tendsto (fun n : ℕ => -((n + 1 : ℕ) : ℝ)⁻¹ * ‖x‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            (tendsto_add_atTop_nat 1))).neg.mul_const (‖x‖ ^ 2)
        simpa only [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp h0'
      have h1 : Tendsto (fun n : ℕ => ((Real.exp (-((n + 1 : ℕ) : ℝ)⁻¹ * ‖x‖ ^ 2) : ℝ) : ℂ))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa only [one_mul] using h1.mul_const (φ₁ x)
    have htight : IsTightMeasureSet (Set.range μs) :=
      isTightMeasureSet_of_tendsto_charFun hφ₁_cont.continuousAt htend
    let P : ℕ → ProbabilityMeasure Euc4 := fun n => ⟨μs n, hprob n⟩
    have hcompact : IsCompact (closure (Set.range P)) := by
      refine isCompact_closure_of_isTightMeasureSet ?_
      convert htight using 1
      ext μ; simp only [Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨P n, ⟨n, rfl⟩, h⟩⟩
    obtain ⟨P₀, -, hcl⟩ : ∃ P₀ ∈ closure (Set.range P), MapClusterPt P₀ atTop P :=
      hcompact.exists_mapClusterPt (f := atTop) (u := P)
        (Filter.tendsto_principal.mpr (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)))
    have hP₀_char (x : Euc4) : φ₁ x = charFun (P₀ : Measure Euc4) x := by
      have hcont_cf : ContinuousAt (fun Q : ProbabilityMeasure Euc4 => charFun (Q : Measure Euc4) x) P₀ := by
        have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
          (tendsto_id (x := 𝓝 P₀)) (innerProbChar x)
        simpa only [ContinuousAt, Function.comp_def, id_eq, ← charFun_eq_integral_innerProbChar] using h
      have hcl' : ClusterPt (charFun (P₀ : Measure Euc4) x) (map (fun n => charFun (μs n) x) atTop) := by
        have h1 := hcl.map hcont_cf tendsto_map
        rw [Filter.map_map] at h1
        exact h1
      exact (eq_of_nhds_neBot (hcl'.mono (htend x))).symm
    let μ : Measure Euc4 := ENNReal.ofReal c • (P₀ : Measure Euc4)
    have hfin_μ : IsFiniteMeasure μ := ⟨by
      simp only [μ, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    refine ⟨μ, hfin_μ, fun x => ?_⟩
    rw [charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal hpos.le, Complex.real_smul,
      ← charFun_apply, ← hP₀_char x]
    dsimp only [φ₁]
    rw [← mul_assoc]
    have hc1 : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hpos.ne'
    rw [hc1, one_mul]

/-! ### Section 2: Transfer to Minkowski `Momentum` & Fourier Uniqueness -/

private def momToEuc (p : Momentum) : Euc4 := WithLp.toLp 2 (minkReflect p)
private def eucToMom (v : Euc4) : Momentum := minkReflect (WithLp.ofLp v)

private lemma eucToMom_momToEuc (p : Momentum) : eucToMom (momToEuc p) = p := by
  simp [eucToMom, momToEuc, minkReflect_involutive p]

private lemma momToEuc_eucToMom (v : Euc4) : momToEuc (eucToMom v) = v := by
  ext μ
  change minkReflect (minkReflect (WithLp.ofLp v)) μ = WithLp.ofLp v μ
  rw [minkReflect_involutive]

private lemma measurable_momToEuc : Measurable momToEuc :=
  ((PiLp.continuous_toLp 2 _).comp continuous_minkReflect).measurable

private lemma measurable_eucToMom : Measurable eucToMom :=
  (continuous_minkReflect.comp (PiLp.continuous_ofLp 2 _)).measurable

private lemma inner_momToEuc (a p : Momentum) :
    ⟪momToEuc p, WithLp.toLp 2 a⟫ = minkDot a p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [momToEuc, dotProduct, star_trivial, WithLp.ofLp_toLp]
  rw [← minkDot_minkReflect_right a (minkReflect p), minkReflect_involutive]

private lemma inner_eucToMom (a : Momentum) (v : Euc4) :
    ⟪v, WithLp.toLp 2 a⟫ = minkDot a (eucToMom v) := by
  simpa [momToEuc_eucToMom] using inner_momToEuc a (eucToMom v)

/-- Basic properties of positive-definite functions on `Momentum`. -/
theorem isPosDefMomentum_zero {φ : Momentum → ℂ} (hφ : IsPosDefMomentum φ) :
    (φ 0).im = 0 ∧ 0 ≤ (φ 0).re :=
  isPosDefEuc_zero (φ := fun v => φ (WithLp.ofLp v)) fun n a c => hφ n (fun i => WithLp.ofLp (a i)) c

theorem isPosDefMomentum_neg {φ : Momentum → ℂ} (hφ : IsPosDefMomentum φ) (a : Momentum) :
    φ (-a) = star (φ a) :=
  isPosDefEuc_neg (φ := fun v => φ (WithLp.ofLp v))
    (fun n b c => hφ n (fun i => WithLp.ofLp (b i)) c) (WithLp.toLp 2 a)

theorem isPosDefMomentum_norm_le {φ : Momentum → ℂ} (hφ : IsPosDefMomentum φ) (a : Momentum) :
    ‖φ a‖ ≤ (φ 0).re :=
  isPosDefEuc_norm_le (φ := fun v => φ (WithLp.ofLp v))
    (fun n b c => hφ n (fun i => WithLp.ofLp (b i)) c) (WithLp.toLp 2 a)

/-- **Fourier Uniqueness on `Momentum`:** Two finite Borel measures on Minkowski 4-momentum space
with the same Minkowski Fourier transform are equal. -/
theorem measure_eq_of_minkFourier_eq {μ ν : Measure Momentum} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : Momentum,
      ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂μ =
      ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂ν) :
    μ = ν := by
  have hcf : charFun (μ.map momToEuc) = charFun (ν.map momToEuc) := by
    ext v
    have hcont : Continuous fun w : Euc4 => Complex.exp ((⟪w, v⟫ : ℂ) * I) := by fun_prop
    rw [charFun_apply, charFun_apply,
      integral_map measurable_momToEuc.aemeasurable hcont.aestronglyMeasurable,
      integral_map measurable_momToEuc.aemeasurable hcont.aestronglyMeasurable]
    have hv : v = WithLp.toLp 2 (WithLp.ofLp v) := rfl
    have heq (p : Momentum) : (⟪momToEuc p, v⟫ : ℂ) * I = I * (minkDot (WithLp.ofLp v) p : ℂ) := by
      rw [hv, inner_momToEuc, mul_comm]
    simp_rw [heq]
    exact h (WithLp.ofLp v)
  have hmap : μ.map momToEuc = ν.map momToEuc := Measure.ext_of_charFun hcf
  have hback := congr_arg (Measure.map eucToMom) hmap
  rw [Measure.map_map measurable_eucToMom measurable_momToEuc,
      Measure.map_map measurable_eucToMom measurable_momToEuc] at hback
  have hid : eucToMom ∘ momToEuc = id := funext eucToMom_momToEuc
  simpa [hid] using hback

/-- **Bochner's Theorem on `Momentum` (`ℝ⁴`):** Every continuous positive-definite function on
Minkowski 4-momentum space is the Minkowski Fourier transform of a unique finite Borel measure. -/
theorem bochner_momentum {φ : Momentum → ℂ} (hcont : Continuous φ) (hpd : IsPosDefMomentum φ) :
    ∃! μ : Measure Momentum, IsFiniteMeasure μ ∧
      ∀ a : Momentum, φ a = ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂μ := by
  let φE : Euc4 → ℂ := fun v => φ (WithLp.ofLp v)
  have hφE_cont : Continuous φE := hcont.comp (PiLp.continuous_ofLp 2 _)
  have hφE_pd : IsPosDefEuc φE := fun n a c => hpd n (fun i => WithLp.ofLp (a i)) c
  obtain ⟨ν, hfin_ν, hchar_ν⟩ := bochner_euc4 hφE_cont hφE_pd
  let μ : Measure Momentum := ν.map eucToMom
  have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν eucToMom
  have hfour (a : Momentum) : φ a = ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂μ := by
    have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by
      have hmd : Continuous fun p : Momentum => minkDot a p := by unfold minkDot; fun_prop
      fun_prop
    rw [integral_map measurable_eucToMom.aemeasurable hcont_exp.aestronglyMeasurable]
    have heq (v : Euc4) : I * (minkDot a (eucToMom v) : ℂ) = (⟪v, WithLp.toLp 2 a⟫ : ℂ) * I := by
      rw [← inner_eucToMom, mul_comm]
    simp_rw [heq, ← charFun_apply]
    exact hchar_ν (WithLp.toLp 2 a)
  exact ⟨μ, ⟨hfin_μ, hfour⟩, fun μ' ⟨hfin', hfour'⟩ =>
    measure_eq_of_minkFourier_eq (μ := μ') (ν := μ) fun a => (hfour' a).symm.trans (hfour a)⟩

/-- Converse sanity check: the Minkowski Fourier transform of any finite Borel measure on
`Momentum` is positive-definite. -/
theorem isPosDefMomentum_of_measure (μ : Measure Momentum) [IsFiniteMeasure μ] :
    IsPosDefMomentum (fun a => ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂μ) := by
  intro n a c
  have hint (i j : Fin n) : Integrable (fun p : Momentum =>
      star (c i) * c j * Complex.exp (I * (minkDot (a j - a i) p : ℂ))) μ := by
    refine (integrable_const (‖star (c i) * c j‖)).mono' (by
      have hmd : Continuous fun p : Momentum => minkDot (a j - a i) p := by
        unfold minkDot; fun_prop
      fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_sq : Integrable (fun p : Momentum =>
      ‖∑ i : Fin n, c i * Complex.exp (I * (minkDot (a i) p : ℂ))‖ ^ 2) μ := by
    refine (integrable_const ((∑ i : Fin n, ‖c i‖) ^ 2)).mono' (by
      have hmd (i : Fin n) : Continuous fun p : Momentum => minkDot (a i) p := by
        unfold minkDot; fun_prop
      fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖∑ i : Fin n, c i * Complex.exp (I * (minkDot (a i) p : ℂ))‖
      _ ≤ ∑ i : Fin n, ‖c i * Complex.exp (I * (minkDot (a i) p : ℂ))‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖c i‖ := Finset.sum_congr rfl fun i _ => by
          rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      star (c i) * c j * ∫ p : Momentum, Complex.exp (I * (minkDot (a j - a i) p : ℂ)) ∂μ) =
      ((∫ p : Momentum, ‖∑ i : Fin n, c i * Complex.exp (I * (minkDot (a i) p : ℂ))‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp_rw [← integral_const_mul]
    simp_rw [← integral_finsetSum _ fun j _ => hint _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    change _ = Complex.ofRealCLM (∫ p : Momentum,
      ‖∑ i : Fin n, c i * Complex.exp (I * (minkDot (a i) p : ℂ))‖ ^ 2 ∂μ)
    rw [← Complex.ofRealCLM.integral_comp_comm hint_sq]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change _ = ((‖∑ i : Fin n, c i * Complex.exp (I * (minkDot (a i) p : ℂ))‖ ^ 2 : ℝ) : ℂ)
    have hnorm : ((‖∑ i : Fin n, c i * Complex.exp (I * (minkDot (a i) p : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        star (∑ i : Fin n, c i * Complex.exp (I * (minkDot (a i) p : ℂ))) *
          (∑ j : Fin n, c j * Complex.exp (I * (minkDot (a j) p : ℂ))) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (I * (minkDot (a i) p : ℂ)) = -(I * (minkDot (a i) p : ℂ)) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    have hmd : minkDot (a j - a i) p = minkDot (a j) p - minkDot (a i) p := by
      unfold minkDot; simp only [Pi.sub_apply]; ring
    rw [hmd, Complex.ofReal_sub, mul_sub]
    calc star (c i) * c j * Complex.exp (I * (minkDot (a j) p : ℂ) - I * (minkDot (a i) p : ℂ))
      _ = star (c i) * c j * (Complex.exp (-(I * (minkDot (a i) p : ℂ))) *
            Complex.exp (I * (minkDot (a j) p : ℂ))) := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = (star (c i) * Complex.exp (-(I * (minkDot (a i) p : ℂ)))) *
            (c j * Complex.exp (I * (minkDot (a j) p : ℂ))) := by ring
  rw [hsum, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ => sq_nonneg _⟩

end
end EverythingIsALie.Spacetime.Wigner