/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeDiracFockPoincare4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarRealSpectral4D

/-!
# Fermionic Fock SNAG Spectral Condition, Infinite-Dimensionality, & Real Dirac Spectral Measures

1. **Strong Translation Continuity & SNAG Forward-Cone Spectral Condition:** Proves strong
   continuity of translations on `FermionicFockHilbert m` (`fermionicFockPoincareRep_trans_continuous`)
   and identifies the SNAG diagonal spectral measure with the total-momentum pushforward supported
   on `ClosedForwardCone` (`fermionicFockPoincareRep_spectral_condition`).
2. **Invariant Unit Vacuum & Infinite-Dimensionality:** Constructs `fermionicFockVac m` (`‖Ω‖ = 1`,
   `U g Ω = Ω`), an explicit infinite orthonormal family of 1-particle states orthogonal to `Ω`
   (`diracOneParticleUnit hm`), `exists_unit_orth_to_fermionicFockVac`, and
   `fermionicFockHilbert_infiniteDimensional`.
3. **Real-Covariant Dirac Källén–Lehmann Spectral Measures:** Constructs
   `freeDiracRealSpectralPlus hm` and `freeDiracRealSpectralMinus hm` of type
   `RealKallenLehmannSpectral diracSpinorRep4D` on `onShellMomentumMeasure hm` with mass-shell
   Hermitian PSD densities `(p\slash + m) γ⁰` and `(p\slash - m) γ⁰`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Strong Translation Continuity & SNAG Forward-Cone Spectral Condition -/

private lemma diracLpUnitary_trans_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    diracLpUnitary hm n (poincareTrans a) f =ᵐ[prodMeasure (diracModeMeasure m) n]
      fun x => diracFockPhase hm a x * f x := by
  filter_upwards [diracLpUnitary_coeFn hm n (poincareTrans a) f] with x hx
  rw [hx]; unfold diracLpUnitaryRaw
  have hW (k : Fin n) : diracWignerRot hm (poincareTrans a).rot (x k).2.2 = 1 := wignerRotSU2_one hm _
  congr 1
  have hterm (s' : Fin n → Fin 2) :
      (∏ k : Fin n, wignerSpinHalfMat (x k).1 (diracWignerRot hm (poincareTrans a).rot (x k).2.2) (x k).2.1 (s' k)) =
        if s' = (fun k => (x k).2.1) then 1 else 0 := by
    simp_rw [hW, wignerSpinHalfMat_one, Matrix.one_apply]
    by_cases h : s' = fun k => (x k).2.1
    · subst h; simp
    · rw [if_neg h]; obtain ⟨k, hk⟩ : ∃ k, (x k).2.1 ≠ s' k := by
        by_contra hall; push Not at hall; exact h (funext fun k => (hall k).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp_rw [hterm]
  rw [Finset.sum_eq_single (fun k => (x k).2.1) (fun s' _ hne => by simp [hne]) (by simp)]
  simp only [↓reduceIte, one_mul]
  congr 1; funext k; exact Prod.ext rfl (Prod.ext rfl (by
    change boostSpatial hm (1 : SL2C)⁻¹ (x k).2.2 = (x k).2.2; rw [inv_one, boostSpatial_one]; rfl))

private lemma diracSectorUnitary_trans_continuous {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) :
    Continuous fun a : Momentum => diracSectorUnitary hm n (poincareTrans a) f := by
  refine continuous_iff_seqContinuous.mpr fun a a₀ ha => ?_; rw [tendsto_iff_norm_sub_tendsto_zero]
  set μn := prodMeasure (diracModeMeasure m) n
  let F : ℕ → (Fin n → DiracModeIdx) → ℝ := fun k x => ‖(diracFockPhase hm (a k) x - diracFockPhase hm a₀ x) * f.1 x‖ ^ 2
  have hnorm_sq (k : ℕ) : ‖diracSectorUnitary hm n (poincareTrans (a k)) f -
      diracSectorUnitary hm n (poincareTrans a₀) f‖ ^ 2 = ∫ x, F k x ∂μn := by
    let δ : Lp ℂ 2 μn := diracLpUnitary hm n (poincareTrans (a k)) f.1 - diracLpUnitary hm n (poincareTrans a₀) f.1
    change ‖δ‖ ^ 2 = _; rw [lp_norm_sq_eq_integral_dirac δ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (diracLpUnitary hm n (poincareTrans (a k)) f.1)
        (diracLpUnitary hm n (poincareTrans a₀) f.1),
      diracLpUnitary_trans_coeFn hm n (a k) f.1, diracLpUnitary_trans_coeFn hm n a₀ f.1] with x hsub hak ha0
    simp only [δ, F, hsub, Pi.sub_apply, hak, ha0, sub_mul]
  have hmeas (k : ℕ) : AEStronglyMeasurable (F k) μn :=
    ((((continuous_diracFockPhase hm n (a k)).sub (continuous_diracFockPhase hm n a₀)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f.1)).norm).pow 2
  have hbound_int : Integrable (fun x => 4 * ‖f.1 x‖ ^ 2) μn := ((Lp.memLp f.1).norm.integrable_sq).const_mul 4
  have hbound (k : ℕ) : ∀ᵐ x ∂μn, ‖F k x‖ ≤ 4 * ‖f.1 x‖ ^ 2 := ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [norm_mul, mul_pow]
    have h1 := norm_diracFockPhase hm (a k) x; have h2 := norm_diracFockPhase hm a₀ x
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [norm_sub_le (diracFockPhase hm (a k) x) (diracFockPhase hm a₀ x),
            norm_nonneg (diracFockPhase hm (a k) x - diracFockPhase hm a₀ x)]) (sq_nonneg _)
  have hlim : ∀ᵐ x ∂μn, Tendsto (fun k => F k x) atTop (𝓝 0) := ae_of_all _ fun x => by
    have hdot : Continuous fun b : Momentum => minkDot b (totalDiracFourMom hm x) := by unfold minkDot; fun_prop
    have hc : Continuous fun b : Momentum => ‖(diracFockPhase hm b x - diracFockPhase hm a₀ x) * f.1 x‖ ^ 2 :=
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).sub
        continuous_const).mul continuous_const).norm).pow 2
    simpa [F, Function.comp_def] using hc.continuousAt.tendsto.comp ha
  have htend_sq : Tendsto (fun k => ‖diracSectorUnitary hm n (poincareTrans (a k)) f -
      diracSectorUnitary hm n (poincareTrans a₀) f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f.1 x‖ ^ 2) hmeas hbound_int hbound hlim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

private lemma fermionic_trans_sub_norm_sq {m : ℝ} (hm : 0 < m) (a b : Momentum)
    (Φ : FermionicFockDom m) (n : ℕ) :
    ‖(fermionicFockPoincareRep hm (poincareTrans a) (fermionicDomEmbed m Φ) -
      fermionicFockPoincareRep hm (poincareTrans b) (fermionicDomEmbed m Φ)) n‖ ^ 2 =
      ‖diracSectorUnitary hm n (poincareTrans a) (Φ n) -
        diracSectorUnitary hm n (poincareTrans b) (Φ n)‖ ^ 2 := rfl

private lemma norm_sub_le_three_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T₁ T₂ : E →ₗᵢ[ℂ] E) (x y : E) : ‖T₁ x - T₂ x‖ ≤ ‖x - y‖ + ‖T₁ y - T₂ y‖ + ‖x - y‖ := by
  have h : T₁ x - T₂ x = T₁ (x - y) + (T₁ y - T₂ y) + T₂ (y - x) := by simp only [map_sub]; abel
  rw [h]; have h1 := norm_add_le (T₁ (x - y) + (T₁ y - T₂ y)) (T₂ (y - x))
  have h2 := norm_add_le (T₁ (x - y)) (T₁ y - T₂ y)
  rw [T₂.norm_map, norm_sub_rev y x] at h1; rw [T₁.norm_map] at h2; linarith

private lemma fermionic_trans_trunc_norm_sq {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m)
    (N : ℕ) (a a₀ : Momentum) :
    ‖fermionicFockPoincareRep hm (poincareTrans a) (fermionicDomEmbed m (fermionicFockTrunc m N Ψ)) -
      fermionicFockPoincareRep hm (poincareTrans a₀) (fermionicDomEmbed m (fermionicFockTrunc m N Ψ))‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖diracSectorUnitary hm n (poincareTrans a) (Ψ n) -
        diracSectorUnitary hm n (poincareTrans a₀) (Ψ n)‖ ^ 2 := by
  rw [fermionicFockHilbert_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range N) fun n hn => by
    rw [fermionic_trans_sub_norm_sq, fermionicFockTrunc_apply, if_neg (mt Finset.mem_range.mpr hn)]; simp]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [fermionic_trans_sub_norm_sq, fermionicFockTrunc_apply, if_pos (Finset.mem_range.mp hn)]

/-- **Strong Continuity of Spacetime Translations on `FermionicFockHilbert m`.** -/
theorem fermionicFockPoincareRep_trans_continuous {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    Continuous fun a : Momentum => fermionicFockPoincareRep hm (poincareTrans a) Ψ := by
  refine continuous_iff_continuousAt.mpr fun a₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (fermionicFockTrunc_tendsto m Ψ) (ε / 3) (by positivity)
  let φ : FermionicFockHilbert m := fermionicDomEmbed m (fermionicFockTrunc m N Ψ)
  have hφ_dist : ‖Ψ - φ‖ < ε / 3 := by rw [norm_sub_rev]; simpa [φ, dist_eq_norm] using hN N le_rfl
  have hcont_sq : Continuous fun a : Momentum =>
      ∑ n ∈ Finset.range N, ‖diracSectorUnitary hm n (poincareTrans a) (Ψ n) -
        diracSectorUnitary hm n (poincareTrans a₀) (Ψ n)‖ ^ 2 :=
    continuous_finsetSum _ fun n _ => (((diracSectorUnitary_trans_continuous hm n (Ψ n)).sub continuous_const).norm).pow 2
  have hlim0 : Tendsto (fun a : Momentum => ‖fermionicFockPoincareRep hm (poincareTrans a) φ -
      fermionicFockPoincareRep hm (poincareTrans a₀) φ‖ ^ 2) (𝓝 a₀) (𝓝 0) := by
    simp_rw [φ, fermionic_trans_trunc_norm_sq hm Ψ N _ a₀]
    simpa using (hcont_sq.continuousAt (x := a₀)).tendsto
  filter_upwards [Metric.tendsto_nhds.mp hlim0 ((ε / 3) ^ 2) (by positivity)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ha
  have hφ_lt : ‖fermionicFockPoincareRep hm (poincareTrans a) φ -
      fermionicFockPoincareRep hm (poincareTrans a₀) φ‖ < ε / 3 := by
    nlinarith [norm_nonneg (fermionicFockPoincareRep hm (poincareTrans a) φ -
      fermionicFockPoincareRep hm (poincareTrans a₀) φ)]
  rw [dist_eq_norm]
  linarith [norm_sub_le_three_dirac (fermionicFockPoincareRep hm (poincareTrans a))
    (fermionicFockPoincareRep hm (poincareTrans a₀)) Ψ φ]

/-- Explicit total-momentum spectral measure on `Momentum` for any `Ψ : FermionicFockHilbert m`. -/
def fermionicFockSpectralMeasure {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) : Measure Momentum :=
  Measure.sum fun n : ℕ =>
    Measure.map (totalDiracFourMom hm (n := n))
      ((prodMeasure (diracModeMeasure m) n).withDensity fun x => ENNReal.ofReal (‖(Ψ n).1 x‖ ^ 2))

private lemma fermionicFockSpectralMeasure_isFinite {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    IsFiniteMeasure (fermionicFockSpectralMeasure hm Ψ) := ⟨by
  rw [fermionicFockSpectralMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (n : ℕ) : Measure.map (totalDiracFourMom hm (n := n))
      ((prodMeasure (diracModeMeasure m) n).withDensity fun x => ENNReal.ofReal (‖(Ψ n).1 x‖ ^ 2)) Set.univ =
      ENNReal.ofReal (‖Ψ n‖ ^ 2) := by
    rw [Measure.map_apply (continuous_totalDiracFourMom hm n).measurable MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun x => ‖(Ψ n).1 x‖ ^ 2) (prodMeasure (diracModeMeasure m) n) :=
      (Lp.memLp (Ψ n).1).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
      ← lp_norm_sq_eq_integral_dirac (Ψ n).1]; rfl
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (fermionicFockHilbert_summable_norm_sq m Ψ)]
  exact ENNReal.ofReal_lt_top⟩

private lemma fermionicFockSpectralMeasure_sector_fourier {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) (a : Momentum) :
    ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ))
        ∂(Measure.map (totalDiracFourMom hm (n := n))
          ((prodMeasure (diracModeMeasure m) n).withDensity fun x => ENNReal.ofReal (‖f.1 x‖ ^ 2))) =
      ⟪f, diracSectorUnitary hm n (poincareTrans a) f⟫_ℂ := by
  have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by unfold minkDot; fun_prop
  set μn := prodMeasure (diracModeMeasure m) n
  have haem : AEMeasurable (fun x => ENNReal.ofReal (‖f.1 x‖ ^ 2)) μn :=
    ((Lp.aestronglyMeasurable f.1).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [integral_map (continuous_totalDiracFourMom hm n).measurable.aemeasurable hcont_exp.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ haem (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change _ = ⟪f.1, diracLpUnitary hm n (poincareTrans a) f.1⟫_ℂ; rw [L2.inner_def]
  refine integral_congr_ae ((diracLpUnitary_trans_coeFn hm n a f.1).mono fun x hx => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, hx, RCLike.inner_apply,
    mul_assoc, Complex.mul_conj', Complex.ofReal_pow]; unfold diracFockPhase; ring

private lemma fermionicFockSpectralMeasure_fourier {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) (a : Momentum) :
    ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂(fermionicFockSpectralMeasure hm Ψ) =
      ⟪Ψ, fermionicFockPoincareRep hm (poincareTrans a) Ψ⟫_ℂ := by
  have : IsFiniteMeasure (fermionicFockSpectralMeasure hm Ψ) := fermionicFockSpectralMeasure_isFinite hm Ψ
  have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by unfold minkDot; fun_prop
  have hint_sum : Integrable (fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)))
      (fermionicFockSpectralMeasure hm Ψ) :=
    (integrable_const (1 : ℝ)).mono' hcont_exp.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I])
  rw [fermionicFockSpectralMeasure, integral_sum_measure hint_sum, lp.inner_eq_tsum]
  exact tsum_congr fun n => fermionicFockSpectralMeasure_sector_fourier hm n (Ψ n) a

private lemma fermionicFockSpectralMeasure_compl_zero {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    fermionicFockSpectralMeasure hm Ψ ClosedForwardConeᶜ = 0 := by
  rw [fermionicFockSpectralMeasure, Measure.sum_apply _ closedForwardCone_measurable.compl]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  rw [Measure.map_apply (continuous_totalDiracFourMom hm n).measurable closedForwardCone_measurable.compl,
    show (totalDiracFourMom hm (n := n)) ⁻¹' ClosedForwardConeᶜ = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx (totalDiracFourMom_mem_closedForwardCone hm x), measure_empty]

/-- **Exact SNAG Forward-Cone Spectral Condition on `FermionicFockHilbert m`.** -/
theorem fermionicFockPoincareRep_spectral_condition {m : ℝ} (hm : 0 < m) :
    (snagCovariantMomentumPVM (fermionicFockPoincareRep hm)
      (fermionicFockPoincareRep_trans_continuous hm)).E ClosedForwardCone = 1 := by
  let P := snagCovariantMomentumPVM (fermionicFockPoincareRep hm) (fermionicFockPoincareRep_trans_continuous hm)
  refine ContinuousLinearMap.ext fun Ψ => ?_
  have : IsFiniteMeasure (fermionicFockSpectralMeasure hm Ψ) := fermionicFockSpectralMeasure_isFinite hm Ψ
  have hμ : P.spectralMeasure Ψ = fermionicFockSpectralMeasure hm Ψ := measure_eq_of_minkFourier_eq fun a =>
    (P.trans_spectral a Ψ).symm.trans (fermionicFockSpectralMeasure_fourier hm Ψ a).symm
  have hnorm : ‖P.E ClosedForwardConeᶜ Ψ‖ ^ 2 = 0 := by
    have h1 := P.spectralMeasure_apply Ψ closedForwardCone_measurable.compl
    rw [hμ, fermionicFockSpectralMeasure_compl_zero] at h1
    exact (ENNReal.ofReal_eq_zero.mp h1.symm).antisymm (sq_nonneg _)
  have h0 : P.E ClosedForwardConeᶜ Ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hcomp : P.E ClosedForwardConeᶜ Ψ = Ψ - P.E ClosedForwardCone Ψ :=
    congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m => T Ψ)
      (pvm_compl P closedForwardCone_measurable)
  exact (sub_eq_zero.mp (h0.symm.trans hcomp).symm).symm

/-! ### Section 2: Invariant Unit Vacuum, Orthogonal 1-Particle Witness & Infinite-Dimensionality -/

/-- Unit fermionic Fock vacuum `Ω ∈ FermionicFockHilbert m`. -/
def fermionicFockVac (m : ℝ) : FermionicFockHilbert m := fermionicDomEmbed m (diracVac m)
lemma fermionicFockVac_mem_domain (m : ℝ) : fermionicFockVac m ∈ fermionicFockDomain m := ⟨diracVac m, rfl⟩

theorem fermionicFockVac_norm (m : ℝ) : ‖fermionicFockVac m‖ = 1 := by
  have hsq : ‖fermionicFockVac m‖ ^ 2 = 1 := by
    have h := congr_arg Complex.re (fermionicDomEmbed_inner m (diracVac m) (diracVac m))
    rwa [fockInner_vac_vac, Complex.one_re, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (fermionicFockVac m)]

theorem fermionicFockVac_inv {m : ℝ} (hm : 0 < m) (g : PoincareCover) :
    fermionicFockPoincareRep hm g (fermionicFockVac m) = fermionicFockVac m := by
  refine lp.ext (funext fun n => ?_)
  change fermionicFockPoincareRep hm g (fermionicFockVac m) n = fermionicFockVac m n
  rw [fermionicFockPoincareRep_apply]
  cases n with
  | zero =>
    apply Subtype.ext; apply Lp.ext
    filter_upwards [diracLpUnitary_coeFn hm 0 g (fermionicFockVac m 0).1] with x hx
    change (diracLpUnitary hm 0 g (fermionicFockVac m 0).1) x = (fermionicFockVac m 0).1 x
    rw [hx]; unfold diracLpUnitaryRaw
    have hph : diracFockPhase hm g.trans x = 1 := by simp [diracFockPhase, totalDiracFourMom, minkDot]
    rw [hph, one_mul, Finset.univ_unique, Finset.sum_singleton, Fintype.prod_empty, one_mul]
    congr 1; funext k; exact Fin.elim0 k
  | succ k =>
    rw [show fermionicFockVac m (k + 1) = 0 from DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k), map_zero]

private def momCube (k : ℕ) : Set (Fin 3 → ℝ) := Metric.ball (fun _ : Fin 3 => (k : ℝ)) (1 / 4)

private lemma momCube_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (momCube i) (momCube j) := by
  rw [Set.disjoint_left]; intro q hi hj
  have h1 : |q 0 - (i : ℝ)| < 1 / 4 := by
    have hbi := Metric.mem_ball.mp hi; rw [dist_eq_norm] at hbi
    have h0 := norm_le_pi_norm (q - fun _ : Fin 3 => (i : ℝ)) 0; rw [Pi.sub_apply, Real.norm_eq_abs] at h0; linarith
  have h2 : |q 0 - (j : ℝ)| < 1 / 4 := by
    have hbj := Metric.mem_ball.mp hj; rw [dist_eq_norm] at hbj
    have h0 := norm_le_pi_norm (q - fun _ : Fin 3 => (j : ℝ)) 0; rw [Pi.sub_apply, Real.norm_eq_abs] at h0; linarith
  have hdiff : |(i : ℝ) - (j : ℝ)| < 1 / 2 := by
    have htri := abs_sub_le (i : ℝ) (q 0) (j : ℝ); rw [abs_sub_comm (i : ℝ) (q 0)] at htri; linarith
  have hge : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hij : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast h
    have : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hij); exact_mod_cast this
  linarith

private lemma onShellMeasure_momCube_pos_lt_top {m : ℝ} (hm : 0 < m) (k : ℕ) :
    0 < onShellMeasure m (momCube k) ∧ onShellMeasure m (momCube k) < ⊤ := by
  refine ⟨?_, ?_⟩
  · unfold momCube; rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]
    refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
    rw [show Function.support (fun q : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m q)) = Set.univ from
      Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne', Set.univ_inter]
    exact Metric.measure_ball_pos volume _ (by norm_num)
  · calc onShellMeasure m (momCube k)
        ≤ (ENNReal.ofReal (1 / (2 * m)) • (volume : Measure (Fin 3 → ℝ))) (momCube k) :=
          lorentzInvMeasure_le_volume hm (momCube k)
      _ = ENNReal.ofReal (1 / (2 * m)) * volume (momCube k) := rfl
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private lemma memLp_momCube_ind {m : ℝ} (hm : 0 < m) (k : ℕ) :
    MemLp (Set.indicator (momCube k) (fun _ : Fin 3 → ℝ => (1 : ℂ))) 2 (onShellMeasure m) := by
  have hm_meas : AEStronglyMeasurable (Set.indicator (momCube k) (fun _ : Fin 3 → ℝ => (1 : ℂ))) (onShellMeasure m) :=
    (measurable_const.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm_meas).mpr ?_
  have h1 : Integrable (Set.indicator (momCube k) (fun _ : Fin 3 → ℝ => (1 : ℝ))) (onShellMeasure m) :=
    (integrableOn_const (hs := (onShellMeasure_momCube_pos_lt_top hm k).2.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
  exact h1.congr (ae_of_all _ fun q => by by_cases hq : q ∈ momCube k <;> simp [hq])

private def diracOneParticleRaw {m : ℝ} (hm : 0 < m) (k : ℕ) : SectorLp (diracModeMeasure m) false 1 :=
  ⟨Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m)
      (diracModeLp m false (ψ := fun s => if s = 0 then Set.indicator (momCube k) (fun _ => (1 : ℂ)) else 0)
        fun s => by fin_cases s; exact memLp_momCube_ind hm k; exact MemLp.zero),
    fun σ => by
      have hσ : σ = 1 := Subsingleton.elim σ 1; subst hσ
      apply Lp.ext; filter_upwards [permComp_coeFn (diracModeMeasure m) (1 : Equiv.Perm (Fin 1)) _] with x hx
      rw [hx, permSign_one, one_smul]; rfl⟩

private lemma diracOneParticleRaw_inner {m : ℝ} (hm : 0 < m) (i j : ℕ) :
    ⟪(diracOneParticleRaw hm i).1, (diracOneParticleRaw hm j).1⟫_ℂ =
      if i = j then ((onShellMeasure m (momCube i)).toReal : ℂ) else 0 := by
  have hmap := LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m))
    (diracModeLp m false (ψ := fun s => if s = 0 then Set.indicator (momCube i) (fun _ => (1 : ℂ)) else 0)
      fun s => by fin_cases s; exact memLp_momCube_ind hm i; exact MemLp.zero)
    (diracModeLp m false (ψ := fun s => if s = 0 then Set.indicator (momCube j) (fun _ => (1 : ℂ)) else 0)
      fun s => by fin_cases s; exact memLp_momCube_ind hm j; exact MemLp.zero)
  unfold diracOneParticleRaw; dsimp only; rw [hmap, inner_diracModeLp_same]
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10, Pi.zero_apply, star_zero, zero_mul, integral_zero, add_zero]
  by_cases h : i = j
  · subst h; rw [if_pos rfl]
    have hpt : (fun p : Fin 3 → ℝ => star (Set.indicator (momCube i) (fun _ => (1 : ℂ)) p) *
        Set.indicator (momCube i) (fun _ => (1 : ℂ)) p) = Set.indicator (momCube i) (fun _ => (1 : ℂ)) :=
      funext fun p => by by_cases hp : p ∈ momCube i <;> simp [hp]
    rw [hpt]; unfold momCube; rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const]
    simp [Complex.real_smul, Measure.real]
  · rw [if_neg h]; refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    by_cases hi : p ∈ momCube i
    · have hj : p ∉ momCube j := Set.disjoint_left.mp (momCube_disjoint h) hi; simp [hi, hj]
    · simp [hi]

private lemma diracOneParticleRaw_norm_pos {m : ℝ} (hm : 0 < m) (k : ℕ) : 0 < ‖diracOneParticleRaw hm k‖ := by
  have hsq : ‖(diracOneParticleRaw hm k).1‖ ^ 2 = (onShellMeasure m (momCube k)).toReal := by
    have h := congr_arg Complex.re (diracOneParticleRaw_inner hm k k)
    rw [if_pos rfl, Complex.ofReal_re, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h; exact h
  have ⟨hpos, hlt⟩ := onShellMeasure_momCube_pos_lt_top hm k
  have htr : 0 < (onShellMeasure m (momCube k)).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
  change 0 < ‖(diracOneParticleRaw hm k).1‖; nlinarith [norm_nonneg (diracOneParticleRaw hm k).1]

/-- Explicit infinite orthonormal sequence of 1-particle states in `FermionicFockHilbert m`. -/
def diracOneParticleUnit {m : ℝ} (hm : 0 < m) (k : ℕ) : FermionicFockHilbert m :=
  lp.single 2 1 (((‖diracOneParticleRaw hm k‖ : ℂ)⁻¹) • diracOneParticleRaw hm k)

lemma diracOneParticleUnit_orthonormal {m : ℝ} (hm : 0 < m) : Orthonormal ℂ (diracOneParticleUnit hm) :=
  orthonormal_iff_ite.mpr fun i j => by
    unfold diracOneParticleUnit
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_same]
    change ⟪((‖diracOneParticleRaw hm i‖ : ℂ)⁻¹) • (diracOneParticleRaw hm i).1,
      ((‖diracOneParticleRaw hm j‖ : ℂ)⁻¹) • (diracOneParticleRaw hm j).1⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, diracOneParticleRaw_inner]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl]
      have hsq : ((onShellMeasure m (momCube i)).toReal : ℂ) =
          (‖diracOneParticleRaw hm i‖ : ℂ) * (‖diracOneParticleRaw hm i‖ : ℂ) := by
        have h1 := congr_arg Complex.re (diracOneParticleRaw_inner hm i i)
        rw [if_pos rfl, Complex.ofReal_re, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h1
        change ‖diracOneParticleRaw hm i‖ ^ 2 = _ at h1; rw [← h1, sq]; push_cast; rfl
      have hne : (‖diracOneParticleRaw hm i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diracOneParticleRaw_norm_pos hm i).ne'
      rw [hsq, map_inv₀, Complex.conj_ofReal]; field_simp [hne]
    · simp [h]

lemma diracOneParticleUnit_norm {m : ℝ} (hm : 0 < m) (k : ℕ) : ‖diracOneParticleUnit hm k‖ = 1 :=
  (diracOneParticleUnit_orthonormal hm).1 k

/-- Explicit orthogonal unit 1-particle excited state witness in `FermionicFockHilbert m`. -/
theorem exists_unit_orth_to_fermionicFockVac {m : ℝ} (hm : 0 < m) :
    ∃ ψ : FermionicFockHilbert m, ⟪fermionicFockVac m, ψ⟫_ℂ = 0 ∧ ‖ψ‖ = 1 :=
  ⟨diracOneParticleUnit hm 0, by
    rw [diracOneParticleUnit, lp.inner_single_right,
      show fermionicFockVac m 1 = 0 from DFinsupp.single_eq_of_ne (by decide), inner_zero_left],
    diracOneParticleUnit_norm hm 0⟩

/-- `FermionicFockHilbert m` is genuinely infinite-dimensional over `ℂ`. -/
theorem fermionicFockHilbert_infiniteDimensional {m : ℝ} (hm : 0 < m) :
    ¬ FiniteDimensional ℂ (FermionicFockHilbert m) := fun _ => by
  have hle := (diracOneParticleUnit_orthonormal hm).linearIndependent.cardinal_le_rank
  rw [Cardinal.mk_nat] at hle; exact not_lt_of_ge hle (Module.rank_lt_aleph0 ℂ (FermionicFockHilbert m))

/-! ### Section 3: Real-Covariant Dirac Källén–Lehmann Spectral Measures -/

/-- Forward mass-shell subset `{ p ∈ ℝ^{1,3} | p² = m² ∧ p₀ > 0 }`. -/
def diracMassShellSet (m : ℝ) : Set Momentum := { p | minkNormSq p = m ^ 2 ∧ 0 < p 0 }

lemma measurableSet_diracMassShellSet (m : ℝ) : MeasurableSet (diracMassShellSet m) :=
  (isClosed_eq (by unfold minkNormSq minkDot; fun_prop) continuous_const).measurableSet.inter
    (isOpen_lt continuous_const (continuous_apply 0)).measurableSet

lemma onShellFourMom_mem_diracMassShellSet {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    onShellFourMom hm q ∈ diracMassShellSet m :=
  ⟨onShellFourMom_minkNormSq hm q, by rw [onShellFourMom_zero]; exact massShellEnergy_pos hm q⟩

lemma eq_onShellFourMom_of_mem_diracMassShellSet {m : ℝ} (hm : 0 < m) {p : Momentum}
    (hp : p ∈ diracMassShellSet m) : p = onShellFourMom hm (fun i : Fin 3 => p i.succ) := by
  have hsq : p 0 ^ 2 = m ^ 2 + ∑ i : Fin 3, (p i.succ) ^ 2 := by
    have h1 := hp.1; rw [minkNormSq_eq] at h1; rw [Fin.sum_univ_three]
    change p 0 ^ 2 = m ^ 2 + (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2); linarith
  have h0 : p 0 = omegaMass m (fun i : Fin 3 => p i.succ) := by
    unfold omegaMass massShellEnergy; rw [← hsq, Real.sqrt_sq hp.2.le]
  ext μ; fin_cases μ
  · simpa [onShellFourMom_zero] using h0
  · simp [onShellFourMom_one]
  · simp [onShellFourMom_two]
  · simp [onShellFourMom_three]

lemma sl2Act_mem_diracMassShellSet_iff {m : ℝ} (_hm : 0 < m) (A : SL2C) (p : Momentum) :
    sl2Act A p ∈ diracMassShellSet m ↔ p ∈ diracMassShellSet m := by
  have hfwd : ∀ (B : SL2C) (q : Momentum), q ∈ diracMassShellSet m → sl2Act B q ∈ diracMassShellSet m :=
    fun B q hq => ⟨(sl2Act_preserves_minkNormSq B q).trans hq.1, (sl2ActMassShell B ⟨q, hq⟩).2.2⟩
  refine ⟨fun h => ?_, hfwd A p⟩
  have hinv := hfwd A⁻¹ (sl2Act A p) h
  rwa [← sl2Act_mul, inv_mul_cancel, sl2Act_one] at hinv

/-- Mass-shell Dirac spectral densities `1_{H_m⁺}(p) (p\slash ± m) γ⁰`. -/
def diracMassShellDensityPlus {m : ℝ} (_hm : 0 < m) (p : Momentum) : Matrix (Fin 4) (Fin 4) ℂ :=
  if p ∈ diracMassShellSet m then (diracSlash p + (m : ℂ) • 1) * diracGamma 0 else 0

def diracMassShellDensityMinus {m : ℝ} (_hm : 0 < m) (p : Momentum) : Matrix (Fin 4) (Fin 4) ℂ :=
  if p ∈ diracMassShellSet m then (diracSlash p - (m : ℂ) • 1) * diracGamma 0 else 0

lemma diracMassShellDensityPlus_onShell {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    diracMassShellDensityPlus hm (onShellFourMom hm q) = diracPosProj hm q * diracGamma 0 := by
  simp [diracMassShellDensityPlus, onShellFourMom_mem_diracMassShellSet hm q, diracPosProj]

lemma diracMassShellDensityMinus_onShell {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    diracMassShellDensityMinus hm (onShellFourMom hm q) = diracNegProj hm q * diracGamma 0 := by
  simp [diracMassShellDensityMinus, onShellFourMom_mem_diracMassShellSet hm q, diracNegProj]

private lemma mul_conjTranspose_psd_re (U : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    0 ≤ (star v ⬝ᵥ ((U * Uᴴ) *ᵥ v)).re := by
  have heq : star v ⬝ᵥ ((U * Uᴴ) *ᵥ v) = ∑ k : Fin 4, star ((Uᴴ *ᵥ v) k) * (Uᴴ *ᵥ v) k := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvec : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
      ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hvec]; rfl
  rw [heq, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _

private lemma norm_diracGamma_entry_le_one (μ α β : Fin 4) : ‖diracGamma μ α β‖ ≤ 1 := by
  fin_cases μ <;> fin_cases α <;> fin_cases β <;>
    simp [diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag]

private lemma norm_diracProj_mul_gamma0_le {m : ℝ} (hm : 0 < m) (sgn : ℝ) (hsgn : |sgn| = 1)
    (q : Fin 3 → ℝ) (α β : Fin 4) :
    ‖((diracSlash (onShellFourMom hm q) + (sgn * m : ℂ) • 1) * diracGamma 0) α β‖ ≤ 20 * omegaMass m q := by
  have hp_le (μ : Fin 4) : |onShellFourMom hm q μ| ≤ omegaMass m q := by
    have hsq := onShellFourMom_minkNormSq hm q
    rw [minkNormSq_eq, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three] at hsq
    have hω := (massShellEnergy_pos hm q).le
    fin_cases μ
    · change |onShellFourMom hm q 0| ≤ omegaMass m q; rw [onShellFourMom_zero, abs_of_nonneg hω]
    · change |onShellFourMom hm q 1| ≤ omegaMass m q; rw [onShellFourMom_one, abs_le]; constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg m]
    · change |onShellFourMom hm q 2| ≤ omegaMass m q; rw [onShellFourMom_two, abs_le]; constructor <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 2), sq_nonneg m]
    · change |onShellFourMom hm q 3| ≤ omegaMass m q; rw [onShellFourMom_three, abs_le]; constructor <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg m]
  have hm_le : m ≤ omegaMass m q := by
    have hsq := onShellFourMom_minkNormSq hm q; rw [minkNormSq_eq, onShellFourMom_zero] at hsq
    nlinarith [massShellEnergy_pos hm q, sq_nonneg (onShellFourMom hm q 1), sq_nonneg (onShellFourMom hm q 2), sq_nonneg (onShellFourMom hm q 3)]
  have h1 (γ : Fin 4) : ‖(diracSlash (onShellFourMom hm q) + (sgn * m : ℂ) • 1) α γ‖ ≤ 5 * omegaMass m q := by
    simp only [diracSlash, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have htri := norm_add_le (∑ μ : Fin 4, (onShellFourMom hm q μ : ℂ) * diracGamma μ α γ)
      ((sgn * m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α γ)
    have hsum : ‖∑ μ : Fin 4, (onShellFourMom hm q μ : ℂ) * diracGamma μ α γ‖ ≤ 4 * omegaMass m q := by
      calc ‖∑ μ : Fin 4, (onShellFourMom hm q μ : ℂ) * diracGamma μ α γ‖
          ≤ ∑ μ : Fin 4, ‖(onShellFourMom hm q μ : ℂ) * diracGamma μ α γ‖ := norm_sum_le _ _
        _ ≤ ∑ _μ : Fin 4, omegaMass m q := Finset.sum_le_sum fun μ _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_of_le_one_right (abs_nonneg _) (norm_diracGamma_entry_le_one μ α γ)).trans (hp_le μ)
        _ = 4 * omegaMass m q := by simp
    have hm_bd : ‖(sgn * m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α γ‖ ≤ omegaMass m q := by
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hm]
      by_cases h : α = γ
      · subst h; simpa using hm_le
      · simp [h, (massShellEnergy_pos hm q).le]
    linarith
  rw [Matrix.mul_apply]
  calc ‖∑ γ : Fin 4, (diracSlash (onShellFourMom hm q) + (sgn * m : ℂ) • 1) α γ * diracGamma 0 γ β‖
      ≤ ∑ γ : Fin 4, ‖(diracSlash (onShellFourMom hm q) + (sgn * m : ℂ) • 1) α γ * diracGamma 0 γ β‖ := norm_sum_le _ _
    _ ≤ ∑ _γ : Fin 4, (5 * omegaMass m q) := Finset.sum_le_sum fun γ _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_diracGamma_entry_le_one 0 γ β)).trans (h1 γ)
    _ = 20 * omegaMass m q := by simp; ring

private lemma integrable_exp_neg_mul_omegaMass_linear {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    Integrable (fun q : Fin 3 → ℝ => Real.exp (-r * omegaMass m q) * (20 * omegaMass m q)) (onShellMeasure m) := by
  refine ((integrable_exp_neg_mul_omegaMass hm (half_pos hr)).const_mul (40 / r)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_massShellEnergy m))).mul
      (continuous_const.mul (continuous_massShellEnergy m))).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have hω : 0 < omegaMass m q := massShellEnergy_pos hm q
  rw [Real.norm_of_nonneg (by positivity)]
  have hlin : (r / 2) * omegaMass m q * Real.exp (-(r / 2) * omegaMass m q) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (show (r / 2) * omegaMass m q ≤ Real.exp ((r / 2) * omegaMass m q) by
      linarith [Real.add_one_le_exp ((r / 2) * omegaMass m q)]) (Real.exp_pos (-(r / 2) * omegaMass m q)).le
    rwa [← Real.exp_add, show r / 2 * omegaMass m q + -(r / 2) * omegaMass m q = 0 by ring, Real.exp_zero] at h1
  have hexp : Real.exp (-r * omegaMass m q) = Real.exp (-(r / 2) * omegaMass m q) * Real.exp (-(r / 2) * omegaMass m q) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hmul : (r / 2) * (Real.exp (-(r / 2) * omegaMass m q) * Real.exp (-(r / 2) * omegaMass m q) * (20 * omegaMass m q)) ≤
      20 * Real.exp (-(r / 2) * omegaMass m q) := by
    have h2 : (r / 2) * (Real.exp (-(r / 2) * omegaMass m q) * Real.exp (-(r / 2) * omegaMass m q) * (20 * omegaMass m q)) =
        20 * ((r / 2) * omegaMass m q * Real.exp (-(r / 2) * omegaMass m q)) * Real.exp (-(r / 2) * omegaMass m q) := by ring
    rw [h2]; nlinarith [Real.exp_pos (-(r / 2) * omegaMass m q)]
  have hdiv := (le_div_iff₀' (half_pos hr)).mpr hmul
  have hrhs : 20 * Real.exp (-(r / 2) * omegaMass m q) / (r / 2) = 40 / r * Real.exp (-(r / 2) * omegaMass m q) := by
    field_simp [hr.ne']; ring
  linarith

private lemma dirac_real_covariant_aux {m : ℝ} (_hm : 0 < m) (sgn : ℂ) (A : SL2C) (p : Momentum) :
    diracSpinorMat A * ((diracSlash p + sgn • 1) * diracGamma 0) * (diracSpinorMat A)ᴴ =
      (diracSlash (sl2Act A p) + sgn • 1) * diracGamma 0 := by
  have hinv : diracSpinorMat A * (diracSpinorMat A)⁻¹ = 1 := by
    rw [diracSpinorMat_inv, ← diracSpinorMat_mul, mul_inv_cancel, diracSpinorMat_one]
  calc diracSpinorMat A * ((diracSlash p + sgn • 1) * diracGamma 0) * (diracSpinorMat A)ᴴ
      = diracSpinorMat A * (diracSlash p + sgn • 1) * (diracGamma 0 * (diracSpinorMat A)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = diracSpinorMat A * (diracSlash p + sgn • 1) * ((diracSpinorMat A)⁻¹ * diracGamma 0) := by
        rw [← diracGamma0_spinorMat_conjTranspose]
    _ = (diracSpinorMat A * (diracSlash p + sgn • 1) * (diracSpinorMat A)⁻¹) * diracGamma 0 := by simp only [Matrix.mul_assoc]
    _ = (diracSlash (sl2Act A p) + sgn • 1) * diracGamma 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, diracSlash_covariant, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hinv]

private lemma measurable_diracMassShellDensityPlus {m : ℝ} (hm : 0 < m) (α β : Fin 4) :
    Measurable fun p : Momentum => diracMassShellDensityPlus hm p α β := by
  have heq : (fun p : Momentum => diracMassShellDensityPlus hm p α β) =
      fun p => if p ∈ diracMassShellSet m then ((diracSlash p + (m : ℂ) • 1) * diracGamma 0) α β else 0 :=
    funext fun p => by unfold diracMassShellDensityPlus; split_ifs <;> rfl
  rw [heq]
  have hc : Continuous fun p : Momentum => ((diracSlash p + (m : ℂ) • 1) * diracGamma 0) α β := by
    simp only [Matrix.mul_apply, Matrix.add_apply, diracSlash, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  exact hc.measurable.ite (measurableSet_diracMassShellSet m) measurable_const

private lemma measurable_diracMassShellDensityMinus {m : ℝ} (hm : 0 < m) (α β : Fin 4) :
    Measurable fun p : Momentum => diracMassShellDensityMinus hm p α β := by
  have heq : (fun p : Momentum => diracMassShellDensityMinus hm p α β) =
      fun p => if p ∈ diracMassShellSet m then ((diracSlash p - (m : ℂ) • 1) * diracGamma 0) α β else 0 :=
    funext fun p => by unfold diracMassShellDensityMinus; split_ifs <;> rfl
  rw [heq]
  have hc : Continuous fun p : Momentum => ((diracSlash p - (m : ℂ) • 1) * diracGamma 0) α β := by
    simp only [Matrix.mul_apply, Matrix.sub_apply, diracSlash, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  exact hc.measurable.ite (measurableSet_diracMassShellSet m) measurable_const

/-- Positive-frequency real-covariant Dirac Källén–Lehmann spectral measure `(p\slash + m) γ⁰ dμ_m`. -/
def freeDiracRealSpectralPlus {m : ℝ} (hm : 0 < m) : RealKallenLehmannSpectral diracSpinorRep4D where
  ν := onShellMomentumMeasure hm
  sfinite := onShellMomentumMeasure_sfinite hm
  M := diracMassShellDensityPlus hm
  support := onShellMomentumMeasure_support hm
  meas := measurable_diracMassShellDensityPlus hm
  lorentz_inv_measure := onShellMomentumMeasure_lorentz_inv hm
  posSemidef p _ := by
    unfold diracMassShellDensityPlus; split_ifs with hp
    · let q : Fin 3 → ℝ := fun i => p i.succ
      rw [eq_onShellFourMom_of_mem_diracMassShellSet hm hp]
      have hfac := diracPosProj_mul_gamma0_eq hm q
      change (diracPosProj hm q * diracGamma 0).IsHermitian ∧ ∀ v, 0 ≤ (star v ⬝ᵥ ((diracPosProj hm q * diracGamma 0) *ᵥ v)).re
      rw [hfac]; exact ⟨Matrix.isHermitian_mul_conjTranspose_self _, mul_conjTranspose_psd_re _⟩
    · exact ⟨Matrix.isHermitian_zero, fun v => by simp⟩
  real_covariant A p _ := by
    rw [diracSpinorRep4D_toRealRep]; unfold diracMassShellDensityPlus
    by_cases hp : p ∈ diracMassShellSet m
    · rw [if_pos hp, if_pos ((sl2Act_mem_diracMassShellSet_iff hm A p).mpr hp)]
      exact dirac_real_covariant_aux hm (m : ℂ) A p
    · rw [if_neg hp, if_neg (mt (sl2Act_mem_diracMassShellSet_iff hm A p).mp hp)]; simp
  tempered α β r hr := by
    have hm_f : AEStronglyMeasurable (fun p : Momentum => Real.exp (-r * p 0) * ‖diracMassShellDensityPlus hm p α β‖)
        (onShellMomentumMeasure hm) :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).measurable.mul
        (measurable_diracMassShellDensityPlus hm α β).norm).aestronglyMeasurable
    rw [onShellMomentumMeasure, integrable_map_measure hm_f (continuous_onShellFourMom hm).measurable.aemeasurable]
    refine (integrable_exp_neg_mul_omegaMass_linear hm hr).mono' (hm_f.comp_measurable (continuous_onShellFourMom hm).measurable)
      (ae_of_all _ fun q => ?_)
    simp only [Function.comp_apply, onShellFourMom_zero, diracMassShellDensityPlus_onShell]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (by simpa [diracPosProj] using norm_diracProj_mul_gamma0_le hm 1 (by simp) q α β) (Real.exp_pos _).le

/-- Negative-frequency real-covariant Dirac Källén–Lehmann spectral measure `(p\slash - m) γ⁰ dμ_m`. -/
def freeDiracRealSpectralMinus {m : ℝ} (hm : 0 < m) : RealKallenLehmannSpectral diracSpinorRep4D where
  ν := onShellMomentumMeasure hm
  sfinite := onShellMomentumMeasure_sfinite hm
  M := diracMassShellDensityMinus hm
  support := onShellMomentumMeasure_support hm
  meas := measurable_diracMassShellDensityMinus hm
  lorentz_inv_measure := onShellMomentumMeasure_lorentz_inv hm
  posSemidef p _ := by
    unfold diracMassShellDensityMinus; split_ifs with hp
    · let q : Fin 3 → ℝ := fun i => p i.succ
      rw [eq_onShellFourMom_of_mem_diracMassShellSet hm hp]
      have hfac := diracNegProj_mul_gamma0_eq hm q
      change (diracNegProj hm q * diracGamma 0).IsHermitian ∧ ∀ v, 0 ≤ (star v ⬝ᵥ ((diracNegProj hm q * diracGamma 0) *ᵥ v)).re
      rw [hfac]; exact ⟨Matrix.isHermitian_mul_conjTranspose_self _, mul_conjTranspose_psd_re _⟩
    · exact ⟨Matrix.isHermitian_zero, fun v => by simp⟩
  real_covariant A p _ := by
    rw [diracSpinorRep4D_toRealRep]; unfold diracMassShellDensityMinus
    by_cases hp : p ∈ diracMassShellSet m
    · rw [if_pos hp, if_pos ((sl2Act_mem_diracMassShellSet_iff hm A p).mpr hp)]
      simpa [sub_eq_add_neg, neg_smul] using dirac_real_covariant_aux hm (-(m : ℂ)) A p
    · rw [if_neg hp, if_neg (mt (sl2Act_mem_diracMassShellSet_iff hm A p).mp hp)]; simp
  tempered α β r hr := by
    have hm_f : AEStronglyMeasurable (fun p : Momentum => Real.exp (-r * p 0) * ‖diracMassShellDensityMinus hm p α β‖)
        (onShellMomentumMeasure hm) :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).measurable.mul
        (measurable_diracMassShellDensityMinus hm α β).norm).aestronglyMeasurable
    rw [onShellMomentumMeasure, integrable_map_measure hm_f (continuous_onShellFourMom hm).measurable.aemeasurable]
    refine (integrable_exp_neg_mul_omegaMass_linear hm hr).mono' (hm_f.comp_measurable (continuous_onShellFourMom hm).measurable)
      (ae_of_all _ fun q => ?_)
    simp only [Function.comp_apply, onShellFourMom_zero, diracMassShellDensityMinus_onShell]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (by simpa [diracNegProj, sub_eq_add_neg, neg_smul] using norm_diracProj_mul_gamma0_le hm (-1) (by simp) q α β) (Real.exp_pos _).le

end
end EverythingIsALie.Spacetime.Wightman
