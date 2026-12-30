/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.JostWLCConverseAndIff4D

/-!
# Negative-Frequency Pure-Annihilation Test Function for Free Massive Scalar Field

Constructs an explicit Schwartz test function `negFreqTestFn hm : TestFn4D` (`m > 0`) whose
4D Minkowski Fourier transform is supported in a small ball around `(-m, 0, 0, 0)` — strictly
disjoint from the upper mass hyperboloid `H_m⁺` and strictly nonzero at the base of the lower mass
hyperboloid `-H_m⁺`.

Consequently `posShellLp hm (schwartzToFreeTestFn hm h) = 0` while
`negShellLp hm (schwartzToFreeTestFn hm h) ≠ 0`, yielding `exists_pure_annihil_vac`:
`φ(h) (φ(h*) Ω₀) = c • Ω₀` with `c ≠ 0`. This powers global vacuum cyclicity of the 2-component
non-local WLC witness `Φ = (σ_z ⊗ φ, σ_x ⊗ φ)` on `H₀ ⊕ H₀`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-- Smooth Schwartz test function whose 4D Fourier transform is a bump around `(-m, 0, 0, 0)`. -/
def negFreqTestFn {m : ℝ} (hm : 0 < m) : TestFn4D :=
  let e1 : Momentum ≃L[ℝ] (Fin 1 → Momentum) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x _ => x, invFun := fun y => y 0
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun y => funext fun i => by fin_cases i; rfl }
  let gfn : Momentum → ℂ := fun p =>
    ((Real.smoothTransition (1 - 4 * eucNormSq (p + ![m, 0, 0, 0]) / m ^ 2) : ℝ) : ℂ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) gfn := by
    have heuc : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => eucNormSq (p + ![m, 0, 0, 0])) := by
      unfold eucNormSq
      have hc (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => (p + ![m, 0, 0, 0]) μ ^ 2) :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.add contDiff_const).pow 2)
      exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
    exact Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub ((contDiff_const.mul heuc).div_const (m ^ 2))))
  have hg_comp : HasCompactSupport gfn :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (![-m, 0, 0, 0]) (m / 2)) fun p hp => by
      rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hlt; push Not at hlt
      have hpm : p - ![-m, 0, 0, 0] = p + ![m, 0, 0, 0] := by ext μ; fin_cases μ <;> simp [sub_neg_eq_add]
      have hnorm : m / 2 < ‖p + ![m, 0, 0, 0]‖ := hpm ▸ hlt
      have heuc_ge : ‖p + ![m, 0, 0, 0]‖ ^ 2 ≤ eucNormSq (p + ![m, 0, 0, 0]) := by
        have hcoord (μ : Fin 4) : ‖(p + ![m, 0, 0, 0]) μ‖ ^ 2 ≤ eucNormSq (p + ![m, 0, 0, 0]) := by
          unfold eucNormSq
          fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, sq_abs] <;>
            nlinarith [sq_nonneg ((p + ![m, 0, 0, 0]) 0), sq_nonneg ((p + ![m, 0, 0, 0]) 1),
              sq_nonneg ((p + ![m, 0, 0, 0]) 2), sq_nonneg ((p + ![m, 0, 0, 0]) 3)]
        have hle : ‖p + ![m, 0, 0, 0]‖ ≤ Real.sqrt (eucNormSq (p + ![m, 0, 0, 0])) :=
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => Real.le_sqrt_of_sq_le (hcoord μ)
        have hnn : 0 ≤ eucNormSq (p + ![m, 0, 0, 0]) := by unfold eucNormSq; positivity
        calc ‖p + ![m, 0, 0, 0]‖ ^ 2 ≤ (Real.sqrt (eucNormSq (p + ![m, 0, 0, 0]))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = eucNormSq (p + ![m, 0, 0, 0]) := Real.sq_sqrt hnn
      have hnonpos : 1 - 4 * eucNormSq (p + ![m, 0, 0, 0]) / m ^ 2 ≤ 0 := by
        have hm2 : 0 < m ^ 2 := pow_pos hm 2
        have h1 : m ^ 2 / 4 < eucNormSq (p + ![m, 0, 0, 0]) := by nlinarith
        have h2 : 1 < 4 * eucNormSq (p + ![m, 0, 0, 0]) / m ^ 2 := by rw [lt_div_iff₀ hm2]; linarith
        linarith
      exact hp (by dsimp only [gfn]; rw [Real.smoothTransition.zero_of_nonpos hnonpos]; rfl)
  schwartzCompCLE e1 ((nPointMinkFourierPosCLE 1).symm (schwartzCompCLE e1.symm (hg_comp.toSchwartzMap hg_cd)))

lemma fourier4D_negFreqTestFn {m : ℝ} (hm : 0 < m) (p : Momentum) :
    fourier4D (negFreqTestFn hm) p =
      ((Real.smoothTransition (1 - 4 * eucNormSq (p + ![m, 0, 0, 0]) / m ^ 2) : ℝ) : ℂ) := by
  let e1 : Momentum ≃L[ℝ] (Fin 1 → Momentum) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x _ => x, invFun := fun y => y 0
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun y => funext fun i => by fin_cases i; rfl }
  have hmp := (volume_preserving_funUnique (Fin 1) Momentum).symm (MeasurableEquiv.funUnique (Fin 1) Momentum)
  have hf_eq : fourier4D (negFreqTestFn hm) p =
      nPointMinkFourierPosCLE 1 (schwartzCompCLE e1.symm (negFreqTestFn hm)) (fun _ => p) := by
    rw [nPointMinkFourierPosCLE_apply]; unfold fourier4D nPointMinkFourierPos
    have hcomp := hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) Momentum).symm.measurableEmbedding
      (fun y : Fin 1 → Momentum => schwartzCompCLE e1.symm (negFreqTestFn hm) y *
        Complex.exp (I * ∑ k : Fin 1, (minkowskiBilin ((fun _ : Fin 1 => p) k) (y k) : ℂ)))
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans hcomp
    simp [schwartzCompCLE, e1, minkowskiBilin, mul_comm]
  rw [hf_eq]
  change nPointMinkFourierPosCLE 1 (schwartzCompCLE e1.symm (schwartzCompCLE e1
    ((nPointMinkFourierPosCLE 1).symm _))) (fun _ => p) = _
  have hcancel : ∀ Φ : SchwartzConfig 1, schwartzCompCLE e1.symm (schwartzCompCLE e1 Φ) = Φ := fun Φ => by
    ext y; change Φ (e1 (e1.symm y)) = Φ y; simp
  rw [hcancel, ContinuousLinearEquiv.apply_symm_apply]; rfl

private lemma exists_negFreqTestFn {m : ℝ} (hm : 0 < m) :
    ∃ h : TestFn4D, ∀ p : Momentum,
      fourier4D h p =
        ((Real.smoothTransition (1 - 4 * eucNormSq (p + ![m, 0, 0, 0]) / m ^ 2) : ℝ) : ℂ) :=
  ⟨negFreqTestFn hm, fourier4D_negFreqTestFn hm⟩

private lemma bosonCreate_zero_on_one {m : ℝ} (u : Lp ℂ 2 (onShellMeasure m)) :
    bosonCreate m (0 : Lp ℂ 2 (onShellMeasure m)) (bosonCreate m u (bosonVac m)) = 0 := by
  change createOp (onShellMeasure m) true (0 : Lp ℂ 2 (onShellMeasure m))
    (createOp (onShellMeasure m) true u (DFinsupp.single 0 (vacSector (onShellMeasure m) true))) = 0
  rw [createOp_single, createOp_single]
  suffices hsec0 : createSector (onShellMeasure m) true (0 : Lp ℂ 2 (onShellMeasure m))
      (createSector (onShellMeasure m) true u (vacSector (onShellMeasure m) true)) = 0 by
    rw [hsec0, DFinsupp.single_zero]
  apply Subtype.ext; apply Lp.ext
  have hqmp (k : Fin 2) : Measure.QuasiMeasurePreserving (fun q : Fin 2 → (Fin 3 → ℝ) => q k)
      (prodMeasure (onShellMeasure m) 2) (onShellMeasure m) :=
    (Measure.quasiMeasurePreserving_fst (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) 1)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => onShellMeasure m) k).quasiMeasurePreserving
  have hraw0 : createRaw (onShellMeasure m) true (0 : Lp ℂ 2 (onShellMeasure m))
      (createSector (onShellMeasure m) true u (vacSector (onShellMeasure m) true)).1 =ᵐ[prodMeasure (onShellMeasure m) 2]
        (0 : (Fin 2 → (Fin 3 → ℝ)) → ℂ) := by
    filter_upwards [ae_all_iff.mpr fun k : Fin 2 =>
      (hqmp k).ae_eq_comp (Lp.coeFn_zero ℂ 2 (onShellMeasure m))] with q hq
    unfold createRaw
    have hsum0 : ∑ k : Fin 2, statSign true ^ k.val * (0 : Lp ℂ 2 (onShellMeasure m)) (q k) *
        (createSector (onShellMeasure m) true u (vacSector (onShellMeasure m) true)).1 (q ∘ k.succAbove) = 0 :=
      Finset.sum_eq_zero fun k _ => by have hk := hq k; simp only [Function.comp_apply, Pi.zero_apply] at hk; rw [hk]; ring
    rw [hsum0, mul_zero]; rfl
  have hmem0 : MemLp (createRaw (onShellMeasure m) true (0 : Lp ℂ 2 (onShellMeasure m))
      (createSector (onShellMeasure m) true u (vacSector (onShellMeasure m) true)).1) 2 (prodMeasure (onShellMeasure m) 2) :=
    (MemLp.zero (p := 2) (μ := prodMeasure (onShellMeasure m) 2)).ae_eq hraw0.symm
  filter_upwards [hmem0.coeFn_toLp, hraw0, Lp.coeFn_zero ℂ 2 (prodMeasure (onShellMeasure m) 2)] with q h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

private lemma posShellLp_eq_zero_of_negFreq {m : ℝ} (hm : 0 < m) (h : TestFn4D)
    (hfourier : ∀ p : Momentum, fourier4D h p =
      ((Real.smoothTransition (1 - 4 * eucNormSq (p + ![m, 0, 0, 0]) / m ^ 2) : ℝ) : ℂ)) :
    posShellLp hm (schwartzToFreeTestFn hm h) = 0 := by
  apply Lp.ext
  filter_upwards [(schwartzToFreeTestFn hm h).mem_pos.coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (onShellMeasure m)] with q hq1 hq2
  unfold posShellLp; rw [hq1, hq2]; change fourierOnShell hm h q = 0
  rw [fourierOnShell, hfourier]
  have hω : m ≤ omegaMass m q := by
    unfold omegaMass massShellEnergy; rw [← Real.sqrt_sq hm.le]
    exact Real.sqrt_le_sqrt (by
      rw [Real.sq_sqrt (sq_nonneg m)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have heuc : 4 * m ^ 2 ≤ eucNormSq (onShellFourMom hm q + ![m, 0, 0, 0]) := by
    unfold eucNormSq
    have h0 : 2 * m ≤ (onShellFourMom hm q + ![m, 0, 0, 0]) 0 := by simp [onShellFourMom_zero]; linarith
    nlinarith [sq_nonneg ((onShellFourMom hm q + ![m, 0, 0, 0]) 1),
      sq_nonneg ((onShellFourMom hm q + ![m, 0, 0, 0]) 2),
      sq_nonneg ((onShellFourMom hm q + ![m, 0, 0, 0]) 3)]
  have hnonpos : 1 - 4 * eucNormSq (onShellFourMom hm q + ![m, 0, 0, 0]) / m ^ 2 ≤ 0 := by
    have hm2 : 0 < m ^ 2 := pow_pos hm 2
    have h1 : 16 ≤ 4 * eucNormSq (onShellFourMom hm q + ![m, 0, 0, 0]) / m ^ 2 := by rw [le_div_iff₀ hm2]; linarith
    linarith
  rw [Real.smoothTransition.zero_of_nonpos hnonpos]; rfl

private lemma negShellLp_ne_zero_of_negFreq {m : ℝ} (hm : 0 < m) (h : TestFn4D)
    (hfourier : ∀ p : Momentum, fourier4D h p =
      ((Real.smoothTransition (1 - 4 * eucNormSq (p + ![m, 0, 0, 0]) / m ^ 2) : ℝ) : ℂ)) :
    negShellLp hm (schwartzToFreeTestFn hm h) ≠ 0 := by
  intro hzero
  have hae : fourierOnShell hm (conjTestFn h) =ᵐ[onShellMeasure m] (0 : (Fin 3 → ℝ) → ℂ) := by
    filter_upwards [(schwartzToFreeTestFn hm h).mem_neg.coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (onShellMeasure m)] with q hq1 hq2
    have hval : (negShellLp hm (schwartzToFreeTestFn hm h) : (Fin 3 → ℝ) → ℂ) q = 0 := by rw [hzero]; exact hq2
    exact hq1.symm.trans hval
  have hfour_conj (p : Momentum) : fourier4D (conjTestFn h) p = star (fourier4D h (-p)) := by
    unfold fourier4D
    have hint_neg : Integrable (fun x : Momentum => Complex.exp (I * (minkDot (-p) x : ℂ)) * h x) volume :=
      h.integrable.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (show Continuous fun x : Momentum => minkDot (-p) x by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul
          h.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    have h1 : ∫ x : Momentum, Complex.exp (I * (minkDot p x : ℂ)) * star (h x) =
        star (∫ x : Momentum, Complex.exp (I * (minkDot (-p) x : ℂ)) * h x) := by
      change _ = Complex.conjCLE.toContinuousLinearMap
        (∫ x : Momentum, Complex.exp (I * (minkDot (-p) x : ℂ)) * h x)
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change Complex.exp (I * (minkDot p x : ℂ)) * star (h x) =
        star (Complex.exp (I * (minkDot (-p) x : ℂ)) * h x)
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]; congr 2
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hdot : minkDot (-p) x = -minkDot p x := by unfold minkDot; simp; ring
      rw [hdot, Complex.ofReal_neg]; ring
    simpa [conjTestFn_apply] using h1
  have hval0 : fourierOnShell hm (conjTestFn h) 0 = 1 := by
    rw [fourierOnShell, hfour_conj, hfourier]
    have h0 : -onShellFourMom hm 0 + ![m, 0, 0, 0] = 0 := by
      ext μ; fin_cases μ <;> simp [onShellFourMom_zero, onShellFourMom_one,
        onShellFourMom_two, onShellFourMom_three, omegaMass, massShellEnergy, Real.sqrt_sq hm.le]
    rw [h0]; simp [eucNormSq, Real.smoothTransition.one_of_one_le le_rfl]
  have hcont : Continuous fun q : Fin 3 → ℝ => fourierOnShell hm (conjTestFn h) q := by
    have h4 (q : Fin 3 → ℝ) : fourierOnShell hm (conjTestFn h) q =
        star (((Real.smoothTransition (1 - 4 * eucNormSq (-onShellFourMom hm q + ![m, 0, 0, 0]) / m ^ 2) : ℝ) : ℂ)) := by
      rw [fourierOnShell, hfour_conj, hfourier]
    simp_rw [h4]
    have hmom : Continuous (onShellFourMom hm) := continuous_pi fun μ => by
      fin_cases μ
      · exact (show Continuous (fun q => onShellFourMom hm q 0) by
          simp only [onShellFourMom_zero]; unfold omegaMass massShellEnergy; fun_prop)
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_apply 2
    have heuc : Continuous fun q : Fin 3 → ℝ => eucNormSq (-onShellFourMom hm q + ![m, 0, 0, 0]) := by
      unfold eucNormSq; fun_prop
    exact Complex.continuous_conj.comp (Complex.continuous_ofReal.comp
      ((Real.smoothTransition.continuous).comp (continuous_const.sub ((continuous_const.mul heuc).div_const _))))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 2) (by norm_num)
  have hne_ball : ∀ q ∈ Metric.ball (0 : Fin 3 → ℝ) δ, fourierOnShell hm (conjTestFn h) q ≠ 0 := fun q hq h0 => by
    have hdist := hball hq; rw [hval0, h0, dist_zero_left, norm_one] at hdist; norm_num at hdist
  have hmeas0 : onShellMeasure m (Metric.ball (0 : Fin 3 → ℝ) δ) = 0 :=
    measure_mono_null (fun q hq => hne_ball q hq) (ae_iff.mp hae)
  have hmeas_pos : 0 < onShellMeasure m (Metric.ball (0 : Fin 3 → ℝ) δ) := by
    rw [onShellMeasure, lorentzInvMeasure, MeasureTheory.withDensity_apply _ Metric.isOpen_ball.measurableSet]
    have hvol_pos : (volume.restrict (Metric.ball (0 : Fin 3 → ℝ) δ)) Set.univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]; exact (Metric.measure_ball_pos volume (0 : Fin 3 → ℝ) hδ_pos).ne'
    have hmeas_dens : Measurable fun q : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m q) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_invEnergyDensity hm).measurable
    refine (MeasureTheory.lintegral_pos_iff_support hmeas_dens).mpr ?_
    rw [show Function.support (fun q => ENNReal.ofReal (invEnergyDensity m q)) = Set.univ from
      Set.eq_univ_iff_forall.mpr fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne']
    exact pos_iff_ne_zero.mpr hvol_pos
  exact hmeas_pos.ne' hmeas0

/-- Pure-annihilation witness: `∃ h c, c ≠ 0 ∧ φ(h) (φ(h*) Ω₀) = c • Ω₀`. -/
theorem exists_pure_annihil_vac {m : ℝ} (hm : 0 < m) :
    ∃ (h : TestFn4D) (c : ℂ), c ≠ 0 ∧
      (freeScalarDomainOp hm h (freeScalarDomainOp hm (conjTestFn h)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) : BosonicFockHilbert m) =
        c • bosonicFockVac m :=
  (exists_negFreqTestFn hm).elim fun h hfourier => by
  have hpos0 := posShellLp_eq_zero_of_negFreq hm h hfourier
  have hneg_ne := negShellLp_ne_zero_of_negFreq hm h hfourier
  let u := negShellLp hm (schwartzToFreeTestFn hm h)
  have hu_pos : ⟪u, u⟫_ℂ ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hneg_ne))
  refine ⟨h, ⟪u, u⟫_ℂ, hu_pos, ?_⟩
  have hconj_pos : posShellLp hm (schwartzToFreeTestFn hm (conjTestFn h)) = u := by
    unfold posShellLp u negShellLp; apply Lp.ext
    filter_upwards [(schwartzToFreeTestFn hm (conjTestFn h)).mem_pos.coeFn_toLp,
      (schwartzToFreeTestFn hm h).mem_neg.coeFn_toLp] with q h1 h2
    exact h1.trans h2.symm
  have hsymm_vac : (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m :=
    fockDomEmbed_injective m (congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply _))
  have hstep1 : (fockDomEquiv m).symm (freeScalarDomainOp hm (conjTestFn h)
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) = bosonCreate m u (bosonVac m) := by
    have h1 : (fockDomEquiv m).symm (freeScalarDomainOp hm (conjTestFn h)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) =
        freeScalarField hm (schwartzToFreeTestFn hm (conjTestFn h))
          ((fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) :=
      (fockDomEquiv m).symm_apply_apply _
    rw [h1, hsymm_vac]
    simp only [freeScalarField, LinearMap.add_apply, hconj_pos, bosonAnnihil, bosonVac, fockVac,
      annihilOp_single_zero, zero_add]
  have hrel := annihilOp_createOp_relation (onShellMeasure m) true u u (bosonVac m)
  have hann0 : annihilOp (onShellMeasure m) true u (bosonVac m) = 0 :=
    annihilOp_single_zero (onShellMeasure m) true u (vacSector (onShellMeasure m) true)
  rw [hann0, (createOp (onShellMeasure m) true u).map_zero, smul_zero, sub_zero] at hrel
  have hstep2 : (fockDomEquiv m).symm (freeScalarDomainOp hm h (freeScalarDomainOp hm (conjTestFn h)
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)) = ⟪u, u⟫_ℂ • bosonVac m := by
    have h2 : (fockDomEquiv m).symm (freeScalarDomainOp hm h (freeScalarDomainOp hm (conjTestFn h)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)) =
        freeScalarField hm (schwartzToFreeTestFn hm h)
          ((fockDomEquiv m).symm (freeScalarDomainOp hm (conjTestFn h)
            ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)) :=
      (fockDomEquiv m).symm_apply_apply _
    rw [h2, hstep1, freeScalarField, LinearMap.add_apply, hpos0, bosonCreate_zero_on_one u, add_zero]
    exact hrel
  have hval := congr_arg (fockDomEmbed m) hstep2
  have hcoe : fockDomEmbed m ((fockDomEquiv m).symm (freeScalarDomainOp hm h (freeScalarDomainOp hm (conjTestFn h)
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩))) =
      (freeScalarDomainOp hm h (freeScalarDomainOp hm (conjTestFn h)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) : BosonicFockHilbert m) :=
    congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply _)
  have hsmul : fockDomEmbed m (⟪u, u⟫_ℂ • bosonVac m) = ⟪u, u⟫_ℂ • fockDomEmbed m (bosonVac m) :=
    (fockDomEmbed m).map_smul ⟪u, u⟫_ℂ (bosonVac m)
  exact hcoe.symm.trans (hval.trans hsmul)

end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
