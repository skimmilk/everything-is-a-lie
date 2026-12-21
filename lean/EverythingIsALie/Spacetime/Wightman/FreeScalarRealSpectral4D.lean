/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.SpinStatisticsFromOpLocality4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarWightmanInstance4D

/-!
# Non-Trivial 4D Free Massive Klein–Gordon Instance of `RealSpectralWightmanField4D`

Instantiates the real-covariant spectral Wightman axiom structure
`RealSpectralWightmanField4D scalarSpinorRep (BosonicFockHilbert m)` (`m > 0`) using the
infinite-dimensional bosonic Fock-space free massive Klein–Gordon field, with zero extended-tube
or complex-covariance axioms:
1. **Lorentz-Invariant On-Shell Spectral Measure (`freeScalarRealSpectral`):** Proves
   `SFinite` and real `SL(2, ℂ)`-invariance of `onShellMomentumMeasure hm`, building a concrete
   `RealKallenLehmannSpectral scalarSpinorRep`.
2. **Real-Spectral Wightman Field Instance (`freeScalarRealSpectralField`):** Proves the
   momentum-space 2-point inner-product identities on the dense bosonic Fock domain and
   instantiates `RealSpectralWightmanField4D scalarSpinorRep (BosonicFockHilbert m)`.
3. **Non-Vacuity of Operator-Locality Spin–Statistics (`free_scalar_real_spectral_4d_master`):**
   Establishes `RealOpSpacelikeComm`, strict non-triviality `0 < ‖φ(f₀) Ω‖`, and directly rules
   out `RealOpSpacelikeAnticomm` via `spin_statistics_4d_from_op_locality_boson` on this
   infinite-dimensional 4D quantum field.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Real `SL(2, ℂ)`-Invariant On-Shell Spectral Measure -/

private lemma continuous_onShellFourMom_rs {m : ℝ} (hm : 0 < m) : Continuous (onShellFourMom hm) :=
  continuous_pi fun μ => by
    fin_cases μ
    · exact (continuous_massShellEnergy m).congr fun q => (onShellFourMom_zero hm q).symm
    · exact (continuous_apply (0 : Fin 3)).congr fun q => (onShellFourMom_one hm q).symm
    · exact (continuous_apply (1 : Fin 3)).congr fun q => (onShellFourMom_two hm q).symm
    · exact (continuous_apply (2 : Fin 3)).congr fun q => (onShellFourMom_three hm q).symm

private lemma continuous_sl2Act_rs (A : SL2C) : Continuous (sl2Act A) := by
  have h : sl2Act A = fun p : Momentum => (lorentzMat A).mulVec p :=
    funext fun p => (lorentzMat_mulVec_eq_sl2Act A p).symm
  rw [h]
  exact continuous_pi fun μ => by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop

private lemma onShellMeasure_sigmaFinite (m : ℝ) : SigmaFinite (onShellMeasure m) := by
  rw [onShellMeasure, lorentzInvMeasure]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

/-- The pushed-forward mass-shell measure on `Momentum` is `SFinite`. -/
lemma onShellMomentumMeasure_sfinite {m : ℝ} (hm : 0 < m) : SFinite (onShellMomentumMeasure hm) := by
  have : SigmaFinite (onShellMeasure m) := onShellMeasure_sigmaFinite m
  unfold onShellMomentumMeasure
  infer_instance

/-- Real `SL(2, ℂ)` Lorentz invariance of the pushed-forward mass-shell spectral measure. -/
lemma onShellMomentumMeasure_lorentz_inv {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Measure.map (sl2Act A) (onShellMomentumMeasure hm) = onShellMomentumMeasure hm := by
  rw [onShellMomentumMeasure,
    Measure.map_map (continuous_sl2Act_rs A).measurable (continuous_onShellFourMom_rs hm).measurable]
  have hcomp : sl2Act A ∘ onShellFourMom hm = onShellFourMom hm ∘ boostSpatial hm A := funext fun q => by
    simp only [Function.comp_apply]
    unfold onShellFourMom boostSpatial
    rw [massShellChart_spatialOfMassShell]
    rfl
  rw [hcomp,
    ← Measure.map_map (continuous_onShellFourMom_rs hm).measurable (continuous_boostSpatial hm A).measurable,
    (measurePreserving_boostSpatial hm A).map_eq]

/-- Concrete real-covariant Källén–Lehmann spectral measure for the 4D free massive scalar field. -/
def freeScalarRealSpectral {m : ℝ} (hm : 0 < m) : RealKallenLehmannSpectral scalarSpinorRep where
  ν := onShellMomentumMeasure hm
  sfinite := onShellMomentumMeasure_sfinite hm
  M := fun _ => 1
  support := onShellMomentumMeasure_support hm
  meas := fun _ _ => measurable_const
  lorentz_inv_measure := onShellMomentumMeasure_lorentz_inv hm
  posSemidef := fun _ _ =>
    ⟨Matrix.isHermitian_one, fun v => by
      simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.star_apply, Complex.star_def]
      rw [Complex.conj_mul']
      exact_mod_cast sq_nonneg ‖v 0‖⟩
  real_covariant := fun _ _ _ => by simp [SpinorRep.toRealRep, scalarSpinorRep]
  tempered := fun α β r hr => by
    fin_cases α; fin_cases β
    change Integrable (fun p : Momentum => Real.exp (-r * p 0) * ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖)
      (onShellMomentumMeasure hm)
    simp only [Matrix.one_apply_eq, norm_one, mul_one]
    have hcont : Continuous fun p : Momentum => Real.exp (-r * p 0) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))
    rw [onShellMomentumMeasure,
      integrable_map_measure hcont.aestronglyMeasurable
        (continuous_onShellFourMom_rs hm).measurable.aemeasurable]
    exact (integrable_exp_neg_mul_omegaMass hm hr).congr
      (ae_of_all _ fun q => by simp [onShellFourMom_zero])

/-! ### Section 2: Momentum-Space 2-Point Inner Products & `RealSpectralWightmanField4D` Instance -/

private lemma continuous_minkFourierPos_rs (f : TestFn4D) : Continuous (minkFourierPos f) :=
  continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
    (fun p => (f.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
    (fun p => ae_of_all _ fun x => by
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    f.integrable.norm
    (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))

private lemma continuous_minkFourierNeg_rs (f : TestFn4D) : Continuous (minkFourierNeg f) :=
  continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
    (fun p => (f.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
    (fun p => ae_of_all _ fun x => by
      rw [norm_mul, show (-I) * (minkDot p x : ℂ) = ((-minkDot p x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
    f.integrable.norm
    (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))

private lemma minkFourierNeg_eq_star_minkFourierPos_conj (f : TestFn4D) (p : Momentum) :
    minkFourierNeg f p = star (minkFourierPos (conjTestFn f) p) := by
  dsimp only [minkFourierNeg, minkFourierPos]
  rw [show star (∫ x : Momentum, conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ))) =
      ∫ x : Momentum, star (conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ))) by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
      (φ := fun x => conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ)))).symm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [conjTestFn_apply, star_mul', star_star, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma freeScalar_twoPoint_integrable_base {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    Integrable (fun p : Momentum => minkFourierNeg f p * minkFourierPos g p)
      (onShellMomentumMeasure hm) := by
  have hcont : Continuous fun p : Momentum => minkFourierNeg f p * minkFourierPos g p :=
    (continuous_minkFourierNeg_rs f).mul (continuous_minkFourierPos_rs g)
  rw [onShellMomentumMeasure,
    integrable_map_measure hcont.aestronglyMeasurable
      (continuous_onShellFourMom_rs hm).measurable.aemeasurable]
  have hint := (memLp_fourierOnShell_schwartz hm (conjTestFn f)).star.integrable_mul
    (memLp_fourierOnShell_schwartz hm g)
  refine hint.congr (ae_of_all _ fun q => ?_)
  simp only [Function.comp_apply, Pi.mul_apply, Pi.star_apply, fourierOnShell,
    ← minkFourierPos_eq_fourier4D, minkFourierNeg_eq_star_minkFourierPos_conj]

private lemma freeScalarDomainOp_vac_inner {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    ⟪(freeScalarDomainOp hm (conjTestFn f) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
        BosonicFockHilbert m),
      (freeScalarDomainOp hm g ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
        BosonicFockHilbert m)⟫_ℂ =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p ∂(onShellMomentumMeasure hm) := by
  have hsymm_vac :
      (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m := by
    apply fockDomEmbed_injective m
    have h := congr_arg Subtype.val
      ((fockDomEquiv m).apply_symm_apply ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)
    rw [fockDomEquiv_coe] at h
    exact h
  have hinner :
      ⟪(freeScalarDomainOp hm (conjTestFn f) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
          BosonicFockHilbert m),
        (freeScalarDomainOp hm g ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
          BosonicFockHilbert m)⟫_ℂ =
        freeScalarW2 hm (conjTestFn f) g := by
    change ⟪fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (conjTestFn f))
        ((fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)),
      fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm g)
        ((fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩))⟫_ℂ = _
    rw [hsymm_vac, fockDomEmbed_inner]
    exact freeScalarField_w2_sesq hm (schwartzToFreeTestFn hm (conjTestFn f)) (schwartzToFreeTestFn hm g)
  rw [hinner, freeScalarW2, onShellMomentumMeasure]
  have hcont : Continuous fun p : Momentum => minkFourierNeg f p * minkFourierPos g p :=
    (continuous_minkFourierNeg_rs f).mul (continuous_minkFourierPos_rs g)
  rw [integral_map (continuous_onShellFourMom_rs hm).measurable.aemeasurable
    hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [fourierOnShell, ← minkFourierPos_eq_fourier4D,
    minkFourierNeg_eq_star_minkFourierPos_conj]

/-- **Genuine Infinite-Dimensional 4D Free Massive Scalar `RealSpectralWightmanField4D` (`m > 0`).**
Backed strictly by the real `SL(2, ℂ)`-invariant mass-shell spectral measure with zero extended-tube
or complex-covariance axioms. -/
def freeScalarRealSpectralField {m : ℝ} (hm : 0 < m) :
    RealSpectralWightmanField4D scalarSpinorRep (BosonicFockHilbert m) where
  U := bosonicFockPoincareRep hm
  U_trans_cont := bosonicFockPoincareRep_trans_continuous hm
  spectral_condition := bosonicFockPoincareRep_spectral_condition hm
  Ω := bosonicFockVac m
  Ω_norm := bosonicFockVac_norm m
  Ω_inv := bosonicFockVac_inv hm
  domain := bosonicFockDomain m
  domain_dense := bosonicFockDomain_dense m
  Ω_mem_domain := bosonicFockVac_mem_domain m
  domain_poincare_inv := fun g _ h => bosonicFockDomain_poincare_inv hm g h
  field := fun _ => freeScalarDomainOp hm
  fieldAdj := fun _ => freeScalarDomainOp hm
  field_adj_inner := fun _ => freeScalarDomainOp_adj hm
  poincare_covariant := fun g α f ψ => by
    have h1 : ∀ β : Fin 1, scalarSpinorRep.toRealRep g.rot⁻¹ α β = 1 := fun β => by
      fin_cases α; fin_cases β; rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1, one_smul]
    exact freeScalarDomainOp_poincare_covariant hm g f ψ
  spec_plus := freeScalarRealSpectral hm
  spec_minus := freeScalarRealSpectral hm
  twoPoint_integrable_plus := fun α β f g => by
    fin_cases α; fin_cases β
    simpa [freeScalarRealSpectral] using freeScalar_twoPoint_integrable_base hm f g
  twoPoint_integrable_minus := fun α β f g => by
    fin_cases α; fin_cases β
    have h := freeScalar_twoPoint_integrable_base hm g f
    simpa [freeScalarRealSpectral, mul_comm] using h
  twoPoint_inner_plus := fun α β f g => by
    fin_cases α; fin_cases β
    simpa [freeScalarRealSpectral] using freeScalarDomainOp_vac_inner hm f g
  twoPoint_inner_minus := fun α β f g => by
    fin_cases α; fin_cases β
    have h := freeScalarDomainOp_vac_inner hm g f
    simpa [freeScalarRealSpectral, mul_comm] using h

/-! ### Section 3: Non-Vacuity of Operator-Locality Spin–Statistics on a Physical 4D QFT -/

/-- Exact operator-level spacelike commutation for `freeScalarRealSpectralField hm`. -/
theorem freeScalarRealSpectralField_comm {m : ℝ} (hm : 0 < m) :
    RealOpSpacelikeComm (freeScalarRealSpectralField hm) :=
  fun α β f g hsep ψ => freeScalarWightmanField_opSpacelikeComm hm α β f g hsep ψ

/-- Strict non-triviality: there exists a Schwartz test function `f₀` with `0 < ‖φ(f₀) Ω‖`. -/
theorem freeScalarRealSpectralField_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D,
      0 < ‖((freeScalarRealSpectralField hm).field 0 f₀
        ⟨(freeScalarRealSpectralField hm).Ω, (freeScalarRealSpectralField hm).Ω_mem_domain⟩ :
        BosonicFockHilbert m)‖ :=
  freeScalarWightmanField_nontrivial hm

/-- **Direct Operator-Locality Spin–Statistics Obstruction on the 4D Free Massive Scalar Field:**
rules out `RealOpSpacelikeAnticomm` directly via `spin_statistics_4d_from_op_locality_boson`
(derived from 2-point BHW and shrinking bump functions, without using 2-particle CCR). -/
theorem freeScalarRealSpectralField_not_anticomm_by_spin_statistics {m : ℝ} (hm : 0 < m) :
    ¬ RealOpSpacelikeAnticomm (freeScalarRealSpectralField hm) := by
  intro hanti
  obtain ⟨f₀, hpos⟩ := freeScalarRealSpectralField_nontrivial hm
  have hzero := (spin_statistics_4d_from_op_locality_boson isHolomorphicSpinorRep_scalar
    (freeScalarRealSpectralField hm) ⟨0, rfl⟩ hanti 0 f₀).1
  rw [hzero, ZeroMemClass.coe_zero, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **4D Free Massive Scalar Real-Spectral Master Theorem:**
Bundles the infinite-dimensional Hilbert space `BosonicFockHilbert m`, the non-trivial
`RealSpectralWightmanField4D scalarSpinorRep` instance (and its BHW-derived `WightmanField4D`),
the SNAG spectral condition, invariant unit vacuum with orthogonal 1-particle state, exact
`RealOpSpacelikeComm`, strict non-triviality `0 < ‖φ(f₀) Ω‖`, and failure of
`RealOpSpacelikeAnticomm` via `spin_statistics_4d_from_op_locality_boson`. -/
theorem free_scalar_real_spectral_4d_master {m : ℝ} (hm : 0 < m) :
    CompleteSpace (BosonicFockHilbert m) ∧ ¬ FiniteDimensional ℂ (BosonicFockHilbert m) ∧
    ∃ F : RealSpectralWightmanField4D scalarSpinorRep (BosonicFockHilbert m),
      (snagCovariantMomentumPVM F.U F.U_trans_cont).E ClosedForwardCone = 1 ∧
      (‖F.Ω‖ = 1 ∧ ∀ g : PoincareCover, F.U g F.Ω = F.Ω) ∧
      (∃ ψ : BosonicFockHilbert m, ⟪F.Ω, ψ⟫_ℂ = 0 ∧ ‖ψ‖ = 1) ∧
      RealOpSpacelikeComm F ∧
      (∃ f₀ : TestFn4D, 0 < ‖(F.field 0 f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : BosonicFockHilbert m)‖) ∧
      ¬ RealOpSpacelikeAnticomm F ∧
      Nonempty (WightmanField4D scalarSpinorRep (BosonicFockHilbert m)) :=
  ⟨bosonicFockHilbert_complete m, bosonicFockHilbert_infiniteDimensional hm,
   freeScalarRealSpectralField hm,
   bosonicFockPoincareRep_spectral_condition hm,
   ⟨bosonicFockVac_norm m, bosonicFockVac_inv hm⟩,
   exists_unit_orth_to_bosonicFockVac hm,
   freeScalarRealSpectralField_comm hm,
   freeScalarRealSpectralField_nontrivial hm,
   freeScalarRealSpectralField_not_anticomm_by_spin_statistics hm,
   ⟨(freeScalarRealSpectralField hm).toWightmanField4D isHolomorphicSpinorRep_scalar⟩⟩

end
end EverythingIsALie.Spacetime.Wightman
