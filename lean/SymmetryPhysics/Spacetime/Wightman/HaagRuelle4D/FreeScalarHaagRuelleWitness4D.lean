/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.FreeScalarMassShell4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.DerivativeFieldWitness4D

/-!
# Concrete 4D Haag–Ruelle & Borchers-Class Witnesses: `φ` and `∂^0 φ`

Instantiates the non-vacuous 1-particle witness, the Borchers-class derivative-field witness
`∂^0 φ` (`freeScalarDerivField hm`), and the label/normalization counterexample (`c • φ`) on the
4D free massive Klein–Gordon scalar `φ` (`m > 0`):

1. **Non-Vacuous 1-Particle Witness (`stdMomProfile3D`, `freeScalar_exists_nonzero_oneParticle`):**
   Exhibits an explicit smooth compactly supported profile `stdMomProfile3D` and smooth mass-shell
   filter `h₀` with `IsMassShellFilter m (2 * m) h₀` such that
   `haagRuelleOneParticle φ ... h₀ stdTimeWindow stdMomProfile3D ≠ 0`.
2. **Borchers-Class Derivative Field `∂^0 φ` (`MomProfile3D.divIOmega`,
   `freeScalar_deriv_oneParticle_eq`, `freeScalar_deriv_haagRuelle_and_s_matrix_eq`):**
   With exact momentum-space normalization matching `g.divIOmega hm` (`q ↦ (i ω_m(q))⁻¹ g(q)`),
   `∂^0 φ` creates the exact same 1-particle states as `φ`, so by `borchers_asymptotic_states_eq`
   and `borchers_s_matrix_eq`:
   `haagRuelleOut (∂^0 φ) = haagRuelleOut φ`, `haagRuelleIn (∂^0 φ) = haagRuelleIn φ`, and
   `S(∂^0 φ) = S(φ) = 1`.
3. **Label & Normalization Matching Witness (`freeScalar_relative_locality_counterexample`):**
   Instantiates `borchers_relative_locality_insufficient_without_oneParticle_match` on `φ` for
   `c = 0` (zero 1-particle projection) and `c = 2` (unmatched normalization, where after
   renormalizing states the scattering operator agrees with `φ`'s), illustrating that the
   1-particle labels and normalization must match in `borchers_asymptotic_states_eq` and
   `borchers_s_matrix_eq`. (The textbook `:φ³:` example with genuinely different 1-particle content
   is noted as an unproved remark in `BorchersSMatrix4D`.)

## Scope of Concrete Examples
The concrete 4D examples instantiated here (`φ` and `∂^μ φ`) have trivial scattering `S = 1`.
This is all the concrete examples show: no interacting 4D Wightman quantum field theory is known.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-- Explicit smooth compactly supported 3-momentum profile `p ↦ smoothTransition (1 - ‖p‖₂²)`
with `stdMomProfile3D.fn 0 = 1`. -/
def stdMomProfile3D : MomProfile3D where
  fn p := (Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp <|
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp <|
      contDiff_const.sub (((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).pow 2).add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff).pow 2)).add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff).pow 2))
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 3 → ℝ) 1) fun p hp => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    have h1 : 1 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      have hex : ∃ i : Fin 3, 1 < |p i| := by
        by_contra hall; push Not at hall
        have hle : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
          simpa [Real.norm_eq_abs] using hall i
        linarith
      rcases hex with ⟨i, hi⟩
      have hsq : 1 < p i ^ 2 := by rw [← sq_abs (p i)]; nlinarith [abs_nonneg (p i)]
      fin_cases i
      · change 1 < p 0 ^ 2 at hsq; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      · change 1 < p 1 ^ 2 at hsq; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
      · change 1 < p 2 ^ 2 at hsq; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact hp (by dsimp only; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp)

/-- **Non-Vacuous 1-Particle Witness (`freeScalar_exists_nonzero_oneParticle`):**
Exhibits an explicit smooth mass-shell filter `h₀` (`IsMassShellFilter m (2 * m) h₀`) for which
`haagRuelleOneParticle φ ... h₀ stdTimeWindow stdMomProfile3D ≠ 0`. -/
theorem freeScalar_exists_nonzero_oneParticle {m : ℝ} (hm : 0 < m) :
    ∃ h₀ : TestFn4D, IsMassShellFilter m (2 * m) h₀ ∧
      haagRuelleOneParticle (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
        false 0 h₀ stdTimeWindow stdMomProfile3D ≠ 0 := by
  obtain ⟨h₀, hh₀, hh₀_one⟩ := exists_massShellFilter_eq_one_on_ball hm (by linarith : m < 2 * m) (R := 2) (by norm_num)
  refine ⟨h₀, hh₀, ?_⟩
  let f₀ : TestFn4D := haagRuelleOpFn hm h₀ stdTimeWindow 0 stdMomProfile3D
  have hfourier (q : Fin 3 → ℝ) :
      fourierOnShell hm f₀ q = ((2 * Real.pi) ^ 3 : ℂ) * stdMomProfile3D.fn q := by
    rw [fourierOnShell, fourier4D_eq_minkFourierPos]
    unfold f₀ haagRuelleOpFn
    rw [minkFourierPos_schwartzConv4D, minkFourierPos_covTimeSmearedPacket_onShell, stdTimeWindow_integral, mul_one]
    by_cases hq : ‖q‖ ≤ 2
    · have hshell : onShellFourMom hm q ∈ MassHyperboloid m :=
        ⟨by rw [onShellFourMom_zero]; exact massShellEnergy_pos hm q, onShellFourMom_minkNormSq hm q⟩
      have hsp : spatialVec (onShellFourMom hm q) = q := funext fun i => onShellFourMom_succ hm q i
      rw [hh₀_one (onShellFourMom hm q) hshell (by rwa [hsp]), mul_one]
    · push Not at hq
      have h0 : stdMomProfile3D.fn q = 0 := by
        have h1 : 1 ≤ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
          have hex : ∃ i : Fin 3, 2 < |q i| := by
            by_contra hall; push Not at hall
            have hle : ‖q‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
              simpa [Real.norm_eq_abs] using hall i
            linarith
          rcases hex with ⟨i, hi⟩
          have hsq : 4 < q i ^ 2 := by rw [← sq_abs (q i)]; nlinarith [abs_nonneg (q i)]
          fin_cases i
          · change 4 < q 0 ^ 2 at hsq; nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
          · change 4 < q 1 ^ 2 at hsq; nlinarith [sq_nonneg (q 0), sq_nonneg (q 2)]
          · change 4 < q 2 ^ 2 at hsq; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
        dsimp only [stdMomProfile3D]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
      rw [h0, mul_zero, zero_mul]
  have hnorm_sq : ‖haagRuelleOneParticle (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
        false 0 h₀ stdTimeWindow stdMomProfile3D‖ ^ 2 =
      ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f₀ q‖ ^ 2 ∂(onShellMeasure m) := by
    have hval : haagRuelleOneParticle (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
        false 0 h₀ stdTimeWindow stdMomProfile3D =
        fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m)) := by
      change (freeScalarDomainOp hm f₀ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) = _
      have hvac_eq : (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m :=
        (fockDomEquiv m).symm_apply_apply (bosonVac m)
      change fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀)
        ((fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)) = _
      rw [hvac_eq]
    rw [hval]
    have hi : ⟪fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m)),
        fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m))⟫_ℂ =
        ⟪posShellLp hm (schwartzToFreeTestFn hm f₀), posShellLp hm (schwartzToFreeTestFn hm f₀)⟫_ℂ := by
      unfold posShellLp; rw [fockDomEmbed_inner, freeScalarField_w2_sesq, inner_shellLp_eq_freeScalarW2]
    have hre := congr_arg Complex.re hi
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    rw [hre]
    have hi2 := congr_arg Complex.re (inner_shellLp_eq_freeScalarW2 hm
      (schwartzToFreeTestFn hm f₀).mem_pos (schwartzToFreeTestFn hm f₀).mem_pos)
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at hi2
    have hint_w2 : Integrable (fun q : Fin 3 → ℝ => star (fourierOnShell hm f₀ q) * fourierOnShell hm f₀ q) (onShellMeasure m) :=
      (memLp_fourierOnShell_schwartz hm f₀).star.integrable_mul (memLp_fourierOnShell_schwartz hm f₀)
    unfold posShellLp; rw [hi2, freeScalarW2, show (schwartzToFreeTestFn hm f₀).fn = f₀ from rfl, ← integral_re hint_w2]
    exact integral_congr_ae (ae_of_all _ fun q => by simp [Complex.sq_norm, Complex.normSq_apply])
  have hpos_int : 0 < ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f₀ q‖ ^ 2 ∂(onShellMeasure m) := by
    have hcont : Continuous fun q : Fin 3 → ℝ => ‖fourierOnShell hm f₀ q‖ ^ 2 := by
      simp_rw [hfourier]; exact (continuous_const.mul stdMomProfile3D.smooth.continuous).norm.pow 2
    have hval0 : 0 < ‖fourierOnShell hm f₀ 0‖ ^ 2 := by
      rw [hfourier]
      have hstd0 : stdMomProfile3D.fn 0 = 1 := by
        dsimp only [stdMomProfile3D]; simp [Real.smoothTransition.one_of_one_le]
      rw [hstd0, mul_one]
      have hpi : (0 : ℝ) < (2 * Real.pi) ^ 3 := by positivity
      have hne : ((2 * Real.pi) ^ 3 : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : Fin 3 → ℝ)))
      (‖fourierOnShell hm f₀ 0‖ ^ 2 / 2) (by positivity)
    have hball_pos : (0 : ℝ≥0∞) < onShellMeasure m (Metric.ball (0 : Fin 3 → ℝ) δ) := by
      rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
      have hsupp_eq : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
        Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
      rw [hsupp_eq, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 hδ
    have hint_sq : Integrable (fun q : Fin 3 → ℝ => ‖fourierOnShell hm f₀ q‖ ^ 2) (onShellMeasure m) :=
      (memLp_fourierOnShell_schwartz hm f₀).norm.integrable_sq
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
    have hzero_set : onShellMeasure m {q : Fin 3 → ℝ | ¬ ‖fourierOnShell hm f₀ q‖ ^ 2 = 0} = 0 :=
      ae_iff.mp ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp h0.symm)
    have hsub : Metric.ball (0 : Fin 3 → ℝ) δ ⊆ {q : Fin 3 → ℝ | ¬ ‖fourierOnShell hm f₀ q‖ ^ 2 = 0} := by
      intro q hq hq0
      have hlt : |‖fourierOnShell hm f₀ q‖ ^ 2 - ‖fourierOnShell hm f₀ 0‖ ^ 2| < ‖fourierOnShell hm f₀ 0‖ ^ 2 / 2 := by
        simpa [Real.dist_eq] using hδ_lt hq
      rw [hq0, zero_sub, abs_neg, abs_of_pos hval0] at hlt; linarith
    exact hball_pos.ne' (measure_mono_null hsub hzero_set)
  intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; linarith

/-- Rescaled 3-momentum profile `q ↦ (i ω_m(q))⁻¹ g(q)` matching the 1-particle state of `∂^0 φ`
to that of `φ`. -/
def MomProfile3D.divIOmega {m : ℝ} (hm : 0 < m) (g : MomProfile3D) : MomProfile3D :=
  g.mulSmooth (fun q => (I * (omegaMass m q : ℂ))⁻¹)
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_omegaMass hm))).inv fun q =>
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (massShellEnergy_pos hm q).ne'))

private lemma minkFourierPos_coordDerivTestFn_zero (f : TestFn4D) (p : Momentum) :
    minkFourierPos (coordDerivTestFn 0 f) p = -I * (p 0 : ℂ) * minkFourierPos f p := by
  have hdiff (x : Momentum) : Differentiable ℝ (fun t : ℝ => f (Function.update x 0 t)) := fun t =>
    f.differentiableAt.comp t (differentiableAt_pi.mpr fun ν => by
      by_cases hν : ν = 0; · subst hν; simp [Function.update]
      · simp [Function.update, hν])
  have h1 := fourier4D_coordDeriv 0 f p hdiff f.integrable
    (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv 0 f).integrable)
  rw [← fourier4D_eq_minkFourierPos, ← fourier4D_eq_minkFourierPos,
    show coordDerivTestFn 0 f = schwartzCoordDeriv 0 f from by
      ext x; simp [coordDerivTestFn, schwartzCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv],
    ← coordDeriv_schwartz_eq]
  simpa [etaDiag] using h1

/-- Exact 1-particle matching between `∂^0 φ` (with profile `g.divIOmega hm`) and `φ` (with
profile `g`) for every mass-shell filter `IsMassShellFilter m (2 * m) h` and window `χ`. -/
lemma freeScalar_deriv_oneParticle_eq {m : ℝ} (hm : 0 < m) {h : TestFn4D}
    (hh : IsMassShellFilter m (2 * m) h) (χ : TimeWindow1D) (g : MomProfile3D) :
    haagRuelleOneParticle (freeScalarStandardWightmanField hm).toPureWightmanField4D hm false 0 h χ g =
      haagRuelleOneParticle (freeScalarDerivFieldOnBg hm).toPureWightmanField4D hm
        false 0 h χ (g.divIOmega hm) := by
  unfold haagRuelleOneParticle
  change (freeScalarDomainOp hm (haagRuelleOpFn hm h χ 0 g) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
      BosonicFockHilbert m) =
    ((-((etaDiag 0 : ℝ) : ℂ)) • freeScalarDomainOp hm
      (coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)
  have hsmul : ((-((etaDiag 0 : ℝ) : ℂ)) • (freeScalarDomainOp hm
      (coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)) =
      (freeScalarDomainOp hm ((-((etaDiag 0 : ℝ) : ℂ)) • coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) :=
    congr_arg Subtype.val
      (LinearMap.congr_fun ((freeScalarDomainOpLM hm).map_smul (-((etaDiag 0 : ℝ) : ℂ))
        (coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm))))
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩).symm
  rw [hsmul]
  refine congr_arg Subtype.val (freeScalarDomainOp_eq_of_onShell hm _ _ (fun q => ?_) (fun q => ?_) _)
  · have hlin : minkFourierPos ((-((etaDiag 0 : ℝ) : ℂ)) • coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))
        (onShellFourMom hm q) =
        (-((etaDiag 0 : ℝ) : ℂ)) * minkFourierPos (coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))
          (onShellFourMom hm q) := by
      unfold minkFourierPos; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by simp; ring)
    rw [hlin, minkFourierPos_coordDerivTestFn_zero, onShellFourMom_zero]
    unfold haagRuelleOpFn
    rw [minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D,
      minkFourierPos_covTimeSmearedPacket_onShell, minkFourierPos_covTimeSmearedPacket_onShell]
    dsimp only [MomProfile3D.divIOmega, MomProfile3D.mulSmooth]
    have heta0 : etaDiag 0 = 1 := rfl
    rw [heta0]
    have hωne : (omegaMass m q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (massShellEnergy_pos hm q).ne'
    have hcancel : -((1 : ℝ) : ℂ) * (-I * (omegaMass m q : ℂ)) * (I * (omegaMass m q : ℂ))⁻¹ = 1 := by
      push_cast; field_simp [Complex.I_ne_zero, hωne]
    linear_combination minkFourierPos h (onShellFourMom hm q) *
      ((2 * Real.pi) ^ 3 : ℂ) * (∫ s : ℝ, χ.fn s) * g.fn q * hcancel.symm
  · have hq_fc : onShellFourMom hm q ∈ Spacetime.WightmanTube.ClosedForwardCone :=
      ⟨by rw [onShellFourMom_zero]; exact (massShellEnergy_pos hm q).le,
       by rw [show minkowskiQuad (onShellFourMom hm q) = minkNormSq (onShellFourMom hm q) by
            unfold minkowskiQuad minkNormSq minkDot; ring, onShellFourMom_minkNormSq hm q]; positivity⟩
    have hlin : minkFourierPos (conjTestFn ((-((etaDiag 0 : ℝ) : ℂ)) •
        coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))) (onShellFourMom hm q) =
        star (-((etaDiag 0 : ℝ) : ℂ)) * star (minkFourierPos (coordDerivTestFn 0
          (haagRuelleOpFn hm h χ 0 (g.divIOmega hm))) (-onShellFourMom hm q)) := by
      rw [minkFourierPos_conjTestFn]
      have hsm : minkFourierPos ((-((etaDiag 0 : ℝ) : ℂ)) • coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))
          (-onShellFourMom hm q) =
          (-((etaDiag 0 : ℝ) : ℂ)) * minkFourierPos (coordDerivTestFn 0 (haagRuelleOpFn hm h χ 0 (g.divIOmega hm)))
            (-onShellFourMom hm q) := by
        unfold minkFourierPos; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by simp; ring)
      rw [hsm, star_mul']
    rw [hlin, minkFourierPos_coordDerivTestFn_zero, minkFourierPos_conjTestFn]
    unfold haagRuelleOpFn
    rw [minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D, hh.2.2 _ hq_fc]
    simp

private lemma relativelyLocal4D_self_of_pureStar {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hev : Even ρ.parity)
    (hcomm : PureStarOpSpacelikeComm F.toPureWightmanField4D) :
    RelativelyLocal4D (fieldOnBackgroundOfStandardField F) (fieldOnBackgroundOfStandardField F) := by
  have hsign : ((-1 : ℂ) ^ (ρ.parity * ρ.parity)) = 1 := (hev.mul_right _).neg_one_pow
  intro b₁ b₂ α β f g hsep u
  rw [hsign, one_smul]
  have heq : pureFieldOrAdj F.toPureWightmanField4D b₁ α f (pureFieldOrAdj F.toPureWightmanField4D b₂ β g u) =
      pureFieldOrAdj F.toPureWightmanField4D b₂ β g (pureFieldOrAdj F.toPureWightmanField4D b₁ α f u) :=
    sub_eq_zero.mp (hcomm b₁ b₂ α β f g (spacelikeSeparated_of_strict hsep) u)
  cases b₁ <;> cases b₂ <;> exact heq

/-- **Concrete 4D Borchers-Class Witness (`∂^0 φ` and `φ`):**
For every `m > 0`, the contravariant derivative field `∂^0 φ` (`freeScalarDerivFieldOnBg hm`,
component `0`) and the free massive scalar `φ` satisfy:
1. `haagRuelleOut (∂^0 φ; g_i / (i ω)) = haagRuelleOut (φ; g_i)` and
   `haagRuelleIn (∂^0 φ; g_i / (i ω)) = haagRuelleIn (φ; g_i)`;
2. `haagRuelleSMatrixElem (∂^0 φ) = haagRuelleSMatrixElem φ` (`S(∂^0 φ) = S(φ) = 1`, trivial
   scattering equal to the bosonic Fock permanent for `n₁ = n₂` and `0` for `n₁ ≠ n₂`). -/
theorem freeScalar_deriv_haagRuelle_and_s_matrix_eq {m : ℝ} (hm : 0 < m) :
    let φ := fieldOnBackgroundOfStandardField (freeScalarStandardWightmanField hm)
    let dφ := freeScalarDerivFieldOnBg hm
    (∀ {n : ℕ} (h : Fin n → TestFn4D) (_hh : ∀ i, IsMassShellFilter m (2 * m) (h i))
        (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D),
      haagRuelleOut dφ.toPureWightmanField4D hm (fun _ => false) (fun _ => 0) h χ (fun i => (g i).divIOmega hm) =
        haagRuelleOut φ.toPureWightmanField4D hm (fun _ => false) (fun _ => 0) h χ g ∧
      haagRuelleIn dφ.toPureWightmanField4D hm (fun _ => false) (fun _ => 0) h χ (fun i => (g i).divIOmega hm) =
        haagRuelleIn φ.toPureWightmanField4D hm (fun _ => false) (fun _ => 0) h χ g) ∧
    (∀ {n₁ n₂ : ℕ}
        (h₁ : Fin n₁ → TestFn4D) (_hh₁ : ∀ i, IsMassShellFilter m (2 * m) (h₁ i))
        (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
        (h₂ : Fin n₂ → TestFn4D) (_hh₂ : ∀ i, IsMassShellFilter m (2 * m) (h₂ i))
        (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D),
      haagRuelleSMatrixElem dφ.toPureWightmanField4D hm
        (fun _ => false) (fun _ => 0) h₁ χ₁ (fun i => (g₁ i).divIOmega hm)
        (fun _ => false) (fun _ => 0) h₂ χ₂ (fun j => (g₂ j).divIOmega hm) =
      haagRuelleSMatrixElem φ.toPureWightmanField4D hm
        (fun _ => false) (fun _ => 0) h₁ χ₁ g₁
        (fun _ => false) (fun _ => 0) h₂ χ₂ g₂) := by
  intro φ dφ
  have hbor := freeScalar_and_deriv_borchers_class_4d hm
  have hrel : RelativelyLocal4D φ dφ := hbor.1
  have hdφ_loc : RelativelyLocal4D dφ dφ := hbor.2.1
  have hφ_loc : RelativelyLocal4D φ φ :=
    relativelyLocal4D_self_of_pureStar (freeScalarStandardWightmanField hm) ⟨0, rfl⟩
      (freeScalarPureWightmanField_star_comm hm)
  have hcyc : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set (BosonicFockHilbert m)) :=
    (freeScalarStandardWightmanField hm).vacuum_cyclic
  have hiso := freeScalar_hasIsolatedMassShell hm
  have hvac : HasUniqueVacuum (φ.toStandardWightmanField4D hcyc) :=
    (freeScalar_hasUniqueVacuum_and_cluster hm).1
  refine ⟨fun h hh χ g => ?_, fun h₁ hh₁ χ₁ g₁ h₂ hh₂ χ₂ g₂ => ?_⟩
  · exact borchers_asymptotic_states_eq (⟨0, rfl⟩ : Even scalarSpinorRep.parity)
      (⟨1, rfl⟩ : Even vectorSpinorRep.parity) φ hcyc dφ hφ_loc hdφ_loc hrel hm (by linarith) hiso hvac
      (fun _ => false) (fun _ => 0) h hh χ g
      (fun _ => false) (fun _ => 0) h hh χ (fun i => (g i).divIOmega hm)
      (fun i => freeScalar_deriv_oneParticle_eq hm (hh i) (χ i) (g i))
  · exact borchers_s_matrix_eq (⟨0, rfl⟩ : Even scalarSpinorRep.parity)
      (⟨1, rfl⟩ : Even vectorSpinorRep.parity) φ hcyc dφ hφ_loc hdφ_loc hrel hm (by linarith) hiso hvac
      (fun _ => false) (fun _ => 0) h₁ hh₁ χ₁ g₁
      (fun _ => false) (fun _ => 0) h₁ hh₁ χ₁ (fun i => (g₁ i).divIOmega hm)
      (fun i => freeScalar_deriv_oneParticle_eq hm (hh₁ i) (χ₁ i) (g₁ i))
      (fun _ => false) (fun _ => 0) h₂ hh₂ χ₂ g₂
      (fun _ => false) (fun _ => 0) h₂ hh₂ χ₂ (fun j => (g₂ j).divIOmega hm)
      (fun j => freeScalar_deriv_oneParticle_eq hm (hh₂ j) (χ₂ j) (g₂ j))

/-- **Label & Normalization Matching Witness on the 4D Free Massive Scalar:**
For `c = 0` (zero 1-particle projection) and `c = 2` (unmatched normalization; after normalizing
states the scattering operator for `c ≠ 0` agrees with `φ`'s), `scaleFieldOnBg c φ` is self-local
and relatively spacelike local to `φ`, yet its unnormalized `haagRuelleOut` state and 1-to-1
`haagRuelleSMatrixElem` strictly differ from those of `φ`. -/
theorem freeScalar_relative_locality_counterexample {m : ℝ} (hm : 0 < m) :
    let φ := fieldOnBackgroundOfStandardField (freeScalarStandardWightmanField hm)
    ∃ h₀ : TestFn4D, IsMassShellFilter m (2 * m) h₀ ∧
      ∀ c : ℝ, c ≠ 1 → c ^ 2 ≠ 1 →
        let ψ := scaleFieldOnBg c φ
        RelativelyLocal4D φ ψ ∧ RelativelyLocal4D ψ ψ ∧
        haagRuelleOut ψ.toPureWightmanField4D hm (fun _ : Fin 1 => false) (fun _ => 0)
            (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D) ≠
          haagRuelleOut φ.toPureWightmanField4D hm (fun _ : Fin 1 => false) (fun _ => 0)
            (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D) ∧
        haagRuelleSMatrixElem ψ.toPureWightmanField4D hm
            (fun _ : Fin 1 => false) (fun _ => 0) (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D)
            (fun _ : Fin 1 => false) (fun _ => 0) (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D) ≠
          haagRuelleSMatrixElem φ.toPureWightmanField4D hm
            (fun _ : Fin 1 => false) (fun _ => 0) (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D)
            (fun _ : Fin 1 => false) (fun _ => 0) (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D) := by
  intro φ
  obtain ⟨h₀, hh₀, hne0⟩ := freeScalar_exists_nonzero_oneParticle hm
  have hφ_loc : RelativelyLocal4D φ φ :=
    relativelyLocal4D_self_of_pureStar (freeScalarStandardWightmanField hm) ⟨0, rfl⟩
      (freeScalarPureWightmanField_star_comm hm)
  refine ⟨h₀, hh₀, fun c hc1 hcsq => ?_⟩
  exact borchers_relative_locality_insufficient_without_oneParticle_match φ
    (freeScalarStandardWightmanField hm).vacuum_cyclic hφ_loc hm (freeScalar_hasIsolatedMassShell hm)
    false 0 hh₀ stdTimeWindow stdMomProfile3D hne0 c hc1 hcsq

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
