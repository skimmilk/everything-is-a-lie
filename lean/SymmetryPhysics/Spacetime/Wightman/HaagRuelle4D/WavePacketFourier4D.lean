/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.WavePacketBase4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.LpFourierRules4D
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Spatial Schwartz Property, 3D Plancherel `L²`, 3D Fourier Inversion, and Slab Bounds

Connects positive-frequency massive Klein–Gordon wave packets `kgWavePacket hm g` (`m > 0`) to
Mathlib's 3D Euclidean Schwartz Fourier transform:

1. **Spatial Schwartz & Exact 3D Plancherel (`kgWavePacketSlice`, `kgWavePacket_L2_norm_sq`):**
   Proves `x ↦ f_g(t, x)` lies in `SchwartzMap (Fin 3 → ℝ) ℂ` for every `t : ℝ`, with exact
   time-independent `L²` norm `∫ ‖f_g(t, x)‖² dx = (2π)³ ∫ ‖g(p) / (2 ω_m(p))‖² dp`.
2. **Exact 3D Fourier Inversion (`spatialFourier_kgWavePacket`):**
   `∫ f_g(t, x) e^{-i q·x} dx = (2π)³ e^{-i ω_m(q) t} (2 ω_m(q))⁻¹ g(q)`.
3. **Coordinate Integration by Parts & Uniform Slab Schwartz Bounds
   (`kgWavePacket_coord_mul_ibp`, `kgWavePacket_slab_bound`):**
   Exact identity `Y_{i+1} f_g(Y) = Y₀ f_{v_i g}(Y) + i f_{2 ω ∂_i (g / (2 ω))}(Y)` and uniform
   Schwartz bounds on time slabs `|Y₀| ≤ T`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open MeasureTheory Filter Topology Metric FourierTransform RealInnerProductSpace
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal FourierTransform SchwartzMap

noncomputable section

/-! ### Section 1: 3D Euclidean Fourier Identification, Plancherel `L²`, and Fourier Inversion -/

/-- Continuous linear equivalence `(Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def euc3Equiv : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv

@[simp] lemma euc3Equiv_ofLp (x : Fin 3 → ℝ) (i : Fin 3) : (euc3Equiv x).ofLp i = x i := rfl
@[simp] lemma euc3Equiv_symm_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    euc3Equiv.symm y i = y.ofLp i := rfl

lemma measurePreserving_euc3Equiv :
    MeasurePreserving euc3Equiv
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm

lemma measurePreserving_euc3Equiv_symm :
    MeasurePreserving euc3Equiv.symm
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (volume : Measure (Fin 3 → ℝ)) :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)

/-- Time-evolved momentum integrand `p ↦ e^{-i ω_m(p) t} (2 ω_m(p))⁻¹ g(p)` in `𝓢(ℝ³, ℂ)`. -/
def evolvedMomSchwartz {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (t : ℝ) :
    SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
  HasCompactSupport.toSchwartzMap
    (f := fun p : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (-I * ((omegaMass m (euc3Equiv.symm p) * t : ℝ) : ℂ)) *
        (g.divTwoOmega hm).fn (euc3Equiv.symm p))
    (((g.divTwoOmega hm).compact.comp_homeomorph euc3Equiv.symm.toHomeomorph).mul_left)
    ((Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_omegaMass hm).comp euc3Equiv.symm.contDiff).mul contDiff_const)))).mul
      ((g.divTwoOmega hm).smooth.comp euc3Equiv.symm.contDiff))

lemma kgWavePacket_eq_fourier {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (t : ℝ) (x : Fin 3 → ℝ) :
    kgWavePacket hm g (mkMomentum t x) =
      (𝓕 (evolvedMomSchwartz hm g t)) ((-(2 * Real.pi)⁻¹) • euc3Equiv x) := by
  rw [kgWavePacket_eq_lebesgue, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hemb := euc3Equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← measurePreserving_euc3Equiv.integral_comp hemb]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change _ = Real.fourierChar (-inner ℝ (euc3Equiv p) ((-(2 * Real.pi)⁻¹) • euc3Equiv x)) •
    (Complex.exp (-I * ((omegaMass m (euc3Equiv.symm (euc3Equiv p)) * t : ℝ) : ℂ)) *
      (g.divTwoOmega hm).fn (euc3Equiv.symm (euc3Equiv p)))
  rw [ContinuousLinearEquiv.symm_apply_apply, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hinner : inner ℝ (euc3Equiv p) ((-(2 * Real.pi)⁻¹) • euc3Equiv x) =
      (-(2 * Real.pi)⁻¹) * (p 0 * x 0 + p 1 * x 1 + p 2 * x 2) := by
    rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [euc3Equiv_ofLp, RCLike.inner_apply, conj_trivial]; ring
  rw [hinner]
  have hcancel : 2 * Real.pi * -(-(2 * Real.pi)⁻¹ * (p 0 * x 0 + p 1 * x 1 + p 2 * x 2)) =
      p 0 * x 0 + p 1 * x 1 + p 2 * x 2 := by field_simp [hpi]
  have hdot : minkDot (onShellFourMom hm p) (mkMomentum t x) =
      omegaMass m p * t - (p 0 * x 0 + p 1 * x 1 + p 2 * x 2) := by
    unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
      onShellFourMom_three, mkMomentum, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; ring
  change Complex.exp (-I * (minkDot (onShellFourMom hm p) (mkMomentum t x) : ℂ)) * (g.divTwoOmega hm).fn p = _
  rw [hdot, show (2 * Real.pi * -(-(2 * Real.pi)⁻¹ * (p 0 * x 0 + p 1 * x 1 + p 2 * x 2)) : ℝ) =
    p 0 * x 0 + p 1 * x 1 + p 2 * x 2 from hcancel]
  congr 2; push_cast; ring

/-- Fixed-time spatial slice `x ↦ f_g(t, x)` as a 3D Schwartz function `𝓢(ℝ³, ℂ)`. -/
def kgWavePacketSlice {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (t : ℝ) :
    SchwartzMap (Fin 3 → ℝ) ℂ :=
  let c : ℝ := -(2 * Real.pi)⁻¹
  let hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  let S : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    euc3Equiv.trans (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => c • v
        invFun := fun v => c⁻¹ • v
        map_add' := fun x y => smul_add c x y
        map_smul' := fun r x => smul_comm c r x
        left_inv := fun v => by simp [smul_smul, hc]
        right_inv := fun v => by simp [smul_smul, hc] })
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ S (𝓕 (evolvedMomSchwartz hm g t))

lemma kgWavePacketSlice_apply {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (t : ℝ) (x : Fin 3 → ℝ) :
    kgWavePacketSlice hm g t x = kgWavePacket hm g (mkMomentum t x) := by
  rw [kgWavePacket_eq_fourier]; rfl

private lemma integral_comp_neg_smul_euc3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ y : EuclideanSpace ℝ (Fin 3), f ((-c) • y) = (c ^ 3)⁻¹ • ∫ z : EuclideanSpace ℝ (Fin 3), f z := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin 3) => f ((-c) • y)) = fun y => f (c • (-y)) :=
    funext fun y => by rw [smul_neg, neg_smul]
  rw [h1, MeasureTheory.integral_neg_eq_self (fun y => f (c • y))]
  have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (hR := hc.le) f c
  simpa [finrank_euclideanSpace_fin] using hsc

/-- **Exact 3D Plancherel `L²` Conservation:**
`∫_{ℝ³} ‖f_g(t, x)‖² dx = (2π)³ ∫_{ℝ³} ‖g(p) / (2 ω_m(p))‖² dp`, strictly independent of `t`. -/
theorem kgWavePacket_L2_norm_sq {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (t : ℝ) :
    ∫ x : Fin 3 → ℝ, ‖kgWavePacket hm g (mkMomentum t x)‖ ^ 2 =
      (2 * Real.pi) ^ 3 * ∫ p : Fin 3 → ℝ, ‖(g.divTwoOmega hm).fn p‖ ^ 2 := by
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  set φ := evolvedMomSchwartz hm g t
  have hscale : ∫ x : Fin 3 → ℝ, ‖kgWavePacket hm g (mkMomentum t x)‖ ^ 2 =
      (2 * Real.pi) ^ 3 * ∫ y : EuclideanSpace ℝ (Fin 3), ‖(𝓕 φ) y‖ ^ 2 := by
    simp_rw [kgWavePacket_eq_fourier]
    have hemb_symm := euc3Equiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← measurePreserving_euc3Equiv_symm.integral_comp hemb_symm]
    have hsimp : (fun y : EuclideanSpace ℝ (Fin 3) =>
        ‖(𝓕 φ) ((-(2 * Real.pi)⁻¹) • euc3Equiv (euc3Equiv.symm y))‖ ^ 2) =
        fun y => ‖(𝓕 φ) ((-(2 * Real.pi)⁻¹) • y)‖ ^ 2 :=
      funext fun y => by rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hsimp]
    have hsc := integral_comp_neg_smul_euc3 (inv_pos.mpr hpi) (fun z => ‖(𝓕 φ) z‖ ^ 2)
    rw [hsc, inv_pow, inv_inv, smul_eq_mul]
  rw [hscale]; congr 1
  have hpl : ∫ y : EuclideanSpace ℝ (Fin 3), ‖(𝓕 φ) y‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin 3), ‖φ p‖ ^ 2 := by
    have hnorm_eq : ‖(𝓕 φ).toLp 2 volume‖ = ‖φ.toLp 2 volume‖ := by
      have h1 : (𝓕 φ).toLp 2 volume = Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ (φ.toLp 2 volume) :=
        (SchwartzMap.toLp_fourier_eq φ).symm
      rw [h1, (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ).norm_map]
    have hnorm_sq (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
        ‖ψ.toLp 2 volume‖ ^ 2 = ∫ p : EuclideanSpace ℝ (Fin 3), ‖ψ p‖ ^ 2 := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (ψ.toLp 2 volume) (ψ.toLp 2 volume))
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
      rw [show ‖ψ.toLp 2 volume‖ ^ 2 = ∫ p, ‖(ψ.toLp 2 volume) p‖ ^ 2 by simpa only [inner_self_eq_norm_sq] using hi]
      exact integral_congr_ae ((ψ.coeFn_toLp 2 volume).mono fun p hp => by
        change ‖(ψ.toLp 2 volume) p‖ ^ 2 = ‖ψ p‖ ^ 2; rw [hp])
    rw [← hnorm_sq, ← hnorm_sq, hnorm_eq]
  rw [hpl]
  have hemb := euc3Equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← measurePreserving_euc3Equiv.integral_comp hemb]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change ‖Complex.exp (-I * ((omegaMass m (euc3Equiv.symm (euc3Equiv p)) * t : ℝ) : ℂ)) *
      (g.divTwoOmega hm).fn (euc3Equiv.symm (euc3Equiv p))‖ ^ 2 = _
  rw [ContinuousLinearEquiv.symm_apply_apply, norm_mul,
    show -I * ((omegaMass m p * t : ℝ) : ℂ) = ((-(omegaMass m p * t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Exact 3D Spatial Fourier Inversion of `kgWavePacket`:**
`∫_{ℝ³} f_g(t, x) e^{-i q · x} dx = (2π)³ e^{-i ω_m(q) t} (2 ω_m(q))⁻¹ g(q)`. -/
theorem spatialFourier_kgWavePacket {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (t : ℝ)
    (q : Fin 3 → ℝ) :
    ∫ x : Fin 3 → ℝ, kgWavePacket hm g (mkMomentum t x) *
        Complex.exp (-I * ((q 0 * x 0 + q 1 * x 1 + q 2 * x 2 : ℝ) : ℂ)) =
      ((2 * Real.pi) ^ 3 : ℂ) * Complex.exp (-I * ((omegaMass m q * t : ℝ) : ℂ)) *
        (g.divTwoOmega hm).fn q := by
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  set φ := evolvedMomSchwartz hm g t
  simp_rw [kgWavePacket_eq_fourier]
  have hemb_symm := euc3Equiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← measurePreserving_euc3Equiv_symm.integral_comp hemb_symm]
  have hrewrite : (fun y : EuclideanSpace ℝ (Fin 3) =>
      (𝓕 φ) ((-(2 * Real.pi)⁻¹) • euc3Equiv (euc3Equiv.symm y)) *
        Complex.exp (-I * ((q 0 * euc3Equiv.symm y 0 + q 1 * euc3Equiv.symm y 1 +
          q 2 * euc3Equiv.symm y 2 : ℝ) : ℂ))) =
      fun y => Real.fourierChar (inner ℝ ((-(2 * Real.pi)⁻¹) • y) (euc3Equiv q)) •
        (𝓕 φ) ((-(2 * Real.pi)⁻¹) • y) := by
    funext y
    rw [ContinuousLinearEquiv.apply_symm_apply, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul, mul_comm]
    congr 2
    have hinner : inner ℝ ((-(2 * Real.pi)⁻¹) • y) (euc3Equiv q) =
        (-(2 * Real.pi)⁻¹) * (q 0 * euc3Equiv.symm y 0 + q 1 * euc3Equiv.symm y 1 + q 2 * euc3Equiv.symm y 2) := by
      rw [inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [euc3Equiv_ofLp, euc3Equiv_symm_apply, RCLike.inner_apply, conj_trivial]
    rw [hinner]
    have hcancel : 2 * Real.pi * (-(2 * Real.pi)⁻¹ *
        (q 0 * euc3Equiv.symm y 0 + q 1 * euc3Equiv.symm y 1 + q 2 * euc3Equiv.symm y 2)) =
        -(q 0 * euc3Equiv.symm y 0 + q 1 * euc3Equiv.symm y 1 + q 2 * euc3Equiv.symm y 2) := by
      field_simp [hpi.ne']
    rw [show (2 * Real.pi * (-(2 * Real.pi)⁻¹ *
        (q 0 * euc3Equiv.symm y 0 + q 1 * euc3Equiv.symm y 1 + q 2 * euc3Equiv.symm y 2)) : ℝ) =
      -(q 0 * euc3Equiv.symm y 0 + q 1 * euc3Equiv.symm y 1 + q 2 * euc3Equiv.symm y 2) from hcancel]
    simp only [Complex.ofReal_neg, neg_mul, mul_comm I]
  rw [hrewrite]
  have hsc := integral_comp_neg_smul_euc3 (inv_pos.mpr hpi)
      (fun z : EuclideanSpace ℝ (Fin 3) => Real.fourierChar (inner ℝ z (euc3Equiv q)) • (𝓕 φ) z)
  rw [hsc, inv_pow, inv_inv, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hinv : ∫ z : EuclideanSpace ℝ (Fin 3), Real.fourierChar (inner ℝ z (euc3Equiv q)) • (𝓕 φ) z =
      φ (euc3Equiv q) := by
    have h1 : (𝓕⁻ (𝓕 φ)) (euc3Equiv q) = φ (euc3Equiv q) :=
      congr_fun (congr_arg DFunLike.coe (FourierTransform.fourierInv_fourier_eq φ)) (euc3Equiv q)
    rwa [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h1
  rw [hinv]
  change ((2 * Real.pi) ^ 3 : ℂ) * (Complex.exp (-I * ((omegaMass m (euc3Equiv.symm (euc3Equiv q)) * t : ℝ) : ℂ)) *
      (g.divTwoOmega hm).fn (euc3Equiv.symm (euc3Equiv q))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]; ring

/-! ### Section 2: Spatial Integration by Parts & Uniform Slab Schwartz Bounds -/

/-- Derivative profile `p ↦ (2 ω_m(p)) ∂_{p_i} (g(p) / (2 ω_m(p)))` in `MomProfile3D`. -/
def MomProfile3D.velDeriv {m : ℝ} (hm : 0 < m) (i : Fin 3) (g : MomProfile3D) : MomProfile3D :=
  MomProfile3D.mulTwoOmega hm
    { fn := fun p => fderiv ℝ (g.divTwoOmega hm).fn p (Pi.single i 1)
      smooth := (ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))).contDiff.comp
        ((g.divTwoOmega hm).smooth.fderiv_right (by simp))
      compact := HasCompactSupport.of_support_subset_isCompact (g.divTwoOmega hm).compact fun p hp => by
        by_contra hnot
        have hev : (g.divTwoOmega hm).fn =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        exact hp (show fderiv ℝ (g.divTwoOmega hm).fn p (Pi.single i 1) = 0 by
          rw [hev.fderiv_eq]; simp) }

/-- Velocity-multiplied profile `p ↦ v_i(p) g(p)` in `MomProfile3D`. -/
def MomProfile3D.mulVel {m : ℝ} (hm : 0 < m) (i : Fin 3) (g : MomProfile3D) : MomProfile3D :=
  g.mulSmooth (fun p => ((massVelocity hm p i : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp
        (contDiff_massVelocity hm)))

/-- **Exact Spatial Multiplication Integration-by-Parts Identity:**
`Y_{i+1} f_g(Y) = Y₀ f_{v_i g}(Y) + i f_{2 ω ∂_{p_i} (g / (2 ω))}(Y)`. -/
theorem kgWavePacket_coord_mul_ibp {m : ℝ} (hm : 0 < m) (i : Fin 3) (g : MomProfile3D)
    (Y : Momentum) :
    (Y i.succ : ℂ) * kgWavePacket hm g Y =
      (Y 0 : ℂ) * kgWavePacket hm (g.mulVel hm i) Y +
      I * kgWavePacket hm (g.velDeriv hm i) Y := by
  rw [kgWavePacket_eq_lebesgue, kgWavePacket_eq_lebesgue, kgWavePacket_eq_lebesgue]
  let h := g.divTwoOmega hm
  have hmul_eq (p : Fin 3 → ℝ) : ((g.mulVel hm i).divTwoOmega hm).fn p =
      ((massVelocity hm p i : ℝ) : ℂ) * h.fn p := by
    simp only [h, MomProfile3D.divTwoOmega, MomProfile3D.mulVel, MomProfile3D.mulSmooth]; ring
  have hder_eq (p : Fin 3 → ℝ) : ((g.velDeriv hm i).divTwoOmega hm).fn p =
      fderiv ℝ h.fn p (Pi.single i 1) := by
    simp only [h, MomProfile3D.divTwoOmega, MomProfile3D.velDeriv, MomProfile3D.mulTwoOmega, MomProfile3D.mulSmooth]
    rw [Complex.ofReal_inv]
    have hne : ((2 * omegaMass m p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos two_pos (massShellEnergy_pos hm p)).ne'
    field_simp [hne]
  simp_rw [hmul_eq, hder_eq, ← integral_const_mul]
  have hcomb (p : Fin 3 → ℝ) :
      (Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p) -
        (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) *
          (((massVelocity hm p i : ℝ) : ℂ) * h.fn p)) -
        I * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) *
          fderiv ℝ h.fn p (Pi.single i 1)) =
      (-I) * deriv (fun s : ℝ => Complex.exp (-I * (minkDot (onShellFourMom hm (Function.update p i s)) Y : ℂ)) *
        h.fn (Function.update p i s)) (p i) := by
    let γ : ℝ → (Fin 3 → ℝ) := Function.update p i
    have hγ : HasDerivAt γ (Pi.single i (1 : ℝ)) (p i) := hasDerivAt_pi.mpr fun j => by
      by_cases hj : j = i
      · subst hj
        have hfun : (fun x : ℝ => γ x j) = fun x => x := funext fun x => Function.update_self j x p
        rw [hfun, Pi.single_eq_same]; exact hasDerivAt_id (p j)
      · have hfun : (fun x : ℝ => γ x j) = fun _ => p j := funext fun x => Function.update_of_ne hj x p
        rw [hfun, Pi.single_eq_of_ne hj]; exact hasDerivAt_const (p i) (p j)
    have hγ_self : γ (p i) = p := Function.update_eq_self i p
    have hω : HasDerivAt (fun s => omegaMass m (γ s)) (massVelocity hm p i) (p i) := by
      have hsq : HasDerivAt (fun s => m ^ 2 + ∑ j : Fin 3, (γ s j) ^ 2) (2 * p i) (p i) := by
        have hsum : HasDerivAt (fun s => ∑ j : Fin 3, (γ s j) ^ 2) (2 * p i) (p i) := by
          have h1 := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j s => (γ s j) ^ 2)
            (A' := fun j => 2 * p j * (if j = i then (1 : ℝ) else 0)) (x := p i) fun j _ => by
              have hcoord := hasDerivAt_pi.mp hγ j
              have hp2 := hcoord.fun_mul hcoord
              have hsq_fn : (fun s => γ s j * γ s j) = fun s => (γ s j) ^ 2 := funext fun s => (sq _).symm
              rw [hsq_fn, hγ_self] at hp2
              have hd_eq : Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) j * p j +
                  p j * Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) j =
                  2 * p j * (if j = i then 1 else 0) := by
                rw [Pi.single_apply]; split_ifs <;> ring
              rwa [hd_eq] at hp2
          have hval : (∑ j : Fin 3, 2 * p j * (if j = i then (1 : ℝ) else 0)) = 2 * p i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji]
            · intro h0; exact absurd (Finset.mem_univ i) h0
          rwa [hval] at h1
        simpa using (hasDerivAt_const (p i) (m ^ 2)).fun_add hsum
      have hne0 : m ^ 2 + ∑ j : Fin 3, (γ (p i) j) ^ 2 ≠ 0 := by
        rw [hγ_self]; exact (massShellEnergy_sq_arg_pos hm p).ne'
      have hres := hsq.sqrt hne0
      have hval : 2 * p i / (2 * Real.sqrt (m ^ 2 + ∑ j : Fin 3, (γ (p i) j) ^ 2)) = massVelocity hm p i := by
        rw [hγ_self]; unfold massVelocity; simp only [Pi.smul_apply, smul_eq_mul]
        have hpos : omegaMass m p ≠ 0 := (massShellEnergy_pos hm p).ne'
        change 2 * p i / (2 * omegaMass m p) = (omegaMass m p)⁻¹ * p i
        field_simp [hpos]
      rwa [hval] at hres
    have hdot_d : HasDerivAt (fun s => minkDot (onShellFourMom hm (γ s)) Y)
        (massVelocity hm p i * Y 0 - Y i.succ) (p i) := by
      have h0 := hω.mul_const (Y 0)
      have hk (j : Fin 3) : HasDerivAt (fun s => γ s j * Y j.succ)
          ((if j = i then (1 : ℝ) else 0) * Y j.succ) (p i) := by
        simpa [Pi.single_apply] using (hasDerivAt_pi.mp hγ j).mul_const (Y j.succ)
      have htot := ((h0.fun_sub (hk 0)).fun_sub (hk 1)).fun_sub (hk 2)
      have hfn_eq : (fun s => omegaMass m (γ s) * Y 0 - γ s 0 * Y (Fin.succ 0) -
          γ s 1 * Y (Fin.succ 1) - γ s 2 * Y (Fin.succ 2)) =
          fun s => minkDot (onShellFourMom hm (γ s)) Y := funext fun s => by
        unfold minkDot; simp [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
      have hder_eq : massVelocity hm p i * Y 0 - (if (0 : Fin 3) = i then 1 else 0) * Y (Fin.succ 0) -
          (if (1 : Fin 3) = i then 1 else 0) * Y (Fin.succ 1) - (if (2 : Fin 3) = i then 1 else 0) * Y (Fin.succ 2) =
          massVelocity hm p i * Y 0 - Y i.succ := by
        fin_cases i <;> simp
      rwa [hfn_eq, hder_eq] at htot
    have hexp_d : HasDerivAt (fun s => Complex.exp (-I * (minkDot (onShellFourMom hm (γ s)) Y : ℂ)))
        (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) *
          (-I * ((massVelocity hm p i * Y 0 - Y i.succ : ℝ) : ℂ))) (p i) := by
      simpa [hγ_self] using ((hdot_d.ofReal_comp).const_mul (-I)).cexp
    have hh_d : HasDerivAt (fun s => h.fn (γ s)) (fderiv ℝ h.fn p (Pi.single i 1)) (p i) := by
      have hf : HasFDerivAt h.fn (fderiv ℝ h.fn p) (γ (p i)) := by
        rw [hγ_self]; exact (h.smooth.differentiable (by simp) p).hasFDerivAt
      exact hf.comp_hasDerivAt (p i) hγ
    rw [(hexp_d.fun_mul hh_d).deriv, hγ_self]
    push_cast; linear_combination
      -(Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p *
        ((massVelocity hm p i : ℂ) * (Y 0 : ℂ) - (Y i.succ : ℂ)) * Complex.I_sq)
  have hexp_c : Continuous fun p : Fin 3 → ℝ => Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) := by
    have hc (μ : Fin 4) := (continuous_apply μ).comp (continuous_onShellFourMom hm)
    unfold minkDot
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((((hc 0 |>.mul continuous_const).sub (hc 1 |>.mul continuous_const)).sub
        (hc 2 |>.mul continuous_const)).sub (hc 3 |>.mul continuous_const))))
  have hfd_comp : HasCompactSupport fun p => fderiv ℝ h.fn p (Pi.single i 1) :=
    HasCompactSupport.of_support_subset_isCompact h.compact fun p hp => by
      by_contra hnot
      have hev : h.fn =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hp (show fderiv ℝ h.fn p (Pi.single i 1) = 0 by rw [hev.fderiv_eq]; simp)
  have hfd_c : Continuous fun p : Fin 3 → ℝ => fderiv ℝ h.fn p (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)) :=
    ((ContinuousLinearMap.apply ℝ ℂ (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ))).contDiff.comp
      (h.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
  have hzero : ∫ p : Fin 3 → ℝ, deriv (fun s : ℝ =>
      Complex.exp (-I * (minkDot (onShellFourMom hm (Function.update p i s)) Y : ℂ)) *
        h.fn (Function.update p i s)) (p i) = 0 := by
    let F : (Fin 3 → ℝ) → ℂ := fun p =>
      deriv (fun s : ℝ => Complex.exp (-I * (minkDot (onShellFourMom hm (Function.update p i s)) Y : ℂ)) *
        h.fn (Function.update p i s)) (p i)
    have hF_eq : F = fun p => I * ((Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p) -
        (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * (((massVelocity hm p i : ℝ) : ℂ) * h.fn p)) -
        I * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * fderiv ℝ h.fn p (Pi.single i 1))) := by
      funext p
      linear_combination -I * hcomb p + F p * Complex.I_sq
    have hF_int : Integrable F volume := by
      rw [hF_eq]
      have hvel_c : Continuous fun p => ((massVelocity hm p i : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((continuous_apply i).comp (contDiff_massVelocity hm).continuous)
      exact (continuous_const.mul (((continuous_const.mul (hexp_c.mul h.smooth.continuous)).sub
        (continuous_const.mul (hexp_c.mul (hvel_c.mul h.smooth.continuous)))).sub
        (continuous_const.mul (hexp_c.mul hfd_c)))).integrable_of_hasCompactSupport
          (((h.compact.mul_left.mul_left).sub (h.compact.mul_left.mul_left.mul_left)).sub
            (hfd_comp.mul_left.mul_left)).mul_left
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    rw [← hmp.symm.integral_comp' (g := F)]
    have hcomp_int : Integrable (fun q : ℝ × (Fin 2 → ℝ) =>
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hmp.symm.integrable_comp_of_integrable hF_int
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hcomp_int]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
    let ins : ℝ → (Fin 3 → ℝ) := fun s => i.insertNth (α := fun _ : Fin 3 => ℝ) s y
    let u : ℝ → ℂ := fun s =>
      Complex.exp (-I * (minkDot (onShellFourMom hm (ins s)) Y : ℂ)) * h.fn (ins s)
    have hins_eq (s : ℝ) : ins s = ins 0 + s • Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) := by
      ext j; simp only [ins, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp
    have hu_eq : (fun s : ℝ => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm (s, y))) = deriv u := by
      funext s; simp only [F, u, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hupd (r : ℝ) : Function.update ((Fin.insertNthEquiv (fun _ : Fin 3 => ℝ) i) (s, y)) i r = ins r := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [ins]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [ins]
      have heval : (Fin.insertNthEquiv (fun _ : Fin 3 => ℝ) i) (s, y) i = s := by simp
      rw [heval]; congr 1; funext r; rw [hupd r]
    rw [hu_eq]
    have hins : ContDiff ℝ (⊤ : ℕ∞) ins := by
      have heq : ins = fun s => ins 0 + s • Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) := funext hins_eq
      rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u := by
      have hc (μ : Fin 4) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
        ((contDiff_onShellFourMom hm).comp hins)
      have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun s => minkDot (onShellFourMom hm (ins s)) Y) :=
        ((((hc 0).mul contDiff_const).sub ((hc 1).mul contDiff_const)).sub
          ((hc 2).mul contDiff_const)).sub ((hc 3).mul contDiff_const)
      exact (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdot))).mul
        (h.smooth.comp hins)
    obtain ⟨R, hR⟩ := h.compact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    have hu_zero : ∀ s : ℝ, R < |s| → u s = 0 := fun s hs => by
      have hnot : ins s ∉ tsupport h.fn := fun hm' => by
        have hnorm : ‖ins s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm'
        have hs_le : |s| ≤ R := by
          simpa [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] using (norm_le_pi_norm (ins s) i).trans hnorm
        linarith
      simp [u, image_eq_zero_of_notMem_tsupport hnot]
    have hu_comp : HasCompactSupport u :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0)) (b := max R 0)) fun s hs => by
        by_contra hnot
        have hgt : max R 0 < |s| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith
          · rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith
        exact hs (hu_zero s (lt_of_le_of_lt (le_max_left R 0) hgt))
    have hI := integral_of_hasDerivAt_of_tendsto (fun s => (hu_sm.differentiable (by simp) s).hasDerivAt)
      ((hu_sm.continuous_deriv (by simp)).integrable_of_hasCompactSupport hu_comp.deriv)
      (tendsto_const_nhds.congr' <| Filter.eventually_atBot.mpr ⟨-(max R 0 + 1), fun s hs =>
        (hu_zero s (by rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm⟩)
      (tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨max R 0 + 1, fun s hs =>
        (hu_zero s (by rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm⟩)
    simpa using hI
  have hint1 : Integrable (fun p => (Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p)) volume :=
    ((hexp_c.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left).const_mul _
  have hint2 : Integrable (fun p => (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) *
      (((massVelocity hm p i : ℝ) : ℂ) * h.fn p))) volume :=
    ((hexp_c.mul ((Complex.continuous_ofReal.comp ((continuous_apply i).comp (contDiff_massVelocity hm).continuous)).mul
      h.smooth.continuous)).integrable_of_hasCompactSupport h.compact.mul_left.mul_left).const_mul _
  have hint3 : Integrable (fun p => I * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) *
      fderiv ℝ h.fn p (Pi.single i 1))) volume :=
    ((hexp_c.mul hfd_c).integrable_of_hasCompactSupport hfd_comp.mul_left).const_mul _
  have hsub0 : (∫ p, (Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p)) -
      (∫ p, (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * (((massVelocity hm p i : ℝ) : ℂ) * h.fn p))) -
      (∫ p, I * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * fderiv ℝ h.fn p (Pi.single i 1))) = 0 := by
    have h12 : (∫ p, (Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p)) -
        (∫ p, (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * (((massVelocity hm p i : ℝ) : ℂ) * h.fn p))) =
        ∫ p, ((Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p) -
          (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * (((massVelocity hm p i : ℝ) : ℂ) * h.fn p))) :=
      (integral_sub hint1 hint2).symm
    have h123 : (∫ p, ((Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p) -
          (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * (((massVelocity hm p i : ℝ) : ℂ) * h.fn p)))) -
        (∫ p, I * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * fderiv ℝ h.fn p (Pi.single i 1))) =
        ∫ p, ((Y i.succ : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p) -
          (Y 0 : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * (((massVelocity hm p i : ℝ) : ℂ) * h.fn p)) -
          I * (Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * fderiv ℝ h.fn p (Pi.single i 1))) :=
      (integral_sub (hint1.sub hint2) hint3).symm
    rw [h12, h123, integral_congr_ae (ae_of_all _ hcomb), integral_const_mul, hzero, mul_zero]
  exact sub_eq_zero.mp (by linear_combination hsub0)

/-- Uniform Schwartz derivative bound on any time slab `|Y 0| ≤ T`. -/
theorem kgWavePacket_slab_bound {m : ℝ} (hm : 0 < m) (g : MomProfile3D) {T : ℝ} (hT : 0 ≤ T)
    (k n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : Momentum, |Y 0| ≤ T →
      ‖Y‖ ^ k * ‖iteratedFDeriv ℝ n (kgWavePacket hm g) Y‖ ≤ M := by
  have hpoly : ∀ (k' : ℕ) (g' : MomProfile3D),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : Momentum, |Y 0| ≤ T → ‖Y‖ ^ k' * ‖kgWavePacket hm g' Y‖ ≤ M := by
    intro k'; induction k' with
    | zero =>
      intro g'
      have hint : Integrable (fun p : Fin 3 → ℝ => ‖(g'.divTwoOmega hm).fn p‖) volume :=
        (g'.divTwoOmega hm).smooth.continuous.norm.integrable_of_hasCompactSupport (g'.divTwoOmega hm).compact.norm
      refine ⟨∫ p, ‖(g'.divTwoOmega hm).fn p‖, integral_nonneg fun _ => norm_nonneg _, fun Y _ => ?_⟩
      rw [pow_zero, one_mul, kgWavePacket_eq_lebesgue]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint
        (ae_of_all _ fun p => ?_))
      change ‖Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * (g'.divTwoOmega hm).fn p‖ ≤
        ‖(g'.divTwoOmega hm).fn p‖
      rw [norm_mul, show -I * (minkDot (onShellFourMom hm p) Y : ℂ) =
        ((-minkDot (onShellFourMom hm p) Y : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    | succ k' ih =>
      intro g'
      obtain ⟨M₀, hM₀_nn, hM₀⟩ := ih g'
      have hMi : ∀ i : Fin 3, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ Y : Momentum, |Y 0| ≤ T →
          ‖Y‖ ^ k' * ‖(Y i.succ : ℂ) * kgWavePacket hm g' Y‖ ≤ Mi := fun i => by
        obtain ⟨Ma, hMa_nn, hMa⟩ := ih (g'.mulVel hm i)
        obtain ⟨Mb, hMb_nn, hMb⟩ := ih (g'.velDeriv hm i)
        refine ⟨T * Ma + Mb, by positivity, fun Y hY => ?_⟩
        rw [kgWavePacket_coord_mul_ibp hm i g' Y]
        calc ‖Y‖ ^ k' * ‖_ + _‖
            ≤ ‖Y‖ ^ k' * (‖(Y 0 : ℂ)‖ * ‖kgWavePacket hm (g'.mulVel hm i) Y‖ +
                ‖I‖ * ‖kgWavePacket hm (g'.velDeriv hm i) Y‖) :=
              mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le))
                (pow_nonneg (norm_nonneg Y) k')
          _ = |Y 0| * (‖Y‖ ^ k' * ‖kgWavePacket hm (g'.mulVel hm i) Y‖) +
                (‖Y‖ ^ k' * ‖kgWavePacket hm (g'.velDeriv hm i) Y‖) := by
              rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]; ring
          _ ≤ T * Ma + Mb := add_le_add (mul_le_mul hY (hMa Y hY) (by positivity) hT) (hMb Y hY)
      choose Mi hMi_nn hMi using hMi
      refine ⟨T * M₀ + ∑ i : Fin 3, Mi i,
        add_nonneg (mul_nonneg hT hM₀_nn) (Finset.sum_nonneg fun i _ => hMi_nn i), fun Y hY => ?_⟩
      have hnormY : ‖Y‖ ≤ |Y 0| + ∑ i : Fin 3, |Y i.succ| := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro μ
        rw [Real.norm_eq_abs, Fin.sum_univ_three]
        fin_cases μ
        · exact le_add_of_nonneg_right (by positivity)
        · change |Y (Fin.succ 0)| ≤ _; linarith [abs_nonneg (Y 0), abs_nonneg (Y (Fin.succ 1)), abs_nonneg (Y (Fin.succ 2))]
        · change |Y (Fin.succ 1)| ≤ _; linarith [abs_nonneg (Y 0), abs_nonneg (Y (Fin.succ 0)), abs_nonneg (Y (Fin.succ 2))]
        · change |Y (Fin.succ 2)| ≤ _; linarith [abs_nonneg (Y 0), abs_nonneg (Y (Fin.succ 0)), abs_nonneg (Y (Fin.succ 1))]
      calc ‖Y‖ ^ (k' + 1) * ‖kgWavePacket hm g' Y‖
          = ‖Y‖ * (‖Y‖ ^ k' * ‖kgWavePacket hm g' Y‖) := by rw [pow_succ']; ring
        _ ≤ (|Y 0| + ∑ i : Fin 3, |Y i.succ|) * (‖Y‖ ^ k' * ‖kgWavePacket hm g' Y‖) :=
            mul_le_mul_of_nonneg_right hnormY (by positivity)
        _ = |Y 0| * (‖Y‖ ^ k' * ‖kgWavePacket hm g' Y‖) +
            ∑ i : Fin 3, ‖Y‖ ^ k' * ‖(Y i.succ : ℂ) * kgWavePacket hm g' Y‖ := by
            rw [add_mul, Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ T * M₀ + ∑ i : Fin 3, Mi i :=
            add_le_add (mul_le_mul hY (hM₀ Y hY) (by positivity) hT) (Finset.sum_le_sum fun i _ => hMi i Y hY)
  induction n generalizing g with
  | zero =>
    obtain ⟨M, hM_nn, hM⟩ := hpoly k g
    exact ⟨M, hM_nn, fun Y hY => by rw [norm_iteratedFDeriv_zero]; exact hM Y hY⟩
  | succ n ih =>
    let S : Fin 4 → ℂ →L[ℝ] (Momentum →L[ℝ] ℂ) := fun μ =>
      ContinuousLinearMap.smulRightL ℝ Momentum ℂ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ)
    choose Mμ hMμ_nn hMμ using fun μ : Fin 4 => ih (g.mulCoordMom hm μ)
    refine ⟨∑ μ : Fin 4, ‖S μ‖ * Mμ μ,
      Finset.sum_nonneg fun μ _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg (S μ)) (hMμ_nn μ),
      fun Y hY => ?_⟩
    have hnorm_succ : ‖iteratedFDeriv ℝ (n + 1) (kgWavePacket hm g) Y‖ =
        ‖iteratedFDeriv ℝ n (fderiv ℝ (kgWavePacket hm g)) Y‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        (continuousMultilinearCurryRightEquiv' ℝ n Momentum ℂ).symm.norm_map]
    rw [hnorm_succ]
    have hfderiv_eq : fderiv ℝ (kgWavePacket hm g) =
        ∑ μ : Fin 4, fun Z => S μ (kgWavePacket hm (g.mulCoordMom hm μ) Z) :=
      funext fun Z => by rw [(kgWavePacket_hasFDerivAt hm g Z).fderiv, Finset.sum_apply]; rfl
    have hsum_iter : iteratedFDeriv ℝ n (∑ μ : Fin 4, fun Z => S μ (kgWavePacket hm (g.mulCoordMom hm μ) Z)) Y =
        ∑ μ : Fin 4, iteratedFDeriv ℝ n (fun Z => S μ (kgWavePacket hm (g.mulCoordMom hm μ) Z)) Y :=
      iteratedFDeriv_sum_apply fun μ _ =>
        (((S μ).contDiff.comp (contDiff_kgWavePacket hm _)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [hfderiv_eq, hsum_iter]
    calc ‖Y‖ ^ k * ‖∑ μ : Fin 4, iteratedFDeriv ℝ n (fun Z => S μ (kgWavePacket hm (g.mulCoordMom hm μ) Z)) Y‖
        ≤ ‖Y‖ ^ k * ∑ μ : Fin 4, ‖iteratedFDeriv ℝ n (fun Z => S μ (kgWavePacket hm (g.mulCoordMom hm μ) Z)) Y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg Y) k)
      _ = ∑ μ : Fin 4, ‖Y‖ ^ k * ‖(S μ).compContinuousMultilinearMap (iteratedFDeriv ℝ n (kgWavePacket hm (g.mulCoordMom hm μ)) Y)‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
          change ‖Y‖ ^ k * ‖iteratedFDeriv ℝ n ((⇑(S μ)) ∘ kgWavePacket hm (g.mulCoordMom hm μ)) Y‖ = _
          rw [(S μ).iteratedFDeriv_comp_left
            (((contDiff_kgWavePacket hm _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) le_rfl]
      _ ≤ ∑ μ : Fin 4, ‖S μ‖ * Mμ μ := Finset.sum_le_sum fun μ _ => by
          have h1 := (S μ).norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n (kgWavePacket hm (g.mulCoordMom hm μ)) Y)
          calc ‖Y‖ ^ k * ‖(S μ).compContinuousMultilinearMap _‖
              ≤ ‖S μ‖ * (‖Y‖ ^ k * ‖iteratedFDeriv ℝ n (kgWavePacket hm (g.mulCoordMom hm μ)) Y‖) := by
                have := mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg Y) k); linarith
            _ ≤ ‖S μ‖ * Mμ μ := mul_le_mul_of_nonneg_left (hMμ μ Y hY) (ContinuousLinearMap.opNorm_nonneg (S μ))

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
