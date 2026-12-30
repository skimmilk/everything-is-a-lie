/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarWightmanInstance4D
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth Massive Klein–Gordon Wave Packets, Smoothness, PDE, and Poincaré Covariance

Defines smooth compactly supported 3-momentum profiles `MomProfile3D`, smooth 1D time-smearing
windows `TimeWindow1D`, and positive-frequency 4D massive Klein–Gordon wave packets `kgWavePacket`
(`m > 0`), proving:

1. **Smoothness & Derivative Rule (`kgWavePacket_hasFDerivAt`, `contDiff_kgWavePacket`):**
   `f_g(X) = ∫_{ℝ³} e^{-i p · X} g(p) dμ_m(p)` is `C^∞` on `Momentum = ℝ^{1,3}`.
2. **Massive Klein–Gordon PDE (`kgWavePacket_solves_kleinGordon`):**
   `(∂₀² - ∂₁² - ∂₂² - ∂₃² + m²) f_g(X) = 0` everywhere on `ℝ^{1,3}`.
3. **Poincaré Covariance (`kgWavePacket_poincare_cov`):**
   `f_g(Λ(A)⁻¹(X - a)) = f_{gP · g}(X)` for all `gP = (A, a) ∈ PoincareCover`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Spacetime Coordinates, Momentum Profiles, and Time Windows -/

/-- Combines a time coordinate `t : ℝ` and spatial vector `x : Fin 3 → ℝ` into `Momentum`. -/
def mkMomentum (t : ℝ) (x : Fin 3 → ℝ) : Momentum := ![t, x 0, x 1, x 2]

/-- Extracts the spatial 3-vector `(X 1, X 2, X 3)` of `X : Momentum`. -/
def spatialVec (X : Momentum) : Fin 3 → ℝ := fun i => X i.succ

@[simp] lemma mkMomentum_zero (t : ℝ) (x : Fin 3 → ℝ) : mkMomentum t x 0 = t := rfl
@[simp] lemma mkMomentum_succ (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    mkMomentum t x i.succ = x i := by fin_cases i <;> rfl
@[simp] lemma spatialVec_mkMomentum (t : ℝ) (x : Fin 3 → ℝ) :
    spatialVec (mkMomentum t x) = x := funext fun i => mkMomentum_succ t x i
@[simp] lemma mkMomentum_spatialVec (X : Momentum) :
    mkMomentum (X 0) (spatialVec X) = X := by ext μ; fin_cases μ <;> rfl

/-- Relativistic group velocity `v(p) = p / ω_m(p) ∈ ℝ³` for mass `m > 0`. -/
def massVelocity {m : ℝ} (_hm : 0 < m) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (omegaMass m p)⁻¹ • p

lemma contDiff_omegaMass {m : ℝ} (hm : 0 < m) : ContDiff ℝ (⊤ : ℕ∞) (omegaMass m) :=
  (contDiff_const.add (ContDiff.sum fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).pow 2)).sqrt
    fun p => (massShellEnergy_sq_arg_pos hm p).ne'

lemma contDiff_onShellFourMom {m : ℝ} (hm : 0 < m) : ContDiff ℝ (⊤ : ℕ∞) (onShellFourMom hm) := by
  refine contDiff_pi.mpr fun μ => ?_
  fin_cases μ
  · convert contDiff_omegaMass hm using 1; ext p; exact onShellFourMom_zero hm p
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff

lemma contDiff_boostSpatial {m : ℝ} (hm : 0 < m) (A : SL2C) :
    ContDiff ℝ (⊤ : ℕ∞) (boostSpatial hm A) :=
  contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).contDiff.comp
      ((sl2ActCLE A).contDiff.comp (contDiff_onShellFourMom hm))

lemma contDiff_massVelocity {m : ℝ} (hm : 0 < m) : ContDiff ℝ (⊤ : ℕ∞) (massVelocity hm) :=
  ((contDiff_omegaMass hm).inv fun p => (massShellEnergy_pos hm p).ne').smul contDiff_id

lemma boostSpatial_left_inv {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) :
    boostSpatial hm A (boostSpatial hm A⁻¹ q) = q := by
  unfold boostSpatial
  rw [massShellChart_spatialOfMassShell]
  have h1 : sl2ActMassShell A (sl2ActMassShell A⁻¹ (massShellChart hm q)) = massShellChart hm q := by
    apply Subtype.ext
    change sl2Act A (sl2Act A⁻¹ (massShellChart hm q).1) = (massShellChart hm q).1
    rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
  rw [h1, spatialOfMassShell_massShellChart]

/-- Measurable equivalence `(q ↦ boostSpatial hm A q)` on `ℝ³`. -/
def boostSpatialMeasEquiv {m : ℝ} (hm : 0 < m) (A : SL2C) : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := boostSpatial hm A
      invFun := boostSpatial hm A⁻¹
      left_inv := fun q => by simpa using boostSpatial_left_inv hm A⁻¹ q
      right_inv := boostSpatial_left_inv hm A
      continuous_toFun := (contDiff_boostSpatial hm A).continuous
      continuous_invFun := (contDiff_boostSpatial hm A⁻¹).continuous }

/-- Smooth compactly supported 3-momentum wave-packet profile `g ∈ C_c^∞(ℝ³, ℂ)`. -/
structure MomProfile3D where
  fn : (Fin 3 → ℝ) → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) fn
  compact : HasCompactSupport fn

namespace MomProfile3D

/-- Velocity support `V(g) = { p / ω_m(p) | p ∈ tsupport g } ⊂ B(0, 1)`. -/
def velocitySupport {m : ℝ} (hm : 0 < m) (g : MomProfile3D) : Set (Fin 3 → ℝ) :=
  massVelocity hm '' tsupport g.fn

/-- Pairwise disjoint compact velocity supports `V(g₁) ∩ V(g₂) = ∅`. -/
def DisjointVelocity {m : ℝ} (hm : 0 < m) (g₁ g₂ : MomProfile3D) : Prop :=
  Disjoint (g₁.velocitySupport hm) (g₂.velocitySupport hm)

lemma isCompact_velocitySupport {m : ℝ} (hm : 0 < m) (g : MomProfile3D) :
    IsCompact (g.velocitySupport hm) :=
  g.compact.image (contDiff_massVelocity hm).continuous

/-- Pointwise multiplication by any smooth function `c : (Fin 3 → ℝ) → ℂ`. -/
def mulSmooth (c : (Fin 3 → ℝ) → ℂ) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (g : MomProfile3D) : MomProfile3D where
  fn p := c p * g.fn p
  smooth := hc.mul g.smooth
  compact := g.compact.mul_left

lemma tsupport_mulSmooth_subset (c : (Fin 3 → ℝ) → ℂ) (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (g : MomProfile3D) : tsupport (g.mulSmooth c hc).fn ⊆ tsupport g.fn :=
  tsupport_mul_subset_right

/-- Rescaled profile `p ↦ (2 ω_m(p)) g(p)` used for Lorentz-covariant time smearing. -/
def mulTwoOmega {m : ℝ} (hm : 0 < m) (g : MomProfile3D) : MomProfile3D :=
  g.mulSmooth (fun p => ((2 * omegaMass m p : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_omegaMass hm)))

/-- Divided profile `p ↦ (2 ω_m(p))⁻¹ g(p)` giving the Lebesgue integrand of `kgWavePacket`. -/
def divTwoOmega {m : ℝ} (hm : 0 < m) (g : MomProfile3D) : MomProfile3D :=
  g.mulSmooth (fun p => (((2 * omegaMass m p)⁻¹ : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_omegaMass hm)).inv fun p =>
      (mul_pos two_pos (massShellEnergy_pos hm p)).ne'))

/-- Poincaré action `(gP · g)(q) = e^{i a · (ω_q, q)} g(A⁻¹ · q)` on `MomProfile3D`. -/
def poincareAct {m : ℝ} (hm : 0 < m) (gP : PoincareCover) (g : MomProfile3D) : MomProfile3D where
  fn q := Complex.exp (I * (minkDot gP.trans (onShellFourMom hm q) : ℂ)) *
    g.fn (boostSpatial hm gP.rot⁻¹ q)
  smooth := by
    have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ => minkDot gP.trans (onShellFourMom hm q)) := by
      have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff.comp (contDiff_onShellFourMom hm)
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.comp (contDiff_onShellFourMom hm)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.comp (contDiff_onShellFourMom hm)
      have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (3 : Fin 4)).contDiff.comp (contDiff_onShellFourMom hm)
      unfold minkDot
      exact (((contDiff_const.mul h0).sub (contDiff_const.mul h1)).sub (contDiff_const.mul h2)).sub
        (contDiff_const.mul h3)
    exact (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdot))).mul
      (g.smooth.comp (contDiff_boostSpatial hm gP.rot⁻¹))
  compact := by
    have hcomp_g : HasCompactSupport (fun q : Fin 3 → ℝ => g.fn (boostSpatial hm gP.rot⁻¹ q)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (g.compact.image (contDiff_boostSpatial hm gP.rot).continuous) fun q hq => ?_
      exact ⟨boostSpatial hm gP.rot⁻¹ q, subset_tsupport g.fn hq, boostSpatial_left_inv hm gP.rot q⟩
    exact hcomp_g.mul_left

end MomProfile3D

/-- Smooth compactly supported 1D time-smearing window `χ ∈ C_c^∞(ℝ, ℂ)`. -/
structure TimeWindow1D where
  fn : ℝ → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) fn
  compact : HasCompactSupport fn

/-- Negated derivative window `s ↦ -χ'(s)` appearing in `d/dt χ(x₀ - t) = -χ'(x₀ - t)`. -/
def TimeWindow1D.negDeriv (χ : TimeWindow1D) : TimeWindow1D where
  fn s := -deriv χ.fn s
  smooth := by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => fderiv ℝ χ.fn s (1 : ℝ)) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (χ.smooth.fderiv_right (by simp))
    have heq : deriv χ.fn = fun s : ℝ => fderiv ℝ χ.fn s (1 : ℝ) :=
      funext fun s => by rw [fderiv_eq_smul_deriv, one_smul]
    exact (heq ▸ hfd).neg
  compact := χ.compact.deriv.neg

lemma TimeWindow1D.integral_negDeriv (χ : TimeWindow1D) :
    ∫ s : ℝ, χ.negDeriv.fn s = 0 := by
  have hdiff : ∀ s : ℝ, HasDerivAt χ.fn (deriv χ.fn s) s := fun s =>
    (χ.smooth.differentiable (by simp) s).hasDerivAt
  have hint : Integrable (deriv χ.fn) volume :=
    (χ.smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport χ.compact.deriv
  obtain ⟨R, hR⟩ := χ.compact.isBounded.subset_closedBall (0 : ℝ)
  have hzero_out : ∀ s : ℝ, R < |s| → χ.fn s = 0 := fun s hs =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have hle : |s| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
      linarith
  have h0 : Tendsto χ.fn atTop (𝓝 0) := tendsto_const_nhds.congr' <|
    Filter.eventually_atTop.mpr ⟨max R 0 + 1, fun s hs =>
      (hzero_out s (by rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm⟩
  have h0' : Tendsto χ.fn atBot (𝓝 0) := tendsto_const_nhds.congr' <|
    Filter.eventually_atBot.mpr ⟨-(max R 0 + 1), fun s hs =>
      (hzero_out s (by rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm⟩
  have hI := integral_of_hasDerivAt_of_tendsto hdiff hint h0' h0
  rw [sub_self] at hI
  change ∫ s : ℝ, -deriv χ.fn s = 0
  rw [integral_neg, hI, neg_zero]

private def stdBump1D (s : ℝ) : ℝ := Real.smoothTransition (1 - s ^ 2)

private lemma contDiff_stdBump1D : ContDiff ℝ (⊤ : ℕ∞) stdBump1D :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma hasCompactSupport_stdBump1D : HasCompactSupport stdBump1D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun s hs => by
    constructor <;> by_contra h <;> push Not at h <;>
      exact hs (Real.smoothTransition.zero_of_nonpos (by nlinarith))

private lemma integral_stdBump1D_pos : 0 < ∫ s : ℝ, stdBump1D s :=
  contDiff_stdBump1D.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    hasCompactSupport_stdBump1D (fun s => Real.smoothTransition.nonneg _)
    (by simp [stdBump1D, Real.smoothTransition.one_of_one_le])

/-- Explicit normalized 1D time window `stdTimeWindow` with `∫ s, stdTimeWindow.fn s = 1`. -/
def stdTimeWindow : TimeWindow1D where
  fn s := (((∫ u : ℝ, stdBump1D u)⁻¹ * stdBump1D s : ℝ) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_stdBump1D)
  compact := (hasCompactSupport_stdBump1D.mul_left).comp_left Complex.ofReal_zero

lemma stdTimeWindow_integral : ∫ s : ℝ, stdTimeWindow.fn s = 1 := by
  have hint : Integrable (fun s : ℝ => (∫ u : ℝ, stdBump1D u)⁻¹ * stdBump1D s) volume :=
    (contDiff_stdBump1D.continuous.integrable_of_hasCompactSupport hasCompactSupport_stdBump1D).const_mul _
  have h1 := Complex.ofRealCLM.integral_comp_comm hint
  change ∫ s : ℝ, Complex.ofRealCLM ((∫ u : ℝ, stdBump1D u)⁻¹ * stdBump1D s) = 1
  rw [h1, integral_const_mul, inv_mul_cancel₀ integral_stdBump1D_pos.ne']; simp

/-! ### Section 2: Positive-Frequency Massive Klein–Gordon Wave Packets & PDE -/

/-- Positive-frequency 4D massive Klein–Gordon wave packet
`f_g(X) = ∫_{ℝ³} e^{-i p · X} g(p) d³p / (2 ω_m(p))`. -/
def kgWavePacket {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (X : Momentum) : ℂ :=
  ∫ p : Fin 3 → ℝ, Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p
    ∂(onShellMeasure m)

lemma kgWavePacket_eq_lebesgue {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (X : Momentum) :
    kgWavePacket hm g X =
      ∫ p : Fin 3 → ℝ, Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) *
        (g.divTwoOmega hm).fn p := by
  rw [kgWavePacket, integral_onShellMeasure_eq hm]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [MomProfile3D.divTwoOmega, MomProfile3D.mulSmooth]
  rw [Complex.ofReal_inv]; ring

lemma kgWavePacket_poincare_cov {m : ℝ} (hm : 0 < m) (gP : PoincareCover) (g : MomProfile3D)
    (X : Momentum) :
    kgWavePacket hm g (sl2Act gP.rot⁻¹ (X - gP.trans)) =
      kgWavePacket hm (g.poincareAct hm gP) X := by
  unfold kgWavePacket
  have hmp : MeasurePreserving (boostSpatialMeasEquiv hm gP.rot⁻¹)
      (onShellMeasure m) (onShellMeasure m) := measurePreserving_boostSpatial hm gP.rot⁻¹
  rw [← hmp.integral_comp' (g := fun q => Complex.exp (-I * (minkDot (onShellFourMom hm q)
      (sl2Act gP.rot⁻¹ (X - gP.trans)) : ℂ)) * g.fn q)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change Complex.exp (-I * (minkDot (onShellFourMom hm (boostSpatial hm gP.rot⁻¹ q))
      (sl2Act gP.rot⁻¹ (X - gP.trans)) : ℂ)) * g.fn (boostSpatial hm gP.rot⁻¹ q) = _
  dsimp only [MomProfile3D.poincareAct]
  have hsl : onShellFourMom hm (boostSpatial hm gP.rot⁻¹ q) = sl2Act gP.rot⁻¹ (onShellFourMom hm q) := by
    unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
  have hsub : minkDot (onShellFourMom hm q) (X - gP.trans) =
      minkDot (onShellFourMom hm q) X - minkDot gP.trans (onShellFourMom hm q) := by
    unfold minkDot; simp only [Pi.sub_apply]; ring
  rw [hsl, sl2Act_preserves_minkDot, hsub, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Coordinate-derivative momentum profile `p ↦ (-i η_{μμ} p_μ) g(p)`. -/
def MomProfile3D.mulCoordMom {m : ℝ} (hm : 0 < m) (μ : Fin 4) (g : MomProfile3D) : MomProfile3D :=
  g.mulSmooth (fun p => -I * ((etaDiag μ * onShellFourMom hm p μ : ℝ) : ℂ))
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
        (contDiff_onShellFourMom hm)))))

lemma kgWavePacket_hasFDerivAt {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (X : Momentum) :
    HasFDerivAt (kgWavePacket hm g)
      (∑ μ : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).smulRight
        (kgWavePacket hm (g.mulCoordMom hm μ) X)) X := by
  let h := g.divTwoOmega hm
  let F : Momentum → (Fin 3 → ℝ) → ℂ := fun Y p =>
    Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p
  let F' : Momentum → (Fin 3 → ℝ) → (Momentum →L[ℝ] ℂ) := fun Y p =>
    ∑ μ : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).smulRight
      ((-I * ((etaDiag μ * onShellFourMom hm p μ : ℝ) : ℂ)) *
        Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p)
  have hbound_int : Integrable (fun p : Fin 3 → ℝ => (∑ μ : Fin 4, |onShellFourMom hm p μ|) * ‖h.fn p‖) volume :=
    ((continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp (continuous_onShellFourMom hm)).abs).mul
      h.smooth.continuous.norm).integrable_of_hasCompactSupport h.compact.norm.mul_left
  have hexp_cont (Y : Momentum) : Continuous fun p : Fin 3 → ℝ =>
      Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) := by
    have hc (μ : Fin 4) := (continuous_apply μ).comp (continuous_onShellFourMom hm)
    unfold minkDot
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((((hc 0 |>.mul continuous_const).sub (hc 1 |>.mul continuous_const)).sub
        (hc 2 |>.mul continuous_const)).sub (hc 3 |>.mul continuous_const))))
  have hF_int : ∀ Y : Momentum, Integrable (F Y) volume := fun Y =>
    ((hexp_cont Y).mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left
  have hF'_meas : AEStronglyMeasurable (F' X) volume := by
    refine Continuous.aestronglyMeasurable (continuous_finsetSum _ fun μ _ => ?_)
    let S : ℂ →L[ℝ] (Momentum →L[ℝ] ℂ) :=
      ContinuousLinearMap.smulRightL ℝ Momentum ℂ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ)
    have hμ := (continuous_apply μ).comp (continuous_onShellFourMom hm)
    exact S.continuous.comp (((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul hμ))).mul (hexp_cont X)).mul h.smooth.continuous)
  have hF'_bd : ∀ Y : Momentum, ∀ p : Fin 3 → ℝ, ‖F' Y p‖ ≤ (∑ μ : Fin 4, |onShellFourMom hm p μ|) * ‖h.fn p‖ := by
    intro Y p
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖F' Y p v‖
        ≤ ∑ μ : Fin 4, ‖(v μ : ℝ) • ((-I * ((etaDiag μ * onShellFourMom hm p μ : ℝ) : ℂ)) *
            Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p)‖ := by
          simpa [F'] using norm_sum_le Finset.univ fun μ : Fin 4 =>
            (v μ : ℝ) • ((-I * ((etaDiag μ * onShellFourMom hm p μ : ℝ) : ℂ)) *
              Complex.exp (-I * (minkDot (onShellFourMom hm p) Y : ℂ)) * h.fn p)
      _ ≤ ∑ μ : Fin 4, (|onShellFourMom hm p μ| * ‖h.fn p‖) * ‖v‖ := Finset.sum_le_sum fun μ _ => by
          rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            show |etaDiag μ| = 1 by fin_cases μ <;> simp [etaDiag], one_mul,
            show -I * (minkDot (onShellFourMom hm p) Y : ℂ) = ((-minkDot (onShellFourMom hm p) Y : ℝ) : ℂ) * I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hv : |v μ| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v μ
          have hnn : 0 ≤ |onShellFourMom hm p μ| * ‖h.fn p‖ := by positivity
          calc |v μ| * (|onShellFourMom hm p μ| * ‖h.fn p‖)
              = (|onShellFourMom hm p μ| * ‖h.fn p‖) * |v μ| := mul_comm _ _
            _ ≤ (|onShellFourMom hm p μ| * ‖h.fn p‖) * ‖v‖ := mul_le_mul_of_nonneg_left hv hnn
      _ = (∑ μ : Fin 4, |onShellFourMom hm p μ|) * ‖h.fn p‖ * ‖v‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hF_diff : ∀ (p : Fin 3 → ℝ) (Y : Momentum), HasFDerivAt (fun Z => F Z p) (F' Y p) Y := by
    intro p Y
    let L : Momentum →L[ℝ] ℂ :=
      ∑ μ : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).smulRight
        (-I * ((etaDiag μ * onShellFourMom hm p μ : ℝ) : ℂ))
    have hL_eq : ∀ Z : Momentum, L Z = -I * (minkDot (onShellFourMom hm p) Z : ℂ) := fun Z => by
      have hsum : L Z = ∑ μ : Fin 4, (Z μ : ℝ) • (-I * ((etaDiag μ * onShellFourMom hm p μ : ℝ) : ℂ)) := by
        simp [L]
      rw [hsum, Fin.sum_univ_four]
      simp only [Complex.real_smul, etaDiag, minkDot, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      push_cast; ring
    have hexp : HasFDerivAt (fun Z => Complex.exp (L Z))
        (((Complex.exp (L Y)) • ContinuousLinearMap.id ℝ ℂ).comp L) Y := by
      have hce : HasFDerivAt Complex.exp ((Complex.exp (L Y)) • ContinuousLinearMap.id ℝ ℂ) (L Y) := by
        have h1 := ((Complex.hasDerivAt_exp (L Y)).hasFDerivAt).restrictScalars ℝ
        have hlin : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L Y))).restrictScalars ℝ =
            (Complex.exp (L Y)) • ContinuousLinearMap.id ℝ ℂ := by
          ext z; simp [smul_eq_mul, mul_comm]
        rwa [hlin] at h1
      exact hce.comp Y L.hasFDerivAt
    have hmul := hexp.mul_const (h.fn p)
    have hfn_eq : (fun Z => Complex.exp (L Z) * h.fn p) = (fun Z => F Z p) :=
      funext fun Z => by simp [F, hL_eq]
    have hder_eq : (h.fn p • ((Complex.exp (L Y) • ContinuousLinearMap.id ℝ ℂ).comp L)) = F' Y p := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, F', FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, hL_eq,
        Complex.real_smul, smul_eq_mul]
      rw [Fin.sum_univ_four]
      simp only [minkDot, etaDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      push_cast; ring
    rwa [hfn_eq, hder_eq] at hmul
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := F) (F' := F') (x₀ := X) (s := Metric.ball X 1) (Metric.ball_mem_nhds X zero_lt_one)
    (Eventually.of_forall fun Y => (hF_int Y).aestronglyMeasurable) (hF_int X) hF'_meas
    (ae_of_all _ fun p Y _ => hF'_bd Y p) hbound_int
    (ae_of_all _ fun p Y _ => hF_diff p Y)
  have heq_fn : (fun Y => ∫ p, F Y p) = kgWavePacket hm g :=
    funext fun Y => (kgWavePacket_eq_lebesgue hm g Y).symm
  rw [heq_fn] at hmain
  have hF'_int : Integrable (F' X) volume := hbound_int.mono' hF'_meas (ae_of_all _ fun p => hF'_bd X p)
  have hder_eq : (∫ p, F' X p) =
      ∑ μ : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).smulRight
        (kgWavePacket hm (g.mulCoordMom hm μ) X) := by
    ext v
    rw [ContinuousLinearMap.integral_apply hF'_int]
    simp only [F', FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [integral_smul, kgWavePacket_eq_lebesgue]
      congr 1; refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [h, MomProfile3D.mulCoordMom, MomProfile3D.mulSmooth, MomProfile3D.divTwoOmega]; ring
    · intro μ _
      have hμ := (continuous_apply μ).comp (continuous_onShellFourMom hm)
      exact ((continuous_const.smul (((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul hμ))).mul (hexp_cont X)).mul h.smooth.continuous)).integrable_of_hasCompactSupport
          h.compact.mul_left.smul_left)
  rwa [hder_eq] at hmain

lemma fderiv_kgWavePacket_single {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (μ : Fin 4)
    (X : Momentum) :
    fderiv ℝ (kgWavePacket hm g) X (Pi.single μ 1) =
      kgWavePacket hm (g.mulCoordMom hm μ) X := by
  rw [(kgWavePacket_hasFDerivAt hm g X).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single μ]
  · simp
  · intro ν _ hνμ; simp [Pi.single_eq_of_ne hνμ]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- Every positive-frequency massive Klein–Gordon wave packet `kgWavePacket hm g` is `C^∞`. -/
theorem contDiff_kgWavePacket {m : ℝ} (hm : 0 < m) (g : MomProfile3D) :
    ContDiff ℝ (⊤ : ℕ∞) (kgWavePacket hm g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun X => (kgWavePacket_hasFDerivAt hm g X).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun X => (kgWavePacket_hasFDerivAt hm g X).differentiableAt, fun h => by simp at h, ?_⟩
    have hfderiv_eq : fderiv ℝ (kgWavePacket hm g) =
        fun X => ∑ μ : Fin 4, (ContinuousLinearMap.smulRightL ℝ Momentum ℂ
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ))
          (kgWavePacket hm (g.mulCoordMom hm μ) X) :=
      funext fun X => (kgWavePacket_hasFDerivAt hm g X).fderiv
    rw [hfderiv_eq]
    exact ContDiff.sum fun μ _ =>
      (ContinuousLinearMap.smulRightL ℝ Momentum ℂ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ)).contDiff.comp (ih _)

/-- **Massive Klein–Gordon PDE:** `(∂₀² - ∂₁² - ∂₂² - ∂₃² + m²) f_g(X) = 0` everywhere on `ℝ^{1,3}`. -/
theorem kgWavePacket_solves_kleinGordon {m : ℝ} (hm : 0 < m) (g : MomProfile3D) (X : Momentum) :
    (∑ μ : Fin 4, ((etaDiag μ : ℝ) : ℂ) *
        fderiv ℝ (fun Y => fderiv ℝ (kgWavePacket hm g) Y (Pi.single μ 1)) X (Pi.single μ 1)) +
      ((m ^ 2 : ℝ) : ℂ) * kgWavePacket hm g X = 0 := by
  have hexp_cont : Continuous fun p : Fin 3 → ℝ =>
      Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) := by
    have hc (μ : Fin 4) := (continuous_apply μ).comp (continuous_onShellFourMom hm)
    unfold minkDot
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((((hc 0 |>.mul continuous_const).sub (hc 1 |>.mul continuous_const)).sub
        (hc 2 |>.mul continuous_const)).sub (hc 3 |>.mul continuous_const))))
  have hterm (μ : Fin 4) :
      fderiv ℝ (fun Y => fderiv ℝ (kgWavePacket hm g) Y (Pi.single μ 1)) X (Pi.single μ 1) =
        ∫ p : Fin 3 → ℝ, (-((onShellFourMom hm p μ ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p) ∂(onShellMeasure m) := by
    have hfun : (fun Y => fderiv ℝ (kgWavePacket hm g) Y (Pi.single μ 1)) =
        kgWavePacket hm (g.mulCoordMom hm μ) := funext fun Y => fderiv_kgWavePacket_single hm g μ Y
    rw [hfun, fderiv_kgWavePacket_single]; unfold kgWavePacket
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [MomProfile3D.mulCoordMom, MomProfile3D.mulSmooth]
    have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
    push_cast
    have hcoeff : (-I * ((etaDiag μ : ℂ) * (onShellFourMom hm p μ : ℂ))) *
        (-I * ((etaDiag μ : ℂ) * (onShellFourMom hm p μ : ℂ))) = -(onShellFourMom hm p μ : ℂ) ^ 2 := by
      linear_combination ((etaDiag μ : ℂ) * (onShellFourMom hm p μ : ℂ)) ^ 2 * Complex.I_sq -
        (onShellFourMom hm p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
    linear_combination Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p * hcoeff
  have hint_m (μ : Fin 4) :
      Integrable (fun p : Fin 3 → ℝ => ((etaDiag μ : ℝ) : ℂ) *
        ((-((onShellFourMom hm p μ ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p))) (onShellMeasure m) := by
    have hμ := (continuous_apply μ).comp (continuous_onShellFourMom hm)
    exact (((continuous_const.mul ((Complex.continuous_ofReal.comp (hμ.pow 2)).neg.mul
      (hexp_cont.mul g.smooth.continuous))).integrable_of_hasCompactSupport
        g.compact.mul_left.mul_left.mul_left).smul_measure ENNReal.ofReal_ne_top).mono_measure
      (lorentzInvMeasure_le_volume hm)
  have hint_g : Integrable (fun p : Fin 3 → ℝ => ((m ^ 2 : ℝ) : ℂ) *
      (Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p)) (onShellMeasure m) :=
    (((continuous_const.mul (hexp_cont.mul g.smooth.continuous)).integrable_of_hasCompactSupport
      g.compact.mul_left.mul_left).smul_measure ENNReal.ofReal_ne_top).mono_measure
      (lorentzInvMeasure_le_volume hm)
  simp_rw [hterm, ← integral_const_mul]
  rw [← integral_finsetSum _ fun μ _ => hint_m μ, kgWavePacket, ← integral_const_mul,
    ← integral_add (integrable_finsetSum _ fun μ _ => hint_m μ) hint_g]
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (integral_zero _ _)
  have hshell : (∑ μ : Fin 4, ((etaDiag μ : ℝ) : ℂ) * (-((onShellFourMom hm p μ ^ 2 : ℝ) : ℂ))) +
      ((m ^ 2 : ℝ) : ℂ) = 0 := by
    rw [Fin.sum_univ_four]
    have hms := onShellFourMom_minkNormSq hm p; rw [minkNormSq_eq] at hms
    have hmsC : ((onShellFourMom hm p 0 ^ 2 - onShellFourMom hm p 1 ^ 2 -
        onShellFourMom hm p 2 ^ 2 - onShellFourMom hm p 3 ^ 2 : ℝ) : ℂ) = ((m ^ 2 : ℝ) : ℂ) :=
      congr_arg Complex.ofReal hms
    simp only [etaDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    push_cast at hmsC ⊢; linear_combination -hmsC
  change (∑ μ : Fin 4, ((etaDiag μ : ℝ) : ℂ) * (-((onShellFourMom hm p μ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p))) +
    ((m ^ 2 : ℝ) : ℂ) * (Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p) = 0
  have hfac : ∀ μ : Fin 4, ((etaDiag μ : ℝ) : ℂ) * (-((onShellFourMom hm p μ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p)) =
      (((etaDiag μ : ℝ) : ℂ) * (-((onShellFourMom hm p μ ^ 2 : ℝ) : ℂ))) *
      (Complex.exp (-I * (minkDot (onShellFourMom hm p) X : ℂ)) * g.fn p) := fun _ => by ring
  simp_rw [hfac, ← Finset.sum_mul, ← add_mul, hshell, zero_mul]

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
