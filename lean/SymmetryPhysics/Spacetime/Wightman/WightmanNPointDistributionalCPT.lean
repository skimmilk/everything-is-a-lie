/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointFourierLaplace
import SymmetryPhysics.Spacetime.Wightman.BargmannHallWightmanN
import SymmetryPhysics.Spacetime.Wightman.PureWightmanGaussian4D

/-!
# Unconditional Spectral-to-Extended-Tube BHW and Distributional General-`n` Dynamical CPT

Proves the unconditional Bargmann–Hall–Wightman analytic continuation theorem and the three-way
distributional dynamical CPT equivalence for Wightman functions whose Fourier transform is given
by a polynomially-bounded real-`SL(2, ℂ)`-covariant density `f` against a polynomially-tempered
positive spectral measure `μ` supported on `(V̄₊)^m` (automatic for 2-point Källén–Lehmann, and an
explicit spectral-density hypothesis for `n ≥ 3`):

1. **Schwartz Boundary Distribution & Reversal (`nPointDistWightman`, `revSchwartz`):** Exact
   Schwartz boundary-value distribution `φ ↦ ∫ nPointMinkFourierPos m φ p * f p ∂μ` and coordinate
   reversal `revSchwartz m φ`.
2. **Modulated Schwartz Gaussian Probes (`gaussProbe1`, `prodSchwartz`):** Explicit Schwartz test
   functions on `(ℝ⁴)^m` whose Minkowski Fourier transforms equal
   `exp(-(ε/2) ∑ eucNormSq (p k)) * exp(i ∑ p_k · z_k)` for any `z ∈ ForwardTube m`, recovering
   forward-tube values from the Schwartz boundary distribution as `ε → 0⁺`.
3. **Unconditional Spectral-to-Extended-Tube BHW (`unconditional_spectral_bhw_scalar`,
   `unconditional_spectral_bhw_spinor`, and Schwartz boundary-value strengthenings):** Discharges
   every extended-tube holomorphy and fiber path-connectedness hypothesis from `supp μ ⊆ (V̄₊)^m`.
4. **Unconditional General-`n` Distributional Spectral Dynamical CPT
   (`unconditional_spectral_dynamical_cpt_spinor`):** Full three-way equivalence between WLC at real
   Jost points for `W_ext`, global extended-tube CPT symmetry on `ExtendedTube m`, and global
   Schwartz distributional CPT symmetry for arbitrary holomorphic spinor representations `ρ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal

noncomputable section

/-! ### Section 1: Schwartz Boundary Distribution and Coordinate Reversal -/

/-- Exact Schwartz distributional boundary value of `nPointLaplaceWightman m μ f`. -/
def nPointDistWightman (m : ℕ) (μ : Measure (Fin m → Momentum))
    (f : (Fin m → Momentum) → ℂ) (φ : SchwartzMap (Fin m → Momentum) ℂ) : ℂ :=
  ∫ p : Fin m → Momentum, nPointMinkFourierPos m φ p * f p ∂μ

/-- Continuous linear involution reversing `m` spacetime difference coordinates. -/
def revRealConfigCLE (m : ℕ) : (Fin m → Momentum) ≃L[ℝ] (Fin m → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := revRealConfig, invFun := revRealConfig
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ξ => by funext k; simp [revRealConfig]
      right_inv := fun ξ => by funext k; simp [revRealConfig] }

/-- Reversal pullback `(revSchwartz m φ) ξ = φ (revRealConfig ξ)` on `SchwartzMap`. -/
def revSchwartz (m : ℕ) (φ : SchwartzMap (Fin m → Momentum) ℂ) : SchwartzMap (Fin m → Momentum) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (revRealConfigCLE m) φ

lemma revSchwartz_apply {m : ℕ} (φ : SchwartzMap (Fin m → Momentum) ℂ) (ξ : Fin m → Momentum) :
    revSchwartz m φ ξ = φ (revRealConfig ξ) := rfl

lemma measurePreserving_revRealConfig (m : ℕ) :
    MeasurePreserving (revRealConfig (m := m)) (volume : Measure (Fin m → Momentum)) volume := by
  have hmeas : Measurable (revRealConfig (m := m)) := (revRealConfigCLE m).continuous.measurable
  refine ⟨hmeas, ?_⟩
  rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : revRealConfig ⁻¹' Set.univ.pi s = Set.univ.pi (fun k => s (Fin.rev k)) := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_univ_pi, revRealConfig]
    exact ⟨fun h k => by simpa [Fin.rev_rev] using h (Fin.rev k),
      fun h k => by simpa [Fin.rev_rev] using h (Fin.rev k)⟩
  rw [hpre, Measure.pi_pi]; exact Equiv.prod_comp Fin.revPerm (fun k => volume (s k))

lemma nPointMinkFourierPos_revSchwartz {m : ℕ} (φ : SchwartzMap (Fin m → Momentum) ℂ)
    (p : Fin m → Momentum) :
    nPointMinkFourierPos m (revSchwartz m φ) p = nPointMinkFourierPos m φ (revRealConfig p) := by
  unfold nPointMinkFourierPos
  have hemb : MeasurableEmbedding (revRealConfig (m := m)) :=
    (revRealConfigCLE m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← (measurePreserving_revRealConfig m).integral_comp hemb]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [revSchwartz_apply]
  have hrev : revRealConfig (revRealConfig y) = y := by funext k; simp [revRealConfig]
  rw [hrev]; congr 3
  simpa [revRealConfig] using
    (Equiv.sum_comp Fin.revPerm fun k : Fin m => (minkowskiBilin (p k) (y (Fin.rev k)) : ℂ)).symm

lemma ofReal_add_imag_mem_forwardTube {m : ℕ} (x : Fin m → Momentum)
    {η : Fin m → Momentum} (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone)
    {ε : ℝ} (hε : 0 < ε) :
    ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
  have him : imVec ((ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η) k) = ε • η k := by
    ext μ'; simp [imVec, ofRealConfig, ofRealVec]
  rw [him]; exact forwardCone_smul hε (hη k)

/-! ### Section 2: Modulated Schwartz Gaussian Probes and Forward-Tube Recovery -/

private lemma hasTemperateGrowth_planeWave (L : Momentum →L[ℝ] ℝ) (c : ℝ) :
    Function.HasTemperateGrowth fun x : Momentum => Complex.exp (I * ((L x - c : ℝ) : ℂ)) := by
  let e : ℝ → ℂ := fun t => Complex.exp (I * ((t - c : ℝ) : ℂ))
  have he_diff : ContDiff ℝ (⊤ : ℕ∞) e :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)))
  have he_iter : ∀ n (t : ℝ), iteratedDeriv n e t = I ^ n * e t := by
    intro n; induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : HasDerivAt (fun s : ℝ => I * ((s - c : ℝ) : ℂ)) I t := by
        simpa using (((hasDerivAt_id t).sub_const c).ofReal_comp.const_mul I)
      have hd : HasDerivAt e (I * e t) t := by
        simpa [e, mul_comm] using h1.cexp
      rw [iteratedDeriv_succ, show iteratedDeriv n e = fun s => I ^ n * e s from funext ih,
        (hd.const_mul (I ^ n)).deriv, pow_succ']; ring
  refine ⟨he_diff.comp L.contDiff, fun n => ⟨0, ‖L‖ ^ n, fun x => ?_⟩⟩
  rw [pow_zero, mul_one, show (fun y : Momentum => Complex.exp (I * ((L y - c : ℝ) : ℂ))) = e ∘ L from rfl,
    L.iteratedFDeriv_comp_right (he_diff.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    he_iter n (L x), norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    show ‖e (L x)‖ = 1 by dsimp only [e]; rw [mul_comm I, Complex.norm_exp_ofReal_mul_I], one_mul]

private def scaleMomCLE {s : ℝ} (hs : 0 < s) : Momentum ≃L[ℝ] Momentum :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => s⁻¹ • x, invFun := fun x => s • x
      map_add' := fun x y => smul_add s⁻¹ x y
      map_smul' := fun r x => smul_comm s⁻¹ r x
      left_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      right_inv := fun x => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] }

private def minkDotCLM (v : Momentum) : Momentum →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => minkDot v x
      map_add' := fun _ _ => by simp [minkDot]; ring
      map_smul' := fun _ _ => by simp [minkDot]; ring }

private def gaussProbe1Aux {ε : ℝ} (hε : 0 < ε) (z : Fin 4 → ℂ) : TestFn4D :=
  let s : ℝ := Real.sqrt ε; have hs : 0 < s := Real.sqrt_pos.mpr hε
  let a : Momentum := fun μ => (z μ).re; let y : Momentum := imVec z
  let L := minkDotCLM (ε⁻¹ • ![y 0, -y 1, -y 2, -y 3])
  let g1 : TestFn4D := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleMomCLE hs) gaussChi0).compSubConstCLM ℂ a
  ((((2 * Real.pi) ^ 2 * s ^ 4)⁻¹ * Real.exp (eucNormSq y / (2 * ε)) : ℝ) : ℂ) •
    SchwartzMap.smulLeftCLM ℂ (fun x : Momentum => Complex.exp (I * ((L x - L a : ℝ) : ℂ))) g1

/-- Explicit 1-particle modulated Schwartz Gaussian probe whose Minkowski Fourier transform is
`exp(-(ε/2) eucNormSq p) * exp(i p · z)` for `ε > 0`. -/
def gaussProbe1 (ε : ℝ) (z : Fin 4 → ℂ) : TestFn4D :=
  if hε : 0 < ε then gaussProbe1Aux hε z else 0

lemma minkFourierPos_gaussProbe1 {ε : ℝ} (hε : 0 < ε) (z : Fin 4 → ℂ) (p : Momentum) :
    minkFourierPos (gaussProbe1 ε z) p =
      ((Real.exp (-(ε / 2) * eucNormSq p) : ℝ) : ℂ) * Complex.exp (I * minkowskiBilinC (ofRealVec p) z) := by
  simp only [gaussProbe1, dif_pos hε, minkFourierPos]
  set s : ℝ := Real.sqrt ε; have hs : 0 < s := Real.sqrt_pos.mpr hε; have hs2 : s ^ 2 = ε := Real.sq_sqrt hε.le
  set a : Momentum := fun μ => (z μ).re; set y : Momentum := imVec z; set ytilde : Momentum := ![y 0, -y 1, -y 2, -y 3]
  set L := minkDotCLM (ε⁻¹ • ytilde)
  set C : ℂ := ((((2 * Real.pi) ^ 2 * s ^ 4)⁻¹ * Real.exp (eucNormSq y / (2 * ε)) : ℝ) : ℂ)
  have hval (x : Momentum) : gaussProbe1Aux hε z x =
      C * Complex.exp (I * ((minkDot (ε⁻¹ • ytilde) (x - a) : ℝ) : ℂ)) * gaussChi0 (s⁻¹ • (x - a)) := by
    change C * (SchwartzMap.smulLeftCLM ℂ (fun x : Momentum => Complex.exp (I * ((L x - L a : ℝ) : ℂ)))
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleMomCLE hs) gaussChi0).compSubConstCLM ℂ a)) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_planeWave L (L a)), smul_eq_mul,
      show L x - L a = minkDot (ε⁻¹ • ytilde) (x - a) from by rw [← L.map_sub]; rfl]
    change C * (Complex.exp (I * ((minkDot (ε⁻¹ • ytilde) (x - a) : ℝ) : ℂ)) * gaussChi0 (s⁻¹ • (x - a))) = _; ring
  let F : Momentum → ℂ := fun v =>
    C * Complex.exp (I * ((minkDot (ε⁻¹ • ytilde) v : ℝ) : ℂ)) * gaussChi0 (s⁻¹ • v) *
      Complex.exp (I * (minkDot p (v + a) : ℂ))
  have hshift : (∫ x : Momentum, gaussProbe1Aux hε z x * Complex.exp (I * (minkDot p x : ℂ))) = ∫ v : Momentum, F v := by
    simp_rw [hval]
    simpa [F, add_sub_cancel_right] using (MeasureTheory.integral_add_right_eq_self (fun x : Momentum =>
      C * Complex.exp (I * ((minkDot (ε⁻¹ • ytilde) (x - a) : ℝ) : ℂ)) *
        gaussChi0 (s⁻¹ • (x - a)) * Complex.exp (I * (minkDot p x : ℂ))) a).symm
  have hscale : (∫ v : Momentum, F v) = ((s ^ 4 : ℝ) : ℂ) * ∫ u : Momentum, F (s • u) := by
    have hchg := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Momentum)) (hR := hs.le) F s
    have hfin : Module.finrank ℝ Momentum = 4 := by simp [Momentum]
    simp only [hfin, Complex.real_smul] at hchg
    rw [hchg, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hs 4).ne', Complex.ofReal_one, one_mul]
  let q : Momentum := s • p + s⁻¹ • ytilde
  have hfactor (u : Momentum) : F (s • u) =
      (C * Complex.exp (I * (minkDot p a : ℂ))) * (gaussChi0 u * Complex.exp (I * (minkDot q u : ℂ))) := by
    have hreal : minkDot (ε⁻¹ • ytilde) (s • u) + minkDot p (s • u + a) = minkDot p a + minkDot q u := by
      have hεs : ε⁻¹ * s = s⁻¹ := by rw [← hs2, sq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
      simp only [q, minkDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc _ = (p 0 * a 0 - p 1 * a 1 - p 2 * a 2 - p 3 * a 3) +
            ((s * p 0 + (ε⁻¹ * s) * ytilde 0) * u 0 - (s * p 1 + (ε⁻¹ * s) * ytilde 1) * u 1 -
              (s * p 2 + (ε⁻¹ * s) * ytilde 2) * u 2 - (s * p 3 + (ε⁻¹ * s) * ytilde 3) * u 3) := by ring
        _ = _ := by rw [hεs]
    dsimp only [F]; rw [show s⁻¹ • (s • u) = u by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]]
    have hexp : Complex.exp (I * ((minkDot (ε⁻¹ • ytilde) (s • u) : ℝ) : ℂ)) * Complex.exp (I * (minkDot p (s • u + a) : ℂ)) =
        Complex.exp (I * (minkDot p a : ℂ)) * Complex.exp (I * (minkDot q u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add, hreal]
    calc _ = C * (Complex.exp (I * ((minkDot (ε⁻¹ • ytilde) (s • u) : ℝ) : ℂ)) *
              Complex.exp (I * (minkDot p (s • u + a) : ℂ))) * gaussChi0 u := by ring
      _ = _ := by rw [hexp]; ring
  rw [hshift, hscale]; simp_rw [hfactor, integral_const_mul]
  change ((s ^ 4 : ℝ) : ℂ) * (C * Complex.exp (I * (minkDot p a : ℂ)) * minkFourierPos gaussChi0 q) = _
  rw [minkFourierPos_gaussChi0 q]
  have hnorm_eq : eucNormSq y / (2 * ε) - eucNormSq q / 2 = -(ε / 2) * eucNormSq p - minkowskiBilin p y := by
    have hsq (u v : ℝ) : (s * u + s⁻¹ * v) ^ 2 = ε * u ^ 2 + 2 * (u * v) + ε⁻¹ * v ^ 2 := by
      calc _ = s ^ 2 * u ^ 2 + 2 * (s * s⁻¹) * (u * v) + (s⁻¹) ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [hs2, mul_inv_cancel₀ hs.ne', inv_pow, hs2]; ring
    simp only [q, eucNormSq, ytilde, minkowskiBilin, minkDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq]
    have hε_ne : ε ≠ 0 := hε.ne'; field_simp [hε_ne]; ring
  have hz_split : I * minkowskiBilinC (ofRealVec p) z = ((-minkowskiBilin p y : ℝ) : ℂ) + I * (minkDot p a : ℂ) := by
    have hzμ (μ : Fin 4) : z μ = (a μ : ℂ) + (y μ : ℂ) * I := (Complex.re_add_im (z μ)).symm
    simp only [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec, hzμ]
    push_cast; linear_combination ((p 0 : ℂ) * (y 0 : ℂ) - (p 1 : ℂ) * (y 1 : ℂ) -
      (p 2 : ℂ) * (y 2 : ℂ) - (p 3 : ℂ) * (y 3 : ℂ)) * Complex.I_sq
  have hreal_fac : s ^ 4 * (((2 * Real.pi) ^ 2 * s ^ 4)⁻¹ * Real.exp (eucNormSq y / (2 * ε))) *
      ((2 * Real.pi) ^ 2 * Real.exp (-eucNormSq q / 2)) =
      Real.exp (-(ε / 2) * eucNormSq p) * Real.exp (-minkowskiBilin p y) := by
    rw [← Real.exp_add, show s ^ 4 * (((2 * Real.pi) ^ 2 * s ^ 4)⁻¹ * Real.exp (eucNormSq y / (2 * ε))) *
        ((2 * Real.pi) ^ 2 * Real.exp (-eucNormSq q / 2)) =
        (((2 * Real.pi) ^ 2 * s ^ 4) * ((2 * Real.pi) ^ 2 * s ^ 4)⁻¹) *
          (Real.exp (eucNormSq y / (2 * ε)) * Real.exp (-eucNormSq q / 2)) by ring,
      mul_inv_cancel₀ (by positivity), one_mul, ← Real.exp_add,
      show eucNormSq y / (2 * ε) + -eucNormSq q / 2 = eucNormSq y / (2 * ε) - eucNormSq q / 2 by ring, hnorm_eq, sub_eq_add_neg]
  calc _ = ((s ^ 4 * (((2 * Real.pi) ^ 2 * s ^ 4)⁻¹ * Real.exp (eucNormSq y / (2 * ε))) *
          ((2 * Real.pi) ^ 2 * Real.exp (-eucNormSq q / 2)) : ℝ) : ℂ) * Complex.exp (I * (minkDot p a : ℂ)) := by push_cast [C]; ring
    _ = ((Real.exp (-(ε / 2) * eucNormSq p) : ℝ) : ℂ) *
          (Complex.exp ((-minkowskiBilin p y : ℝ) : ℂ) * Complex.exp (I * (minkDot p a : ℂ))) := by
          rw [hreal_fac, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp (-minkowskiBilin p y)]
    _ = _ := by rw [← Complex.exp_add, hz_split]

private lemma contDiff_finset_prod_schwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {n : WithTop ℕ∞} (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℂ))
  | insert a s ha ih =>
    rw [show (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x from
      funext fun x => Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_iteratedFDeriv_comp_opNorm_le_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1) (i : ℕ) (x : E₁) :
    ‖iteratedFDeriv ℝ i (fun y => g (L y)) x‖ ≤ ‖iteratedFDeriv ℝ i g (L x)‖ := by
  rw [show (fun y => g (L y)) = g ∘ L from rfl,
    L.iteratedFDeriv_comp_right (hg.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL)
      (norm_nonneg _)).trans_eq (by simp))

private lemma prod_schwartz_weighted_decay :
    ∀ {m : ℕ} (h : Fin m → TestFn4D) (K N : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → Momentum,
        (∏ k : Fin m, (1 + ‖x k‖) ^ K) * ‖iteratedFDeriv ℝ N (fun y => ∏ k : Fin m, h k (y k)) x‖ ≤ C
  | 0, _, _, N => ⟨1, zero_le_one, fun x => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      cases N with | zero => simp [norm_iteratedFDeriv_zero] | succ n => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]⟩
  | m + 1, h, K, N => by
    let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Momentum) 0
    have hP0 : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa [P0, one_mul] using norm_le_pi_norm v 0
    have hhead (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Fin (m + 1) → Momentum,
        (1 + ‖x 0‖) ^ K * ‖iteratedFDeriv ℝ i (fun y : Fin (m + 1) → Momentum => h 0 (y 0)) x‖ ≤ B := by
      obtain ⟨C0, hC0⟩ := (h 0).decay' 0 i; obtain ⟨CK, hCK⟩ := (h 0).decay' K i
      refine ⟨(2 : ℝ) ^ K * (max C0 0 + max CK 0), by positivity, fun x => ?_⟩
      have hcomp := norm_iteratedFDeriv_comp_opNorm_le_one ((h 0).smooth ⊤) P0 hP0 i x
      have h1r : (1 + ‖x 0‖) ^ K ≤ (2 : ℝ) ^ K * (1 + ‖x 0‖ ^ K) := by
        rcases le_total 1 ‖x 0‖ with hle | hge
        · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x 0‖ ≤ 2 * ‖x 0‖) K
          rw [mul_pow] at this; nlinarith [pow_nonneg (norm_nonneg (x 0)) K, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
        · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x 0‖ ≤ 2) K
          nlinarith [pow_nonneg (norm_nonneg (x 0)) K, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
      have h0' : ‖iteratedFDeriv ℝ i (h 0) (x 0)‖ ≤ max C0 0 := by have := hC0 (x 0); rw [pow_zero, one_mul] at this; exact this.trans (le_max_left _ _)
      have hK' : ‖x 0‖ ^ K * ‖iteratedFDeriv ℝ i (h 0) (x 0)‖ ≤ max CK 0 := (hCK (x 0)).trans (le_max_left _ _)
      calc _ ≤ (1 + ‖x 0‖) ^ K * ‖iteratedFDeriv ℝ i (h 0) (x 0)‖ := mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ ≤ (2 : ℝ) ^ K * (1 + ‖x 0‖ ^ K) * ‖iteratedFDeriv ℝ i (h 0) (x 0)‖ := mul_le_mul_of_nonneg_right h1r (norm_nonneg _)
        _ = (2 : ℝ) ^ K * (‖iteratedFDeriv ℝ i (h 0) (x 0)‖ + ‖x 0‖ ^ K * ‖iteratedFDeriv ℝ i (h 0) (x 0)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h0' hK') (by positivity)
    let tailCLM : (Fin (m + 1) → Momentum) →L[ℝ] (Fin m → Momentum) := LinearMap.toContinuousLinearMap
      { toFun := fun y k => y k.succ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have htail_norm : ‖tailCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k => norm_le_pi_norm v k.succ
    have hsm_tail : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin m → Momentum => ∏ k : Fin m, h k.succ (z k)) :=
      contDiff_finset_prod_schwartz Finset.univ (fun k (z : Fin m → Momentum) => h k.succ (z k)) fun k _ =>
        ((h k.succ).smooth ⊤).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) k).contDiff
    have htail (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Fin (m + 1) → Momentum,
        (∏ k : Fin m, (1 + ‖x k.succ‖) ^ K) *
          ‖iteratedFDeriv ℝ j (fun y : Fin (m + 1) → Momentum => ∏ k : Fin m, h k.succ (y k.succ)) x‖ ≤ B := by
      obtain ⟨B, hB_nn, hB⟩ := prod_schwartz_weighted_decay (fun k => h k.succ) K j
      exact ⟨B, hB_nn, fun x => (mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_comp_opNorm_le_one hsm_tail tailCLM htail_norm j x)
        (Finset.prod_nonneg fun _ _ => by positivity)).trans (hB (tailCLM x))⟩
    choose Bf hBf_nn hBf using hhead; choose Bg hBg_nn hBg using htail
    have hsm_f : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin (m + 1) → Momentum => h 0 (y 0)) := ((h 0).smooth ⊤).comp P0.contDiff
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * Bf i * Bg (N - i),
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBf_nn i)) (hBg_nn _), fun x => ?_⟩
    rw [show (fun y : Fin (m + 1) → Momentum => ∏ k : Fin (m + 1), h k (y k)) =
      fun y => h 0 (y 0) * ∏ k : Fin m, h k.succ (y k.succ) from funext fun y => Fin.prod_univ_succ _, Fin.prod_univ_succ]
    calc _ ≤ (1 + ‖x 0‖) ^ K * (∏ k : Fin m, (1 + ‖x k.succ‖) ^ K) *
            ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => h 0 (y 0)) x‖ *
              ‖iteratedFDeriv ℝ (N - i) (fun y => ∏ k : Fin m, h k.succ (y k.succ)) x‖ :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hsm_f (hsm_tail.comp tailCLM.contDiff) x (n := N) (WithTop.coe_le_coe.mpr le_top))
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((1 + ‖x 0‖) ^ K * ‖iteratedFDeriv ℝ i (fun y => h 0 (y 0)) x‖) *
            ((∏ k : Fin m, (1 + ‖x k.succ‖) ^ K) * ‖iteratedFDeriv ℝ (N - i) (fun y => ∏ k : Fin m, h k.succ (y k.succ)) x‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul (mul_le_mul_of_nonneg_left (hBf i x) (Nat.cast_nonneg _))
          (hBg (N - i) x) (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (norm_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (hBf_nn i))

private lemma le_finset_prod_of_one_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (by linarith [hf a ha])
    (Finset.one_le_prod fun i hi => hf i (Finset.mem_of_mem_erase hi))

/-- Tensor product `x ↦ ∏ k, h k (x k)` in `SchwartzMap (Fin m → Momentum) ℂ`. -/
def prodSchwartz {m : ℕ} (h : Fin m → TestFn4D) : SchwartzMap (Fin m → Momentum) ℂ where
  toFun := fun x => ∏ k : Fin m, h k (x k)
  smooth' := contDiff_finset_prod_schwartz Finset.univ (fun k (x : Fin m → Momentum) => h k (x k)) fun k _ =>
    ((h k).smooth ⊤).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) k).contDiff
  decay' := fun K N => by
    obtain ⟨C, _, hC⟩ := prod_schwartz_weighted_decay h K N
    refine ⟨C, fun x => ?_⟩
    have hnorm_le : ‖x‖ ^ K ≤ ∏ k : Fin m, (1 + ‖x k‖) ^ K := by
      rw [show (∏ k : Fin m, (1 + ‖x k‖) ^ K) = (∏ k : Fin m, (1 + ‖x k‖)) ^ K from Finset.prod_pow _ _ _]
      refine pow_le_pow_left₀ (norm_nonneg x) ((pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)).mpr fun k => ?_) K
      calc ‖x k‖ ≤ 1 + ‖x k‖ := by linarith
        _ ≤ ∏ j : Fin m, (1 + ‖x j‖) :=
          le_finset_prod_of_one_le (f := fun j : Fin m => 1 + ‖x j‖)
            (fun j _ => by linarith [norm_nonneg (x j)]) (Finset.mem_univ k)
    exact (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)).trans (hC x)

lemma nPointMinkFourierPos_prodSchwartz {m : ℕ} (h : Fin m → TestFn4D) (p : Fin m → Momentum) :
    nPointMinkFourierPos m (prodSchwartz h) p = ∏ k : Fin m, minkFourierPos (h k) (p k) := by
  unfold nPointMinkFourierPos
  have hprod : (fun x : Fin m → Momentum =>
      prodSchwartz h x * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ))) =
      fun x : Fin m → Momentum => ∏ k : Fin m, (h k (x k) * Complex.exp (I * (minkDot (p k) (x k) : ℂ))) :=
    funext fun x => by
      change (∏ k, h k (x k)) * Complex.exp (I * ∑ k, (minkDot (p k) (x k) : ℂ)) = _
      rw [Finset.mul_sum, Complex.exp_sum, Finset.prod_mul_distrib]
  rw [hprod, volume_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod (fun k x => h k x * Complex.exp (I * (minkDot (p k) x : ℂ)))

/-- **Forward-Tube Recovery from the Schwartz Boundary Distribution:** Evaluating
`nPointDistWightman m μ f` on `prodSchwartz (fun k => gaussProbe1 ε (z k))` converges to
`nPointLaplaceWightman m μ f z` as `ε → 0⁺` for every `z ∈ ForwardTube m`. -/
theorem tendsto_nPointDistWightman_gaussProbe {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hμ : IsPolyTemperedSpectral m μ) (hf : IsPolyBoundedDensity μ f)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    Tendsto (fun ε : ℝ => nPointDistWightman m μ f (prodSchwartz fun k => gaussProbe1 ε (z k)))
      (𝓝[>] (0 : ℝ)) (𝓝 (nPointLaplaceWightman m μ f z)) := by
  have hint := integrable_nPointLaplaceWightman_integrand hμ.toLaplaceTempered hf hz
  have hlim : Tendsto
      (fun ε : ℝ => ∫ p : Fin m → Momentum,
        ((Real.exp (-(ε / 2) * ∑ k : Fin m, eucNormSq (p k)) : ℝ) : ℂ) *
          (f p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (nPointLaplaceWightman m μ f z)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun p => ‖f p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))‖)
      (Filter.Eventually.of_forall fun ε =>
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_finsetSum _ fun k _ => by unfold eucNormSq; fun_prop)))).aestronglyMeasurable.mul
          hint.aestronglyMeasurable)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ae_of_all _ fun p => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hnn : 0 ≤ ∑ k : Fin m, eucNormSq (p k) := Finset.sum_nonneg fun k _ => by unfold eucNormSq; positivity
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith)))
      hint.norm (ae_of_all _ fun p => by
        have hcont : Continuous fun ε : ℝ =>
            ((Real.exp (-(ε / 2) * ∑ k : Fin m, eucNormSq (p k)) : ℝ) : ℂ) *
              (f p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))) := by fun_prop
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
  unfold nPointDistWightman
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; rw [nPointMinkFourierPos_prodSchwartz]; simp_rw [minkFourierPos_gaussProbe1 hε]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum,
    ← Complex.exp_sum, ← Finset.mul_sum]; ring

/-! ### Section 3: Unconditional Spectral-to-Extended-Tube BHW Continuation -/

/-- **Unconditional Spectral-to-Extended-Tube BHW Theorem + Schwartz Boundary Values (Scalar):**
From ONLY a polynomially-tempered spectral measure `μ` on `(V̄₊)^m` and a polynomially-bounded
real-`SL(2, ℂ)`-invariant density `f`, `bhwExtendScalar (nPointLaplaceWightman m μ f)` is the
unique globally holomorphic, `SL(2, ℂ) × SL(2, ℂ)`-invariant (`PT = -I₄`-invariant) extension to
`ExtendedTube m`, uniquely determined by `ForwardTube m` or real Jost points, and attaining the
exact Schwartz distributional boundary value `nPointDistWightman m μ f φ` along every `η ∈ (V₊)^m`. -/
theorem unconditional_spectral_bhw_scalar {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hμ : IsPolyTemperedSpectral m μ)
    (hf : IsPolyBoundedDensity μ f) (hμ_inv : ∀ A : SL2C, Measure.map (sl2ActConfig A) μ = μ)
    (hf_inv : ∀ A : SL2C, ∀ᵐ p ∂μ, f (sl2ActConfig A p) = f p) :
    let W := nPointLaplaceWightman m μ f; let W_ext := bhwExtendScalar W
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube m) ∧
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext z = W z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W_ext (sl2cPairActConfig g z) = W_ext z) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W_ext (-z) = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ, DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' z = W z) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ, DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W' (ofRealConfig ξ) = W_ext (ofRealConfig ξ)) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) ∧
    (∀ (η : Fin m → Momentum), (∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone) →
      ∀ φ : SchwartzMap (Fin m → Momentum) ℂ,
        Tendsto (fun ε : ℝ => ∫ x, φ x * W_ext (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
          (𝓝[>] (0 : ℝ)) (𝓝 (nPointDistWightman m μ f φ))) := by
  obtain ⟨hdh, hft, hcov, hpt, huniq_ft, huniq_jost⟩ :=
    bargmann_hall_wightman_npt_scalar (differentiableOn_nPointLaplaceWightman hμ.toLaplaceTempered hf)
      (fun A z _ => by rw [← sl2cPairToComplexLorentz_real]; exact nPointLaplaceWightman_sl2c_invariant A (hμ_inv A) hf.1 (hf_inv A) z)
  refine ⟨hdh, hft, hcov, hpt, huniq_ft, huniq_jost, fun η hη φ =>
    (tendsto_nPointLaplaceWightman_schwartz hμ hf hη φ).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hft _ (ofReal_add_imag_mem_forwardTube x hη hε)]))⟩

/-- **Unconditional Spectral-to-Extended-Tube BHW Theorem + Schwartz Boundary Values (Spinors):**
From ONLY a polynomially-tempered spectral measure `μ` on `(V̄₊)^m` and a polynomially-bounded
real-`SL(2, ℂ)`-covariant spinor density `f` in any holomorphic `(j₁, j₂)` representation `ρ`,
`bhwExtendSpinor ρ (fun α => nPointLaplaceWightman m μ (f α))` is the unique globally holomorphic,
`SL(2, ℂ) × SL(2, ℂ)`-covariant (`PT = -I₄`-covariant) extension to `ExtendedTube m` attaining the
exact Schwartz distributional boundary value `nPointDistWightman m μ (f α) φ` along every `η ∈ (V₊)^m`. -/
theorem unconditional_spectral_bhw_spinor {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ) {μ : Measure (Fin m → Momentum)}
    {f : (Fin (m + 1) → Fin d) → (Fin m → Momentum) → ℂ}
    (hμ : IsPolyTemperedSpectral m μ) (hf : ∀ α, IsPolyBoundedDensity μ (f α))
    (hμ_inv : ∀ A : SL2C, Measure.map (sl2ActConfig A) μ = μ)
    (hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d), ∀ᵐ p ∂μ, f α (sl2ActConfig A p) =
      ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * f β p) :
    let W := fun α => nPointLaplaceWightman m μ (f α); let W_ext := bhwExtendSpinor ρ W
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = spinorProdAction ρ g W_ext α z) ∧
    (∀ (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (-z) = spinorProdAction ρ (-1, 1) W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' α z = W α z) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W' α (ofRealConfig ξ) = W_ext α (ofRealConfig ξ)) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) ∧
    (∀ (α : Fin (m + 1) → Fin d) (η : Fin m → Momentum), (∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone) →
      ∀ φ : SchwartzMap (Fin m → Momentum) ℂ,
        Tendsto (fun ε : ℝ => ∫ x, φ x * W_ext α (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
          (𝓝[>] (0 : ℝ)) (𝓝 (nPointDistWightman m μ (f α) φ))) := by
  obtain ⟨hform, hdh, hft, hcov_ext, hpt, huniq_ft, huniq_jost⟩ :=
    bargmann_hall_wightman_npt hρ (fun α => differentiableOn_nPointLaplaceWightman hμ.toLaplaceTempered (hf α))
      (fun A α _ hz => by rw [← sl2cPairActConfig_real]; exact nPointLaplaceWightman_sl2c_covariant hμ.toLaplaceTempered hf A (hμ_inv A) (hcov A) α hz)
  refine ⟨hform, hdh, hft, hcov_ext, hpt, huniq_ft, huniq_jost, fun α η hη φ =>
    (tendsto_nPointLaplaceWightman_schwartz hμ (hf α) hη φ).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hft α _ (ofReal_add_imag_mem_forwardTube x hη hε)]))⟩

/-! ### Section 4: Unconditional General-`n` Distributional Spectral Dynamical CPT -/

private lemma revConfig_mem_forwardTube {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) : revConfig z ∈ Spacetime.WightmanTube.ForwardTube m :=
  fun k => hz (Fin.rev k)

private lemma revSchwartz_prodSchwartz {m : ℕ} (h : Fin m → TestFn4D) :
    revSchwartz m (prodSchwartz h) = prodSchwartz (fun k => h (Fin.rev k)) := by
  ext x; rw [revSchwartz_apply]
  change (∏ k : Fin m, h k (x (Fin.rev k))) = ∏ k : Fin m, h (Fin.rev k) (x k)
  simpa [Fin.rev_rev] using (Equiv.prod_comp Fin.revPerm fun k : Fin m => h k (x (Fin.rev k))).symm

private lemma continuous_ofRealConfig_dist (m : ℕ) : Continuous (ofRealConfig (n := m)) :=
  continuous_pi fun k => continuous_pi fun μ => Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply k))

/-- **Unconditional General-`n` Distributional Spectral Dynamical CPT (General Holomorphic Spinors):**
Three-way equivalence between spinor WLC at real Jost points for the globally analytic extension
`W_ext`, global extended-tube spinor CPT symmetry on `ExtendedTube m`, and global Schwartz
distributional spinor CPT symmetry with `ρ.holoRep (-1, 1)`. -/
theorem unconditional_spectral_dynamical_cpt_spinor {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ) {μ : Measure (Fin m → Momentum)}
    {f : (Fin (m + 1) → Fin d) → (Fin m → Momentum) → ℂ} {η : ℂ}
    (hμ : IsPolyTemperedSpectral m μ) (hf : ∀ α, IsPolyBoundedDensity μ (f α))
    (hμ_inv : ∀ A : SL2C, Measure.map (sl2ActConfig A) μ = μ)
    (hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d), ∀ᵐ p ∂μ, f α (sl2ActConfig A p) =
      ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * f β p) :
    let W_ext := bhwExtendSpinor ρ (fun α => nPointLaplaceWightman m μ (f α))
    (SatisfiesSpinorWLC W_ext η ↔
      ∀ (α : Fin (m + 1) → Fin d), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ∧
    ((∀ (α : Fin (m + 1) → Fin d), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ↔
      ∀ (α : Fin (m + 1) → Fin d) (φ : SchwartzMap (Fin m → Momentum) ℂ),
        nPointDistWightman m μ (f α) φ =
          η * ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), ρ.holoRep (-1, 1) (α (Fin.rev k)) (β k)) *
              nPointDistWightman m μ (f β) (revSchwartz m φ)) := by
  obtain ⟨_, hdh, hft, _, hpt, huniq_ft, _, hsch⟩ := unconditional_spectral_bhw_spinor hρ hμ hf hμ_inv hcov
  set W := fun α => nPointLaplaceWightman m μ (f α); set W_ext := bhwExtendSpinor ρ W
  have heqv1 : SatisfiesSpinorWLC W_ext η ↔
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z) := by
    constructor
    · intro hwlc α z hz
      exact sub_eq_zero.mp (extendedTube_identity_of_jost_zero
        ((hdh α).sub ((DifferentiableOn.fun_sum fun β _ =>
          ((hdh β).comp (differentiable_revConfig m).differentiableOn fun _ hw => revConfig_mem_extendedTube hw).const_mul _).const_mul η))
        (fun ξ hξ => by have h1 := hwlc α ξ hξ; rw [ofRealConfig_neg, hpt _ (revRealConfig_mem_extendedTube hξ)] at h1; exact sub_eq_zero.mpr h1) z hz)
    · intro hext α ξ hξ
      rw [ofRealConfig_neg, hpt _ (revRealConfig_mem_extendedTube hξ)]
      exact hext α _ ((mem_extendedTube_iff_isJostPoint ξ).mpr hξ)
  have heqv2 : (∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ↔
      ∀ α (φ : SchwartzMap (Fin m → Momentum) ℂ),
        nPointDistWightman m μ (f α) φ =
          η * ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), ρ.holoRep (-1, 1) (α (Fin.rev k)) (β k)) *
              nPointDistWightman m μ (f β) (revSchwartz m φ) := by
    constructor
    · intro hext α φ
      let e₀ : Fin m → Momentum := fun _ => ![1, 0, 0, 0]
      have he₀ : ∀ k, e₀ k ∈ Spacetime.WightmanTube.ForwardCone := fun _ => ⟨by simp [e₀], by simp [e₀, minkowskiQuad]⟩
      have hhemb : MeasurableEmbedding (revRealConfig (m := m)) := (revRealConfigCLE m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      refine tendsto_nhds_unique (hsch α e₀ he₀ φ)
        (((tendsto_finsetSum Finset.univ fun β _ => (hsch β e₀ he₀ (revSchwartz m φ)).const_mul _).const_mul η).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_))
      have hint_b (β : Fin (m + 1) → Fin d) :
          Integrable (fun x : Fin m → Momentum => revSchwartz m φ x * W_ext β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀)) volume := by
        let zε : Fin m → (Fin 4 → ℂ) := ((ε : ℂ) * I) • ofRealConfig e₀
        have hzε : zε ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
          rw [show imVec (zε k) = ε • e₀ k by ext μ'; simp [zε, imVec, ofRealConfig, ofRealVec]]; exact forwardCone_smul hε (he₀ k)
        have hint_p := (integrable_nPointLaplaceWightman_integrand hμ.toLaplaceTempered (hf β) hzε).norm
        let C : ℝ := ∫ p, ‖f β p * Complex.exp (I * ∑ k, minkowskiBilinC (ofRealVec (p k)) (zε k))‖ ∂μ
        have hC (x : Fin m → Momentum) : ‖W_ext β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀)‖ ≤ C := by
          rw [hft β _ (ofReal_add_imag_mem_forwardTube x he₀ hε)]
          refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
            (integrable_nPointLaplaceWightman_integrand hμ.toLaplaceTempered (hf β) (ofReal_add_imag_mem_forwardTube x he₀ hε)).norm hint_p
            (ae_of_all _ fun p => by
              simp only [norm_mul, norm_exp_I_sum_minkowskiBilinC_eq]
              have him_eq (k : Fin m) : imVec ((ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀) k) = imVec (zε k) := by
                ext μ'; simp [zε, imVec, ofRealConfig, ofRealVec]
              simp_rw [him_eq]; exact le_rfl))
        have hcont : Continuous fun x : Fin m → Momentum => W_ext β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀) :=
          (hdh β).continuousOn.comp_continuous ((continuous_ofRealConfig_dist m).add continuous_const) fun x =>
            Spacetime.WightmanTube.forwardTube_subset_extendedTube m (ofReal_add_imag_mem_forwardTube x he₀ hε)
        exact ((schwartz_config_integrable (revSchwartz m φ)).norm.mul_const (max C 0)).mono'
          ((revSchwartz m φ).continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
          (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg _))
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun β _ => (hint_b β).const_mul _, ← integral_const_mul,
        ← (measurePreserving_revRealConfig m).integral_comp hhemb]
      refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only [revSchwartz_apply]
      have hrev_x : revRealConfig (revRealConfig x) = x := by funext k; simp [revRealConfig]
      have hz_mem := Spacetime.WightmanTube.forwardTube_subset_extendedTube m (ofReal_add_imag_mem_forwardTube x he₀ hε)
      have hz_rev : revConfig (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀) =
          ofRealConfig (revRealConfig x) + ((ε : ℂ) * I) • ofRealConfig e₀ := by funext k; simp [revConfig, ofRealConfig, revRealConfig, e₀]
      rw [hrev_x, hext α _ hz_mem, hz_rev, spinorProdAction, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    · intro hdist α z hz
      have hft_eq : ∀ α, ∀ w ∈ Spacetime.WightmanTube.ForwardTube m,
          W_ext α w = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig w) := by
        intro α w hw
        have hW_eq : W α w = η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k)) (revConfig w) :=
          tendsto_nhds_unique (tendsto_nPointDistWightman_gaussProbe hμ (hf α) hw)
            (((tendsto_finsetSum Finset.univ fun β _ =>
              (tendsto_nPointDistWightman_gaussProbe hμ (hf β) (revConfig_mem_forwardTube hw)).const_mul _).const_mul η).congr'
              (Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ => by
                have hrev_p : (prodSchwartz fun k => gaussProbe1 ε (revConfig w k)) =
                    revSchwartz m (prodSchwartz fun k => gaussProbe1 ε (w k)) :=
                  (revSchwartz_prodSchwartz fun k => gaussProbe1 ε (w k)).symm
                dsimp only; rw [hrev_p]; exact (hdist α _).symm))
        rw [hft α w hw, hW_eq]; congr 1; unfold spinorProdAction
        exact Finset.sum_congr rfl fun β _ => by rw [hft β (revConfig w) (revConfig_mem_forwardTube hw)]
      exact (huniq_ft (fun α w => η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig w))
        (fun α => (DifferentiableOn.fun_sum fun β _ =>
          ((hdh β).comp (differentiable_revConfig m).differentiableOn fun _ hw => revConfig_mem_extendedTube hw).const_mul _).const_mul η)
        (fun α w hw => by rw [← hft α w hw, hft_eq α w hw]) α z hz).symm
  exact ⟨heqv1, heqv2⟩

end
end SymmetryPhysics.Spacetime.Wightman
