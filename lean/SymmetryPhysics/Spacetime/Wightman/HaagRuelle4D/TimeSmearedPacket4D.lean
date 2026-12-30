/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.WavePacketFourier4D

/-!
# Smooth 4D Time-Smeared Massive Klein–Gordon Wave Packets & Fréchet Time Derivative

Constructs `timeSmearedPacket hm χ t g` and the Lorentz-covariant `covTimeSmearedPacket hm χ t g`
in `TestFn4D`, proving:

1. **Exact 4D Minkowski Fourier Transform (`minkFourierPos_timeSmearedPacket`):**
   `minkFourierPos (timeSmearedPacket hm χ t g) p = (2π)³ (2 ω_m(p⃗))⁻¹ g(p⃗) e^{i (p₀ - ω) t} χ̂(p₀ - ω)`.
2. **Exact Time-Independent On-Shell Formula (`minkFourierPos_covTimeSmearedPacket_onShell`):**
   `minkFourierPos (covTimeSmearedPacket hm χ t g) (onShellFourMom hm q) = (2π)³ (∫ χ) g(q)`,
   and exact on-shell vanishing for `χ.negDeriv` (`minkFourierPos_covTimeSmearedPacket_negDeriv_onShell`).
3. **Fréchet-Space Time Derivative (`tendsto_timeSmearedPacket_deriv`):**
   `(h⁻¹ : ℂ) • (timeSmearedPacket χ (t + h) g - timeSmearedPacket χ t g) → timeSmearedPacket χ.negDeriv t g`
   in the Schwartz Fréchet topology as `h → 0` (`h ≠ 0`), enabling Cook's method for any
   `StandardWightmanField4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => fderiv ℝ (iteratedDeriv n f) s (1 : ℝ)) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (ih.fderiv_right (by simp))
    have heq : deriv (iteratedDeriv n f) = fun s : ℝ => fderiv ℝ (iteratedDeriv n f) s (1 : ℝ) :=
      funext fun s => by rw [fderiv_eq_smul_deriv, one_smul]
    exact heq ▸ hfd

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma iteratedDeriv_sub_const (f : ℝ → ℂ) (t : ℝ) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (fun x => f (x - t)) s = iteratedDeriv j f (s - t) := by
  have heq : (fun x : ℝ => f (x - t)) = fun x => f (x + (-t)) := funext fun x => by ring_nf
  rw [heq, iteratedDeriv_comp_add_const]; ring_nf

private lemma norm_iteratedFDeriv_timeComp_le {r1 : ℝ → ℂ} (hr1 : ContDiff ℝ (⊤ : ℕ∞) r1)
    (t : ℝ) (j : ℕ) (X : Momentum) :
    ‖iteratedFDeriv ℝ j (fun Y : Momentum => r1 (Y 0 - t)) X‖ ≤ ‖iteratedDeriv j r1 (X 0 - t)‖ := by
  let L0 : Momentum →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  have hL0 : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa only [L0, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v 0
  let φ : ℝ → ℂ := fun s => r1 (s - t)
  have hφ : ContDiff ℝ (j : ℕ∞) φ :=
    (hr1.comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcomp : (fun Y : Momentum => r1 (Y 0 - t)) = φ ∘ ⇑L0 := rfl
  rw [hcomp, L0.iteratedFDeriv_comp_right hφ X le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg L0) (fun _ _ => hL0))).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv j (fun s => r1 (s - t)) (X 0)‖ ≤ _
  rw [iteratedDeriv_sub_const]

private lemma timeSmearedPacket_decay {m : ℝ} (hm : 0 < m) (χ : TimeWindow1D) (t : ℝ)
    (g : MomProfile3D) (k n : ℕ) :
    ∃ C : ℝ, ∀ X : Momentum,
      ‖X‖ ^ k * ‖iteratedFDeriv ℝ n (fun Y : Momentum => χ.fn (Y 0 - t) * kgWavePacket hm g Y) X‖ ≤ C := by
  obtain ⟨Rχ, hRχ⟩ := χ.compact.isBounded.subset_closedBall (0 : ℝ)
  let T : ℝ := |t| + max Rχ 0 + 1
  let χ4 : Momentum → ℂ := fun Y => χ.fn (Y 0 - t)
  have hχ4_sm : ContDiff ℝ (⊤ : ℕ∞) χ4 :=
    χ.smooth.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff).sub contDiff_const)
  have hχ_bd (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, ‖iteratedDeriv j χ.fn s‖ ≤ B := by
    have hcont : Continuous fun s : ℝ => ‖iteratedDeriv j χ.fn s‖ :=
      (contDiff_iteratedDeriv_top χ.smooth j).continuous.norm
    obtain ⟨s₀, hs₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv χ.compact j).norm
    exact ⟨‖iteratedDeriv j χ.fn s₀‖, norm_nonneg _, hs₀⟩
  choose Bχ hBχ_nn hBχ using hχ_bd
  choose Mf hMf_nn hMf using fun j => kgWavePacket_slab_bound hm g (by positivity : 0 ≤ T) k j
  refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Bχ j * Mf (n - j), fun X => ?_⟩
  by_cases hX0 : |X 0| ≤ T
  · have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := χ4) (g := kgWavePacket hm g) (n := n)
      hχ4_sm (contDiff_kgWavePacket hm g) X (WithTop.coe_le_coe.mpr le_top)
    calc ‖X‖ ^ k * ‖iteratedFDeriv ℝ n (fun Y => χ4 Y * kgWavePacket hm g Y) X‖
        ≤ ‖X‖ ^ k * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j χ4 X‖ * ‖iteratedFDeriv ℝ (n - j) (kgWavePacket hm g) X‖ :=
          mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg X) k)
      _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ4 X‖ *
            (‖X‖ ^ k * ‖iteratedFDeriv ℝ (n - j) (kgWavePacket hm g) X‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Bχ j * Mf (n - j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul
              (mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_timeComp_le χ.smooth t j X).trans (hBχ j _))
                (Nat.cast_nonneg _))
              (hMf (n - j) X hX0) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hBχ_nn j))
  · have hev : (fun Y : Momentum => χ4 Y * kgWavePacket hm g Y) =ᶠ[𝓝 X] 0 := by
      have hopen : IsOpen {Y : Momentum | max Rχ 0 < |Y 0 - t|} :=
        isOpen_lt continuous_const (((continuous_apply 0).sub continuous_const).abs)
      have hmem : X ∈ {Y : Momentum | max Rχ 0 < |Y 0 - t|} := by
        change max Rχ 0 < |X 0 - t|; push Not at hX0
        have htri : |X 0| ≤ |X 0 - t| + |t| := by simpa using abs_add_le (X 0 - t) t
        linarith
      filter_upwards [hopen.mem_nhds hmem] with Y hY
      have hnot : Y 0 - t ∉ tsupport χ.fn := fun hm' => by
        have hle : |Y 0 - t| ≤ max Rχ 0 :=
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hRχ hm' : |Y 0 - t| ≤ Rχ).trans (le_max_left _ _)
        linarith [show max Rχ 0 < |Y 0 - t| from hY]
      simp [χ4, image_eq_zero_of_notMem_tsupport hnot]
    have hzero_it : iteratedFDeriv ℝ n (fun Y : Momentum => χ4 Y * kgWavePacket hm g Y) X = 0 := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds]; simp
    rw [hzero_it, norm_zero, mul_zero]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBχ_nn j)) (hMf_nn (n - j))

/-- Smooth time-smeared 4D Klein–Gordon wave packet `F_t(X) = χ(X₀ - t) f_g(X)` in `TestFn4D`. -/
def timeSmearedPacket {m : ℝ} (hm : 0 < m) (χ : TimeWindow1D) (t : ℝ) (g : MomProfile3D) :
    TestFn4D where
  toFun X := χ.fn (X 0 - t) * kgWavePacket hm g X
  smooth' := (χ.smooth.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff).sub
    contDiff_const)).mul (contDiff_kgWavePacket hm g)
  decay' k n := timeSmearedPacket_decay hm χ t g k n

@[simp] lemma timeSmearedPacket_apply {m : ℝ} (hm : 0 < m) (χ : TimeWindow1D) (t : ℝ)
    (g : MomProfile3D) (X : Momentum) :
    timeSmearedPacket hm χ t g X = χ.fn (X 0 - t) * kgWavePacket hm g X := rfl

/-- Lorentz-covariant time-smeared 4D wave packet `F_t^{cov}(g)(X) = χ(X₀ - t) f_{2 ω g}(X)`
in `TestFn4D`, whose on-shell 4D Fourier transform is `(2π)³ (∫ χ) g(q)`. -/
def covTimeSmearedPacket {m : ℝ} (hm : 0 < m) (χ : TimeWindow1D) (t : ℝ) (g : MomProfile3D) :
    TestFn4D :=
  timeSmearedPacket hm χ t (g.mulTwoOmega hm)

/-- Exact 4D Minkowski Fourier transform of `timeSmearedPacket` at arbitrary 4-momentum `p`. -/
theorem minkFourierPos_timeSmearedPacket {m : ℝ} (hm : 0 < m) (χ : TimeWindow1D) (t : ℝ)
    (g : MomProfile3D) (p : Momentum) :
    minkFourierPos (timeSmearedPacket hm χ t g) p =
      ((2 * Real.pi) ^ 3 : ℂ) * (g.divTwoOmega hm).fn (spatialVec p) *
        Complex.exp (I * (((p 0 - omegaMass m (spatialVec p)) * t : ℝ) : ℂ)) *
        ∫ s : ℝ, χ.fn s * Complex.exp (I * (((p 0 - omegaMass m (spatialVec p)) * s : ℝ) : ℂ)) := by
  unfold minkFourierPos
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (0 : Fin 4)
  rw [← hmp.symm.integral_comp' (g := fun X : Momentum =>
    timeSmearedPacket hm χ t g X * Complex.exp (I * (minkDot p X : ℂ)))]
  have hmk : ∀ q : ℝ × (Fin 3 → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm q = mkMomentum q.1 q.2 := fun q => by
    ext μ; fin_cases μ <;> rfl
  simp_rw [hmk]
  have hint4 : Integrable (fun X : Momentum =>
      timeSmearedPacket hm χ t g X * Complex.exp (I * (minkDot p X : ℂ))) volume :=
    (timeSmearedPacket hm χ t g).integrable.norm.mono'
      (((timeSmearedPacket hm χ t g).continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
      (ae_of_all _ fun X => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hint_prod : Integrable (fun q : ℝ × (Fin 3 → ℝ) =>
      timeSmearedPacket hm χ t g (mkMomentum q.1 q.2) *
        Complex.exp (I * (minkDot p (mkMomentum q.1 q.2) : ℂ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_of_integrable hint4).congr (ae_of_all _ fun q => by
      dsimp only [Function.comp_def]; rw [hmk])
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_prod]
  have hinner (x₀ : ℝ) :
      ∫ x : Fin 3 → ℝ, timeSmearedPacket hm χ t g (mkMomentum x₀ x) *
          Complex.exp (I * (minkDot p (mkMomentum x₀ x) : ℂ)) =
        ((2 * Real.pi) ^ 3 : ℂ) * (g.divTwoOmega hm).fn (spatialVec p) *
          (χ.fn (x₀ - t) * Complex.exp (I * (((p 0 - omegaMass m (spatialVec p)) * x₀ : ℝ) : ℂ))) := by
    have hfac (x : Fin 3 → ℝ) :
        timeSmearedPacket hm χ t g (mkMomentum x₀ x) *
            Complex.exp (I * (minkDot p (mkMomentum x₀ x) : ℂ)) =
          (χ.fn (x₀ - t) * Complex.exp (I * ((p 0 * x₀ : ℝ) : ℂ))) *
            (kgWavePacket hm g (mkMomentum x₀ x) *
              Complex.exp (-I * ((p 1 * x 0 + p 2 * x 1 + p 3 * x 2 : ℝ) : ℂ))) := by
      rw [timeSmearedPacket_apply, mkMomentum_zero]
      have hdot : minkDot p (mkMomentum x₀ x) = p 0 * x₀ - (p 1 * x 0 + p 2 * x 1 + p 3 * x 2) := by
        unfold minkDot; simp [mkMomentum]; ring
      rw [hdot, show I * ((p 0 * x₀ - (p 1 * x 0 + p 2 * x 1 + p 3 * x 2) : ℝ) : ℂ) =
        I * ((p 0 * x₀ : ℝ) : ℂ) + (-I * ((p 1 * x 0 + p 2 * x 1 + p 3 * x 2 : ℝ) : ℂ)) by
          push_cast; ring, Complex.exp_add]; ring
    simp_rw [hfac, integral_const_mul]
    have hsp := spatialFourier_kgWavePacket hm g x₀ (spatialVec p)
    change _ * (∫ x : Fin 3 → ℝ, kgWavePacket hm g (mkMomentum x₀ x) *
      Complex.exp (-I * ((spatialVec p 0 * x 0 + spatialVec p 1 * x 1 + spatialVec p 2 * x 2 : ℝ) : ℂ))) = _
    rw [hsp]
    have hexp : Complex.exp (I * ((p 0 * x₀ : ℝ) : ℂ)) * Complex.exp (-I * ((omegaMass m (spatialVec p) * x₀ : ℝ) : ℂ)) =
        Complex.exp (I * (((p 0 - omegaMass m (spatialVec p)) * x₀ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination ((2 * Real.pi) ^ 3 : ℂ) * (g.divTwoOmega hm).fn (spatialVec p) * χ.fn (x₀ - t) * hexp
  simp_rw [hinner, integral_const_mul]
  rw [← MeasureTheory.integral_add_right_eq_self _ t]
  simp_rw [add_sub_cancel_right]
  have hshift (s : ℝ) :
      χ.fn s * Complex.exp (I * (((p 0 - omegaMass m (spatialVec p)) * (s + t) : ℝ) : ℂ)) =
        Complex.exp (I * (((p 0 - omegaMass m (spatialVec p)) * t : ℝ) : ℂ)) *
          (χ.fn s * Complex.exp (I * (((p 0 - omegaMass m (spatialVec p)) * s : ℝ) : ℂ))) := by
    rw [show I * (((p 0 - omegaMass m (spatialVec p)) * (s + t) : ℝ) : ℂ) =
      I * (((p 0 - omegaMass m (spatialVec p)) * t : ℝ) : ℂ) +
      I * (((p 0 - omegaMass m (spatialVec p)) * s : ℝ) : ℂ) by push_cast; ring, Complex.exp_add]; ring
  simp_rw [hshift, integral_const_mul]; ring

/-- **Exact Time-Independent On-Shell Fourier Formula for `covTimeSmearedPacket`:**
`minkFourierPos (covTimeSmearedPacket hm χ t g) (onShellFourMom hm q) = (2π)³ (∫ χ) g(q)`. -/
theorem minkFourierPos_covTimeSmearedPacket_onShell {m : ℝ} (hm : 0 < m) (χ : TimeWindow1D)
    (t : ℝ) (g : MomProfile3D) (q : Fin 3 → ℝ) :
    minkFourierPos (covTimeSmearedPacket hm χ t g) (onShellFourMom hm q) =
      ((2 * Real.pi) ^ 3 : ℂ) * (∫ s : ℝ, χ.fn s) * g.fn q := by
  rw [covTimeSmearedPacket, minkFourierPos_timeSmearedPacket]
  have hsp : spatialVec (onShellFourMom hm q) = q := funext fun i => onShellFourMom_succ hm q i
  have h0 : onShellFourMom hm q 0 - omegaMass m (spatialVec (onShellFourMom hm q)) = 0 := by
    rw [hsp, onShellFourMom_zero, sub_self]
  have hcancel : ((g.mulTwoOmega hm).divTwoOmega hm).fn q = g.fn q := by
    change (((2 * omegaMass m q)⁻¹ : ℝ) : ℂ) * (((2 * omegaMass m q : ℝ) : ℂ) * g.fn q) = g.fn q
    rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (mul_pos two_pos (massShellEnergy_pos hm q)).ne'), one_mul]
  rw [h0, hsp, hcancel]; simp; ring

/-- **Exact On-Shell Vanishing of Time-Derivative Packets:**
`minkFourierPos (covTimeSmearedPacket hm χ.negDeriv t g)` vanishes identically on `H_m⁺`. -/
theorem minkFourierPos_covTimeSmearedPacket_negDeriv_onShell {m : ℝ} (hm : 0 < m)
    (χ : TimeWindow1D) (t : ℝ) (g : MomProfile3D) (q : Fin 3 → ℝ) :
    minkFourierPos (covTimeSmearedPacket hm χ.negDeriv t g) (onShellFourMom hm q) = 0 := by
  rw [minkFourierPos_covTimeSmearedPacket_onShell, χ.integral_negDeriv, mul_zero, zero_mul]

/-- **Fréchet-Space Time Derivative in `TestFn4D`:**
`(h⁻¹ : ℂ) • (timeSmearedPacket χ (t + h) g - timeSmearedPacket χ t g) → timeSmearedPacket χ.negDeriv t g`
in `TestFn4D` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_timeSmearedPacket_deriv {m : ℝ} (hm : 0 < m) (χ : TimeWindow1D) (t : ℝ)
    (g : MomProfile3D) :
    Tendsto (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ) •
        (timeSmearedPacket hm χ (t + h) g - timeSmearedPacket hm χ t g))
      (𝓝[≠] 0) (𝓝 (timeSmearedPacket hm χ.negDeriv t g)) := by
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds _ _]
  intro kn ε hε
  obtain ⟨Rχ, hRχ⟩ := χ.compact.isBounded.subset_closedBall (0 : ℝ)
  let T : ℝ := |t| + max Rχ 0 + 2
  choose Mf hMf_nn hMf using fun j => kgWavePacket_slab_bound hm g (by positivity : 0 ≤ T) kn.1 j
  have hχ_d2 (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, ‖iteratedDeriv (j + 2) χ.fn s‖ ≤ B := by
    have hcont : Continuous fun s : ℝ => ‖iteratedDeriv (j + 2) χ.fn s‖ :=
      (contDiff_iteratedDeriv_top χ.smooth (j + 2)).continuous.norm
    obtain ⟨s₀, hs₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv χ.compact (j + 2)).norm
    exact ⟨‖iteratedDeriv (j + 2) χ.fn s₀‖, norm_nonneg _, hs₀⟩
  choose B2 hB2_nn hB2 using hχ_d2
  let K : ℝ := ∑ j ∈ Finset.range (kn.2 + 1), (kn.2.choose j : ℝ) * B2 j * Mf (kn.2 - j)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB2_nn j)) (hMf_nn (kn.2 - j))
  let δ : ℝ := min 1 (ε / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh_ball hh_ne
  have hh_abs : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
  have hh_le1 : |h| ≤ 1 := (hh_abs.le).trans (min_le_left _ _)
  have hh_ne0 : h ≠ 0 := hh_ne
  refine (SchwartzMap.seminorm_le_bound ℂ kn.1 kn.2 _ (mul_nonneg hK_nn (abs_nonneg h)) fun X => ?_).trans_lt ?_
  · let r1 : ℝ → ℂ := fun s => ((h⁻¹ : ℝ) : ℂ) * (χ.fn (s - h) - χ.fn s) + deriv χ.fn s
    let r4 : Momentum → ℂ := fun Y => r1 (Y 0 - t)
    have hfn_eq : (⇑(((h⁻¹ : ℝ) : ℂ) • (timeSmearedPacket hm χ (t + h) g - timeSmearedPacket hm χ t g) -
        timeSmearedPacket hm χ.negDeriv t g) : Momentum → ℂ) = fun Y => r4 Y * kgWavePacket hm g Y := by
      funext Y
      simp only [sub_apply, smul_apply, timeSmearedPacket_apply,
        TimeWindow1D.negDeriv, r4, r1, smul_eq_mul, sub_add_eq_sub_sub]
      ring
    rw [hfn_eq]
    by_cases hX0 : |X 0| ≤ T
    · have hderiv_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv χ.fn) := by
        simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_top χ.smooth 1
      have hr1_sm : ContDiff ℝ (⊤ : ℕ∞) r1 :=
        (contDiff_const.mul ((χ.smooth.comp (contDiff_id.sub contDiff_const)).sub χ.smooth)).add hderiv_sm
      have hr4_sm : ContDiff ℝ (⊤ : ℕ∞) r4 :=
        hr1_sm.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff).sub contDiff_const)
      have hr1_bd (j : ℕ) (s : ℝ) : ‖iteratedDeriv j r1 s‖ ≤ B2 j * |h| := by
        let u : ℝ → ℂ := iteratedDeriv j χ.fn
        have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_iteratedDeriv_top χ.smooth j
        have hit_r1 : iteratedDeriv j r1 s = ((h⁻¹ : ℝ) : ℂ) * (u (s - h) - u s) + deriv u s := by
          have hlin : ∀ (r : ℕ) (x : ℝ),
              iteratedDeriv r r1 x =
                ((h⁻¹ : ℝ) : ℂ) * (iteratedDeriv r χ.fn (x - h) - iteratedDeriv r χ.fn x) +
                  iteratedDeriv (r + 1) χ.fn x := by
            intro r; induction r with
            | zero => intro x; simp [r1, iteratedDeriv_zero, iteratedDeriv_one]
            | succ r ih =>
              intro x
              rw [iteratedDeriv_succ, show iteratedDeriv r r1 = fun z =>
                  ((h⁻¹ : ℝ) : ℂ) * (iteratedDeriv r χ.fn (z - h) - iteratedDeriv r χ.fn z) +
                    iteratedDeriv (r + 1) χ.fn z from funext ih]
              have hr_sm := contDiff_iteratedDeriv_top χ.smooth r
              have hr1_sm' := contDiff_iteratedDeriv_top χ.smooth (r + 1)
              have hd1 : HasDerivAt (fun z => iteratedDeriv r χ.fn (z - h))
                  (iteratedDeriv (r + 1) χ.fn (x - h)) x := by
                have h1 := (hr_sm.differentiable (by simp) (x - h)).hasDerivAt
                have h2 : HasDerivAt (fun z : ℝ => z - h) (1 : ℝ) x := by
                  simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x h)
                have h3 := HasDerivAt.scomp x h1 h2
                rw [one_smul, ← iteratedDeriv_succ] at h3
                exact h3
              have hd2 : HasDerivAt (iteratedDeriv r χ.fn) (iteratedDeriv (r + 1) χ.fn x) x := by
                simpa [iteratedDeriv_succ] using (hr_sm.differentiable (by simp) x).hasDerivAt
              have hd3 : HasDerivAt (iteratedDeriv (r + 1) χ.fn) (iteratedDeriv (r + 2) χ.fn x) x := by
                simpa [iteratedDeriv_succ] using (hr1_sm'.differentiable (by simp) x).hasDerivAt
              exact (((hd1.fun_sub hd2).const_mul ((h⁻¹ : ℝ) : ℂ)).fun_add hd3).deriv
          simpa [u, iteratedDeriv_succ] using hlin j s
        rw [hit_r1]
        let ψ : ℝ → ℂ := fun z => u (s - z) - u s + (z : ℂ) * deriv u s
        have hψ_diff : ∀ z : ℝ, HasDerivAt ψ (deriv u s - deriv u (s - z)) z := fun z => by
          have h1 : HasDerivAt (fun w => u (s - w)) (-(deriv u (s - z))) z := by
            have hd := (hu_sm.differentiable (by simp) (s - z)).hasDerivAt
            have hsub : HasDerivAt (fun w : ℝ => s - w) (-1 : ℝ) z := by
              simpa using (hasDerivAt_const z s).fun_sub (hasDerivAt_id z)
            have hc : HasDerivAt (fun w => u (s - w)) ((-1 : ℝ) • deriv u (s - z)) z := hd.scomp z hsub
            rwa [neg_one_smul] at hc
          have h2 : HasDerivAt (fun w : ℝ => (w : ℂ) * deriv u s) (deriv u s) z := by
            simpa using (hasDerivAt_id z).ofReal_comp.mul_const (deriv u s)
          have h3 := (h1.sub_const (u s)).fun_add h2
          have hval : -deriv u (s - z) + deriv u s = deriv u s - deriv u (s - z) := by ring
          rwa [hval] at h3
        have hdu_lip : ∀ z : ℝ, ‖deriv u s - deriv u (s - z)‖ ≤ B2 j * |z| := fun z => by
          have hdu_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv u) := by
            simpa [u, ← iteratedDeriv_succ] using contDiff_iteratedDeriv_top χ.smooth (j + 1)
          have hbd : ∀ x : ℝ, ‖deriv (deriv u) x‖ ≤ B2 j := fun x => by
            have heq : deriv (deriv u) x = iteratedDeriv (j + 2) χ.fn x := by simp [u, iteratedDeriv_succ]
            rw [heq]; exact hB2 j x
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv u)
            (fun x _ => (hdu_sm.differentiable (by simp) x).hasDerivAt.differentiableAt)
            (fun x _ => hbd x) convex_univ (Set.mem_univ (s - z)) (Set.mem_univ s)
          simpa [sub_sub_cancel, Real.norm_eq_abs] using hmv
        have hψ_bd : ‖ψ h‖ ≤ B2 j * |h| * |h| := by
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := ψ)
            (s := Set.uIcc 0 h) (C := B2 j * |h|)
            (fun z _ => (hψ_diff z).differentiableAt)
            (fun z hz => by
              rw [(hψ_diff z).deriv]
              have hz_le : |z| ≤ |h| := by
                rw [Set.mem_uIcc] at hz
                rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
                · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
              exact (hdu_lip z).trans (mul_le_mul_of_nonneg_left hz_le (hB2_nn j)))
            (convex_uIcc 0 h) Set.left_mem_uIcc Set.right_mem_uIcc
          have hψ0 : ψ 0 = 0 := by simp [ψ]
          simpa [hψ0, Real.norm_eq_abs] using hmv
        have heq_ψ : ((h⁻¹ : ℝ) : ℂ) * (u (s - h) - u s) + deriv u s = ((h⁻¹ : ℝ) : ℂ) * ψ h := by
          dsimp only [ψ]
          have hneC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne0
          rw [Complex.ofReal_inv]; field_simp [hneC]
        rw [heq_ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
        calc |h|⁻¹ * ‖ψ h‖ ≤ |h|⁻¹ * (B2 j * |h| * |h|) :=
              mul_le_mul_of_nonneg_left hψ_bd (inv_nonneg.mpr (abs_nonneg h))
          _ = B2 j * |h| := by
              have habs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh_ne0
              field_simp [habs_ne]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := r4) (g := kgWavePacket hm g) (n := kn.2)
        hr4_sm (contDiff_kgWavePacket hm g) X (WithTop.coe_le_coe.mpr le_top)
      calc ‖X‖ ^ kn.1 * ‖iteratedFDeriv ℝ kn.2 (fun Y => r4 Y * kgWavePacket hm g Y) X‖
          ≤ ∑ j ∈ Finset.range (kn.2 + 1), (kn.2.choose j : ℝ) * ‖iteratedFDeriv ℝ j r4 X‖ *
              (‖X‖ ^ kn.1 * ‖iteratedFDeriv ℝ (kn.2 - j) (kgWavePacket hm g) X‖) := by
            refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg X) kn.1)).trans_eq ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j ∈ Finset.range (kn.2 + 1), (kn.2.choose j : ℝ) * (B2 j * |h|) * Mf (kn.2 - j) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  ((norm_iteratedFDeriv_timeComp_le hr1_sm t j X).trans (hr1_bd j _)) (Nat.cast_nonneg _))
                (hMf (kn.2 - j) X hX0) (by positivity)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB2_nn j) (abs_nonneg h)))
        _ = K * |h| := by dsimp only [K]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    · have hev : (fun Y : Momentum => r4 Y * kgWavePacket hm g Y) =ᶠ[𝓝 X] 0 := by
        have hopen : IsOpen {Y : Momentum | max Rχ 0 + 1 < |Y 0 - t|} :=
          isOpen_lt continuous_const (((continuous_apply 0).sub continuous_const).abs)
        have hmem : X ∈ {Y : Momentum | max Rχ 0 + 1 < |Y 0 - t|} := by
          change max Rχ 0 + 1 < |X 0 - t|; push Not at hX0
          have htri : |X 0| ≤ |X 0 - t| + |t| := by simpa using abs_add_le (X 0 - t) t
          linarith
        filter_upwards [hopen.mem_nhds hmem] with Y hY
        have hnot1 : Y 0 - t ∉ tsupport χ.fn := fun hm' => by
          have hle : |Y 0 - t| ≤ max Rχ 0 :=
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hRχ hm' : |Y 0 - t| ≤ Rχ).trans (le_max_left _ _)
          linarith [show max Rχ 0 + 1 < |Y 0 - t| from hY]
        have hnot2 : Y 0 - t - h ∉ tsupport χ.fn := fun hm' => by
          have hle : |Y 0 - t - h| ≤ max Rχ 0 :=
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hRχ hm' : |Y 0 - t - h| ≤ Rχ).trans (le_max_left _ _)
          have htri : |Y 0 - t| ≤ |Y 0 - t - h| + |h| := by simpa using abs_add_le (Y 0 - t - h) h
          linarith [show max Rχ 0 + 1 < |Y 0 - t| from hY]
        have hd0 : deriv χ.fn (Y 0 - t) = 0 := by
          have hev' : χ.fn =ᶠ[𝓝 (Y 0 - t)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot1
          rw [hev'.deriv_eq]; simp
        simp [r4, r1, image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2, hd0]
      have hzero_it : iteratedFDeriv ℝ kn.2 (fun Y : Momentum => r4 Y * kgWavePacket hm g Y) X = 0 := by
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev kn.2).eq_of_nhds]; simp
      rw [hzero_it, norm_zero, mul_zero]
      exact mul_nonneg hK_nn (abs_nonneg h)
  · have hh_lt : |h| < ε / (K + 1) := hh_abs.trans_le (min_le_right _ _)
    rcases eq_or_lt_of_le hK_nn with hK0 | hK_pos
    · rw [← hK0, zero_mul]; exact hε
    · calc K * |h| < K * (ε / (K + 1)) := mul_lt_mul_of_pos_left hh_lt hK_pos
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
