/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.TimeSmearedPacket4D

/-!
# 3D Oscillatory Integration by Parts & Localized Leibniz Derivative Bounds

Provides the shared oscillatory-integral infrastructure for both velocity-cone rapid decay and the
Ruelle `O((1 + |t|)^{-3/2})` dispersive bound:

1. **Euclidean Norm Helpers & 3D Coordinate Derivatives (`euc3Sq`, `coordDeriv3`,
   `integral_coordDeriv3_eq_zero`).**
2. **General 3D Oscillatory Integration by Parts (`kgWavePacket_ibp_vecField`):**
   `∫ kgPhase hm t x p * h p = I * ∑ j, ∫ kgPhase hm t x p * coordDeriv3 j (w j * h) p`
   whenever `∑ j, w j p * (x j - t * v_j(p)) = 1` on `tsupport h`.
3. **Localized `ContDiffAt` Leibniz & Reciprocal Derivative Bounds
   (`norm_iteratedFDeriv_mul_le_at`, `norm_iteratedFDeriv_smul_le_at`,
   `norm_iteratedFDeriv_inv_le_of_lower`).**
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: 3D Euclidean Squared Norm & Coordinate Derivatives -/

/-- Euclidean squared norm `u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2` on `Fin 3 → ℝ`. -/
def euc3Sq (u : Fin 3 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

lemma euc3Sq_nonneg (u : Fin 3 → ℝ) : 0 ≤ euc3Sq u := by unfold euc3Sq; positivity

lemma contDiff_euc3Sq : ContDiff ℝ (⊤ : ℕ∞) euc3Sq :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiff.pow 2).add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)).contDiff.pow 2)).add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.pow 2)

lemma norm_sq_le_euc3Sq (u : Fin 3 → ℝ) : ‖u‖ ^ 2 ≤ euc3Sq u := by
  have hle : ‖u‖ ≤ Real.sqrt (euc3Sq u) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i; rw [Real.norm_eq_abs]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]; unfold euc3Sq
    fin_cases i
    · change u 0 ^ 2 ≤ _; linarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    · change u 1 ^ 2 ≤ _; linarith [sq_nonneg (u 0), sq_nonneg (u 2)]
    · change u 2 ^ 2 ≤ _; linarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  calc ‖u‖ ^ 2 ≤ (Real.sqrt (euc3Sq u)) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hle 2
    _ = euc3Sq u := Real.sq_sqrt (euc3Sq_nonneg u)

lemma euc3Sq_le_three_norm_sq (u : Fin 3 → ℝ) : euc3Sq u ≤ 3 * ‖u‖ ^ 2 := by
  have h (i : Fin 3) : u i ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
    rw [← sq_abs (u i)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold euc3Sq; linarith [h 0, h 1, h 2]

/-- Single-coordinate partial derivative `∂_{p_i} f` on `Fin 3 → ℝ`. -/
def coordDeriv3 (i : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (p : Fin 3 → ℝ) : ℂ :=
  fderiv ℝ f p (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ))

lemma contDiff_coordDeriv3 {f : (Fin 3 → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (coordDeriv3 i f) :=
  (ContinuousLinearMap.apply ℝ ℂ (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

lemma hasCompactSupport_coordDeriv3 {f : (Fin 3 → ℝ) → ℂ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (coordDeriv3 i f) :=
  HasCompactSupport.of_support_subset_isCompact hf fun p hp => by
    by_contra hnot
    have hev : f =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hp (show fderiv ℝ f p (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)) = 0 by
      rw [hev.fderiv_eq]; simp)

lemma tsupport_coordDeriv3_subset {f : (Fin 3 → ℝ) → ℂ} (i : Fin 3) :
    tsupport (coordDeriv3 i f) ⊆ tsupport f :=
  closure_minimal (fun p hp => by
    by_contra hnot
    have hev : f =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hp (show fderiv ℝ f p (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)) = 0 by
      rw [hev.fderiv_eq]; simp)) isClosed_closure

/-- 1D total derivative of a smooth compactly supported function on `Fin 3 → ℝ` integrates to `0`. -/
lemma integral_coordDeriv3_eq_zero (i : Fin 3) {u : (Fin 3 → ℝ) → ℂ}
    (hu_sm : ContDiff ℝ (⊤ : ℕ∞) u) (hu_comp : HasCompactSupport u) :
    ∫ p : Fin 3 → ℝ, coordDeriv3 i u p = 0 := by
  have hF_int : Integrable (coordDeriv3 i u) volume :=
    (contDiff_coordDeriv3 hu_sm i).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_coordDeriv3 hu_comp i)
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  rw [← hmp.symm.integral_comp' (g := coordDeriv3 i u)]
  have hcomp_int : Integrable (fun q : ℝ × (Fin 2 → ℝ) =>
      coordDeriv3 i u ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hmp.symm.integrable_comp_of_integrable hF_int
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hcomp_int]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
  let ins : ℝ → (Fin 3 → ℝ) := fun s => i.insertNth (α := fun _ : Fin 3 => ℝ) s y
  have hins_eq (s : ℝ) : ins s = ins 0 + s • Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) := by
    ext j; simp only [ins, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp
  have hins_deriv (s : ℝ) : HasDerivAt ins (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)) s := by
    have heq : ins = fun r => ins 0 + r • Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) := funext hins_eq
    have h1 := (hasDerivAt_const s (ins 0)).fun_add
      ((hasDerivAt_id s).smul_const (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)))
    rw [zero_add, one_smul] at h1
    rwa [heq]
  let v : ℝ → ℂ := fun s => u (ins s)
  have hv_deriv (s : ℝ) : HasDerivAt v (coordDeriv3 i u (ins s)) s :=
    (hu_sm.differentiable (by simp) (ins s)).hasFDerivAt.comp_hasDerivAt s (hins_deriv s)
  have hslice_eq : (fun s : ℝ => coordDeriv3 i u
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm (s, y))) = deriv v :=
    funext fun s => (hv_deriv s).deriv.symm
  rw [hslice_eq]
  obtain ⟨R, hR⟩ := hu_comp.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  have hv_zero : ∀ s : ℝ, R < |s| → v s = 0 := fun s hs => by
    have hnot : ins s ∉ tsupport u := fun hm' => by
      have hnorm : ‖ins s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm'
      have hs_le : |s| ≤ R := by
        simpa [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] using (norm_le_pi_norm (ins s) i).trans hnorm
      linarith
    exact show u (ins s) = 0 from image_eq_zero_of_notMem_tsupport hnot
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v :=
    hu_sm.comp (by
      have heq : ins = fun r => ins 0 + r • Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) := funext hins_eq
      rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
  have hv_comp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0)) (b := max R 0)) fun s hs => by
      by_contra hnot
      have hgt : max R 0 < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith
        · rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith
      exact hs (hv_zero s (lt_of_le_of_lt (le_max_left R 0) hgt))
  have hI := integral_of_hasDerivAt_of_tendsto (fun s => (hv_sm.differentiable (by simp) s).hasDerivAt)
    ((hv_sm.continuous_deriv (by simp)).integrable_of_hasCompactSupport hv_comp.deriv)
    (tendsto_const_nhds.congr' <| Filter.eventually_atBot.mpr ⟨-(max R 0 + 1), fun s hs =>
      (hv_zero s (by rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm⟩)
    (tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨max R 0 + 1, fun s hs =>
      (hv_zero s (by rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0])).symm⟩)
  simpa using hI

/-! ### Section 2: Klein–Gordon Phase & General Vector-Field IBP -/

/-- Phase function `p ↦ e^{-i (ω_m(p) t - p · x)}`. -/
def kgPhase {m : ℝ} (hm : 0 < m) (t : ℝ) (x : Fin 3 → ℝ) (p : Fin 3 → ℝ) : ℂ :=
  Complex.exp (-I * (minkDot (onShellFourMom hm p) (mkMomentum t x) : ℂ))

lemma norm_kgPhase {m : ℝ} (hm : 0 < m) (t : ℝ) (x p : Fin 3 → ℝ) : ‖kgPhase hm t x p‖ = 1 := by
  unfold kgPhase
  rw [show -I * (minkDot (onShellFourMom hm p) (mkMomentum t x) : ℂ) =
    ((-minkDot (onShellFourMom hm p) (mkMomentum t x) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma contDiff_kgPhase {m : ℝ} (hm : 0 < m) (t : ℝ) (x : Fin 3 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kgPhase hm t x) := by
  have hc (μ : Fin 4) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
    (contDiff_onShellFourMom hm)
  have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun p => minkDot (onShellFourMom hm p) (mkMomentum t x)) :=
    ((((hc 0).mul contDiff_const).sub ((hc 1).mul contDiff_const)).sub
      ((hc 2).mul contDiff_const)).sub ((hc 3).mul contDiff_const)
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdot))

lemma coordDeriv3_kgPhase {m : ℝ} (hm : 0 < m) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) (p : Fin 3 → ℝ) :
    coordDeriv3 i (kgPhase hm t x) p =
      I * ((x i - t * massVelocity hm p i : ℝ) : ℂ) * kgPhase hm t x p := by
  let γ : ℝ → (Fin 3 → ℝ) := fun s => p + s • Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)
  have hγ : HasDerivAt γ (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) p).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)))
    rwa [zero_add, one_smul] at h1
  have hγ0 : γ 0 = p := by simp [γ]
  have hω : HasDerivAt (fun s => omegaMass m (γ s)) (massVelocity hm p i) 0 := by
    have hsq : HasDerivAt (fun s => m ^ 2 + ∑ j : Fin 3, (γ s j) ^ 2) (2 * p i) 0 := by
      have hsum : HasDerivAt (fun s => ∑ j : Fin 3, (γ s j) ^ 2) (2 * p i) 0 := by
        have h1 := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j s => (γ s j) ^ 2)
          (A' := fun j => 2 * p j * (if j = i then (1 : ℝ) else 0)) (x := (0 : ℝ)) fun j _ => by
            have hc := hasDerivAt_pi.mp hγ j
            have hp2 := hc.fun_mul hc
            have hsq_fn : (fun s => γ s j * γ s j) = fun s => (γ s j) ^ 2 := funext fun s => (sq _).symm
            rw [hsq_fn, hγ0] at hp2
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
      simpa using (hasDerivAt_const (0 : ℝ) (m ^ 2)).fun_add hsum
    have hne0 : m ^ 2 + ∑ j : Fin 3, (γ 0 j) ^ 2 ≠ 0 := by
      rw [hγ0]; exact (massShellEnergy_sq_arg_pos hm p).ne'
    have hres := hsq.sqrt hne0
    have hval : 2 * p i / (2 * Real.sqrt (m ^ 2 + ∑ j : Fin 3, (γ 0 j) ^ 2)) = massVelocity hm p i := by
      rw [hγ0]; unfold massVelocity; simp only [Pi.smul_apply, smul_eq_mul]
      have hpos : omegaMass m p ≠ 0 := (massShellEnergy_pos hm p).ne'
      change 2 * p i / (2 * omegaMass m p) = (omegaMass m p)⁻¹ * p i
      field_simp [hpos]
    rwa [hval] at hres
  have hdot : HasDerivAt (fun s => minkDot (onShellFourMom hm (γ s)) (mkMomentum t x))
      (massVelocity hm p i * t - x i) 0 := by
    have h0 := hω.mul_const t
    have hk (j : Fin 3) : HasDerivAt (fun s => γ s j * x j)
        ((if j = i then (1 : ℝ) else 0) * x j) 0 := by
      simpa [Pi.single_apply] using (hasDerivAt_pi.mp hγ j).mul_const (x j)
    have htot := ((h0.fun_sub (hk 0)).fun_sub (hk 1)).fun_sub (hk 2)
    have hfn_eq : (fun s => omegaMass m (γ s) * t - γ s 0 * x 0 - γ s 1 * x 1 - γ s 2 * x 2) =
        fun s => minkDot (onShellFourMom hm (γ s)) (mkMomentum t x) := funext fun s => by
      unfold minkDot; simp [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
        onShellFourMom_three, mkMomentum]
    have hder_eq : massVelocity hm p i * t - (if (0 : Fin 3) = i then 1 else 0) * x 0 -
        (if (1 : Fin 3) = i then 1 else 0) * x 1 - (if (2 : Fin 3) = i then 1 else 0) * x 2 =
        massVelocity hm p i * t - x i := by fin_cases i <;> simp
    rwa [hfn_eq, hder_eq] at htot
  have hexp : HasDerivAt (fun s => kgPhase hm t x (γ s))
      (kgPhase hm t x p * (-I * ((massVelocity hm p i * t - x i : ℝ) : ℂ))) 0 := by
    simpa [kgPhase, hγ0] using ((hdot.ofReal_comp).const_mul (-I)).cexp
  have hcomp : HasDerivAt (fun s => kgPhase hm t x (γ s)) (coordDeriv3 i (kgPhase hm t x) p) 0 := by
    have hf : HasFDerivAt (kgPhase hm t x) (fderiv ℝ (kgPhase hm t x) p) (γ 0) := by
      rw [hγ0]; exact ((contDiff_kgPhase hm t x).differentiable (by simp) p).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ
  rw [hcomp.unique hexp]; push_cast; ring

/-- **General 3D Oscillatory Integration-by-Parts Identity:**
If `w j * h` is `C^∞` with compact support and `∑ j, w j p * (x j - t * v_j(p)) = 1` on
`tsupport h`, then
`∫ kgPhase hm t x p * h p = I * ∑ j, ∫ kgPhase hm t x p * coordDeriv3 j (fun p => w j p * h p) p`. -/
theorem kgWavePacket_ibp_vecField {m : ℝ} (hm : 0 < m) (t : ℝ) (x : Fin 3 → ℝ)
    {h : (Fin 3 → ℝ) → ℂ} (w : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (hwh_sm : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun p => w j p * h p))
    (hwh_comp : ∀ j, HasCompactSupport (fun p => w j p * h p))
    (hdot1 : ∀ p ∈ tsupport h, ∑ j : Fin 3, w j p * ((x j - t * massVelocity hm p j : ℝ) : ℂ) = 1) :
    ∫ p : Fin 3 → ℝ, kgPhase hm t x p * h p =
      I * ∑ j : Fin 3, ∫ p : Fin 3 → ℝ, kgPhase hm t x p * coordDeriv3 j (fun q => w j q * h q) p := by
  have hprod_deriv (j : Fin 3) (p : Fin 3 → ℝ) :
      coordDeriv3 j (fun q => kgPhase hm t x q * (w j q * h q)) p =
        I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p) +
        kgPhase hm t x p * coordDeriv3 j (fun q => w j q * h q) p := by
    have he := ((contDiff_kgPhase hm t x).differentiable (by simp) p).hasFDerivAt
    have hu := ((hwh_sm j).differentiable (by simp) p).hasFDerivAt
    have hm' := he.fun_mul hu
    have hval : coordDeriv3 j (fun q => kgPhase hm t x q * (w j q * h q)) p =
        (fderiv ℝ (fun q => kgPhase hm t x q * (w j q * h q)) p)
          (Pi.single (M := fun _ : Fin 3 => ℝ) j (1 : ℝ)) := rfl
    rw [hval, hm'.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change kgPhase hm t x p * coordDeriv3 j (fun q => w j q * h q) p +
      (w j p * h p) * coordDeriv3 j (kgPhase hm t x) p = _
    rw [coordDeriv3_kgPhase hm t x j p]; ring
  have hint_term1 (j : Fin 3) : Integrable (fun p : Fin 3 → ℝ =>
      I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p)) volume := by
    have hvel : Continuous fun p : Fin 3 → ℝ => ((x j - t * massVelocity hm p j : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul
        ((continuous_apply j).comp (contDiff_massVelocity hm).continuous)))
    exact (((continuous_const.mul hvel).mul (contDiff_kgPhase hm t x).continuous).mul
      (hwh_sm j).continuous).integrable_of_hasCompactSupport (hwh_comp j).mul_left
  have hint_term2 (j : Fin 3) : Integrable (fun p : Fin 3 → ℝ =>
      kgPhase hm t x p * coordDeriv3 j (fun q => w j q * h q) p) volume :=
    ((contDiff_kgPhase hm t x).continuous.mul
      (contDiff_coordDeriv3 (hwh_sm j) j).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv3 (hwh_comp j) j).mul_left
  have hzero (j : Fin 3) :
      (∫ p : Fin 3 → ℝ, I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p)) +
      (∫ p : Fin 3 → ℝ, kgPhase hm t x p * coordDeriv3 j (fun q => w j q * h q) p) = 0 := by
    rw [← integral_add (hint_term1 j) (hint_term2 j)]
    have hcongr : (fun p : Fin 3 → ℝ =>
        I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p) +
        kgPhase hm t x p * coordDeriv3 j (fun q => w j q * h q) p) =
        coordDeriv3 j (fun q => kgPhase hm t x q * (w j q * h q)) := funext fun p => (hprod_deriv j p).symm
    rw [hcongr]
    exact integral_coordDeriv3_eq_zero j ((contDiff_kgPhase hm t x).mul (hwh_sm j)) (hwh_comp j).mul_left
  have hsum0 : (∑ j : Fin 3, ∫ p : Fin 3 → ℝ,
        I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p)) +
      (∑ j : Fin 3, ∫ p : Fin 3 → ℝ,
        kgPhase hm t x p * coordDeriv3 j (fun q => w j q * h q) p) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => hzero j
  have hsum1 : (∑ j : Fin 3, ∫ p : Fin 3 → ℝ,
        I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p)) =
      I * ∫ p : Fin 3 → ℝ, kgPhase hm t x p * h p := by
    rw [← integral_finsetSum _ fun j _ => hint_term1 j, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change ∑ j : Fin 3, I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p) =
      I * (kgPhase hm t x p * h p)
    by_cases hp : p ∈ tsupport h
    · have hfac : ∑ j : Fin 3, I * ((x j - t * massVelocity hm p j : ℝ) : ℂ) * kgPhase hm t x p * (w j p * h p) =
          I * (kgPhase hm t x p * h p) * ∑ j : Fin 3, w j p * ((x j - t * massVelocity hm p j : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hdot1 p hp, mul_one]
    · have hh0 : h p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp [hh0]
  rw [hsum1] at hsum0
  linear_combination -I * hsum0 + (∫ p : Fin 3 → ℝ, kgPhase hm t x p * h p) * Complex.I_sq

/-! ### Section 3: Localized `ContDiffAt` Leibniz & Reciprocal Derivative Bounds -/

private lemma exists_global_smooth_agree_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 3 → ℝ) → F} {y : Fin 3 → ℝ} (n : ℕ) (hf : ContDiffAt ℝ (n : ℕ∞) f y) :
    ∃ f' : (Fin 3 → ℝ) → F, ContDiff ℝ (n : ℕ∞) f' ∧ f' =ᶠ[𝓝 y] f := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn (m := (n : ℕ∞)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let β : (Fin 3 → ℝ) → ℝ := fun z => Real.smoothTransition (2 - 12 * euc3Sq (z - y) / r ^ 2)
  have hβ_sm : ContDiff ℝ (n : ℕ∞) β :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_euc3Sq.comp (contDiff_id.sub contDiff_const))).div_const _))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hβ_one : ∀ z ∈ Metric.ball y (r / 6), β z = 1 := fun z hz => by
    have hlt : ‖z - y‖ < r / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have heuc : euc3Sq (z - y) ≤ 3 * (r / 6) ^ 2 :=
      (euc3Sq_le_three_norm_sq (z - y)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2) (by norm_num))
    have hdiv : 12 * euc3Sq (z - y) / r ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hr_pos)]; nlinarith
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hβ_zero : ∀ z : Fin 3 → ℝ, r / 2 ≤ ‖z - y‖ → β z = 0 := fun z hz => by
    have heuc : (r / 2) ^ 2 ≤ euc3Sq (z - y) :=
      (pow_le_pow_left₀ (by positivity) hz 2).trans (norm_sq_le_euc3Sq _)
    have hdiv : 2 ≤ 12 * euc3Sq (z - y) / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]; nlinarith
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨fun z => β z • f z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖z - y‖ < 3 * r / 4
    · have hz_u : z ∈ Metric.ball y r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
      exact hβ_sm.contDiffAt.smul (hu_cd.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz_u) hr_sub))
    · have hopen : IsOpen {w : Fin 3 → ℝ | r / 2 < ‖w - y‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hz_mem : z ∈ {w : Fin 3 → ℝ | r / 2 < ‖w - y‖} := by push Not at hz; change r / 2 < ‖z - y‖; linarith
      have hev : (fun w => β w • f w) =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun w hw => by simp [hβ_zero w (le_of_lt hw)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [Metric.ball_mem_nhds y (by positivity : 0 < r / 6)] with z hz
    simp [hβ_one z hz]

/-- Localized `ContDiffAt` Leibniz bound for products `f * g`. -/
lemma norm_iteratedFDeriv_mul_le_at {F : Type*} [NormedRing F] [NormedAlgebra ℝ F]
    {f g : (Fin 3 → ℝ) → F} {y : Fin 3 → ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f y) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g y) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) y‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (n - i) g y‖ := by
  obtain ⟨f', hf'_sm, hf'_eq⟩ := exists_global_smooth_agree_at n (hf.of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨g', hg'_sm, hg'_eq⟩ := exists_global_smooth_agree_at n (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  have hprod : (fun z => f' z * g' z) =ᶠ[𝓝 y] (fun z => f z * g z) :=
    hf'_eq.mul hg'_eq
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ hprod n).eq_of_nhds]
  have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) hf'_sm hg'_sm y le_rfl
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hf'_eq i).eq_of_nhds,
    (Filter.EventuallyEq.iteratedFDeriv ℝ hg'_eq (n - i)).eq_of_nhds]

/-- Localized `ContDiffAt` Leibniz bound for scalar products `f • g`. -/
lemma norm_iteratedFDeriv_smul_le_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 3 → ℝ) → ℝ} {g : (Fin 3 → ℝ) → F} {y : Fin 3 → ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f y) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g y) :
    ‖iteratedFDeriv ℝ n (fun z => f z • g z) y‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (n - i) g y‖ := by
  obtain ⟨f', hf'_sm, hf'_eq⟩ := exists_global_smooth_agree_at n (hf.of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨g', hg'_sm, hg'_eq⟩ := exists_global_smooth_agree_at n (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  have hprod : (fun z => f' z • g' z) =ᶠ[𝓝 y] (fun z => f z • g z) :=
    hf'_eq.smul hg'_eq
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ hprod n).eq_of_nhds]
  have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := n) hf'_sm hg'_sm y le_rfl
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hf'_eq i).eq_of_nhds,
    (Filter.EventuallyEq.iteratedFDeriv ℝ hg'_eq (n - i)).eq_of_nhds]

/-- Strong-induction uniform bound on `‖iteratedFDeriv ℝ k (fun y => (f y)⁻¹) x‖` from a uniform
positive lower bound `0 < c ≤ f` and derivative bounds on `f` over an open set `U`. -/
lemma norm_iteratedFDeriv_inv_le_of_lower (k : ℕ) {c : ℝ} (hc : 0 < c)
    (M : ℕ → ℝ) (hM_nn : ∀ r, 0 ≤ M r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ),
      IsOpen U → ContDiffOn ℝ (⊤ : ℕ∞) f U → (∀ y ∈ U, c ≤ f y) →
      (∀ r ≤ k, ∀ y ∈ U, ‖iteratedFDeriv ℝ r f y‖ ≤ M r) →
      ∀ y ∈ U, ‖iteratedFDeriv ℝ k (fun z => (f z)⁻¹) y‖ ≤ B := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun U f _ _ hlow _ y hy => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_inv, abs_of_pos (lt_of_lt_of_le hc (hlow y hy))]
      exact inv_anti₀ hc (hlow y hy)
    | succ k' =>
      have hsub : ∀ j : Fin (k' + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ),
          IsOpen U → ContDiffOn ℝ (⊤ : ℕ∞) f U → (∀ y ∈ U, c ≤ f y) →
          (∀ r ≤ j.1, ∀ y ∈ U, ‖iteratedFDeriv ℝ r f y‖ ≤ M r) →
          ∀ y ∈ U, ‖iteratedFDeriv ℝ j.1 (fun z => (f z)⁻¹) y‖ ≤ B :=
        fun j => ih j.1 j.2
      choose Bj hBj_nn hBj using hsub
      let B2 : Fin (k' + 1) → ℝ := fun j =>
        ∑ l : Fin (j.1 + 1), (j.1.choose l.1 : ℝ) *
          Bj ⟨l.1, by omega⟩ * Bj ⟨j.1 - l.1, by omega⟩
      have hB2_nn (j : Fin (k' + 1)) : 0 ≤ B2 j :=
        Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBj_nn _)) (hBj_nn _)
      let B : ℝ := ∑ j : Fin (k' + 1), (k'.choose j.1 : ℝ) * B2 j * M (k' - j.1 + 1)
      refine ⟨B, Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB2_nn j)) (hM_nn _),
        fun U f hU hsm hlow hbd y hy => ?_⟩
      have hnorm_succ : ‖iteratedFDeriv ℝ (k' + 1) (fun z => (f z)⁻¹) y‖ =
          ‖iteratedFDeriv ℝ k' (fderiv ℝ fun z => (f z)⁻¹) y‖ := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          (continuousMultilinearCurryRightEquiv' ℝ k' (Fin 3 → ℝ) ℝ).symm.norm_map]
      rw [hnorm_succ]
      have hfd_eq : fderiv ℝ (fun z => (f z)⁻¹) =ᶠ[𝓝 y]
          fun z => (-((f z)⁻¹ * (f z)⁻¹)) • fderiv ℝ f z := by
        filter_upwards [hU.mem_nhds hy] with z hz
        have hfat : ContDiffAt ℝ (⊤ : ℕ∞) f z := hsm.contDiffAt (hU.mem_nhds hz)
        have hfz_ne : f z ≠ 0 := (lt_of_lt_of_le hc (hlow z hz)).ne'
        have h1 := (hasDerivAt_inv hfz_ne).hasFDerivAt.comp z (hfat.differentiableAt (by simp)).hasFDerivAt
        have hlin : (ContinuousLinearMap.toSpanSingleton ℝ (-(f z ^ 2)⁻¹)).comp (fderiv ℝ f z) =
            (-((f z)⁻¹ * (f z)⁻¹)) • fderiv ℝ f z := by
          ext v; simp [smul_eq_mul, sq]; ring
        exact h1.fderiv.trans hlin
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hfd_eq k').eq_of_nhds]
      have hfat : ContDiffAt ℝ (⊤ : ℕ∞) f y := hsm.contDiffAt (hU.mem_nhds hy)
      have hinv_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (f z)⁻¹) y :=
        hfat.inv (lt_of_lt_of_le hc (hlow y hy)).ne'
      have hsq_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => -((f z)⁻¹ * (f z)⁻¹)) y :=
        (hinv_at.mul hinv_at).neg
      have hfd_at : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) y :=
        hfat.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      refine (norm_iteratedFDeriv_smul_le_at k' hsq_at hfd_at).trans ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ => ?_
      have hneg_sq : ‖iteratedFDeriv ℝ j.1 (fun z => -((f z)⁻¹ * (f z)⁻¹)) y‖ ≤ B2 j := by
        change ‖iteratedFDeriv ℝ j.1 (-fun z => (f z)⁻¹ * (f z)⁻¹) y‖ ≤ B2 j
        rw [iteratedFDeriv_neg_apply, norm_neg]
        refine (norm_iteratedFDeriv_mul_le_at j.1 hinv_at hinv_at).trans ?_
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_le_sum fun l _ => mul_le_mul
          (mul_le_mul_of_nonneg_left (hBj ⟨l.1, by omega⟩ U f hU hsm hlow (fun r hr => hbd r (by omega)) y hy)
            (Nat.cast_nonneg _))
          (hBj ⟨j.1 - l.1, by omega⟩ U f hU hsm hlow (fun r hr => hbd r (by omega)) y hy)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hBj_nn _))
      have hf_der : ‖iteratedFDeriv ℝ (k' - j.1) (fderiv ℝ f) y‖ ≤ M (k' - j.1 + 1) := by
        have h1 : ‖iteratedFDeriv ℝ (k' - j.1 + 1) f y‖ = ‖iteratedFDeriv ℝ (k' - j.1) (fderiv ℝ f) y‖ := by
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
            (continuousMultilinearCurryRightEquiv' ℝ (k' - j.1) (Fin 3 → ℝ) ℝ).symm.norm_map]
        rw [← h1]; exact hbd (k' - j.1 + 1) (by omega) y hy
      exact mul_le_mul (mul_le_mul_of_nonneg_left hneg_sq (Nat.cast_nonneg _)) hf_der
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB2_nn j))

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
