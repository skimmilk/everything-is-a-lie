/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.BorchersSMatrix4D
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.WightmanClusterUniqueness

/-!
# Isolated Mass Shell & Trivial Scattering `S(φ) = 1` for the 4D Free Massive Scalar

Proves the spectral mass-shell isolation and exact trivial scattering for the 4D free massive
Klein–Gordon scalar `φ` (`freeScalarStandardWightmanField hm`, `m > 0`):

1. **Isolated Upper Mass Hyperboloid (`freeScalar_hasIsolatedMassShell`):**
   For every `m > 0`, the SNAG energy-momentum spectrum of `bosonicFockPoincareRep hm` is supported
   in `{0} ∪ MassHyperboloid m ∪ UpperMassCone (2 * m)` (`M = 2 * m > m`).
2. **Exact Time-Independence (`freeScalarDomainOp_haagRuelleOpFn_const`,
   `freeScalar_haagRuelleApproxState_const`):**
   For any mass-shell filter `IsMassShellFilter m (2 * m) h`, `φ(h * F_t(g))` has zero annihilation
   part and time-independent creation part, so `haagRuelleApproxState` is strictly constant in `t`.
3. **Trivial Scattering `S(φ) = 1` (`freeScalar_haagRuelle_trivial_scattering`):**
   `haagRuelleOut φ = haagRuelleIn φ` for all `n` and all smooth compactly supported profiles, and
   every `S`-matrix element equals the exact free bosonic Fock inner product.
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

private lemma minkDot_onShellFourMom_ge_sq {m : ℝ} (hm : 0 < m) (p q : Fin 3 → ℝ) :
    m ^ 2 ≤ minkDot (onShellFourMom hm p) (onShellFourMom hm q) := by
  have hωp : 0 < omegaMass m p := massShellEnergy_pos hm p
  have hωq : 0 < omegaMass m q := massShellEnergy_pos hm q
  have hsqp : omegaMass m p ^ 2 = m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    have h := onShellFourMom_minkNormSq hm p
    rw [minkNormSq_eq, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
      onShellFourMom_three] at h
    linarith
  have hsqq : omegaMass m q ^ 2 = m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
    have h := onShellFourMom_minkNormSq hm q
    rw [minkNormSq_eq, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
      onShellFourMom_three] at h
    linarith
  have hdot : minkDot (onShellFourMom hm p) (onShellFourMom hm q) =
      omegaMass m p * omegaMass m q - (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) := by
    unfold minkDot
    simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
    ring
  rw [hdot]
  by_cases hneg : m ^ 2 + (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) ≤ 0
  · linarith [mul_pos hωp hωq]
  · push Not at hneg
    have hdiff : (omegaMass m p * omegaMass m q) ^ 2 - (m ^ 2 + (p 0 * q 0 + p 1 * q 1 + p 2 * q 2)) ^ 2 =
        m ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) +
        ((p 0 * q 1 - p 1 * q 0) ^ 2 + (p 0 * q 2 - p 2 * q 0) ^ 2 + (p 1 * q 2 - p 2 * q 1) ^ 2) := by
      rw [mul_pow, hsqp, hsqq]; ring
    have hsq_le : (m ^ 2 + (p 0 * q 0 + p 1 * q 1 + p 2 * q 2)) ^ 2 ≤ (omegaMass m p * omegaMass m q) ^ 2 := by
      nlinarith [hdiff, sq_nonneg m, sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2),
        sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0), sq_nonneg (p 1 * q 2 - p 2 * q 1)]
    have hle : m ^ 2 + (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) ≤ omegaMass m p * omegaMass m q := by
      nlinarith [mul_pos hωp hωq]
    linarith

private lemma totalFourMom_mem_isolated_spectrum {m : ℝ} (hm : 0 < m) (n : ℕ)
    (q : Fin n → (Fin 3 → ℝ)) :
    totalFourMom hm q ∈ ({(0 : Momentum)} ∪ MassHyperboloid m ∪ UpperMassCone (2 * m)) := by
  cases n with
  | zero =>
    left; left
    ext μ; simp [totalFourMom]
  | succ k =>
    cases k with
    | zero =>
      left; right
      have htot : totalFourMom hm q = onShellFourMom hm (q 0) := by
        ext μ; simp [totalFourMom]
      rw [htot]
      exact ⟨by rw [onShellFourMom_zero]; exact massShellEnergy_pos hm (q 0),
        onShellFourMom_minkNormSq hm (q 0)⟩
    | succ k' =>
      right
      have hqeq (v : Momentum) : minkowskiQuad v = minkNormSq v := by
        unfold minkowskiQuad minkNormSq minkDot; ring
      have hfc_base := totalFourMom_mem_closedForwardCone hm q
      refine ⟨⟨hfc_base.1, by rw [hqeq]; exact hfc_base.2⟩, ?_⟩
      have hnorm : minkNormSq (totalFourMom hm q) =
          ∑ i : Fin (k' + 2), ∑ j : Fin (k' + 2), minkDot (onShellFourMom hm (q i)) (onShellFourMom hm (q j)) := by
        have hdot_self (v : Momentum) : minkNormSq v = minkDot v v := by
          rw [minkNormSq_eq]; unfold minkDot; ring
        have hdot_sum_l (s : Finset (Fin (k' + 2))) (f : Fin (k' + 2) → Momentum) (w : Momentum) :
            minkDot (∑ i ∈ s, f i) w = ∑ i ∈ s, minkDot (f i) w := by
          induction s using Finset.cons_induction with
          | empty => simp [minkDot]
          | cons a s ha ih => rw [Finset.sum_cons, minkDot_add_left, Finset.sum_cons, ih]
        have hdot_sum_r (v : Momentum) (s : Finset (Fin (k' + 2))) (f : Fin (k' + 2) → Momentum) :
            minkDot v (∑ j ∈ s, f j) = ∑ j ∈ s, minkDot v (f j) := by
          induction s using Finset.cons_induction with
          | empty => simp [minkDot]
          | cons a s ha ih => rw [Finset.sum_cons, minkDot_add_right, Finset.sum_cons, ih]
        have htot_eq : totalFourMom hm q = ∑ i : Fin (k' + 2), onShellFourMom hm (q i) := by
          ext μ; simp [totalFourMom]
        rw [hdot_self, htot_eq, hdot_sum_l]
        exact Finset.sum_congr rfl fun i _ => hdot_sum_r _ _ _
      rw [hnorm]
      have hsum_ge : ∑ i : Fin (k' + 2), ∑ j : Fin (k' + 2), (m ^ 2 : ℝ) ≤
          ∑ i : Fin (k' + 2), ∑ j : Fin (k' + 2), minkDot (onShellFourMom hm (q i)) (onShellFourMom hm (q j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => minkDot_onShellFourMom_ge_sq hm (q i) (q j)
      have hconst : (∑ _i : Fin (k' + 2), ∑ _j : Fin (k' + 2), (m ^ 2 : ℝ)) = ((k' + 2 : ℕ) : ℝ) ^ 2 * m ^ 2 := by
        simp [sq]; ring
      have hk2 : (2 : ℝ) ≤ ((k' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k' + 2)
      have h4m : (2 * m) ^ 2 ≤ ((k' + 2 : ℕ) : ℝ) ^ 2 * m ^ 2 := by
        have h4 : (4 : ℝ) ≤ ((k' + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg m]
      linarith

private lemma fockSpectralMeasure_sector_fourier_aux {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) (a : Momentum) :
    ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ))
        ∂(Measure.map (totalFourMom hm (n := n))
          ((prodMeasure (onShellMeasure m) n).withDensity fun q => ENNReal.ofReal (‖f.1 q‖ ^ 2))) =
      ⟪f, fockSectorUnitary hm n (poincareTrans a) f⟫_ℂ := by
  have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by unfold minkDot; fun_prop
  set μn := prodMeasure (onShellMeasure m) n
  have haem : AEMeasurable (fun q => ENNReal.ofReal (‖f.1 q‖ ^ 2)) μn :=
    ((Lp.aestronglyMeasurable f.1).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [integral_map (continuous_totalFourMom hm n).measurable.aemeasurable hcont_exp.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ haem (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change _ = ⟪f.1, fockLpUnitary hm n (poincareTrans a) f.1⟫_ℂ; rw [L2.inner_def]
  refine integral_congr_ae ((fockLpUnitary_coeFn hm n (poincareTrans a) f.1).mono fun q hq => ?_)
  have hbst : boostSpatialPi hm (poincareTrans a).rot⁻¹ q = q := funext fun j => by
    change boostSpatial hm (1 : SL2C)⁻¹ (q j) = q j; rw [inv_one, boostSpatial_one]; rfl
  dsimp only at hq
  rw [hbst] at hq
  dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, hq, RCLike.inner_apply,
    mul_assoc, Complex.mul_conj', Complex.ofReal_pow]; unfold fockPhase poincareTrans; ring

private lemma fockSpectralMeasure_isFinite_aux {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    IsFiniteMeasure (fockSpectralMeasure hm Ψ) := ⟨by
  rw [fockSpectralMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (n : ℕ) : Measure.map (totalFourMom hm (n := n))
      ((prodMeasure (onShellMeasure m) n).withDensity fun q => ENNReal.ofReal (‖(Ψ n).1 q‖ ^ 2)) Set.univ =
      ENNReal.ofReal (‖Ψ n‖ ^ 2) := by
    rw [Measure.map_apply (continuous_totalFourMom hm n).measurable MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun q => ‖(Ψ n).1 q‖ ^ 2) (prodMeasure (onShellMeasure m) n) := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
        (L2.integrable_inner (𝕜 := ℂ) (Ψ n).1 (Ψ n).1).re
    have hnorm : ‖Ψ n‖ ^ 2 = ∫ q, ‖(Ψ n).1 q‖ ^ 2 ∂(prodMeasure (onShellMeasure m) n) := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (Ψ n).1 (Ψ n).1)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (Ψ n).1 (Ψ n).1)] at hi
      change ‖(Ψ n).1‖ ^ 2 = _; simpa only [inner_self_eq_norm_sq] using hi
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _), ← hnorm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (bosonicFockHilbert_summable_norm_sq m Ψ)]
  exact ENNReal.ofReal_lt_top⟩

private lemma fockSpectralMeasure_fourier_aux {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) (a : Momentum) :
    ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂(fockSpectralMeasure hm Ψ) =
      ⟪Ψ, bosonicFockPoincareRep hm (poincareTrans a) Ψ⟫_ℂ := by
  have : IsFiniteMeasure (fockSpectralMeasure hm Ψ) := fockSpectralMeasure_isFinite_aux hm Ψ
  have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by unfold minkDot; fun_prop
  have hint_sum : Integrable (fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ))) (fockSpectralMeasure hm Ψ) :=
    (integrable_const (1 : ℝ)).mono' hcont_exp.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I])
  rw [fockSpectralMeasure, integral_sum_measure hint_sum, lp.inner_eq_tsum]
  exact tsum_congr fun n => fockSpectralMeasure_sector_fourier_aux hm n (Ψ n) a

/-- **Isolated Upper Mass Hyperboloid (`M = 2 * m`) for the 4D Free Massive Scalar:**
The SNAG energy-momentum PVM of `bosonicFockPoincareRep hm` is supported on
`{0} ∪ MassHyperboloid m ∪ UpperMassCone (2 * m)`. -/
theorem freeScalar_hasIsolatedMassShell {m : ℝ} (hm : 0 < m) :
    HasIsolatedMassShell (bosonicFockPoincareRep hm)
      (bosonicFockPoincareRep_trans_continuous hm) m (2 * m) := by
  let S : Set Momentum := {(0 : Momentum)} ∪ MassHyperboloid m ∪ UpperMassCone (2 * m)
  have hS_meas : MeasurableSet S :=
    ((measurableSet_singleton (0 : Momentum)).union (measurableSet_massHyperboloid m)).union
      (measurableSet_upperMassCone (2 * m))
  let P := snagCovariantMomentumPVM (bosonicFockPoincareRep hm) (bosonicFockPoincareRep_trans_continuous hm)
  refine ContinuousLinearMap.ext fun Ψ => ?_
  have : IsFiniteMeasure (fockSpectralMeasure hm Ψ) := fockSpectralMeasure_isFinite_aux hm Ψ
  have hμ : P.spectralMeasure Ψ = fockSpectralMeasure hm Ψ :=
    measure_eq_of_minkFourier_eq fun a => (P.trans_spectral a Ψ).symm.trans (fockSpectralMeasure_fourier_aux hm Ψ a).symm
  have hcompl_zero : fockSpectralMeasure hm Ψ Sᶜ = 0 := by
    rw [fockSpectralMeasure, Measure.sum_apply _ hS_meas.compl]
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    rw [Measure.map_apply (continuous_totalFourMom hm n).measurable hS_meas.compl,
      show (totalFourMom hm (n := n)) ⁻¹' Sᶜ = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun q hq => hq (totalFourMom_mem_isolated_spectrum hm n q),
      measure_empty]
  have hnorm : ‖P.E Sᶜ Ψ‖ ^ 2 = 0 := by
    have h1 := P.spectralMeasure_apply Ψ hS_meas.compl
    rw [hμ, hcompl_zero] at h1; exact (ENNReal.ofReal_eq_zero.mp h1.symm).antisymm (sq_nonneg _)
  have hcomp := congr_arg (fun T : BosonicFockHilbert m →L[ℂ] BosonicFockHilbert m => T Ψ) (pvm_compl P hS_meas)
  change P.E Sᶜ Ψ = Ψ - P.E S Ψ at hcomp
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)] at hcomp
  exact (sub_eq_zero.mp hcomp.symm).symm

lemma fourier4D_eq_minkFourierPos (f : TestFn4D) (p : Momentum) :
    fourier4D (⇑f) p = minkFourierPos f p := by
  unfold fourier4D minkFourierPos
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

lemma freeScalarDomainOp_eq_of_onShell {m : ℝ} (hm : 0 < m) (f₁ f₂ : TestFn4D)
    (hpos : ∀ q : Fin 3 → ℝ, minkFourierPos f₁ (onShellFourMom hm q) = minkFourierPos f₂ (onShellFourMom hm q))
    (hneg : ∀ q : Fin 3 → ℝ, minkFourierPos (conjTestFn f₁) (onShellFourMom hm q) =
      minkFourierPos (conjTestFn f₂) (onShellFourMom hm q))
    (u : bosonicFockDomain m) :
    freeScalarDomainOp hm f₁ u = freeScalarDomainOp hm f₂ u := by
  have hpos_lp : posShellLp hm (schwartzToFreeTestFn hm f₁) = posShellLp hm (schwartzToFreeTestFn hm f₂) := by
    unfold posShellLp; apply Lp.ext
    filter_upwards [(schwartzToFreeTestFn hm f₁).mem_pos.coeFn_toLp,
      (schwartzToFreeTestFn hm f₂).mem_pos.coeFn_toLp] with q h1 h2
    rw [h1, h2, fourierOnShell, fourierOnShell]
    change fourier4D (⇑f₁) (onShellFourMom hm q) = fourier4D (⇑f₂) (onShellFourMom hm q)
    rw [fourier4D_eq_minkFourierPos, fourier4D_eq_minkFourierPos]
    exact hpos q
  have hneg_lp : negShellLp hm (schwartzToFreeTestFn hm f₁) = negShellLp hm (schwartzToFreeTestFn hm f₂) := by
    unfold negShellLp; apply Lp.ext
    filter_upwards [(schwartzToFreeTestFn hm f₁).mem_neg.coeFn_toLp,
      (schwartzToFreeTestFn hm f₂).mem_neg.coeFn_toLp] with q h1 h2
    rw [h1, h2, fourierOnShell, fourierOnShell]
    change fourier4D (⇑(conjTestFn f₁)) (onShellFourMom hm q) = fourier4D (⇑(conjTestFn f₂)) (onShellFourMom hm q)
    rw [fourier4D_eq_minkFourierPos, fourier4D_eq_minkFourierPos]
    exact hneg q
  apply Subtype.ext
  exact congr_arg (fockDomEmbed m) (by simp only [freeScalarField, hpos_lp, hneg_lp])

/-- For any mass-shell filter `IsMassShellFilter m (2 * m) h`, the filtered free massive scalar
operator `φ(h * F_t(g))` is strictly independent of `t` on `bosonicFockDomain m`. -/
lemma freeScalarDomainOp_haagRuelleOpFn_const {m : ℝ} (hm : 0 < m) {h : TestFn4D}
    (hh : IsMassShellFilter m (2 * m) h) (χ : TimeWindow1D) (g : MomProfile3D) (t : ℝ)
    (u : bosonicFockDomain m) :
    freeScalarDomainOp hm (haagRuelleOpFn hm h χ t g) u =
      freeScalarDomainOp hm (haagRuelleOpFn hm h χ 0 g) u := by
  refine freeScalarDomainOp_eq_of_onShell hm _ _ (fun q => ?_) (fun q => ?_) u
  · unfold haagRuelleOpFn
    rw [minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D,
      minkFourierPos_covTimeSmearedPacket_onShell, minkFourierPos_covTimeSmearedPacket_onShell]
  · unfold haagRuelleOpFn
    have hq_fc : onShellFourMom hm q ∈ Spacetime.WightmanTube.ClosedForwardCone :=
      ⟨by rw [onShellFourMom_zero]; exact (massShellEnergy_pos hm q).le,
       by rw [show minkowskiQuad (onShellFourMom hm q) = minkNormSq (onShellFourMom hm q) by
            unfold minkowskiQuad minkNormSq minkDot; ring, onShellFourMom_minkNormSq hm q]; positivity⟩
    rw [minkFourierPos_conjTestFn, minkFourierPos_conjTestFn,
      minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D,
      hh.2.2 _ hq_fc, mul_zero, mul_zero]

private lemma evalPureStarWord_congr_op {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) :
    ∀ {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d) (f₁ f₂ : Fin k → TestFn4D),
      (∀ i : Fin k, pureFieldOrAdj F (b i) (α i) (f₁ i) = pureFieldOrAdj F (b i) (α i) (f₂ i)) →
      evalPureStarWord F (List.ofFn fun i => (b i, α i, f₁ i)) =
        evalPureStarWord F (List.ofFn fun i => (b i, α i, f₂ i))
  | 0, _, _, _, _, _ => rfl
  | k + 1, b, α, f₁, f₂, h => by
    simp only [List.ofFn_succ, evalPureStarWord]
    rw [h 0, evalPureStarWord_congr_op F (fun i => b i.succ) (fun i => α i.succ)
      (fun i => f₁ i.succ) (fun i => f₂ i.succ) (fun i => h i.succ)]

/-- The `n`-particle Haag–Ruelle approximating state of the 4D free massive scalar `φ` is strictly
constant in `t` for every `n`, every `IsMassShellFilter m (2 * m)`, and every `χ, g`. -/
theorem freeScalar_haagRuelleApproxState_const {m : ℝ} (hm : 0 < m)
    {n : ℕ} (b : Fin n → Bool) (h : Fin n → TestFn4D)
    (hh : ∀ i, IsMassShellFilter m (2 * m) (h i))
    (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) (t : ℝ) :
    haagRuelleApproxState (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
      b (fun _ => 0) h χ g t =
    haagRuelleApproxState (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
      b (fun _ => 0) h χ g 0 := by
  unfold haagRuelleApproxState
  refine congr_arg Subtype.val (evalPureStarWord_congr_op (freeScalarPureWightmanField hm)
    b (fun _ => 0) (fun i => haagRuelleOpFn hm (h i) (χ i) t (g i))
    (fun i => haagRuelleOpFn hm (h i) (χ i) 0 (g i)) fun i => ?_)
  have hop : freeScalarDomainOpLM hm (haagRuelleOpFn hm (h i) (χ i) t (g i)) =
      freeScalarDomainOpLM hm (haagRuelleOpFn hm (h i) (χ i) 0 (g i)) :=
    LinearMap.ext fun u => freeScalarDomainOp_haagRuelleOpFn_const hm (hh i) (χ i) (g i) t u
  cases b i <;> exact hop

/-- **Trivial Scattering `S(φ) = 1` for the 4D Free Massive Scalar (`freeScalar_haagRuelle_trivial_scattering`):**
For every `m > 0`, `haagRuelleOut φ = haagRuelleIn φ` for all `n` and all smooth compactly supported
momentum profiles `g_1, …, g_n`, and every `S`-matrix element equals the exact free bosonic Fock
inner product (permanent for `n₁ = n₂`, zero for `n₁ ≠ n₂`). -/
theorem freeScalar_haagRuelle_trivial_scattering {m : ℝ} (hm : 0 < m) :
    let F := freeScalarStandardWightmanField hm
    (∀ {n : ℕ} (b : Fin n → Bool) (h : Fin n → TestFn4D)
        (_hh : ∀ i, IsMassShellFilter m (2 * m) (h i))
        (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D),
      haagRuelleOut F.toPureWightmanField4D hm b (fun _ => 0) h χ g =
        haagRuelleIn F.toPureWightmanField4D hm b (fun _ => 0) h χ g) ∧
    (∀ {n : ℕ} (b₁ : Fin n → Bool) (h₁ : Fin n → TestFn4D)
        (_hh₁ : ∀ i, IsMassShellFilter m (2 * m) (h₁ i))
        (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
        (b₂ : Fin n → Bool) (h₂ : Fin n → TestFn4D)
        (_hh₂ : ∀ i, IsMassShellFilter m (2 * m) (h₂ i))
        (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D),
      haagRuelleSMatrixElem F.toPureWightmanField4D hm
        b₁ (fun _ => 0) h₁ χ₁ g₁ b₂ (fun _ => 0) h₂ χ₂ g₂ =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) 0 (h₁ i) (χ₁ i) (g₁ i),
         haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) 0 (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ) ∧
    (∀ {n₁ n₂ : ℕ} (_hne : n₁ ≠ n₂)
        (b₁ : Fin n₁ → Bool) (h₁ : Fin n₁ → TestFn4D)
        (_hh₁ : ∀ i, IsMassShellFilter m (2 * m) (h₁ i))
        (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
        (b₂ : Fin n₂ → Bool) (h₂ : Fin n₂ → TestFn4D)
        (_hh₂ : ∀ i, IsMassShellFilter m (2 * m) (h₂ i))
        (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D),
      haagRuelleSMatrixElem F.toPureWightmanField4D hm
        b₁ (fun _ => 0) h₁ χ₁ g₁ b₂ (fun _ => 0) h₂ χ₂ g₂ = 0) := by
  intro F
  have hcomm := strictPureStarOpSpacelikeComm_of_pureStar (freeScalarPureWightmanField_star_comm hm)
  have hiso := freeScalar_hasIsolatedMassShell hm
  have hvac := (freeScalar_hasUniqueVacuum_and_cluster hm).1
  have hout_eq_in : ∀ {n : ℕ} (b : Fin n → Bool) (h : Fin n → TestFn4D)
      (_hh : ∀ i, IsMassShellFilter m (2 * m) (h i))
      (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D),
      haagRuelleOut F.toPureWightmanField4D hm b (fun _ => 0) h χ g =
        haagRuelleIn F.toPureWightmanField4D hm b (fun _ => 0) h χ g := by
    intro n b h hh χ g
    have hconst := freeScalar_haagRuelleApproxState_const hm b h hh χ g
    have hout : haagRuelleOut F.toPureWightmanField4D hm b (fun _ => 0) h χ g =
        haagRuelleApproxState F.toPureWightmanField4D hm b (fun _ => 0) h χ g 0 := by
      unfold haagRuelleOut; rw [funext hconst]
      exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, tendsto_const_nhds⟩) tendsto_const_nhds
    have hin : haagRuelleIn F.toPureWightmanField4D hm b (fun _ => 0) h χ g =
        haagRuelleApproxState F.toPureWightmanField4D hm b (fun _ => 0) h χ g 0 := by
      unfold haagRuelleIn; rw [funext hconst]
      exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, tendsto_const_nhds⟩) tendsto_const_nhds
    rw [hout, hin]
  refine ⟨hout_eq_in, ?_, ?_⟩
  · intro n b₁ h₁ hh₁ χ₁ g₁ b₂ h₂ hh₂ χ₂ g₂
    unfold haagRuelleSMatrixElem
    rw [← hout_eq_in b₂ h₂ hh₂ χ₂ g₂]
    exact haagRuelleOut_inner_eq_fock F hcomm hm (by linarith) hiso hvac
      b₁ (fun _ => 0) h₁ hh₁ χ₁ g₁ b₂ (fun _ => 0) h₂ hh₂ χ₂ g₂
  · intro n₁ n₂ hne b₁ h₁ hh₁ χ₁ g₁ b₂ h₂ hh₂ χ₂ g₂
    unfold haagRuelleSMatrixElem
    rw [← hout_eq_in b₂ h₂ hh₂ χ₂ g₂]
    exact (haagRuelle_inner_ne_zero F hcomm hm (by linarith) hiso hvac hne
      b₁ (fun _ => 0) h₁ hh₁ χ₁ g₁ b₂ (fun _ => 0) h₂ hh₂ χ₂ g₂).1

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
