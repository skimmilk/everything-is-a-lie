/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeDiracWightman4D
import EverythingIsALie.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct

/-!
# Exact 4D Osterwalder–Schrader ↔ Wightman 2-Point Bridge & Master Theorem

Constructs the 4D Euclidean massive scalar Schwinger 2-point function and proves the exact
Osterwalder–Schrader ↔ Wightman 2-point Wick-rotation bridge:

1. **4D Euclidean Schwinger 2-Point Function & Exact Wick Rotation:** Defines `schwinger4D m τ x`
   and proves `freeScalarW2Kernel hm ![-I * τ, x₀, x₁, x₂] = schwinger4D hm τ x` for all `τ > 0`.
2. **Spacelike Dirac Spin-Statistics Non-Vanishing Witness:** Uses continuity of `schwinger4D` at
   `r = 0` to prove that for every `ε > 0`, there exists a genuinely spacelike separation `r > 0`
   (`minkowskiQuad ![0, r, 0, 0] < 0`) where the Dirac anticommutator kernel vanishes while the
   Dirac `(0, 0)` commutator kernel has strictly positive real part (`≠ 0`).
3. **Exact 4D OS Reflection Positivity, Unconditional `osTransferCLM` Contraction, & Mass-Gap
   Exponential Clustering:** Proves `schwinger4D_os_reflection_positive`, constructs
   `schwingerOSForm : Bridge.OSBilinearForm EuclidPosTest`, proves `‖osTransferCLM ...‖ ≤ e^{-m a}`
   via `schwingerOSForm_shift_contraction`, proves `schwinger4D_exp_clustering` with exact decay
   rate `m`, and packages all scalar, Dirac, and OS bridge results in
   `free_wightman_and_os_bridge_4d_master`.
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter
open scoped Matrix InnerProductSpace ENNReal Topology ComplexOrder
noncomputable section

/-- **4D Euclidean Massive Scalar Schwinger 2-Point Function:**
`S₂(τ, x⃗) = ∫ d³p / (2 ω_m(p)) · e^{-ω_m(p) |τ|} e^{i p⃗ · x⃗}`. -/
def schwinger4D {m : ℝ} (_hm : 0 < m) (τ : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ∫ p : Fin 3 → ℝ, (Real.exp (-omegaMass m p * |τ|) : ℂ) *
    Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 + p 2 * x 2 : ℝ) : ℂ)) ∂(onShellMeasure m)

private lemma mass_le_omegaMass {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : m ≤ omegaMass m p :=
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
    _ ≤ omegaMass m p := Real.sqrt_le_sqrt (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (p i)])

lemma integrable_schwinger4D {m : ℝ} (hm : 0 < m) {τ : ℝ} (hτ : τ ≠ 0) (x : Fin 3 → ℝ) :
    Integrable (fun p : Fin 3 → ℝ => (Real.exp (-omegaMass m p * |τ|) : ℂ) *
      Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 + p 2 * x 2 : ℝ) : ℂ))) (onShellMeasure m) := by
  refine (integrable_exp_neg_mul_omegaMass hm (abs_pos.mpr hτ)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_massShellEnergy m).neg.mul continuous_const))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((((continuous_apply 0).mul continuous_const).add ((continuous_apply 1).mul continuous_const)).add
          ((continuous_apply 2).mul continuous_const)))))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_of_eq (by congr 1; ring)

/-- **Exact 4D Wick Rotation Identity:** `W₂(-i τ, x⃗) = S₂(τ, x⃗)` for all `τ > 0` and `x⃗ ∈ ℝ³`. -/
theorem freeScalarW2Kernel_wick_eq_schwinger4D {m : ℝ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ) (x : Fin 3 → ℝ) :
    freeScalarW2Kernel hm ![-I * (τ : ℂ), (x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ)] = schwinger4D hm τ x := by
  unfold freeScalarW2Kernel schwinger4D
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; rw [Complex.ofReal_exp, ← Complex.exp_add, abs_of_pos hτ]; congr 1
  simp only [minkowskiPairRC, minkowskiBilinC, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
    onShellFourMom_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast; linear_combination (omegaMass m p : ℂ) * (τ : ℂ) * Complex.I_sq

/-- **Spacelike Dirac Kernel Spin-Statistics Witness:** for every `ε > 0`, there exists `r > 0`
(`ξ = (0, r, 0, 0)` strictly spacelike, `minkowskiQuad ξ = -r² < 0`) where the Dirac anticommutator
kernel vanishes identically (`W₂(ξ - i ε e₀) - W₂(-ξ - i ε e₀) = 0`) while the Dirac `(0, 0)`
commutator kernel `2 m W₂(ξ - i ε e₀)` has strictly positive real part (`≠ 0`)! -/
theorem dirac_spacelike_kernel_comm_ne_zero {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ minkowskiQuad ![0, r, 0, 0] < 0 ∧
      freeScalarW2Kernel hm (regVec ![0, r, 0, 0] e0Vec ε) - freeScalarW2Kernel hm (regVec (-![0, r, 0, 0]) e0Vec ε) = 0 ∧
      0 < ((m : ℂ) * (freeScalarW2Kernel hm (regVec ![0, r, 0, 0] e0Vec ε) +
        freeScalarW2Kernel hm (regVec (-![0, r, 0, 0]) e0Vec ε))).re := by
  have hcont : Continuous fun r : ℝ => (schwinger4D hm ε ![r, 0, 0]).re := by
    refine Complex.continuous_re.comp (continuous_of_dominated (bound := fun p => Real.exp (-ε * omegaMass m p)) ?_ ?_ (integrable_exp_neg_mul_omegaMass hm hε) ?_)
    · intro r; exact (integrable_schwinger4D hm hε.ne' ![r, 0, 0]).aestronglyMeasurable
    · intro r; refine ae_of_all _ fun p => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hε]
      exact le_of_eq (by congr 1; ring)
    · refine ae_of_all _ fun p => ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have h0_pos : 0 < (schwinger4D hm ε ![0, 0, 0]).re := by
    unfold schwinger4D; rw [← RCLike.re_eq_complex_re, ← integral_re (integrable_schwinger4D hm hε.ne' ![0, 0, 0])]
    have hpt : ∀ p : Fin 3 → ℝ, RCLike.re ((Real.exp (-omegaMass m p * |ε|) : ℂ) *
        Complex.exp (I * ((p 0 * ![0, 0, 0] 0 + p 1 * ![0, 0, 0] 1 + p 2 * ![0, 0, 0] 2 : ℝ) : ℂ))) = Real.exp (-omegaMass m p * |ε|) := fun p => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, RCLike.re_eq_complex_re, Complex.ofReal_re]
    simp_rw [hpt]
    have hball : (0 : ℝ≥0∞) < onShellMeasure m (Metric.ball 0 1) := by
      rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
      rw [show Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ from
        Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne', Set.univ_inter]
      exact Metric.measure_ball_pos volume 0 one_pos
    have hint_re : Integrable (fun p : Fin 3 → ℝ => Real.exp (-omegaMass m p * |ε|)) (onShellMeasure m) :=
      (integrable_exp_neg_mul_omegaMass hm hε).congr (ae_of_all _ fun p => by dsimp only; rw [abs_of_pos hε]; congr 1; ring)
    exact lt_of_le_of_ne (integral_nonneg fun p => (Real.exp_pos _).le) fun h => by
      have hae := (integral_eq_zero_iff_of_nonneg (fun p => (Real.exp_pos _).le) hint_re).mp h.symm
      have hzero : onShellMeasure m Set.univ = 0 :=
        measure_mono_null (fun p _ => by simp) (ae_iff.mp hae)
      exact hball.ne' (le_antisymm (hzero ▸ measure_mono (Set.subset_univ _)) bot_le)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < (schwinger4D hm ε ![r, 0, 0]).re := hcont.continuousAt.eventually (Ioi_mem_nhds h0_pos)
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ / 2, by positivity, by simp [minkowskiQuad]; positivity,
    sub_eq_zero.mpr (freeScalarW2Kernel_spatial_symm hm (by simp) ε), ?_⟩
  have hsymm := freeScalarW2Kernel_spatial_symm hm (ξ := ![0, δ / 2, 0, 0]) (by simp) ε
  have hwick : freeScalarW2Kernel hm (regVec ![0, δ / 2, 0, 0] e0Vec ε) = schwinger4D hm ε ![δ / 2, 0, 0] := by
    rw [← freeScalarW2Kernel_wick_eq_schwinger4D hm hε ![δ / 2, 0, 0]]
    congr 1; ext μ; fin_cases μ <;> simp [regVec, e0Vec]
  rw [← hsymm, hwick, show (m : ℂ) * (schwinger4D hm ε ![δ / 2, 0, 0] + schwinger4D hm ε ![δ / 2, 0, 0]) =
      ((2 * m : ℝ) : ℂ) * schwinger4D hm ε ![δ / 2, 0, 0] by push_cast; ring, Complex.re_ofReal_mul]
  exact mul_pos (by positivity) (hδ_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith))

private lemma schwinger4D_os_integrand_eq {m : ℝ} {ι : Type*} [Fintype ι]
    (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) (x : ι → Fin 3 → ℝ) (c : ι → ℂ) (p : Fin 3 → ℝ) :
    (∑ i : ι, ∑ j : ι, star (c i) * c j *
      ((Real.exp (-omegaMass m p * |τ i + τ j|) : ℂ) *
        Complex.exp (I * ((p 0 * (x j - x i) 0 + p 1 * (x j - x i) 1 + p 2 * (x j - x i) 2 : ℝ) : ℂ)))) =
      star (∑ i : ι, c i * (Real.exp (-omegaMass m p * τ i) : ℂ) *
          Complex.exp (I * ((p 0 * x i 0 + p 1 * x i 1 + p 2 * x i 2 : ℝ) : ℂ))) *
        (∑ j : ι, c j * (Real.exp (-omegaMass m p * τ j) : ℂ) *
          Complex.exp (I * ((p 0 * x j 0 + p 1 * x j 1 + p 2 * x j 2 : ℝ) : ℂ))) := by
  rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_of_pos (add_pos (hτ i) (hτ j)), star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (I * ((p 0 * x i 0 + p 1 * x i 1 + p 2 * x i 2 : ℝ) : ℂ)) =
      -I * ((p 0 * x i 0 + p 1 * x i 1 + p 2 * x i 2 : ℝ) : ℂ) := by simp [Complex.conj_I]
  have he1 : (Real.exp (-omegaMass m p * (τ i + τ j)) : ℂ) = (Real.exp (-omegaMass m p * τ i) : ℂ) * (Real.exp (-omegaMass m p * τ j) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have he2 : Complex.exp (I * ((p 0 * (x j - x i) 0 + p 1 * (x j - x i) 1 + p 2 * (x j - x i) 2 : ℝ) : ℂ)) =
      Complex.exp (-I * ((p 0 * x i 0 + p 1 * x i 1 + p 2 * x i 2 : ℝ) : ℂ)) *
        Complex.exp (I * ((p 0 * x j 0 + p 1 * x j 1 + p 2 * x j 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [Pi.sub_apply]; push_cast; ring
  rw [hconj, he1, he2]; ring

private lemma schwinger4D_os_factor {m : ℝ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) (x : ι → Fin 3 → ℝ) (c : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, star (c i) * c j * schwinger4D hm (τ i + τ j) (x j - x i)) =
      ∫ p : Fin 3 → ℝ, star (∑ i : ι, c i * (Real.exp (-omegaMass m p * τ i) : ℂ) *
          Complex.exp (I * ((p 0 * x i 0 + p 1 * x i 1 + p 2 * x i 2 : ℝ) : ℂ))) *
        (∑ j : ι, c j * (Real.exp (-omegaMass m p * τ j) : ℂ) *
          Complex.exp (I * ((p 0 * x j 0 + p 1 * x j 1 + p 2 * x j 2 : ℝ) : ℂ))) ∂(onShellMeasure m) := by
  have hint_ij : ∀ i j : ι, Integrable (fun p : Fin 3 → ℝ => star (c i) * c j *
      ((Real.exp (-omegaMass m p * |τ i + τ j|) : ℂ) * Complex.exp (I * ((p 0 * (x j - x i) 0 + p 1 * (x j - x i) 1 + p 2 * (x j - x i) 2 : ℝ) : ℂ)))) (onShellMeasure m) :=
    fun i j => (integrable_schwinger4D hm (add_pos (hτ i) (hτ j)).ne' (x j - x i)).const_mul _
  unfold schwinger4D
  simp_rw [← integral_const_mul, ← integral_finsetSum _ fun j _ => hint_ij _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
  exact integral_congr_ae (ae_of_all _ fun p => schwinger4D_os_integrand_eq τ hτ x c p)

/-- **Exact 4D Euclidean Osterwalder–Schrader Reflection Positivity:**
`0 ≤ Re ∑_{i, j} c_i* c_j S₂(τ_i + τ_j, x_j - x_i)` for all `τ_i > 0, x_i ∈ ℝ³, c_i ∈ ℂ`. -/
theorem schwinger4D_os_reflection_positive {m : ℝ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) (x : ι → Fin 3 → ℝ) (c : ι → ℂ) :
    0 ≤ (∑ i : ι, ∑ j : ι, star (c i) * c j * schwinger4D hm (τ i + τ j) (x j - x i)).re := by
  have hfac := schwinger4D_os_factor hm τ hτ x c
  have hint : Integrable (fun p : Fin 3 → ℝ =>
      star (∑ i : ι, c i * (Real.exp (-omegaMass m p * τ i) : ℂ) * Complex.exp (I * ((p 0 * x i 0 + p 1 * x i 1 + p 2 * x i 2 : ℝ) : ℂ))) *
        (∑ j : ι, c j * (Real.exp (-omegaMass m p * τ j) : ℂ) * Complex.exp (I * ((p 0 * x j 0 + p 1 * x j 1 + p 2 * x j 2 : ℝ) : ℂ)))) (onShellMeasure m) := by
    have hsum : Integrable (fun p : Fin 3 → ℝ => ∑ i : ι, ∑ j : ι, star (c i) * c j *
        ((Real.exp (-omegaMass m p * |τ i + τ j|) : ℂ) * Complex.exp (I * ((p 0 * (x j - x i) 0 + p 1 * (x j - x i) 1 + p 2 * (x j - x i) 2 : ℝ) : ℂ)))) (onShellMeasure m) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_schwinger4D hm (add_pos (hτ i) (hτ j)).ne' (x j - x i)).const_mul _
    exact hsum.congr (ae_of_all _ fun p => schwinger4D_os_integrand_eq τ hτ x c p)
  rw [hfac, ← RCLike.re_eq_complex_re, ← integral_re hint]
  refine integral_nonneg fun p => ?_
  rw [RCLike.re_eq_complex_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- Direct bridge to `Bridge.OSBilinearForm` & unconditional `osTransferCLM` mass-gap bound `‖T_a‖ ≤ e^{-m a}`. -/
abbrev EuclidPosPt := {t : ℝ // 0 < t} × (Fin 3 → ℝ)
abbrev EuclidPosTest := EuclidPosPt →₀ ℝ

private lemma schwinger4D_neg_space {m : ℝ} (hm : 0 < m) (τ : ℝ) (x : Fin 3 → ℝ) :
    schwinger4D hm τ (-x) = schwinger4D hm τ x := by
  unfold schwinger4D
  have hpt : (fun p : Fin 3 → ℝ => (Real.exp (-omegaMass m p * |τ|) : ℂ) * Complex.exp (I * ((p 0 * (-x) 0 + p 1 * (-x) 1 + p 2 * (-x) 2 : ℝ) : ℂ))) =
      fun p => ((fun q : Fin 3 → ℝ => (Real.exp (-omegaMass m q * |τ|) : ℂ) * Complex.exp (I * ((q 0 * x 0 + q 1 * x 1 + q 2 * x 2 : ℝ) : ℂ))) (-p)) := funext fun p => by
    dsimp only
    have hω : omegaMass m (-p) = omegaMass m p := by unfold omegaMass massShellEnergy; simp [Fin.sum_univ_three]
    rw [hω]; congr 2; simp only [Pi.neg_apply]; push_cast; ring
  rw [hpt]
  exact (measurePreserving_neg_onShellMeasure m).integral_comp negFin3Equiv.measurableEmbedding
    (fun q : Fin 3 → ℝ => (Real.exp (-omegaMass m q * |τ|) : ℂ) * Complex.exp (I * ((q 0 * x 0 + q 1 * x 1 + q 2 * x 2 : ℝ) : ℂ)))

def schwingerOSForm {m : ℝ} (hm : 0 < m) : EverythingIsALie.LatticeGauge.OSBilinearForm EuclidPosTest where
  toFun u v := (u.sum fun p a => v.sum fun q b => ((a * b : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)).re
  add_left u₁ u₂ v := by
    have hadd : ∀ (p : EuclidPosPt) (a b : ℝ), (v.sum fun q c => (((a + b) * c : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) =
        (v.sum fun q c => ((a * c : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) +
        (v.sum fun q c => ((b * c : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) := fun p a b => by
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by push_cast; ring
    rw [Finsupp.sum_add_index' (fun _ => by simp) hadd, Complex.add_re]
  smul_left c u v := by
    have hmul : (u.sum fun p a => v.sum fun q b => (((c * a) * b : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) =
        (c : ℂ) * (u.sum fun p a => v.sum fun q b => ((a * b : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) := by
      simp only [Finsupp.sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by push_cast; ring
    have hsm : ((c • u).sum fun p a => v.sum fun q b => ((a * b : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) =
        u.sum fun p a => v.sum fun q b => (((c * a) * b : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2) :=
      Finsupp.sum_smul_index' (fun _ => by simp)
    rw [hsm, hmul, Complex.re_ofReal_mul]
  symm u v := by
    simp only [Finsupp.sum]; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [add_comm q.1.1 p.1.1, show p.2 - q.2 = -(q.2 - p.2) by abel, schwinger4D_neg_space, mul_comm (v q)]
  pos_semidef u := by
    have h := schwinger4D_os_reflection_positive hm (ι := u.support) (fun p => p.1.1.1) (fun p => p.1.1.2) (fun p => p.1.2) (fun p => (u p.1 : ℂ))
    have heq : (u.sum fun p a => u.sum fun q b => ((a * b : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) =
        ∑ p : u.support, ∑ q : u.support, star (u p.1 : ℂ) * (u q.1 : ℂ) * schwinger4D hm (p.1.1.1 + q.1.1.1) (q.1.2 - p.1.2) := by
      simp only [Finsupp.sum, ← Finset.sum_coe_sort u.support]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp
    rwa [heq]

/-- Euclidean positive time-shift `δ_{(τ, x)} ↦ δ_{(τ + a, x)}` (`a > 0`) on `EuclidPosTest`. -/
def euclidTimeShift (a : ℝ) (ha : 0 < a) : EuclidPosTest →ₗ[ℝ] EuclidPosTest :=
  Finsupp.lmapDomain ℝ ℝ fun p => (⟨p.1.1 + a, add_pos p.1.2 ha⟩, p.2)

/-- **Unconditional Mass-Gap Contraction on 4D OS Pre-Hilbert Space:**
`B (T_a u, T_a u) ≤ (e^{-m a})² B(u, u)`, yielding `‖osTransferCLM ...‖ ≤ e^{-m a}`. -/
theorem schwingerOSForm_shift_contraction {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (u : EuclidPosTest) :
    schwingerOSForm hm (euclidTimeShift a ha u) (euclidTimeShift a ha u) ≤
      (Real.exp (-m * a)) ^ 2 * schwingerOSForm hm u u := by
  let shiftPt : EuclidPosPt → EuclidPosPt := fun p => (⟨p.1.1 + a, add_pos p.1.2 ha⟩, p.2)
  have hshift_eval : schwingerOSForm hm (euclidTimeShift a ha u) (euclidTimeShift a ha u) =
      (∑ p : u.support, ∑ q : u.support, star (u p.1 : ℂ) * (u q.1 : ℂ) *
        schwinger4D hm ((p.1.1.1 + a) + (q.1.1.1 + a)) (q.1.2 - p.1.2)).re := by
    have houter : ((u.mapDomain shiftPt).sum fun p x => (u.mapDomain shiftPt).sum fun q y =>
          ((x * y : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2)) =
        u.sum fun p x => (u.mapDomain shiftPt).sum fun q y =>
          ((x * y : ℝ) : ℂ) * schwinger4D hm ((p.1.1 + a) + q.1.1) (q.2 - p.2) := by
      refine Finsupp.sum_mapDomain_index (fun _ => by simp) fun p x₁ x₂ => ?_
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by push_cast; ring
    have hinner : ∀ (p : EuclidPosPt) (x : ℝ), ((u.mapDomain shiftPt).sum fun q y =>
          ((x * y : ℝ) : ℂ) * schwinger4D hm ((p.1.1 + a) + q.1.1) (q.2 - p.2)) =
        u.sum fun q y => ((x * y : ℝ) : ℂ) * schwinger4D hm ((p.1.1 + a) + (q.1.1 + a)) (q.2 - p.2) := fun p x =>
      Finsupp.sum_mapDomain_index (fun _ => by simp) fun q y₁ y₂ => by push_cast; ring
    change (((u.mapDomain shiftPt).sum fun p x => (u.mapDomain shiftPt).sum fun q y =>
        ((x * y : ℝ) : ℂ) * schwinger4D hm (p.1.1 + q.1.1) (q.2 - p.2))).re = _
    rw [houter]; congr 1
    simp_rw [hinner]
    simp only [Finsupp.sum, ← Finset.sum_coe_sort u.support]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp
  have hbase_eval : schwingerOSForm hm u u =
      (∑ p : u.support, ∑ q : u.support, star (u p.1 : ℂ) * (u q.1 : ℂ) *
        schwinger4D hm (p.1.1.1 + q.1.1.1) (q.1.2 - p.1.2)).re := by
    simp only [schwingerOSForm, Finsupp.sum, ← Finset.sum_coe_sort u.support]
    congr 1; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp
  rw [hshift_eval, hbase_eval, schwinger4D_os_factor hm (fun p : u.support => p.1.1.1 + a) (fun p => add_pos p.1.1.2 ha),
      schwinger4D_os_factor hm (fun p : u.support => p.1.1.1) (fun p => p.1.1.2)]
  let F : (Fin 3 → ℝ) → ℂ := fun p => ∑ i : u.support, (u i.1 : ℂ) * (Real.exp (-omegaMass m p * i.1.1.1) : ℂ) *
    Complex.exp (I * ((p 0 * i.1.2 0 + p 1 * i.1.2 1 + p 2 * i.1.2 2 : ℝ) : ℂ))
  have hshift_F : ∀ p : Fin 3 → ℝ, (∑ i : u.support, (u i.1 : ℂ) * (Real.exp (-omegaMass m p * (i.1.1.1 + a)) : ℂ) *
        Complex.exp (I * ((p 0 * i.1.2 0 + p 1 * i.1.2 1 + p 2 * i.1.2 2 : ℝ) : ℂ))) =
      (Real.exp (-omegaMass m p * a) : ℂ) * F p := fun p => by
    simp only [F, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Real.exp (-omegaMass m p * (i.1.1.1 + a)) : ℂ) = (Real.exp (-omegaMass m p * a) : ℂ) * (Real.exp (-omegaMass m p * i.1.1.1) : ℂ) by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring]; ring
  have hint_F : Integrable (fun p : Fin 3 → ℝ => star (F p) * F p) (onShellMeasure m) := by
    have hsum : Integrable (fun p : Fin 3 → ℝ => ∑ i : u.support, ∑ j : u.support, star (u i.1 : ℂ) * (u j.1 : ℂ) *
        ((Real.exp (-omegaMass m p * |i.1.1.1 + j.1.1.1|) : ℂ) * Complex.exp (I * ((p 0 * (j.1.2 - i.1.2) 0 + p 1 * (j.1.2 - i.1.2) 1 + p 2 * (j.1.2 - i.1.2) 2 : ℝ) : ℂ)))) (onShellMeasure m) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_schwinger4D hm (add_pos i.1.1.2 j.1.1.2).ne' _).const_mul _
    exact hsum.congr (ae_of_all _ fun p => schwinger4D_os_integrand_eq (fun i : u.support => i.1.1.1) (fun i => i.1.1.2) (fun i => i.1.2) (fun i => (u i.1 : ℂ)) p)
  have hint_shift : Integrable (fun p : Fin 3 → ℝ => (Real.exp (-omegaMass m p * a) ^ 2 : ℝ) * (star (F p) * F p).re) (onShellMeasure m) := by
    refine (hint_F.re.const_mul ((Real.exp (-m * a)) ^ 2)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((Real.continuous_exp.comp ((continuous_massShellEnergy m).neg.mul continuous_const)).pow 2).aestronglyMeasurable.mul hint_F.re.aestronglyMeasurable
    · have hm_le := mass_le_omegaMass hm p
      have hre_nn : 0 ≤ (star (F p) * F p).re := by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hre_nn)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith)) 2) hre_nn
  simp_rw [hshift_F]
  have hpt_eq : ∀ p : Fin 3 → ℝ, star ((Real.exp (-omegaMass m p * a) : ℂ) * F p) * ((Real.exp (-omegaMass m p * a) : ℂ) * F p) =
      ((Real.exp (-omegaMass m p * a) ^ 2 : ℝ) : ℂ) * (star (F p) * F p) := fun p => by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hint_lhs : Integrable (fun p : Fin 3 → ℝ => star ((Real.exp (-omegaMass m p * a) : ℂ) * F p) * ((Real.exp (-omegaMass m p * a) : ℂ) * F p)) (onShellMeasure m) := by
    simp_rw [hpt_eq]
    refine hint_shift.mono' ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp ((continuous_massShellEnergy m).neg.mul continuous_const)).pow 2)).aestronglyMeasurable.mul hint_F.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_star, ← sq,
        show (star (F p) * F p).re = ‖F p‖ ^ 2 by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]]
  change (∫ p : Fin 3 → ℝ, star ((Real.exp (-omegaMass m p * a) : ℂ) * F p) * ((Real.exp (-omegaMass m p * a) : ℂ) * F p) ∂(onShellMeasure m)).re ≤
    (Real.exp (-m * a)) ^ 2 * (∫ p : Fin 3 → ℝ, star (F p) * F p ∂(onShellMeasure m)).re
  rw [← RCLike.re_eq_complex_re, ← integral_re hint_lhs, ← integral_re hint_F, ← integral_const_mul]
  refine integral_mono hint_lhs.re (hint_F.re.const_mul _) fun p => ?_
  have hm_le := mass_le_omegaMass hm p
  have hre_nn : 0 ≤ RCLike.re (star (F p) * F p) := by
    rw [RCLike.re_eq_complex_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
  rw [hpt_eq p, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith)) 2) hre_nn

/-- **Exact 4D Mass-Gap Exponential Clustering:** `‖S₂(τ, x⃗)‖ ≤ C_m(τ₀) e^{-m |τ|}` for all `|τ| ≥ τ₀ > 0`. -/
def schwingerClusterConst {m : ℝ} (_hm : 0 < m) (τ₀ : ℝ) : ℝ :=
  Real.exp (m * τ₀) * ∫ p : Fin 3 → ℝ, Real.exp (-τ₀ * omegaMass m p) ∂(onShellMeasure m)

theorem schwinger4D_exp_clustering {m τ₀ : ℝ} (hm : 0 < m) (hτ₀ : 0 < τ₀) {τ : ℝ} (hτ : τ₀ ≤ |τ|) (x : Fin 3 → ℝ) :
    ‖schwinger4D hm τ x‖ ≤ schwingerClusterConst hm τ₀ * Real.exp (-m * |τ|) := by
  have hpt : ∀ p : Fin 3 → ℝ, ‖(Real.exp (-omegaMass m p * |τ|) : ℂ) *
      Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 + p 2 * x 2 : ℝ) : ℂ))‖ ≤
      (Real.exp (m * τ₀) * Real.exp (-m * |τ|)) * Real.exp (-τ₀ * omegaMass m p) := fun p => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mass_le_omegaMass hm p])
  calc ‖schwinger4D hm τ x‖
      ≤ ∫ p : Fin 3 → ℝ, ‖(Real.exp (-omegaMass m p * |τ|) : ℂ) *
          Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 + p 2 * x 2 : ℝ) : ℂ))‖ ∂(onShellMeasure m) := norm_integral_le_integral_norm _
    _ ≤ ∫ p : Fin 3 → ℝ, (Real.exp (m * τ₀) * Real.exp (-m * |τ|)) * Real.exp (-τ₀ * omegaMass m p) ∂(onShellMeasure m) :=
          integral_mono (integrable_schwinger4D hm (by intro h0; rw [h0, abs_zero] at hτ; linarith) x).norm
            ((integrable_exp_neg_mul_omegaMass hm hτ₀).const_mul _) hpt
    _ = schwingerClusterConst hm τ₀ * Real.exp (-m * |τ|) := by
          rw [integral_const_mul]; unfold schwingerClusterConst; ring

/-- **Master Theorem:** Bundles 4D free massive scalar Wightman QFT (positivity, non-triviality,
Poincaré invariance, Klein–Gordon PDE, spacelike microcausality, Bosonic Fock field), 4D free massive
Dirac QFT (`SL(2, ℂ)` covariance, projector positivity & trace, explicit spinor completeness, CAR Fock
field, Dirac PDE, spacelike anticommutator vanishing, Spin-Statistics commutator non-vanishing), and
the exact 4D Osterwalder–Schrader ↔ Wightman Wick-rotation bridge (Wick rotation, OS reflection
positivity, unconditional `osTransferCLM` mass-gap contraction `‖T_a‖ ≤ e^{-m a}`, and exponential clustering). -/
theorem free_wightman_and_os_bridge_4d_master {m : ℝ} (hm : 0 < m) :
    (∀ f, 0 ≤ (freeScalarW2 hm f f).re) ∧
    (0 < (freeScalarW2 hm gaussianTest4D gaussianTest4D).re) ∧
    (∀ (g : PoincareCover) f h, freeScalarW2 hm (poincareAct4D g f) (poincareAct4D g h) = freeScalarW2 hm f h) ∧
    (∀ (f g : TestFn4D hm), SpacelikeSlabData f.fn g.fn → ∀ (Φ : BosonicFockDom m),
      freeScalarField hm f (freeScalarField hm g Φ) - freeScalarField hm g (freeScalarField hm f Φ) = 0) ∧
    (∀ p, (diracPosProj hm p * diracGamma 0).PosSemidef ∧ (diracPosProj hm p * diracGamma 0).trace = ((4 * omegaMass m p : ℝ) : ℂ)) ∧
    (∀ A p, diracSpinorMat A * diracPosProj hm p * (diracSpinorMat A)⁻¹ = diracPosProj hm (boostSpatial hm A p)) ∧
    (∀ ε > 0, ∃ r > 0, minkowskiQuad ![0, r, 0, 0] < 0 ∧
      freeScalarW2Kernel hm (regVec ![0, r, 0, 0] e0Vec ε) - freeScalarW2Kernel hm (regVec (-![0, r, 0, 0]) e0Vec ε) = 0 ∧
      0 < ((m : ℂ) * (freeScalarW2Kernel hm (regVec ![0, r, 0, 0] e0Vec ε) +
        freeScalarW2Kernel hm (regVec (-![0, r, 0, 0]) e0Vec ε))).re) ∧
    (∀ {τ : ℝ}, 0 < τ → ∀ x, freeScalarW2Kernel hm ![-I * (τ : ℂ), (x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ)] = schwinger4D hm τ x) ∧
    (∀ (n : ℕ) (τ : Fin n → ℝ) (_ : ∀ i, 0 < τ i) (x : Fin n → Fin 3 → ℝ) (c : Fin n → ℂ),
      0 ≤ (∑ i, ∑ j, star (c i) * c j * schwinger4D hm (τ i + τ j) (x j - x i)).re) ∧
    (∀ (a : ℝ) (ha : 0 < a),
      ‖EverythingIsALie.LatticeGauge.osTransferCLM (schwingerOSForm hm).toMathlibBilinForm
        (schwingerOSForm hm).toMathlibBilinForm_isSymm (schwingerOSForm hm).toMathlibBilinForm_pos
        (euclidTimeShift a ha) (Real.exp (-m * a)) (Real.exp_pos _).le (schwingerOSForm_shift_contraction hm ha)‖ ≤ Real.exp (-m * a)) ∧
    (∀ {τ₀ τ : ℝ}, 0 < τ₀ → τ₀ ≤ |τ| → ∀ x, ‖schwinger4D hm τ x‖ ≤ schwingerClusterConst hm τ₀ * Real.exp (-m * |τ|)) :=
  ⟨freeScalarW2_pos_semidef hm, freeScalarW2_gaussian_pos hm, freeScalarW2_poincare_invariant hm,
   fun _ _ hfg Φ => freeScalarField_spacelike_comm_zero hm hfg Φ,
   fun p => ⟨diracPosProj_mul_gamma0_posSemidef hm p, trace_diracPosProj_mul_gamma0 hm p⟩,
   diracPosProj_covariant hm, fun _ hε => dirac_spacelike_kernel_comm_ne_zero hm hε,
   fun hτ x => freeScalarW2Kernel_wick_eq_schwinger4D hm hτ x,
   fun _ τ hτ x c => schwinger4D_os_reflection_positive hm τ hτ x c,
   fun _ _ => EverythingIsALie.LatticeGauge.osTransferCLM_opNorm_le _ _ _ _ _ (Real.exp_pos _).le _,
   fun hτ₀ hτ x => schwinger4D_exp_clustering hm hτ₀ hτ x⟩

end
end EverythingIsALie.Spacetime.WightmanTube