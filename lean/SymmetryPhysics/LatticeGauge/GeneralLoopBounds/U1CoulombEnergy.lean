/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.MinimalSpanningArea
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.RectAreaBenchmarks
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4SpinWave
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 4D Lattice Coulomb Energy for Arbitrary Closed Integer 1-Currents

Defines the continuum-momentum 4D lattice Coulomb energy (free-photon quadratic energy) for
every finitely supported closed integer 1-current `J : ClosedCurrentZ4`:

  `coulombEnergy4D J = (1 / (2π)⁴) ∫_{k ∈ [-π, π)⁴} (∑_μ |Ĵ_μ(k)|²) / (4 ∑_ν sin²(k_ν / 2)) dk`

and establishes all structural, analytic, and finite-torus approximation properties:
1. `currentFourier_zero_eq_zero`: `∂J = 0` forces `Ĵ_μ(0) = 0`, making the integrand
   **uniformly bounded** on the entire Brillouin zone `[-π, π)⁴` (`coulombIntegrand4D_le_const`)
   and hence immediately integrable (`integrableOn_coulombIntegrand4D`).
2. Quadratic-form properties: `coulombEnergy4D_nonneg`, `coulombEnergy4D_zero`,
   `coulombEnergy4D_zsmul` (`E_Coul(q • J) = q² E_Coul(J)`), `coulombEnergy4D_neg`,
   and `coulombEnergy4D_translate`.
3. Torus Riemann-sum convergence (`tendsto_torusCoulombSum_coulombEnergy4D`):
   `(1 / (2N)⁴) ∑_{p ∈ T⁴(2N) \ {0}} (∑_μ |Ĵ_μ(2π p / (2N))|²) / λ_{2N}(p) → coulombEnergy4D J`
   via dominated convergence.
-/

open scoped Real BigOperators Topology
open Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Discrete Fourier Transform, Laplacian Symbol & Coulomb Energy -/

/-- Discrete Fourier transform `Ĵ_μ(k) = ∑_{e=(μ,x)} J(e) exp(-i x · k)` of a `ℤ⁴` 1-current. -/
def currentFourier (J : CurrentZ4) (μ : Fin 4) (k : Fin 4 → ℝ) : ℂ :=
  ∑ e ∈ J.support.filter (fun e : LinkZ4 => e.1 = μ),
    (J e : ℂ) * Complex.exp (-(Complex.I * (∑ ν : Fin 4, (e.2 ν : ℂ) * (k ν : ℂ))))

/-- 4D lattice Laplacian Fourier symbol `λ(k) = ∑_ν 4 sin²(k_ν / 2)`. -/
def lapSymbol4D (k : Fin 4 → ℝ) : ℝ :=
  ∑ ν : Fin 4, 4 * (Real.sin (k ν / 2)) ^ 2

/-- Coulomb energy density `(∑_μ |Ĵ_μ(k)|²) / λ(k)` (defined as `0` where `λ(k) = 0`). -/
def coulombIntegrand4D (J : CurrentZ4) (k : Fin 4 → ℝ) : ℝ :=
  if lapSymbol4D k = 0 then 0 else (∑ μ : Fin 4, ‖currentFourier J μ k‖ ^ 2) / lapSymbol4D k

/-- 4D Brillouin zone `[-π, π)⁴`. -/
def brillouin4D : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun _ : Fin 4 => Set.Ico (-Real.pi) Real.pi

/-- Infinite-volume 4D lattice Coulomb energy `E_Coul(J)` of a closed integer 1-current. -/
def coulombEnergy4D (J : ClosedCurrentZ4) : ℝ :=
  (1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D, coulombIntegrand4D J.1 k

lemma lapSymbol4D_nonneg (k : Fin 4 → ℝ) : 0 ≤ lapSymbol4D k :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma coulombIntegrand4D_nonneg (J : CurrentZ4) (k : Fin 4 → ℝ) : 0 ≤ coulombIntegrand4D J k := by
  unfold coulombIntegrand4D; split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (lapSymbol4D_nonneg k)

lemma currentFourier_zero_current (μ : Fin 4) (k : Fin 4 → ℝ) :
    currentFourier (0 : CurrentZ4) μ k = 0 := by
  simp [currentFourier]

lemma currentFourier_zsmul (q : ℤ) (J : CurrentZ4) (μ : Fin 4) (k : Fin 4 → ℝ) :
    currentFourier (q • J) μ k = (q : ℂ) * currentFourier J μ k := by
  classical
  unfold currentFourier
  have hSub : (q • J).support.filter (fun e : LinkZ4 => e.1 = μ) ⊆ J.support.filter (fun e : LinkZ4 => e.1 = μ) :=
    Finset.filter_subset_filter _ Finsupp.support_smul
  rw [Finset.sum_subset hSub fun e he hNot => by
    have h0 : (q • J) e = 0 := by
      by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp he).2⟩)
    simp [h0], Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring

lemma currentFourier_add (J₁ J₂ : CurrentZ4) (μ : Fin 4) (k : Fin 4 → ℝ) :
    currentFourier (J₁ + J₂) μ k = currentFourier J₁ μ k + currentFourier J₂ μ k := by
  classical
  unfold currentFourier
  let U := (J₁.support ∪ J₂.support).filter (fun e : LinkZ4 => e.1 = μ)
  have hS12 : (J₁ + J₂).support.filter (fun e : LinkZ4 => e.1 = μ) ⊆ U :=
    Finset.filter_subset_filter _ Finsupp.support_add
  have hS1 : J₁.support.filter (fun e : LinkZ4 => e.1 = μ) ⊆ U :=
    Finset.filter_subset_filter _ Finset.subset_union_left
  have hS2 : J₂.support.filter (fun e : LinkZ4 => e.1 = μ) ⊆ U :=
    Finset.filter_subset_filter _ Finset.subset_union_right
  rw [Finset.sum_subset hS12 fun e he hNot => by
        have h0 : (J₁ + J₂) e = 0 := by
          by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp he).2⟩)
        simp [h0],
      Finset.sum_subset hS1 fun e he hNot => by
        have h0 : J₁ e = 0 := by
          by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp he).2⟩)
        simp [h0],
      Finset.sum_subset hS2 fun e he hNot => by
        have h0 : J₂ e = 0 := by
          by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp he).2⟩)
        simp [h0],
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_; simp only [Finsupp.add_apply, Int.cast_add]; ring

lemma currentFourier_periodic (J : CurrentZ4) (μ : Fin 4) (k : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    currentFourier J μ (fun ν => k ν + 2 * Real.pi * (n ν : ℝ)) = currentFourier J μ k := by
  unfold currentFourier; refine Finset.sum_congr rfl fun e _ => ?_; congr 1
  have hSum : -(Complex.I * ∑ ν : Fin 4, (e.2 ν : ℂ) * ((k ν + 2 * Real.pi * (n ν : ℝ) : ℝ) : ℂ)) =
      -(Complex.I * ∑ ν : Fin 4, (e.2 ν : ℂ) * (k ν : ℂ)) +
      ((-(∑ ν : Fin 4, e.2 ν * n ν) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have h1 : ∑ ν : Fin 4, (e.2 ν : ℂ) * ((k ν : ℂ) + 2 * (Real.pi : ℂ) * (n ν : ℂ)) =
        (∑ ν : Fin 4, (e.2 ν : ℂ) * (k ν : ℂ)) + (∑ ν : Fin 4, (e.2 ν : ℂ) * (n ν : ℂ)) * (2 * (Real.pi : ℂ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]; ring
  rw [hSum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma lapSymbol4D_periodic (k : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    lapSymbol4D (fun ν => k ν + 2 * Real.pi * (n ν : ℝ)) = lapSymbol4D k := by
  unfold lapSymbol4D; refine Finset.sum_congr rfl fun ν _ => ?_
  have hEq : (k ν + 2 * Real.pi * (n ν : ℝ)) / 2 = k ν / 2 + (n ν : ℝ) * Real.pi := by ring
  have hSignSq : (((-1 : ℝ) ^ n ν)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm (n ν) ((2 : ℕ) : ℤ), zpow_mul]; norm_num
  rw [hEq, Real.sin_add_int_mul_pi, mul_pow, hSignSq, one_mul]

lemma coulombIntegrand4D_periodic (J : CurrentZ4) (k : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    coulombIntegrand4D J (fun ν => k ν + 2 * Real.pi * (n ν : ℝ)) = coulombIntegrand4D J k := by
  unfold coulombIntegrand4D
  simp_rw [lapSymbol4D_periodic, currentFourier_periodic]

/-! ### 2. Zero-Mode Vanishing, Uniform Boundedness & Integrability -/

/-- Every closed integer 1-current has vanishing zero-momentum Fourier mode `Ĵ_μ(0) = 0`. -/
lemma currentFourier_zero_eq_zero (J : ClosedCurrentZ4) (μ : Fin 4) :
    currentFourier J.1 μ 0 = 0 := by
  obtain ⟨S, hS⟩ := exists_spanning_current2_Z4 J
  rw [← hS]
  have hPlaq : ∀ p : PlaqZ4, currentFourier (plaqCurrentRaw p) μ 0 = 0 := fun ⟨⟨⟨a, b⟩, hlt⟩, x⟩ => by
    have h0 : ∀ e : LinkZ4, Complex.exp (-(Complex.I * ∑ ν : Fin 4, (e.2 ν : ℂ) * ((0 : Fin 4 → ℝ) ν : ℂ))) = 1 :=
      fun _ => by simp
    unfold currentFourier; simp_rw [h0, mul_one]
    have hSub : (plaqCurrentRaw (⟨(a, b), hlt⟩, x)).support.filter (fun e : LinkZ4 => e.1 = μ) ⊆
        (plaqEdgesZ4 (⟨(a, b), hlt⟩, x)).filter (fun e : LinkZ4 => e.1 = μ) :=
      Finset.filter_subset_filter _ fun e he => by
        have hne := Finsupp.mem_support_iff.mp he; unfold plaqCurrentRaw at hne
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply] at hne
        unfold plaqEdgesZ4; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hNot; push Not at hNot; simp [hNot.1.symm, hNot.2.1.symm, hNot.2.2.1.symm, hNot.2.2.2.symm] at hne
    rw [Finset.sum_subset hSub fun e he hNot => by
      have h0' : plaqCurrentRaw (⟨(a, b), hlt⟩, x) e = 0 := by
        by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp he).2⟩)
      simp [h0'], Finset.sum_filter]
    have hne : a ≠ b := ne_of_lt hlt
    have hD : ∀ {c d : Fin 4} {u w : SiteZ4}, c ≠ d → (c, u) ≠ (d, w) := fun h hEq => h (congrArg Prod.fst hEq)
    have h13 : (a, x) ≠ (a, stepZ4 x b) := fun h => (stepZ4_ne_self x b).symm (congrArg Prod.snd h)
    have h24 : (b, stepZ4 x a) ≠ (b, x) := fun h => stepZ4_ne_self x a (congrArg Prod.snd h)
    unfold plaqEdgesZ4
    rw [Finset.sum_insert (by simp [hD hne, h13]), Finset.sum_insert (by simp [hD hne.symm, h24]),
        Finset.sum_insert (by simp [hD hne]), Finset.sum_singleton]
    simp only [plaqCurrentRaw, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
      hD hne, hD hne.symm, h13, h13.symm, h24, h24.symm, ↓reduceIte, add_zero, sub_zero, zero_add, zero_sub]
    split_ifs <;> simp
  clear hS
  induction S using Finsupp.induction_linear with
  | zero => simp [currentFourier_zero_current]
  | add f g ihf ihg => rw [map_add, currentFourier_add, ihf, ihg, add_zero]
  | single p c => rw [boundaryCurrent2Z4_single, currentFourier_zsmul, hPlaq p, mul_zero]

private lemma norm_exp_neg_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1‖ ≤ |θ| := by
  have hEq : Complex.exp (-(Complex.I * (θ : ℂ))) - 1 =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1 := by congr 2; push_cast; ring
  rw [hEq, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  have hNormSq : ‖Complex.cos (θ : ℂ) + -Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 =
      4 * (Real.sin (θ / 2)) ^ 2 := by
    have hRe : (Complex.cos (θ : ℂ) + -Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hIm : (Complex.cos (θ : ℂ) + -Complex.sin (θ : ℂ) * Complex.I - 1).im = -Real.sin θ := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hRe, hIm]
    have hSC := Real.sin_sq_add_cos_sq θ
    have hCos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
      have h2 := Real.sin_sq_add_cos_sq (θ / 2); linarith
    nlinarith
  have hSinLe : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hSq : ‖Complex.cos (θ : ℂ) + -Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hNormSq, show (Real.sin (θ / 2)) ^ 2 = |Real.sin (θ / 2)| ^ 2 from (sq_abs _).symm]
    have h4 : 4 * |θ / 2| ^ 2 = |θ| ^ 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have hPow := pow_le_pow_left₀ (abs_nonneg _) hSinLe 2
    linarith
  nlinarith [norm_nonneg (Complex.cos (θ : ℂ) + -Complex.sin (θ : ℂ) * Complex.I - 1), abs_nonneg θ]

/-- Uniform pointwise upper bound on `coulombIntegrand4D J.1` over the entire Brillouin zone
`[-π, π]⁴` (a direct consequence of `∂J = 0` forcing `Ĵ_μ(0) = 0`). -/
theorem coulombIntegrand4D_le_const (J : ClosedCurrentZ4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 4 → ℝ, (∀ ν, |k ν| ≤ Real.pi) → coulombIntegrand4D J.1 k ≤ C := by
  let M : ℝ := ∑ e ∈ J.1.support, |(J.1 e : ℝ)| * ∑ ν : Fin 4, |(e.2 ν : ℝ)|
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨4 * Real.pi ^ 2 * M ^ 2, by positivity, fun k hk => ?_⟩
  unfold coulombIntegrand4D
  split_ifs with h0
  · positivity
  · have hLapPos : 0 < lapSymbol4D k := lt_of_le_of_ne (lapSymbol4D_nonneg k) (Ne.symm h0)
    have hLapLb : (4 / Real.pi ^ 2) * ∑ ν : Fin 4, (k ν) ^ 2 ≤ lapSymbol4D k := by
      rw [Finset.mul_sum]; unfold lapSymbol4D; refine Finset.sum_le_sum fun ν _ => ?_
      have hHalf : |k ν| / 2 ≤ Real.pi / 2 := by linarith [hk ν]
      have hJ := Real.mul_le_sin (by positivity : 0 ≤ |k ν| / 2) hHalf
      have hEqJ : 2 / Real.pi * (|k ν| / 2) = |k ν| / Real.pi := by field_simp [Real.pi_ne_zero]
      rw [hEqJ] at hJ
      have hSinAbs : Real.sin (|k ν| / 2) = |Real.sin (k ν / 2)| := by
        rcases le_or_gt 0 (k ν) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h, hk ν]))]
        · rw [abs_of_neg h, neg_div, Real.sin_neg, abs_of_nonpos (by
            have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -k ν / 2 by linarith) (by linarith [abs_of_neg h, hk ν])
            rw [neg_div, Real.sin_neg] at h1; linarith)]
      rw [hSinAbs] at hJ
      have hSq : (|k ν| / Real.pi) ^ 2 ≤ |Real.sin (k ν / 2)| ^ 2 :=
        sq_le_sq' (by linarith [show (0 : ℝ) ≤ |k ν| / Real.pi by positivity]) hJ
      rw [sq_abs, div_pow, sq_abs] at hSq
      have hMul := mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 / Real.pi ^ 2 * k ν ^ 2 = 4 * (k ν ^ 2 / Real.pi ^ 2) by ring]
    have hFouUb : ∀ μ : Fin 4, ‖currentFourier J.1 μ k‖ ^ 2 ≤ 4 * M ^ 2 * ∑ ν : Fin 4, (k ν) ^ 2 := fun μ => by
      have hSub0 : currentFourier J.1 μ k =
          ∑ e ∈ J.1.support.filter (fun e : LinkZ4 => e.1 = μ),
            (J.1 e : ℂ) * (Complex.exp (-(Complex.I * ∑ ν : Fin 4, (e.2 ν : ℂ) * (k ν : ℂ))) - 1) := by
        have h0' := currentFourier_zero_eq_zero J μ
        unfold currentFourier at h0' ⊢
        simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, neg_zero, Complex.exp_zero, mul_one] at h0'
        rw [← sub_zero (∑ e ∈ J.1.support.filter (fun e : LinkZ4 => e.1 = μ), _), ← h0', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      have hNorm : ‖currentFourier J.1 μ k‖ ≤ M * ∑ ν : Fin 4, |k ν| := by
        rw [hSub0]
        calc ‖∑ e ∈ J.1.support.filter (fun e : LinkZ4 => e.1 = μ), _‖
            ≤ ∑ e ∈ J.1.support.filter (fun e : LinkZ4 => e.1 = μ),
                ‖(J.1 e : ℂ) * (Complex.exp (-(Complex.I * ∑ ν : Fin 4, (e.2 ν : ℂ) * (k ν : ℂ))) - 1)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ e ∈ J.1.support.filter (fun e : LinkZ4 => e.1 = μ),
                |(J.1 e : ℝ)| * |∑ ν : Fin 4, (e.2 ν : ℝ) * k ν| := Finset.sum_le_sum fun e _ => by
              rw [norm_mul, Complex.norm_intCast, show (∑ ν : Fin 4, (e.2 ν : ℂ) * (k ν : ℂ)) =
                ((∑ ν : Fin 4, (e.2 ν : ℝ) * k ν : ℝ) : ℂ) by push_cast; rfl]
              exact mul_le_mul_of_nonneg_left (norm_exp_neg_I_sub_one_le _) (abs_nonneg _)
          _ ≤ ∑ e ∈ J.1.support, |(J.1 e : ℝ)| * ((∑ ν : Fin 4, |(e.2 ν : ℝ)|) * (∑ ν : Fin 4, |k ν|)) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
              refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |∑ ν : Fin 4, (e.2 ν : ℝ) * k ν|
                  ≤ ∑ ν : Fin 4, |(e.2 ν : ℝ) * k ν| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ ν : Fin 4, |(e.2 ν : ℝ)| * |k ν| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
                _ ≤ ∑ ν : Fin 4, |(e.2 ν : ℝ)| * (∑ ρ : Fin 4, |k ρ|) := Finset.sum_le_sum fun ν _ =>
                    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun ρ : Fin 4 => |k ρ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)) (abs_nonneg _)
                _ = (∑ ν : Fin 4, |(e.2 ν : ℝ)|) * (∑ ρ : Fin 4, |k ρ|) := (Finset.sum_mul _ _ _).symm
          _ = M * ∑ ν : Fin 4, |k ν| := by simp_rw [← mul_assoc, ← Finset.sum_mul]; rfl
      have hCS : (∑ ν : Fin 4, |k ν|) ^ 2 ≤ 4 * ∑ ν : Fin 4, (k ν) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (fun _ => (1 : ℝ)) (fun ν => |k ν|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h
        simpa using h
      have hMknn : 0 ≤ M * ∑ ν : Fin 4, |k ν| := mul_nonneg hMnn (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      calc ‖currentFourier J.1 μ k‖ ^ 2 ≤ (M * ∑ ν : Fin 4, |k ν|) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (currentFourier J.1 μ k)]) hNorm
        _ = M ^ 2 * (∑ ν : Fin 4, |k ν|) ^ 2 := mul_pow _ _ 2
        _ ≤ M ^ 2 * (4 * ∑ ν : Fin 4, (k ν) ^ 2) := mul_le_mul_of_nonneg_left hCS (sq_nonneg M)
        _ = 4 * M ^ 2 * ∑ ν : Fin 4, (k ν) ^ 2 := by ring
    rw [div_le_iff₀ hLapPos]
    have hNum : ∑ μ : Fin 4, ‖currentFourier J.1 μ k‖ ^ 2 ≤ 16 * M ^ 2 * ∑ ν : Fin 4, (k ν) ^ 2 :=
      (Finset.sum_le_sum fun μ _ => hFouUb μ).trans (by simp; ring_nf; exact le_rfl)
    have hPiPos : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    calc ∑ μ : Fin 4, ‖currentFourier J.1 μ k‖ ^ 2
        ≤ 16 * M ^ 2 * ∑ ν : Fin 4, (k ν) ^ 2 := hNum
      _ = (4 * Real.pi ^ 2 * M ^ 2) * ((4 / Real.pi ^ 2) * ∑ ν : Fin 4, (k ν) ^ 2) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (4 * Real.pi ^ 2 * M ^ 2) * lapSymbol4D k := mul_le_mul_of_nonneg_left hLapLb (by positivity)

lemma continuous_currentFourier (J : CurrentZ4) (μ : Fin 4) : Continuous (currentFourier J μ) := by
  unfold currentFourier
  refine continuous_finsetSum _ fun e _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact (continuous_const.mul (continuous_finsetSum _ fun ν _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply ν)))).neg

lemma continuous_lapSymbol4D : Continuous lapSymbol4D :=
  continuous_finsetSum _ fun ν _ => continuous_const.mul (((Real.continuous_sin.comp ((continuous_apply ν).div_const 2)).pow 2))

lemma measurable_coulombIntegrand4D (J : CurrentZ4) : Measurable (coulombIntegrand4D J) := by
  unfold coulombIntegrand4D
  refine Measurable.ite (measurableSet_eq_fun continuous_lapSymbol4D.measurable measurable_const) measurable_const ?_
  exact (Finset.measurable_sum _ fun μ _ => ((continuous_currentFourier J μ).norm.pow 2).measurable).div
    continuous_lapSymbol4D.measurable

lemma volume_brillouin4D_lt_top : volume brillouin4D < ⊤ := by
  unfold brillouin4D; rw [MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

lemma integrableOn_coulombIntegrand4D (J : ClosedCurrentZ4) :
    IntegrableOn (coulombIntegrand4D J.1) brillouin4D := by
  obtain ⟨C, _, hUb⟩ := coulombIntegrand4D_le_const J
  refine (integrableOn_const (C := C) volume_brillouin4D_lt_top.ne).mono'
    (measurable_coulombIntegrand4D J.1).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with k hk
  rw [Real.norm_of_nonneg (coulombIntegrand4D_nonneg J.1 k)]
  exact hUb k fun ν => by
    have hν := hk ν (Set.mem_univ ν); simp only [Set.mem_Ico] at hν; rw [abs_le]; exact ⟨hν.1, hν.2.le⟩

/-! ### 3. Quadratic-Form Properties of `coulombEnergy4D` -/

theorem coulombEnergy4D_nonneg (J : ClosedCurrentZ4) : 0 ≤ coulombEnergy4D J :=
  mul_nonneg (by positivity) (setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun k _ => coulombIntegrand4D_nonneg J.1 k)

theorem coulombEnergy4D_zero : coulombEnergy4D 0 = 0 := by
  unfold coulombEnergy4D coulombIntegrand4D
  have h0 : ∀ k, (if lapSymbol4D k = 0 then 0 else (∑ μ : Fin 4, ‖currentFourier (0 : CurrentZ4) μ k‖ ^ 2) / lapSymbol4D k) = 0 := fun k => by
    simp [currentFourier_zero_current]
  simp [h0]

theorem coulombEnergy4D_zsmul (q : ℤ) (J : ClosedCurrentZ4) :
    coulombEnergy4D (q • J) = (q : ℝ) ^ 2 * coulombEnergy4D J := by
  have hPt : ∀ k, coulombIntegrand4D (q • J).1 k = (q : ℝ) ^ 2 * coulombIntegrand4D J.1 k := fun k => by
    unfold coulombIntegrand4D; split_ifs with h0
    · ring
    · change (∑ μ : Fin 4, ‖currentFourier (q • J.1) μ k‖ ^ 2) / lapSymbol4D k = _
      simp_rw [currentFourier_zsmul, norm_mul, Complex.norm_intCast, mul_pow, sq_abs, ← Finset.mul_sum, mul_div_assoc]
  unfold coulombEnergy4D; simp_rw [hPt, integral_const_mul]; ring

theorem coulombEnergy4D_neg (J : ClosedCurrentZ4) : coulombEnergy4D (-J) = coulombEnergy4D J := by
  have h := coulombEnergy4D_zsmul (-1) J; simpa using h

/-! ### 4. Torus Riemann-Sum Convergence & Rectangular Bound -/

/-- Discrete torus Coulomb sum `(1 / (2N)⁴) ∑_{p ≠ 0} (∑_μ |Ĵ_μ(2π p / (2N))|²) / λ_{2N}(p)`. -/
def torusCoulombSum (N : ℕ) (J : CurrentZ4) : ℝ :=
  if hN : N = 0 then 0 else
  haveI : NeZero (2 * N) := ⟨by omega⟩
  (1 / ((2 * N : ℝ) ^ 4)) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL (2 * N)))).erase 0,
    (∑ μ : Fin 4, ‖currentFourier J μ (fun ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ))‖ ^ 2) /
      lapEig (2 * N) p

/-- **Torus Riemann-Sum Convergence:** As `N → ∞`, `torusCoulombSum N J.1 → coulombEnergy4D J`
for EVERY closed integer 1-current `J : ClosedCurrentZ4`. -/
theorem tendsto_torusCoulombSum_coulombEnergy4D (J : ClosedCurrentZ4) :
    Tendsto (fun N : ℕ => torusCoulombSum N J.1) atTop (𝓝 (coulombEnergy4D J)) := by
  obtain ⟨C, hCnn, hUb⟩ := coulombIntegrand4D_le_const J
  let hStep : ℕ → ℝ := fun N => Real.pi / (N : ℝ)
  let stepFn : ℕ → (Fin 4 → ℝ) → ℝ := fun N k =>
    coulombIntegrand4D J.1 (fun ν => (⌊k ν / hStep N⌋ : ℝ) * hStep N)
  have hEq : ∀ N : ℕ, 1 ≤ N →
      torusCoulombSum N J.1 = (1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D, stepFn N k := fun N hN => by
    have : NeZero (2 * N) := ⟨by omega⟩
    have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hhPos : 0 < hStep N := div_pos Real.pi_pos hNPos
    let I1 : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
    let grid : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => I1
    let cell : (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun m =>
      Set.univ.pi fun ν => Set.Ico ((m ν : ℝ) * hStep N) (((m ν : ℝ) + 1) * hStep N)
    have hCellMeas : ∀ m, MeasurableSet (cell m) := fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hDisj : (grid : Set (Fin 4 → ℤ)).PairwiseDisjoint cell := fun m₁ _ m₂ _ hne =>
      Set.disjoint_left.mpr fun k hk1 hk2 => hne (funext fun ν => by
        have h1 := hk1 ν (Set.mem_univ ν); have h2 := hk2 ν (Set.mem_univ ν)
        simp only [Set.mem_Ico] at h1 h2
        have hlt1 : (m₁ ν : ℝ) < (m₂ ν : ℝ) + 1 := by nlinarith
        have hlt2 : (m₂ ν : ℝ) < (m₁ ν : ℝ) + 1 := by nlinarith
        have h1Z : m₁ ν < m₂ ν + 1 := by exact_mod_cast hlt1
        have h2Z : m₂ ν < m₁ ν + 1 := by exact_mod_cast hlt2
        omega)
    have hCover : brillouin4D = ⋃ m ∈ grid, cell m := by
      ext k; simp only [brillouin4D, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico,
        Set.mem_iUnion, grid, Fintype.mem_piFinset, I1, Finset.mem_Ico, cell]
      constructor
      · intro hk
        refine ⟨fun ν => ⌊k ν / hStep N⌋, fun ν => ?_, fun ν => ?_⟩
        · have h1 : -(N : ℝ) ≤ k ν / hStep N := by
            rw [le_div_iff₀ hhPos]; have := (hk ν).1; dsimp only [hStep]
            have hEqPi : -(N : ℝ) * (Real.pi / (N : ℝ)) = -Real.pi := by field_simp [hNPos.ne']
            linarith
          have h2 : k ν / hStep N < (N : ℝ) := by
            rw [div_lt_iff₀ hhPos]; have := (hk ν).2; dsimp only [hStep]
            have hEqPi : (N : ℝ) * (Real.pi / (N : ℝ)) = Real.pi := by field_simp [hNPos.ne']
            linarith
          exact ⟨Int.le_floor.mpr (by exact_mod_cast h1), Int.floor_lt.mpr (by exact_mod_cast h2)⟩
        · exact ⟨(le_div_iff₀ hhPos).mp (Int.floor_le _), (div_lt_iff₀ hhPos).mp (Int.lt_floor_add_one _)⟩
      · rintro ⟨m, hm, hk⟩ ν
        have hmν := hm ν
        have hlo : -(N : ℝ) ≤ (m ν : ℝ) := by exact_mod_cast hmν.1
        have hhi : (m ν : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : m ν + 1 ≤ (N : ℤ))
        have hEqPi : (N : ℝ) * hStep N = Real.pi := by dsimp only [hStep]; field_simp [hNPos.ne']
        exact ⟨by nlinarith [(hk ν).1], by nlinarith [(hk ν).2]⟩
    have hOnCell : ∀ m ∈ grid, ∀ k ∈ cell m,
        stepFn N k = coulombIntegrand4D J.1 (fun ν => (m ν : ℝ) * hStep N) := fun m _ k hk => by
      dsimp only [stepFn]; congr 1; funext ν; congr 1
      have hν := hk ν (Set.mem_univ ν); simp only [Set.mem_Ico] at hν
      have hFl : ⌊k ν / hStep N⌋ = m ν :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hhPos).mpr hν.1, (div_lt_iff₀ hhPos).mpr hν.2⟩
      rw [hFl]
    have hVolCell : ∀ m : Fin 4 → ℤ, volume (cell m) = (ENNReal.ofReal (hStep N)) ^ 4 := fun m => by
      simp only [cell, MeasureTheory.volume_pi_pi, Real.volume_Ico]
      simp_rw [show ∀ a : ℝ, (a + 1) * hStep N - a * hStep N = hStep N from fun _ => by ring]
      simp [Finset.prod_const]
    have hCellInt : ∀ m ∈ grid,
        ∫ k in cell m, stepFn N k = (hStep N) ^ 4 * coulombIntegrand4D J.1 (fun ν => (m ν : ℝ) * hStep N) := fun m hm => by
      rw [setIntegral_congr_fun (hCellMeas m) (hOnCell m hm), setIntegral_const, smul_eq_mul]
      congr 1; rw [Measure.real, hVolCell m, ENNReal.toReal_pow, ENNReal.toReal_ofReal hhPos.le]
    have hIntCell : ∀ m ∈ grid, IntegrableOn (stepFn N) (cell m) := fun m hm => by
      refine (integrableOn_const (by rw [hVolCell m]; exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne)).congr_fun
        (fun k hk => (hOnCell m hm k hk).symm) (hCellMeas m)
    rw [hCover, integral_biUnion_finset grid (fun m _ => hCellMeas m) hDisj hIntCell,
      Finset.sum_congr rfl hCellInt, ← Finset.mul_sum, ← mul_assoc]
    have hPre : (1 / (2 * Real.pi) ^ 4) * (hStep N) ^ 4 = 1 / ((2 * N : ℝ) ^ 4) := by
      dsimp only [hStep]; field_simp [Real.pi_ne_zero, hNPos.ne']
    rw [hPre]; unfold torusCoulombSum; rw [dif_neg (by omega : N ≠ 0)]; congr 1
    -- Bijection `grid ≃ Vertex (isoL (2 * N))` via `(m ν : ZMod (2 * N))`, dropping `m = 0`.
    let φ : (Fin 4 → ℤ) → Vertex (isoL (2 * N)) := fun m ν => (m ν : ZMod (2 * N))
    have h0Mem : (0 : Fin 4 → ℤ) ∈ grid := Fintype.mem_piFinset.mpr fun _ => Finset.mem_Ico.mpr ⟨by simp, by simp; omega⟩
    have h0Val : coulombIntegrand4D J.1 (fun ν => ((0 : Fin 4 → ℤ) ν : ℝ) * hStep N) = 0 := by
      unfold coulombIntegrand4D; rw [if_pos (by simp [lapSymbol4D])]
    rw [← Finset.add_sum_erase _ _ h0Mem, h0Val, zero_add]
    refine Finset.sum_bij (fun m _ => φ m) ?_ ?_ ?_ ?_ |>.symm
    · intro m hm
      have hne0 : m ≠ 0 := Finset.ne_of_mem_erase hm
      have hMem := Fintype.mem_piFinset.mp (Finset.mem_of_mem_erase hm)
      refine Finset.mem_erase.mpr ⟨fun h0 => hne0 (funext fun ν => ?_), Finset.mem_univ _⟩
      have hν := congrFun h0 ν; dsimp only [φ] at hν
      have hBounds := Finset.mem_Ico.mp (hMem ν)
      have hDvd : ((2 * N : ℕ) : ℤ) ∣ m ν := (ZMod.intCast_zmod_eq_zero_iff_dvd (m ν) (2 * N)).mp hν
      rcases hDvd with ⟨k, hk⟩; push_cast at hk; simp only [Pi.zero_apply]
      have hk0 : k = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      subst hk0; omega
    · intro m₁ hm₁ m₂ hm₂ hEq; funext ν
      have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_of_mem_erase hm₁) ν)
      have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_of_mem_erase hm₂) ν)
      have hSub : ((m₁ ν - m₂ ν : ℤ) : ZMod (2 * N)) = 0 := by
        push_cast; exact sub_eq_zero.mpr (congrFun hEq ν)
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * N)).mp hSub with ⟨k, hk⟩; push_cast at hk
      have hk0 : k = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      subst hk0; omega
    · intro p hp
      have hpNe := Finset.ne_of_mem_erase hp
      let m : Fin 4 → ℤ := fun ν => if (p ν).val < N then ((p ν).val : ℤ) else ((p ν).val : ℤ) - (2 * N : ℤ)
      have hmGrid : m ∈ grid := Fintype.mem_piFinset.mpr fun ν => Finset.mem_Ico.mpr (by
        dsimp only [m]; have hlt := (p ν).val_lt; dsimp only [isoL] at hlt; split_ifs <;> omega)
      have hφm : φ m = p := funext fun ν => by
        dsimp only [φ, m]; split_ifs
        · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        · push_cast; rw [ZMod.natCast_zmod_val, show ((2 : ZMod (2 * N)) * (N : ZMod (2 * N))) = ((2 * N : ℕ) : ZMod (2 * N)) by push_cast; ring, ZMod.natCast_self, sub_zero]
      refine ⟨m, Finset.mem_erase.mpr ⟨fun h0 => hpNe (by rw [← hφm, h0]; funext ν; simp [φ]), hmGrid⟩, hφm⟩
    · intro m hm
      have hMem := Fintype.mem_piFinset.mp (Finset.mem_of_mem_erase hm)
      have hShift : ∃ n : Fin 4 → ℤ, ∀ ν : Fin 4,
          2 * Real.pi * ((φ m ν).val : ℝ) / (2 * N : ℝ) = (m ν : ℝ) * hStep N + 2 * Real.pi * (n ν : ℝ) := by
        refine ⟨fun ν => if 0 ≤ m ν then 0 else 1, fun ν => ?_⟩
        have hB := Finset.mem_Ico.mp (hMem ν)
        dsimp only [φ, hStep]
        by_cases hPos : 0 ≤ m ν
        · rw [if_pos hPos]
          have hVal : ((m ν : ZMod (2 * N)).val : ℤ) = m ν := by
            have hNat : m ν = ((m ν).toNat : ℤ) := by omega
            rw [hNat, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
          have hValR : ((m ν : ZMod (2 * N)).val : ℝ) = (m ν : ℝ) := by exact_mod_cast hVal
          rw [hValR]; field_simp [hNPos.ne']; ring
        · rw [if_neg hPos]
          have hVal : ((m ν : ZMod (2 * N)).val : ℤ) = m ν + 2 * N := by
            have hNat : m ν + 2 * N = ((m ν + 2 * N).toNat : ℤ) := by omega
            have hEqZ : (m ν : ZMod (2 * N)) = (((m ν + 2 * N).toNat : ℕ) : ZMod (2 * N)) := by
              rw [← Int.cast_natCast, ← hNat]; push_cast
              rw [show (2 : ZMod (2 * N)) * (N : ZMod (2 * N)) = ((2 * N : ℕ) : ZMod (2 * N)) by push_cast; ring, ZMod.natCast_self, add_zero]
            rw [hEqZ, ZMod.val_natCast_of_lt (by omega)]; omega
          have hValR : ((m ν : ZMod (2 * N)).val : ℝ) = (m ν : ℝ) + 2 * (N : ℝ) := by exact_mod_cast hVal
          rw [hValR]; field_simp [hNPos.ne']; ring
      rcases hShift with ⟨n, hn⟩
      have hFun : (fun ν => 2 * Real.pi * ((φ m ν).val : ℝ) / (2 * N : ℝ)) =
          fun ν => (m ν : ℝ) * hStep N + 2 * Real.pi * (n ν : ℝ) := funext hn
      have hLapEq : lapSymbol4D (fun ν => 2 * Real.pi * ((φ m ν).val : ℝ) / (2 * N : ℝ)) = lapEig (2 * N) (φ m) := by
        unfold lapSymbol4D lapEig; refine Finset.sum_congr rfl fun ν _ => ?_; congr 2; push_cast; field_simp [hNPos.ne']
      have hφNe : φ m ≠ 0 := by
        intro h0; apply Finset.ne_of_mem_erase hm; funext ν
        have hB := Finset.mem_Ico.mp (hMem ν)
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (m ν) (2 * N)).mp (congrFun h0 ν) with ⟨k, hk⟩
        push_cast at hk; simp only [Pi.zero_apply]
        have hk0 : k = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        subst hk0; omega
      have hLapPos : 0 < lapEig (2 * N) (φ m) := lapEig_pos_of_ne_zero (2 * N) hφNe
      rw [← coulombIntegrand4D_periodic J.1 _ n, ← hFun]
      unfold coulombIntegrand4D; rw [hLapEq, if_neg hLapPos.ne']
  -- Apply dominated convergence on `brillouin4D`:
  have hIntLim : Tendsto (fun N : ℕ => ∫ k in brillouin4D, stepFn N k) atTop
      (𝓝 (∫ k in brillouin4D, coulombIntegrand4D J.1 k)) := by
    have hMeasFloor : Measurable (Int.floor : ℝ → ℤ) :=
      measurable_to_countable fun y : ℝ => by
        rw [show (Int.floor : ℝ → ℤ) ⁻¹' {⌊y⌋} = Set.Ico (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) by ext x; simp]
        exact measurableSet_Ico
    refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
    · intro N; refine (measurable_coulombIntegrand4D J.1 |>.comp (measurable_pi_lambda _ fun ν => ?_)).aestronglyMeasurable
      exact (measurable_from_top.comp (hMeasFloor.comp ((measurable_pi_apply ν).div_const _))).mul_const _
    · exact integrableOn_const volume_brillouin4D_lt_top.ne
    · intro N
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with k hk
      rw [Real.norm_of_nonneg (coulombIntegrand4D_nonneg J.1 _)]
      by_cases hN0 : N = 0
      · subst hN0; exact hUb _ fun ν => by simp [hStep, Real.pi_pos.le]
      · have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hhPos : 0 < hStep N := div_pos Real.pi_pos hNPos
        exact hUb _ fun ν => by
          have hν := hk ν (Set.mem_univ ν); simp only [Set.mem_Ico] at hν
          have hEqPi : (N : ℝ) * hStep N = Real.pi := by dsimp only [hStep]; field_simp [hNPos.ne']
          have h1 : -(N : ℝ) ≤ (⌊k ν / hStep N⌋ : ℝ) := by
            have h1Z : -(N : ℤ) ≤ ⌊k ν / hStep N⌋ := Int.le_floor.mpr (by
              rw [le_div_iff₀ hhPos]; push_cast; nlinarith [hν.1])
            exact_mod_cast h1Z
          have h2 : (⌊k ν / hStep N⌋ : ℝ) * hStep N ≤ k ν := (le_div_iff₀ hhPos).mp (Int.floor_le _)
          rw [abs_le]; exact ⟨by nlinarith, by linarith [hν.2]⟩
    · let badSet : Set (Fin 4 → ℝ) := ({0} : Set (Fin 4 → ℝ)) ∪ ⋃ ν : Fin 4, {k : Fin 4 → ℝ | k ν = -Real.pi}
      have hNull : volume badSet = 0 := by
        refine measure_union_null (by simp) (measure_iUnion_null fun ν => ?_)
        have hSub : {k : Fin 4 → ℝ | k ν = -Real.pi} ⊆ Set.univ.pi fun ρ => if ρ = ν then {-Real.pi} else Set.univ :=
          fun k hk ρ _ => by dsimp only; split_ifs with h; (subst h; exact hk); trivial
        refine measure_mono_null hSub ?_
        rw [MeasureTheory.volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)
      have hAE : ∀ᵐ k ∂(volume.restrict brillouin4D), k ∈ brillouin4D ∧ k ∉ badSet :=
        (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).and
          (ae_restrict_of_ae (compl_mem_ae_iff.mpr hNull))
      filter_upwards [hAE] with k ⟨hkB, hkGood⟩
      simp only [badSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hkGood
      have hLapPos : 0 < lapSymbol4D k := by
        obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, k ν ≠ 0 := by by_contra h; push Not at h; exact hkGood.1 (funext h)
        have hI := hkB ν (Set.mem_univ ν); simp only [Set.mem_Ico] at hI
        have hNePi : k ν ≠ -Real.pi := hkGood.2 ν
        have hSinNe : Real.sin (k ν / 2) ≠ 0 := by
          rcases lt_or_gt_of_ne hν with hNeg | hPos
          · have h1 := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(k ν / 2) by linarith) (by linarith [hI.1, Real.pi_pos])
            rw [Real.sin_neg] at h1; linarith
          · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hI.2, Real.pi_pos])).ne'
        exact lt_of_lt_of_le (by positivity : 0 < 4 * (Real.sin (k ν / 2)) ^ 2)
          (Finset.single_le_sum (f := fun ρ : Fin 4 => 4 * (Real.sin (k ρ / 2)) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ ν))
      have hPtLim : Tendsto (fun N : ℕ => fun ν : Fin 4 => (⌊k ν / hStep N⌋ : ℝ) * hStep N) atTop (𝓝 k) := by
        refine tendsto_pi_nhds.mpr fun ν => ?_
        have hh0 : Tendsto hStep atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hh0) tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hhPos : 0 < hStep N := div_pos Real.pi_pos (by exact_mod_cast hN)
          have := (div_lt_iff₀ hhPos).mp (Int.lt_floor_add_one (k ν / hStep N)); linarith
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hhPos : 0 < hStep N := div_pos Real.pi_pos (by exact_mod_cast hN)
          exact (le_div_iff₀ hhPos).mp (Int.floor_le _)
      have hContAt : ContinuousAt (coulombIntegrand4D J.1) k := by
        have hOpen : IsOpen {x : Fin 4 → ℝ | 0 < lapSymbol4D x} := isOpen_lt continuous_const continuous_lapSymbol4D
        have hContNum : ContinuousAt (fun x => (∑ μ : Fin 4, ‖currentFourier J.1 μ x‖ ^ 2) / lapSymbol4D x) k :=
          (continuous_finsetSum _ fun μ _ => (continuous_currentFourier J.1 μ).norm.pow 2).continuousAt.div
            continuous_lapSymbol4D.continuousAt hLapPos.ne'
        refine hContNum.congr (Filter.eventually_of_mem (hOpen.mem_nhds hLapPos) fun x hx => ?_)
        unfold coulombIntegrand4D; rw [if_neg (ne_of_gt hx)]
      exact hContAt.tendsto.comp hPtLim
  have hScaled := hIntLim.const_mul (1 / (2 * Real.pi) ^ 4)
  refine hScaled.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hEq N hN).symm

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
