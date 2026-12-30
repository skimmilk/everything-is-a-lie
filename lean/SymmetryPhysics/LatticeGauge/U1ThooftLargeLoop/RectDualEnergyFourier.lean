/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.RectLoopGreenBound
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.Green3DCoulomb

/-!
# Exact 4D Momentum-Space Representation of Rectangular Dual Coulomb Energy

Defines the squared 1D Dirichlet kernel `dirichletSq n θ = ‖∑_{j < n} exp(-i j θ)‖²` and proves
the exact Brillouin-zone momentum integral formula for the infinite-volume 4D dual Coulomb energy
of any `R × T` dual rectangular surface `dualRectSurfaceZ4 R T`:

1. `four_sin_sq_mul_dirichletSq`: `4 sin²(θ/2) D_n(θ) = 4 sin²(n θ / 2)`.
2. `integral_dirichletSq`: `∫_{[-π, π)} D_n(θ) dθ = 2π n`.
3. `currentFourier_dualRectSurface_boundary`: exact Fourier norm squared of `∂ Σ_{R, T}`.
4. `dualCoulombEnergy4D_dualRectSurface_eq_fourier`:
   `dualCoulombEnergy4D (dualRectSurfaceZ4 R T) = (1 / (2π)⁴) ∫_{[-π, π)⁴} (4 sin²(R k₂ / 2) D_T(k₃) + 4 sin²(T k₃ / 2) D_R(k₂)) / lapSymbol4D(k) dk`.
-/

open scoped Real BigOperators
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-! ### 1. 1D Dirichlet Kernel Squared `dirichletSq` -/

/-- Squared Dirichlet kernel `D_n(θ) = ‖∑_{j < n} exp(-i j θ)‖²`. -/
def dirichletSq (n : ℕ) (θ : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range n, Complex.exp (-(Complex.I * ((j : ℂ) * (θ : ℂ))))‖ ^ 2

lemma dirichletSq_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ dirichletSq n θ := sq_nonneg _

lemma continuous_dirichletSq (n : ℕ) : Continuous (dirichletSq n) := by
  unfold dirichletSq; fun_prop

lemma norm_sq_one_sub_cexp (u : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(Complex.I * (u : ℂ)))‖ ^ 2 = 4 * (Real.sin (u / 2)) ^ 2 := by
  have hExp : Complex.exp (-(Complex.I * (u : ℂ))) = Complex.cos (u : ℂ) - Complex.sin (u : ℂ) * Complex.I := by
    rw [show -(Complex.I * (u : ℂ)) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring
  rw [hExp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hCos := Real.cos_two_mul (u / 2)
  have hSq := Real.sin_sq_add_cos_sq (u / 2)
  have hSqU := Real.sin_sq_add_cos_sq u
  rw [show 2 * (u / 2) = u by ring] at hCos
  nlinarith

lemma four_sin_sq_mul_dirichletSq (n : ℕ) (θ : ℝ) :
    4 * (Real.sin (θ / 2)) ^ 2 * dirichletSq n θ = 4 * (Real.sin ((n : ℝ) * θ / 2)) ^ 2 := by
  rw [← norm_sq_one_sub_cexp θ, ← norm_sq_one_sub_cexp ((n : ℝ) * θ)]
  unfold dirichletSq
  rw [← mul_pow, ← norm_mul]
  congr 2
  set w : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  have hPow : ∀ j : ℕ, Complex.exp (-(Complex.I * ((j : ℂ) * (θ : ℂ)))) = w ^ j := fun j => by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hPow]
  have hTele : (1 - w) * ∑ j ∈ Finset.range n, w ^ j = 1 - w ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [hTele, ← hPow n]; push_cast; ring_nf

lemma dirichletSq_le_sq (n : ℕ) (θ : ℝ) : dirichletSq n θ ≤ (n : ℝ) ^ 2 := by
  unfold dirichletSq
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖∑ j ∈ Finset.range n, Complex.exp (-(Complex.I * ((j : ℂ) * (θ : ℂ))))‖
      ≤ ∑ j ∈ Finset.range n, ‖Complex.exp (-(Complex.I * ((j : ℂ) * (θ : ℂ))))‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by
        rw [show -(Complex.I * ((j : ℂ) * (θ : ℂ))) = ((-(j : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    _ = (n : ℝ) := by simp

lemma dirichletSq_eq_double_sum (n : ℕ) (θ : ℝ) :
    dirichletSq n θ =
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, Real.cos ((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) := by
  unfold dirichletSq
  set z : ℂ := ∑ j ∈ Finset.range n, Complex.exp (-(Complex.I * ((j : ℂ) * (θ : ℂ))))
  have hNorm : ‖z‖ ^ 2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hNorm]
  have hStar : star z = ∑ l ∈ Finset.range n, Complex.exp (Complex.I * ((l : ℂ) * (θ : ℂ))) := by
    dsimp [z]; rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.exp_conj]
    congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hStar, Finset.sum_mul]; simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.exp_add,
    show -(Complex.I * ((j : ℂ) * (θ : ℂ))) + Complex.I * ((l : ℂ) * (θ : ℂ)) =
      (((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

lemma integral_dirichletSq (n : ℕ) :
    ∫ θ in Set.Ico (-Real.pi) Real.pi, dirichletSq n θ = 2 * Real.pi * (n : ℝ) := by
  simp_rw [dirichletSq_eq_double_sum]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  have hInner : ∀ j ∈ Finset.range n,
      (∫ θ in -Real.pi..Real.pi, ∑ l ∈ Finset.range n, Real.cos ((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) =
        2 * Real.pi := fun j hj => by
    rw [intervalIntegral.integral_finsetSum fun l _ => Continuous.intervalIntegrable (by fun_prop) _ _,
      Finset.sum_eq_single j]
    · simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    · intro l _ hne
      set m : ℤ := (l : ℤ) - (j : ℤ)
      have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))
      have hDeriv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun x : ℝ => Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := fun θ _ => by
        have h1 := ((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (m : ℝ))).div_const (m : ℝ)
        simpa [Function.comp_def, mul_one, mul_div_cancel_right₀ _ hm] using h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (Continuous.intervalIntegrable (by fun_prop) _ _),
        show (m : ℝ) * (-Real.pi) = -((m : ℝ) * Real.pi) by ring, Real.sin_neg,
        Real.sin_int_mul_pi, zero_div, neg_zero, zero_div, sub_self]
    · intro hNot; exact absurd hj hNot
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### 2. Exact Fourier Identity for `dualCoulombEnergy4D (dualRectSurfaceZ4 R T)` -/

private lemma currentFourier_single_link (e : LinkZ4) (c : ℤ) (μ : Fin 4) (k : Fin 4 → ℝ) :
    currentFourier (Finsupp.single e c) μ k =
      if e.1 = μ then (c : ℂ) * Complex.exp (-(Complex.I * ∑ ν : Fin 4, (e.2 ν : ℂ) * (k ν : ℂ))) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [currentFourier]
  · unfold currentFourier
    have hSup : (Finsupp.single e c).support = {e} := by
      ext x; simp only [Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
      by_cases hx : e = x <;> simp [hx, eq_comm, hc]
    rw [hSup]
    by_cases hμ : e.1 = μ
    · rw [if_pos hμ, Finset.filter_singleton, if_pos hμ, Finset.sum_singleton, Finsupp.single_eq_same]
    · rw [if_neg hμ, Finset.filter_singleton, if_neg hμ, Finset.sum_empty]

private lemma currentFourier_sub (J₁ J₂ : CurrentZ4) (μ : Fin 4) (k : Fin 4 → ℝ) :
    currentFourier (J₁ - J₂) μ k = currentFourier J₁ μ k - currentFourier J₂ μ k := by
  rw [sub_eq_add_neg, currentFourier_add, show -J₂ = (-1 : ℤ) • J₂ by simp, currentFourier_zsmul]; push_cast; ring

lemma currentFourier_dualRectSurface_boundary (R T : ℕ) (k : Fin 4 → ℝ) :
    ∑ μ : Fin 4, ‖currentFourier (boundaryCurrent2Z4 (dualRectSurfaceZ4 R T)) μ k‖ ^ 2 =
      (4 * (Real.sin (k 0 / 2)) ^ 2 + 4 * (Real.sin (k 1 / 2)) ^ 2) *
        dirichletSq R (k 2) * dirichletSq T (k 3) := by
  have hBdry : boundaryCurrent2Z4 (dualRectSurfaceZ4 R T) =
      ∑ a ∈ Finset.range R, ∑ b ∈ Finset.range T, plaqCurrentRaw (dualRectPlaq (a : ℤ) (b : ℤ)) := by
    unfold dualRectSurfaceZ4; simp only [map_sum, boundaryCurrent2Z4_single, one_zsmul]
  have hSumF : ∀ (s : Finset ℕ) (g : ℕ → CurrentZ4) (μ : Fin 4),
      currentFourier (∑ i ∈ s, g i) μ k = ∑ i ∈ s, currentFourier (g i) μ k := fun s g μ => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [currentFourier_zero_current]
    | insert a s ha ih => rw [Finset.sum_insert ha, currentFourier_add, Finset.sum_insert ha, ih]
  have hPlaq : ∀ (a b : ℕ) (μ : Fin 4),
      currentFourier (plaqCurrentRaw (dualRectPlaq (a : ℤ) (b : ℤ))) μ k =
        (if μ = 0 then (1 - Complex.exp (-(Complex.I * (k 1 : ℂ)))) else
         if μ = 1 then (Complex.exp (-(Complex.I * (k 0 : ℂ))) - 1) else 0) *
        (Complex.exp (-(Complex.I * ((a : ℂ) * (k 2 : ℂ)))) * Complex.exp (-(Complex.I * ((b : ℂ) * (k 3 : ℂ))))) := by
    intro a b μ
    unfold plaqCurrentRaw dualRectPlaq dir01
    rw [currentFourier_sub, currentFourier_sub, currentFourier_add,
      currentFourier_single_link, currentFourier_single_link, currentFourier_single_link, currentFourier_single_link]
    have hDot0 : ∑ ν : Fin 4, ((dualRectSite (a : ℤ) (b : ℤ) ν : ℤ) : ℂ) * (k ν : ℂ) =
        (a : ℂ) * (k 2 : ℂ) + (b : ℂ) * (k 3 : ℂ) := by
      rw [Fin.sum_univ_four]; simp [dualRectSite]
    have hDot1 : ∑ ν : Fin 4, ((stepZ4 (dualRectSite (a : ℤ) (b : ℤ)) 0 ν : ℤ) : ℂ) * (k ν : ℂ) =
        (k 0 : ℂ) + (a : ℂ) * (k 2 : ℂ) + (b : ℂ) * (k 3 : ℂ) := by
      rw [Fin.sum_univ_four]; simp [stepZ4, dualRectSite]
    have hDot2 : ∑ ν : Fin 4, ((stepZ4 (dualRectSite (a : ℤ) (b : ℤ)) 1 ν : ℤ) : ℂ) * (k ν : ℂ) =
        (k 1 : ℂ) + (a : ℂ) * (k 2 : ℂ) + (b : ℂ) * (k 3 : ℂ) := by
      rw [Fin.sum_univ_four]; simp [stepZ4, dualRectSite]
    simp only [hDot0, hDot1, hDot2, Int.cast_one, one_mul]
    have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
    rcases hμ with rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte, add_zero, sub_zero, zero_add, zero_mul] <;>
      simp only [mul_add, neg_add, Complex.exp_add] <;> ring
  have hEach : ∀ μ : Fin 4,
      currentFourier (boundaryCurrent2Z4 (dualRectSurfaceZ4 R T)) μ k =
        (if μ = 0 then (1 - Complex.exp (-(Complex.I * (k 1 : ℂ)))) else
         if μ = 1 then (Complex.exp (-(Complex.I * (k 0 : ℂ))) - 1) else 0) *
        ((∑ a ∈ Finset.range R, Complex.exp (-(Complex.I * ((a : ℂ) * (k 2 : ℂ))))) *
         (∑ b ∈ Finset.range T, Complex.exp (-(Complex.I * ((b : ℂ) * (k 3 : ℂ)))))) := fun μ => by
    rw [hBdry, hSumF]
    simp_rw [hSumF, hPlaq, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Fin.sum_univ_four]; simp_rw [hEach]
  simp only [Fin.reduceEq, ↓reduceIte, zero_mul, norm_zero, zero_pow two_ne_zero, add_zero, norm_mul, mul_pow]
  rw [show ‖Complex.exp (-(Complex.I * (k 0 : ℂ))) - 1‖ = ‖(1 : ℂ) - Complex.exp (-(Complex.I * (k 0 : ℂ)))‖ by
    rw [← norm_neg]; congr 1; ring]
  rw [norm_sq_one_sub_cexp (k 1), norm_sq_one_sub_cexp (k 0)]
  unfold dirichletSq; ring

/-- **Exact 4D Momentum-Space Formula for `dualCoulombEnergy4D (dualRectSurfaceZ4 R T)`:**
`E_dual(Σ_{R, T}) = (1 / (2π)⁴) ∫_{[-π, π)⁴} (4 sin²(R k₂ / 2) D_T(k₃) + 4 sin²(T k₃ / 2) D_R(k₂)) / lapSymbol4D(k) dk`. -/
theorem dualCoulombEnergy4D_dualRectSurface_eq_fourier (R T : ℕ) :
    dualCoulombEnergy4D (dualRectSurfaceZ4 R T) =
      (1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D,
        (4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2 * dirichletSq T (k 3) +
         4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k := by
  have hMeas4 : MeasurableSet brillouin4D := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hAreaInt : surfaceNormSqZ4 (dualRectSurfaceZ4 R T) =
      (1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D, dirichletSq R (k 2) * dirichletSq T (k 3) := by
    rw [surfaceNormSqZ4_dualRectSurfaceZ4, ← integral_indicator hMeas4]
    let g : Fin 4 → ℝ → ℝ := fun ν θ =>
      (Set.Ico (-Real.pi) Real.pi).indicator
        (fun θ => if ν = 2 then dirichletSq R θ else if ν = 3 then dirichletSq T θ else 1) θ
    have hInd : Set.indicator brillouin4D (fun k : Fin 4 → ℝ => dirichletSq R (k 2) * dirichletSq T (k 3)) =
        fun k => ∏ ν : Fin 4, g ν (k ν) := by
      ext k; unfold brillouin4D g
      by_cases hk : k ∈ Set.univ.pi fun _ : Fin 4 => Set.Ico (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hk]
        simp_rw [Set.indicator_of_mem (hk _ (Set.mem_univ _))]
        rw [Fin.prod_univ_four]; simp
      · rw [Set.indicator_of_notMem hk]
        have hNot : ∃ ν : Fin 4, k ν ∉ Set.Ico (-Real.pi) Real.pi := by
          by_contra hAll; push Not at hAll; exact hk fun ν _ => hAll ν
        obtain ⟨ν, hν⟩ := hNot
        symm; exact Finset.prod_eq_zero (Finset.mem_univ ν) (Set.indicator_of_notMem hν _)
    rw [hInd, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 4 => ℝ) g, Fin.prod_univ_four]
    simp only [g, integral_indicator measurableSet_Ico, Fin.reduceEq, ↓reduceIte,
      integral_dirichletSq, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ico, sub_neg_eq_add, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi)]
    have hPi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hPi]; ring
  have hIntA : IntegrableOn (fun k : Fin 4 → ℝ => dirichletSq R (k 2) * dirichletSq T (k 3)) brillouin4D := by
    have hC : Continuous (fun k : Fin 4 → ℝ => dirichletSq R (k 2) * dirichletSq T (k 3)) :=
      ((continuous_dirichletSq R).comp (continuous_apply 2)).mul
        ((continuous_dirichletSq T).comp (continuous_apply 3))
    refine Integrable.mono' (integrableOn_const (C := (R : ℝ) ^ 2 * (T : ℝ) ^ 2) (hs := volume_brillouin4D_lt_top.ne))
      hC.aestronglyMeasurable ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (dirichletSq_nonneg _ _) (dirichletSq_nonneg _ _))]
    exact mul_le_mul (dirichletSq_le_sq R _) (dirichletSq_le_sq T _) (dirichletSq_nonneg _ _) (sq_nonneg _)
  have hIntC := integrableOn_coulombIntegrand4D (boundaryClosedCurrent2Z4 (dualRectSurfaceZ4 R T))
  unfold dualCoulombEnergy4D coulombEnergy4D
  rw [hAreaInt, ← mul_sub, ← integral_sub hIntA hIntC]
  congr 1; refine integral_congr_ae ?_
  have hNull : (volume.restrict brillouin4D) ({(0 : Fin 4 → ℝ)} : Set (Fin 4 → ℝ)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_singleton 0).le)
  have hNe0 : ∀ᵐ k ∂(volume.restrict brillouin4D), k ≠ 0 := by rw [ae_iff]; simp [hNull]
  filter_upwards [ae_restrict_mem hMeas4, hNe0] with k hk hne
  have hLapPos : 0 < lapSymbol4D k := by
    have hEx : ∃ ν : Fin 4, k ν ≠ 0 := by by_contra hAll; push Not at hAll; exact hne (funext hAll)
    obtain ⟨ν, hν⟩ := hEx
    have hB : -Real.pi ≤ k ν ∧ k ν < Real.pi := hk ν (Set.mem_univ ν)
    have hSinNe : Real.sin (k ν / 2) ≠ 0 := by
      intro h0; rcases Real.sin_eq_zero_iff.mp h0 with ⟨m, hm⟩
      have hEq : k ν = 2 * (m : ℝ) * Real.pi := by linarith
      have hm0 : m = 0 := by
        have hPiPos := Real.pi_pos
        have h1 : -(1 : ℝ) ≤ 2 * (m : ℝ) := by nlinarith
        have h2 : 2 * (m : ℝ) < 1 := by nlinarith
        have hm1 : -1 ≤ 2 * m := by exact_mod_cast h1
        have hm2 : 2 * m < 1 := by exact_mod_cast h2
        omega
      rw [hm0, Int.cast_zero, mul_zero, zero_mul] at hEq; exact hν hEq
    have hT : 0 < 4 * (Real.sin (k ν / 2)) ^ 2 := by positivity
    have hLe : 4 * (Real.sin (k ν / 2)) ^ 2 ≤ lapSymbol4D k :=
      Finset.single_le_sum (f := fun i => 4 * (Real.sin (k i / 2)) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ ν)
    linarith
  unfold coulombIntegrand4D boundaryClosedCurrent2Z4
  rw [if_neg hLapPos.ne', currentFourier_dualRectSurface_boundary]
  have hLap4 : lapSymbol4D k =
      4 * (Real.sin (k 0 / 2)) ^ 2 + 4 * (Real.sin (k 1 / 2)) ^ 2 +
      4 * (Real.sin (k 2 / 2)) ^ 2 + 4 * (Real.sin (k 3 / 2)) ^ 2 := by
    unfold lapSymbol4D; rw [Fin.sum_univ_four]
  have hNum : dirichletSq R (k 2) * dirichletSq T (k 3) * lapSymbol4D k -
      (4 * (Real.sin (k 0 / 2)) ^ 2 + 4 * (Real.sin (k 1 / 2)) ^ 2) * dirichletSq R (k 2) * dirichletSq T (k 3) =
      4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2 * dirichletSq T (k 3) +
      4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2) := by
    rw [hLap4, ← four_sin_sq_mul_dirichletSq R (k 2), ← four_sin_sq_mul_dirichletSq T (k 3)]; ring
  rw [sub_div' hLapPos.ne', hNum]

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
