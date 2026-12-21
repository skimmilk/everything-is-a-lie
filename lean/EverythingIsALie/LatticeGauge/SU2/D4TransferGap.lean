/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D4PerronFrobenius

/-!
# 4D Finite-Volume `SU(2)` Wilson Lattice Transfer Operator: Doeblin Minorization & Gap Lower Bound

Builds on `LatticeSU2D4TransferKernel` and `LatticeSU2D4PerronFrobenius` to establish
the **strict finite-volume Doeblin spectral-gap lower bound**,
**simplicity and uniqueness of the strictly positive Perron–Frobenius vacuum `φ₀ > 0`**, and
**exponential decay of connected temporal correlations** for the 4D finite-volume `SU(2)` Wilson
lattice transfer operator `transferOp3D β` on every finite 3D spatial lattice `(Lx, Ly, Lz)` and
every coupling `β ≥ 0`:

1. **Doeblin Minorization & Orthogonal Spectral Contraction:** Proves
   `(m / M)² ≤ K(x, y) / (λ₀ φ₀(x) φ₀(y))` (`pfDoeblin_minorization`), yielding the strict
   orthogonal contraction `‖T f‖₂ ≤ (1 - (m / M)²) λ₀ ‖f‖₂` (`kernelOpC_spectral_gap`), iterated
   decay `‖T^[n] f‖₂ ≤ (1 - (m / M)²)^n λ₀^n ‖f‖₂` (`kernelOpC_iterate_decay`), connected
   correlator decay (`kernelOpC_connected_correlator_decay`), simplicity of the top eigenvalue
   (`pfTopEig_simple`), uniqueness of the positive ground state (`pfGroundState_unique_pos`), and
   subleading eigenvalue gap `|ev| ≤ (1 - (m / M)²) λ₀` (`kernelOpC_subleading_eig_le`).
2. **4D `SU(2)` Wilson Specialization & Finite-Volume Gap Lower Bound:** Instantiates `wilsonVacuum3D β`,
   `wilsonTopEig3D β`, `spectralContraction3D β Lx Ly Lz < 1`, and
   `finiteVolGapLowerBound3D β Lx Ly Lz = -log (1 - (wilsonKernelMin / wilsonKernelMax)²)` (`> 0` for
   all `β ≠ 0` and nontrivial `(Lx, Ly, Lz)`, with exact rank-1 projection `transferOp3D 0 f = 0`
   on `1^⊥` at `β = 0`), plus universal strict exponential decay for every `β ≥ 0`, nonnegative
   subleading eigenvalue bounds `0 ≤ ev ≤ spectralContraction3D * λ₀`, master theorem, and
   concrete `1 × 1 × 1` sanity checks at `β = 0` and `β = 1`.

**Scope boundary:** This is a general Doeblin minorization lower bound for any strictly positive
continuous kernel on a compact space: `(m / M)² = exp(-8 |β| (#plaquettes + #links))` vanishes
exponentially as spatial volume grows, so it carries no uniform-in-volume Yang–Mills information.
A uniform-in-volume (`L → ∞`) lower bound and the continuum limit (`β → ∞`) remain open.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Real InnerProductSpace

noncomputable section

/-! ### 1. Doeblin Minorization, Strict Spectral Gap, Simplicity & Uniqueness -/

section DoeblinSpectralGap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- **Doeblin Minorization of the Ground-State Markov Kernel:**
`(m / M)² ≤ K(x, y) / (λ₀ φ₀(x) φ₀(y))` for all `x, y ∈ X`. -/
theorem pfDoeblin_minorization (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    (x y : X) :
    (m / M) ^ 2 ≤ K x y /
      (pfTopEig μ hK hm hM hKm hKM * pfGroundState μ hK hm hM hKm hKM x *
        pfGroundState μ hK hm hM hKm hKM y) := by
  set φ := pfGroundState μ hK hm hM hKm hKM
  set lam0 := pfTopEig μ hK hm hM hKm hKM
  have hlam : 0 < lam0 := lt_of_lt_of_le hm (pfTopEig_bounds μ hK hm hM hKm hKM).1
  have hφ_pos : ∀ z, 0 < φ z := pfGroundState_pos μ hK hm hM hKm hKM
  have heig : ∀ z, ∫ w, K z w * φ w ∂μ = lam0 * φ z := fun z =>
    congrArg (fun f : C(X, ℝ) => f z) (pfGroundState_eig μ hK hm hM hKm hKM)
  set I1 := ∫ z, φ z ∂μ
  have hlo : ∀ z, m * I1 ≤ lam0 * φ z := fun z => by
    rw [← heig z, ← integral_const_mul]
    have hKz : Continuous (fun w => K z w) := hK.comp (continuous_const.prodMk continuous_id)
    exact integral_mono (show Integrable (fun w => m * φ w) μ from integrable_of_continuous_compact (continuous_const.mul φ.continuous))
      (show Integrable (fun w => K z w * φ w) μ from integrable_of_continuous_compact (hKz.mul φ.continuous))
      fun w => mul_le_mul_of_nonneg_right (hKm z w) (hφ_pos w).le
  have hhi : ∀ z, lam0 * φ z ≤ M * I1 := fun z => by
    rw [← heig z, ← integral_const_mul]
    have hKz : Continuous (fun w => K z w) := hK.comp (continuous_const.prodMk continuous_id)
    exact integral_mono (show Integrable (fun w => K z w * φ w) μ from integrable_of_continuous_compact (hKz.mul φ.continuous))
      (show Integrable (fun w => M * φ w) μ from integrable_of_continuous_compact (continuous_const.mul φ.continuous))
      fun w => mul_le_mul_of_nonneg_right (hKM z w) (hφ_pos w).le
  have hlam_ge : m * I1 ^ 2 ≤ lam0 := by
    have h1 := integral_mono (show Integrable (fun z => φ z * (m * I1)) μ from integrable_of_continuous_compact (φ.continuous.mul continuous_const))
      (show Integrable (fun z => φ z * (lam0 * φ z)) μ from integrable_of_continuous_compact (φ.continuous.mul (continuous_const.mul φ.continuous)))
      fun z => mul_le_mul_of_nonneg_left (hlo z) (hφ_pos z).le
    rw [integral_mul_const, show (∫ z, φ z * (lam0 * φ z) ∂μ) = lam0 by
      rw [show (fun z => φ z * (lam0 * φ z)) = fun z => lam0 * (φ z) ^ 2 from funext fun z => by ring,
        integral_const_mul, pfGroundState_norm_sq, mul_one]] at h1; linarith
  have hprod : m * (lam0 * φ x * φ y) ≤ M ^ 2 := by
    have h1 : lam0 * (m * (lam0 * φ x * φ y)) ≤ M ^ 2 * lam0 := calc
      lam0 * (m * (lam0 * φ x * φ y)) = m * ((lam0 * φ x) * (lam0 * φ y)) := by ring
      _ ≤ m * ((M * I1) * (M * I1)) := mul_le_mul_of_nonneg_left (mul_le_mul (hhi x) (hhi y) (mul_pos hlam (hφ_pos y)).le
            (mul_nonneg (lt_of_lt_of_le hm hM).le (integral_nonneg fun z => (hφ_pos z).le))) hm.le
      _ = M ^ 2 * (m * I1 ^ 2) := by ring
      _ ≤ M ^ 2 * lam0 := mul_le_mul_of_nonneg_left hlam_ge (sq_nonneg M)
    exact le_of_mul_le_mul_left (by linarith) hlam
  rw [div_pow, div_le_div_iff₀ (pow_pos (lt_of_lt_of_le hm hM) 2) (mul_pos (mul_pos hlam (hφ_pos x)) (hφ_pos y))]
  nlinarith [hKm x y]

/-- **Strict Doeblin Spectral-Gap Contraction on `φ₀^⊥`:** for every continuous `f` with
`∫ f * φ₀ dμ = 0`, `∫ (T f)² dμ ≤ ((1 - (m / M)²) λ₀)² ∫ f² dμ`. -/
theorem kernelOpC_spectral_gap_sq (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    {f : C(X, ℝ)} (horth : ∫ x, f x * pfGroundState μ hK hm hM hKm hKM x ∂μ = 0) :
    ∫ x, (kernelOpC μ K hK f x) ^ 2 ∂μ ≤
      ((1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM) ^ 2 * ∫ x, (f x) ^ 2 ∂μ := by
  set φ := pfGroundState μ hK hm hM hKm hKM
  set lam0 := pfTopEig μ hK hm hM hKm hKM
  set ε := (m / M) ^ 2
  have hlam : 0 < lam0 := lt_of_lt_of_le hm (pfTopEig_bounds μ hK hm hM hKm hKM).1
  have hφ_pos : ∀ z, 0 < φ z := pfGroundState_pos μ hK hm hM hKm hKM
  have heig : ∀ z, ∫ w, K z w * φ w ∂μ = lam0 * φ z := fun z =>
    congrArg (fun g : C(X, ℝ) => g z) (pfGroundState_eig μ hK hm hM hKm hKM)
  let q : X → X → ℝ := fun x y => K x y / (lam0 * φ x * φ y) - ε
  have hq_nn : ∀ x y, 0 ≤ q x y := fun x y => sub_nonneg.mpr (pfDoeblin_minorization μ hK hm hM hKm hKM x y)
  have hq_symm : ∀ x y, q x y = q y x := fun x y => by simp only [q, hK_symm x y]; ring
  have hq_cont : Continuous (fun p : X × X => q p.1 p.2) :=
    (hK.div ((continuous_const.mul (φ.continuous.comp continuous_fst)).mul (φ.continuous.comp continuous_snd))
      fun p => ne_of_gt (mul_pos (mul_pos hlam (hφ_pos p.1)) (hφ_pos p.2))).sub continuous_const
  let h : X → ℝ := fun y => f y / φ y
  have hh_cont : Continuous h := f.continuous.div φ.continuous fun y => ne_of_gt (hφ_pos y)
  have hq_row : ∀ x, ∫ y, q x y * (φ y) ^ 2 ∂μ = 1 - ε := fun x => by
    have hKx : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
    have h1 : (fun y => q x y * (φ y) ^ 2) = fun y => (lam0 * φ x)⁻¹ * (K x y * φ y) - ε * (φ y) ^ 2 :=
      funext fun y => by dsimp only [q]; field_simp [ne_of_gt hlam, ne_of_gt (hφ_pos x), ne_of_gt (hφ_pos y)]
    rw [h1, integral_sub
      (show Integrable (fun y => (lam0 * φ x)⁻¹ * (K x y * φ y)) μ from integrable_of_continuous_compact (continuous_const.mul (hKx.mul φ.continuous)))
      (show Integrable (fun y => ε * (φ y) ^ 2) μ from integrable_of_continuous_compact (continuous_const.mul (φ.continuous.pow 2))),
      integral_const_mul, integral_const_mul, heig x, pfGroundState_norm_sq,
      inv_mul_cancel₀ (ne_of_gt (mul_pos hlam (hφ_pos x))), mul_one]
  have hq_act : ∀ x, ∫ y, q x y * h y * (φ y) ^ 2 ∂μ = kernelOpC μ K hK f x / (lam0 * φ x) := fun x => by
    have hKx : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
    have h1 : (fun y => q x y * h y * (φ y) ^ 2) = fun y => (lam0 * φ x)⁻¹ * (K x y * f y) - ε * (f y * φ y) :=
      funext fun y => by dsimp only [q, h]; field_simp [ne_of_gt hlam, ne_of_gt (hφ_pos x), ne_of_gt (hφ_pos y)]
    rw [h1, integral_sub
      (show Integrable (fun y => (lam0 * φ x)⁻¹ * (K x y * f y)) μ from integrable_of_continuous_compact (continuous_const.mul (hKx.mul f.continuous)))
      (show Integrable (fun y => ε * (f y * φ y)) μ from integrable_of_continuous_compact (continuous_const.mul (f.continuous.mul φ.continuous))),
      integral_const_mul, integral_const_mul, horth, mul_zero, sub_zero, kernelOpC_apply, inv_mul_eq_div]
  have hpt : ∀ x, (kernelOpC μ K hK f x / lam0) ^ 2 ≤ (1 - ε) * ∫ y, q x y * (φ x) ^ 2 * (f y) ^ 2 ∂μ := fun x => by
    have hqx : Continuous (fun y => q x y) := hq_cont.comp (continuous_const.prodMk continuous_id)
    have hA : 0 ≤ 1 - ε := by
      have hrat : m / M ≤ 1 := (div_le_one (lt_of_lt_of_le hm hM)).mpr hM
      have hpos : 0 < m / M := div_pos hm (lt_of_lt_of_le hm hM)
      dsimp only [ε]; nlinarith
    have hQ : ∀ t : ℝ, 0 ≤ (1 - ε) * t ^ 2 - 2 * (kernelOpC μ K hK f x / (lam0 * φ x)) * t +
        ∫ y, q x y * (h y) ^ 2 * (φ y) ^ 2 ∂μ := fun t => by
      have hnn : 0 ≤ ∫ y, q x y * (t - h y) ^ 2 * (φ y) ^ 2 ∂μ :=
        integral_nonneg fun y => mul_nonneg (mul_nonneg (hq_nn x y) (sq_nonneg _)) (sq_nonneg _)
      have hexp : (fun y => q x y * (t - h y) ^ 2 * (φ y) ^ 2) =
          fun y => (t ^ 2 * (q x y * (φ y) ^ 2) - 2 * t * (q x y * h y * (φ y) ^ 2)) +
            q x y * (h y) ^ 2 * (φ y) ^ 2 := funext fun y => by ring
      have hi1 : Integrable (fun y => t ^ 2 * (q x y * (φ y) ^ 2)) μ :=
        integrable_of_continuous_compact (continuous_const.mul (hqx.mul (φ.continuous.pow 2)))
      have hi2 : Integrable (fun y => 2 * t * (q x y * h y * (φ y) ^ 2)) μ :=
        integrable_of_continuous_compact (continuous_const.mul ((hqx.mul hh_cont).mul (φ.continuous.pow 2)))
      have hi3 : Integrable (fun y => q x y * (h y) ^ 2 * (φ y) ^ 2) μ :=
        integrable_of_continuous_compact ((hqx.mul (hh_cont.pow 2)).mul (φ.continuous.pow 2))
      have hisub : Integrable (fun y => t ^ 2 * (q x y * (φ y) ^ 2) - 2 * t * (q x y * h y * (φ y) ^ 2)) μ := hi1.sub hi2
      rw [hexp, integral_add hisub hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
        hq_row x, hq_act x] at hnn; linarith
    have hcs := quad_discriminant hA hQ
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (φ x))
    have hL : (φ x) ^ 2 * (kernelOpC μ K hK f x / (lam0 * φ x)) ^ 2 = (kernelOpC μ K hK f x / lam0) ^ 2 := by
      field_simp [ne_of_gt hlam, ne_of_gt (hφ_pos x)]
    have hR : (φ x) ^ 2 * ((1 - ε) * ∫ y, q x y * (h y) ^ 2 * (φ y) ^ 2 ∂μ) =
        (1 - ε) * ∫ y, q x y * (φ x) ^ 2 * (f y) ^ 2 ∂μ := by
      rw [mul_left_comm, ← integral_const_mul]; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [h]; field_simp [ne_of_gt (hφ_pos y)]
    linarith
  have hint_prod : Integrable (fun p : X × X => q p.1 p.2 * (φ p.1) ^ 2 * (f p.2) ^ 2) (μ.prod μ) :=
    integrable_of_continuous_compact
      ((hq_cont.mul ((φ.continuous.comp continuous_fst).pow 2)).mul ((f.continuous.comp continuous_snd).pow 2))
  have hint_main : ∫ x, (kernelOpC μ K hK f x / lam0) ^ 2 ∂μ ≤ (1 - ε) ^ 2 * ∫ y, (f y) ^ 2 ∂μ := by
    calc ∫ x, (kernelOpC μ K hK f x / lam0) ^ 2 ∂μ
        ≤ ∫ x, (1 - ε) * ∫ y, q x y * (φ x) ^ 2 * (f y) ^ 2 ∂μ ∂μ :=
          integral_mono (integrable_of_continuous_compact (((kernelOpC μ K hK f).continuous.div_const lam0).pow 2))
            (hint_prod.integral_prod_left.const_mul (1 - ε)) hpt
      _ = (1 - ε) * ∫ x, ∫ y, q x y * (φ x) ^ 2 * (f y) ^ 2 ∂μ ∂μ := integral_const_mul _ _
      _ = (1 - ε) * ∫ y, ∫ x, q x y * (φ x) ^ 2 * (f y) ^ 2 ∂μ ∂μ := by rw [integral_integral_swap hint_prod]
      _ = (1 - ε) * ∫ y, (1 - ε) * (f y) ^ 2 ∂μ := by
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only; rw [integral_mul_const]
          have : (∫ x, q x y * (φ x) ^ 2 ∂μ) = 1 - ε := by
            rw [← hq_row y]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hq_symm x y])
          rw [this]
      _ = (1 - ε) ^ 2 * ∫ y, (f y) ^ 2 ∂μ := by rw [integral_const_mul]; ring
  have hsc : (∫ x, (kernelOpC μ K hK f x / lam0) ^ 2 ∂μ) = (lam0 ^ 2)⁻¹ * ∫ x, (kernelOpC μ K hK f x) ^ 2 ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hsc] at hint_main
  have := mul_le_mul_of_nonneg_left hint_main (sq_nonneg lam0)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (pow_pos hlam 2)), one_mul] at this; linarith

theorem kernelOpC_spectral_gap (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    {f : C(X, ℝ)} (horth : ∫ x, f x * pfGroundState μ hK hm hM hKm hKM x ∂μ = 0) :
    Real.sqrt (∫ x, (kernelOpC μ K hK f x) ^ 2 ∂μ) ≤
      (1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM * Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  have hnn : 0 ≤ (1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM := by
    have hrat : m / M ≤ 1 := (div_le_one (lt_of_lt_of_le hm hM)).mpr hM
    exact mul_nonneg (by nlinarith [div_pos hm (lt_of_lt_of_le hm hM)])
      (lt_of_lt_of_le hm (pfTopEig_bounds μ hK hm hM hKm hKM).1).le
  calc Real.sqrt (∫ x, (kernelOpC μ K hK f x) ^ 2 ∂μ)
      ≤ Real.sqrt (((1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM) ^ 2 * ∫ x, (f x) ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt (kernelOpC_spectral_gap_sq μ hK hK_symm hm hM hKm hKM horth)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]

theorem kernelOpC_iterate_orth (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    {f : C(X, ℝ)} (horth : ∫ x, f x * pfGroundState μ hK hm hM hKm hKM x ∂μ = 0) :
    ∀ n : ℕ, ∫ x, ((kernelOpC μ K hK)^[n] f x) * pfGroundState μ hK hm hM hKm hKM x ∂μ = 0
  | 0 => horth
  | n + 1 => by
      rw [Function.iterate_succ_apply', ← kernelOpC_symm hK hK_symm, pfGroundState_eig]
      have hpt : (fun x => ((kernelOpC μ K hK)^[n] f x) * (pfTopEig μ hK hm hM hKm hKM • pfGroundState μ hK hm hM hKm hKM) x) =
          fun x => pfTopEig μ hK hm hM hKm hKM * (((kernelOpC μ K hK)^[n] f x) * pfGroundState μ hK hm hM hKm hKM x) :=
        funext fun x => by
          change ((kernelOpC μ K hK)^[n] f x) * (pfTopEig μ hK hm hM hKm hKM * pfGroundState μ hK hm hM hKm hKM x) = _; ring
      rw [hpt, integral_const_mul, kernelOpC_iterate_orth μ hK hK_symm hm hM hKm hKM horth n, mul_zero]

theorem kernelOpC_iterate_decay (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    {f : C(X, ℝ)} (horth : ∫ x, f x * pfGroundState μ hK hm hM hKm hKM x ∂μ = 0) :
    ∀ n : ℕ, Real.sqrt (∫ x, ((kernelOpC μ K hK)^[n] f x) ^ 2 ∂μ) ≤
      (1 - (m / M) ^ 2) ^ n * pfTopEig μ hK hm hM hKm hKM ^ n * Real.sqrt (∫ x, (f x) ^ 2 ∂μ)
  | 0 => by simp
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      have hnn : 0 ≤ (1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM := by
        have hrat : m / M ≤ 1 := (div_le_one (lt_of_lt_of_le hm hM)).mpr hM
        exact mul_nonneg (by nlinarith [div_pos hm (lt_of_lt_of_le hm hM)])
          (lt_of_lt_of_le hm (pfTopEig_bounds μ hK hm hM hKm hKM).1).le
      calc Real.sqrt (∫ x, (kernelOpC μ K hK ((kernelOpC μ K hK)^[n] f) x) ^ 2 ∂μ)
          ≤ (1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM *
              Real.sqrt (∫ x, ((kernelOpC μ K hK)^[n] f x) ^ 2 ∂μ) :=
            kernelOpC_spectral_gap μ hK hK_symm hm hM hKm hKM (kernelOpC_iterate_orth μ hK hK_symm hm hM hKm hKM horth n)
        _ ≤ (1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM *
              ((1 - (m / M) ^ 2) ^ n * pfTopEig μ hK hm hM hKm hKM ^ n * Real.sqrt (∫ x, (f x) ^ 2 ∂μ)) :=
            mul_le_mul_of_nonneg_left (kernelOpC_iterate_decay μ hK hK_symm hm hM hKm hKM horth n) hnn
        _ = _ := by ring

omit [SecondCountableTopology X] [Nonempty X] in
/-- Continuous `L²` Cauchy–Schwarz: `|∫ f g dμ| ≤ √(∫ f² dμ) √(∫ g² dμ)`. -/
theorem abs_integral_mul_le_L2 (μ : Measure X) [IsProbabilityMeasure μ] (f g : C(X, ℝ)) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hQ : ∀ t : ℝ, 0 ≤ (∫ x, (f x) ^ 2 ∂μ) * t ^ 2 - 2 * (∫ x, f x * g x ∂μ) * t + ∫ x, (g x) ^ 2 ∂μ := fun t => by
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) = fun x => (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) + (g x) ^ 2 :=
      funext fun x => by ring
    have hi1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := integrable_of_continuous_compact (continuous_const.mul (f.continuous.pow 2))
    have hi2 : Integrable (fun x => 2 * t * (f x * g x)) μ := integrable_of_continuous_compact (continuous_const.mul (f.continuous.mul g.continuous))
    have hi3 : Integrable (fun x => (g x) ^ 2) μ := integrable_of_continuous_compact (g.continuous.pow 2)
    have hisub : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) μ := hi1.sub hi2
    rw [hexp, integral_add hisub hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hnn; linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt (quad_discriminant (integral_nonneg fun _ => sq_nonneg _) hQ)

theorem kernelOpC_connected_correlator_decay (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    (f : C(X, ℝ)) {g : C(X, ℝ)} (horth : ∫ x, g x * pfGroundState μ hK hm hM hKm hKM x ∂μ = 0) (n : ℕ) :
    |∫ x, f x * ((kernelOpC μ K hK)^[n] g x) ∂μ| / pfTopEig μ hK hm hM hKm hKM ^ n ≤
      (1 - (m / M) ^ 2) ^ n * Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hlamn : 0 < pfTopEig μ hK hm hM hKm hKM ^ n :=
    pow_pos (lt_of_lt_of_le hm (pfTopEig_bounds μ hK hm hM hKm hKM).1) n
  rw [div_le_iff₀ hlamn]
  calc |∫ x, f x * ((kernelOpC μ K hK)^[n] g x) ∂μ|
      ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, ((kernelOpC μ K hK)^[n] g x) ^ 2 ∂μ) :=
        abs_integral_mul_le_L2 μ f ((kernelOpC μ K hK)^[n] g)
    _ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) *
          ((1 - (m / M) ^ 2) ^ n * pfTopEig μ hK hm hM hKm hKM ^ n * Real.sqrt (∫ x, (g x) ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left (kernelOpC_iterate_decay μ hK hK_symm hm hM hKm hKM horth n) (Real.sqrt_nonneg _)
    _ = _ := by ring

omit [SecondCountableTopology X] [Nonempty X] in
private lemma continuous_eq_zero_of_integral_sq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] {f : C(X, ℝ)} (h0 : ∫ x, (f x) ^ 2 ∂μ = 0) : f = 0 := by
  ext x; by_contra hne
  have hpos : 0 < (f x) ^ 2 := sq_pos_of_ne_zero hne
  let U : Set X := {y | (f x) ^ 2 / 2 < (f y) ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (f.continuous.pow 2)
  have hxU : x ∈ U := show (f x) ^ 2 / 2 < (f x) ^ 2 by linarith
  have hU_meas : μ U ≠ 0 := hU_open.measure_ne_zero μ ⟨x, hxU⟩
  have hU_real_pos : 0 < μ.real U := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨pos_iff_ne_zero.mpr hU_meas, measure_lt_top μ U⟩
  have hmono : ∫ y, U.indicator (fun _ => (f x) ^ 2 / 2) y ∂μ ≤ ∫ y, (f y) ^ 2 ∂μ :=
    integral_mono ((integrable_const _).indicator hU_open.measurableSet)
      (integrable_of_continuous_compact (f.continuous.pow 2)) fun y => by
        by_cases hy : y ∈ U
        · rw [Set.indicator_of_mem hy]; exact (show (f x) ^ 2 / 2 < (f y) ^ 2 from hy).le
        · rw [Set.indicator_of_notMem hy]; exact sq_nonneg _
  rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul, h0] at hmono
  nlinarith

/-- **Simplicity of the Top Eigenvalue `λ₀`:** every continuous eigenfunction with eigenvalue `λ₀`
is a scalar multiple of `pfGroundState`. -/
theorem pfTopEig_simple (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    {ψ : C(X, ℝ)} (heig : kernelOpC μ K hK ψ = pfTopEig μ hK hm hM hKm hKM • ψ) :
    ψ = (∫ x, ψ x * pfGroundState μ hK hm hM hKm hKM x ∂μ) • pfGroundState μ hK hm hM hKm hKM := by
  set φ := pfGroundState μ hK hm hM hKm hKM; set lam0 := pfTopEig μ hK hm hM hKm hKM
  set c := ∫ x, ψ x * φ x ∂μ
  let r : C(X, ℝ) := ψ - c • φ
  have horth : ∫ x, r x * φ x ∂μ = 0 := by
    have hpt : (fun x => r x * φ x) = fun x => ψ x * φ x - c * (φ x) ^ 2 := funext fun x => by
      change (ψ x - c * φ x) * φ x = _; ring
    rw [hpt, integral_sub (show Integrable (fun x => ψ x * φ x) μ from integrable_of_continuous_compact (ψ.continuous.mul φ.continuous))
      (show Integrable (fun x => c * (φ x) ^ 2) μ from integrable_of_continuous_compact (continuous_const.mul (φ.continuous.pow 2))),
      integral_const_mul, pfGroundState_norm_sq, mul_one, sub_self]
  have hreig : kernelOpC μ K hK r = lam0 • r := by
    dsimp only [r]; rw [map_sub, map_smul, heig, pfGroundState_eig, smul_sub, smul_comm]
  have hgap := kernelOpC_spectral_gap μ hK hK_symm hm hM hKm hKM horth
  rw [hreig] at hgap
  have hlam : 0 < lam0 := lt_of_lt_of_le hm (pfTopEig_bounds μ hK hm hM hKm hKM).1
  have hL : Real.sqrt (∫ x, (lam0 • r) x ^ 2 ∂μ) = lam0 * Real.sqrt (∫ x, (r x) ^ 2 ∂μ) := by
    have hpt : (fun x => (lam0 • r) x ^ 2) = fun x => lam0 ^ 2 * (r x) ^ 2 := funext fun x => by
      change (lam0 * r x) ^ 2 = _; ring
    rw [hpt, integral_const_mul, Real.sqrt_mul (sq_nonneg lam0), Real.sqrt_sq hlam.le]
  rw [hL] at hgap
  change lam0 * Real.sqrt (∫ x, (r x) ^ 2 ∂μ) ≤ (1 - (m / M) ^ 2) * lam0 * Real.sqrt (∫ x, (r x) ^ 2 ∂μ) at hgap
  have hεpos : 0 < (m / M) ^ 2 := pow_pos (div_pos hm (lt_of_lt_of_le hm hM)) 2
  have hrt0 : Real.sqrt (∫ x, (r x) ^ 2 ∂μ) = 0 := by
    nlinarith [Real.sqrt_nonneg (∫ x, (r x) ^ 2 ∂μ), mul_pos hεpos hlam]
  have hsq0 : ∫ x, (r x) ^ 2 ∂μ = 0 := by
    have := congrArg (fun t => t ^ 2) hrt0
    simpa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using this
  exact sub_eq_zero.mp (continuous_eq_zero_of_integral_sq_zero hsq0)

/-- **Uniqueness of the Strictly Positive Ground State:** any continuous `ψ > 0` with `∫ ψ² dμ = 1`
and `T ψ = ev • ψ` equals `pfGroundState` with `ev = pfTopEig`. -/
theorem pfGroundState_unique_pos (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    {ψ : C(X, ℝ)} {ev : ℝ} (hψ_pos : ∀ x, 0 < ψ x) (hψ_norm : ∫ x, (ψ x) ^ 2 ∂μ = 1)
    (heig : kernelOpC μ K hK ψ = ev • ψ) :
    ψ = pfGroundState μ hK hm hM hKm hKM ∧ ev = pfTopEig μ hK hm hM hKm hKM := by
  set φ := pfGroundState μ hK hm hM hKm hKM; set lam0 := pfTopEig μ hK hm hM hKm hKM
  have hip_pos : 0 < ∫ x, ψ x * φ x ∂μ := by
    obtain ⟨x0, _, hx0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (ψ.continuous.mul φ.continuous).continuousOn
    have hδ : 0 < ψ x0 * φ x0 := mul_pos (hψ_pos x0) (pfGroundState_pos μ hK hm hM hKm hKM x0)
    have h := integral_mono (integrable_const (μ := μ) (ψ x0 * φ x0))
      (show Integrable (fun x => ψ x * φ x) μ from integrable_of_continuous_compact (ψ.continuous.mul φ.continuous))
      fun x => hx0 (Set.mem_univ x)
    simp at h; exact lt_of_lt_of_le hδ h
  have heveq : ev = lam0 := by
    have hL : ∫ x, (kernelOpC μ K hK ψ) x * φ x ∂μ = ev * ∫ x, ψ x * φ x ∂μ := by
      rw [heig, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by change (ev * ψ x) * φ x = _; ring)
    have hR : ∫ x, ψ x * (kernelOpC μ K hK φ) x ∂μ = lam0 * ∫ x, ψ x * φ x ∂μ := by
      rw [pfGroundState_eig, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by change ψ x * (lam0 * φ x) = _; ring)
    exact mul_right_cancel₀ (ne_of_gt hip_pos) (by rw [← hL, ← hR, kernelOpC_symm hK hK_symm])
  subst heveq
  have hmult := pfTopEig_simple μ hK hK_symm hm hM hKm hKM heig
  set c := ∫ x, ψ x * φ x ∂μ
  have hc2 : c ^ 2 = 1 := by
    have hpt : (fun x => (ψ x) ^ 2) = fun x => c ^ 2 * (φ x) ^ 2 := funext fun x => by
      have hx := congrArg (fun g : C(X, ℝ) => g x) hmult; change ψ x = c * φ x at hx; rw [hx]; ring
    rw [hpt, integral_const_mul, pfGroundState_norm_sq, mul_one] at hψ_norm; exact hψ_norm
  have hc1 : c = 1 := by nlinarith
  rw [hc1, one_smul] at hmult; exact ⟨hmult, rfl⟩

/-- **Subleading Eigenvalue Spectral Gap:** every nonzero continuous eigenfunction with eigenvalue
`ev ≠ pfTopEig` satisfies `|ev| ≤ (1 - (m / M)²) * pfTopEig`. -/
theorem kernelOpC_subleading_eig_le (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (hK_symm : ∀ x y, K x y = K y x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    {ψ : C(X, ℝ)} {ev : ℝ} (hψ : ψ ≠ 0) (heig : kernelOpC μ K hK ψ = ev • ψ)
    (hne : ev ≠ pfTopEig μ hK hm hM hKm hKM) :
    |ev| ≤ (1 - (m / M) ^ 2) * pfTopEig μ hK hm hM hKm hKM := by
  set φ := pfGroundState μ hK hm hM hKm hKM; set lam0 := pfTopEig μ hK hm hM hKm hKM
  have horth : ∫ x, ψ x * φ x ∂μ = 0 := by
    have hL : ∫ x, (kernelOpC μ K hK ψ) x * φ x ∂μ = ev * ∫ x, ψ x * φ x ∂μ := by
      rw [heig, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by change (ev * ψ x) * φ x = _; ring)
    have hR : ∫ x, ψ x * (kernelOpC μ K hK φ) x ∂μ = lam0 * ∫ x, ψ x * φ x ∂μ := by
      rw [pfGroundState_eig, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by change ψ x * (lam0 * φ x) = _; ring)
    by_contra h0; exact hne (mul_right_cancel₀ h0 (by rw [← hL, ← hR, kernelOpC_symm hK hK_symm]))
  have hgap := kernelOpC_spectral_gap μ hK hK_symm hm hM hKm hKM horth
  rw [heig] at hgap
  have hL : Real.sqrt (∫ x, (ev • ψ) x ^ 2 ∂μ) = |ev| * Real.sqrt (∫ x, (ψ x) ^ 2 ∂μ) := by
    have hpt : (fun x => (ev • ψ) x ^ 2) = fun x => ev ^ 2 * (ψ x) ^ 2 := funext fun x => by
      change (ev * ψ x) ^ 2 = _; ring
    rw [hpt, integral_const_mul, Real.sqrt_mul (sq_nonneg ev), Real.sqrt_sq_eq_abs]
  rw [hL] at hgap
  have hnorm_pos : 0 < Real.sqrt (∫ x, (ψ x) ^ 2 ∂μ) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
      (fun h0 => hψ (continuous_eq_zero_of_integral_sq_zero h0.symm)))
  exact le_of_mul_le_mul_right hgap hnorm_pos

end DoeblinSpectralGap

/-! ### 2. 4D `SU(2)` Wilson Ground State, Doeblin Spectral-Gap Lower Bound & Sanity Checks -/

section WilsonTransferGap4D
variable {Lx Ly Lz : ℕ}

/-- Unique strictly positive `L²`-normalized Perron–Frobenius vacuum `φ₀ ∈ C(SpatialConfig3D, ℝ)`
of the 4D finite-volume `SU(2)` Wilson transfer operator `transferOp3D β`. -/
def wilsonVacuum3D (β : ℝ) : C(SpatialConfig3D Lx Ly Lz, ℝ) :=
  pfGroundState (spatialHaar3D Lx Ly Lz) (continuous_wilsonKernel3D β)
    (wilsonKernelMin_pos β Lx Ly Lz) (wilsonKernelMin_le_wilsonKernelMax β Lx Ly Lz)
    (wilsonKernelMin_le_wilsonKernel3D β) (wilsonKernel3D_le_wilsonKernelMax β)

/-- Top Perron–Frobenius eigenvalue `λ₀(β, Lx, Ly, Lz) > 0` of `transferOp3D β`. -/
def wilsonTopEig3D (β : ℝ) : ℝ :=
  pfTopEig (spatialHaar3D Lx Ly Lz) (continuous_wilsonKernel3D β)
    (wilsonKernelMin_pos β Lx Ly Lz) (wilsonKernelMin_le_wilsonKernelMax β Lx Ly Lz)
    (wilsonKernelMin_le_wilsonKernel3D β) (wilsonKernel3D_le_wilsonKernelMax β)

/-- Uniform Doeblin spectral contraction factor `1 - (m / M)² ∈ [0, 1)`. -/
def spectralContraction3D (β : ℝ) (Lx Ly Lz : ℕ) : ℝ :=
  1 - (wilsonKernelMin β Lx Ly Lz / wilsonKernelMax β Lx Ly Lz) ^ 2
/-- Explicit Doeblin spectral-gap lower bound `-log (1 - (m / M)²)`, scaling as `exp(-8 |β| (#plaq + #links))`. -/
def finiteVolGapLowerBound3D (β : ℝ) (Lx Ly Lz : ℕ) : ℝ := -Real.log (spectralContraction3D β Lx Ly Lz)
theorem spectralContraction3D_nonneg (β : ℝ) (Lx Ly Lz : ℕ) : 0 ≤ spectralContraction3D β Lx Ly Lz := by
  unfold spectralContraction3D
  have h1 := (div_le_one (wilsonKernelMax_pos β Lx Ly Lz)).mpr (wilsonKernelMin_le_wilsonKernelMax β Lx Ly Lz)
  have h0 := div_pos (wilsonKernelMin_pos β Lx Ly Lz) (wilsonKernelMax_pos β Lx Ly Lz); nlinarith
theorem spectralContraction3D_lt_one (β : ℝ) (Lx Ly Lz : ℕ) : spectralContraction3D β Lx Ly Lz < 1 := by
  unfold spectralContraction3D
  linarith [pow_pos (div_pos (wilsonKernelMin_pos β Lx Ly Lz) (wilsonKernelMax_pos β Lx Ly Lz)) 2]
theorem spectralContraction3D_pos {β : ℝ} (hβ : β ≠ 0) (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) :
    0 < spectralContraction3D β Lx Ly Lz := by
  unfold spectralContraction3D
  have hlt := (div_lt_one (wilsonKernelMax_pos β Lx Ly Lz)).mpr (wilsonKernelMin_lt_wilsonKernelMax hβ hL)
  have h0 := div_pos (wilsonKernelMin_pos β Lx Ly Lz) (wilsonKernelMax_pos β Lx Ly Lz); nlinarith
/-- Strict positivity of `finiteVolGapLowerBound3D` for every nonzero `β` and nontrivial finite `(Lx, Ly, Lz)`. -/
theorem finiteVolGapLowerBound3D_pos {β : ℝ} (hβ : β ≠ 0) (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) :
    0 < finiteVolGapLowerBound3D β Lx Ly Lz :=
  neg_pos.mpr (Real.log_neg (spectralContraction3D_pos hβ hL) (spectralContraction3D_lt_one β Lx Ly Lz))
theorem exp_neg_finiteVolGapLowerBound3D {β : ℝ} (hβ : β ≠ 0) (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) (n : ℕ) :
    Real.exp (-((n : ℝ) * finiteVolGapLowerBound3D β Lx Ly Lz)) = (spectralContraction3D β Lx Ly Lz) ^ n := by
  unfold finiteVolGapLowerBound3D
  rw [show -((n : ℝ) * -Real.log (spectralContraction3D β Lx Ly Lz)) = (n : ℝ) * Real.log (spectralContraction3D β Lx Ly Lz) by ring,
    Real.exp_nat_mul, Real.exp_log (spectralContraction3D_pos hβ hL)]

theorem wilsonVacuum3D_pos (β : ℝ) (U : SpatialConfig3D Lx Ly Lz) : 0 < wilsonVacuum3D β U :=
  pfGroundState_pos _ _ _ _ _ _ U
theorem wilsonVacuum3D_norm_sq (β : ℝ) :
    ∫ U, (wilsonVacuum3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β U) ^ 2 ∂(spatialHaar3D Lx Ly Lz) = 1 :=
  pfGroundState_norm_sq _ _ _ _ _ _
theorem wilsonTopEig3D_bounds (β : ℝ) :
    wilsonKernelMin β Lx Ly Lz ≤ wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β ∧
      wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β ≤ wilsonKernelMax β Lx Ly Lz :=
  pfTopEig_bounds _ _ _ _ _ _
theorem wilsonVacuum3D_eig (β : ℝ) :
    transferOp3D β (wilsonVacuum3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β) =
      wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β • wilsonVacuum3D β :=
  pfGroundState_eig _ _ _ _ _ _
theorem wilsonVacuum3D_unique_pos (β : ℝ) {ψ : C(SpatialConfig3D Lx Ly Lz, ℝ)} {ev : ℝ}
    (hψ_pos : ∀ U, 0 < ψ U) (hψ_norm : ∫ U, (ψ U) ^ 2 ∂(spatialHaar3D Lx Ly Lz) = 1)
    (heig : transferOp3D β ψ = ev • ψ) :
    ψ = wilsonVacuum3D β ∧ ev = wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β :=
  pfGroundState_unique_pos _ _ (wilsonKernel3D_symm β) _ _ _ _ hψ_pos hψ_norm heig
theorem wilsonTopEig3D_simple (β : ℝ) {ψ : C(SpatialConfig3D Lx Ly Lz, ℝ)}
    (heig : transferOp3D β ψ = wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β • ψ) :
    ψ = (∫ U, ψ U * wilsonVacuum3D β U ∂(spatialHaar3D Lx Ly Lz)) • wilsonVacuum3D β :=
  pfTopEig_simple _ _ (wilsonKernel3D_symm β) _ _ _ _ heig

/-- **Exact `β = 0` Rank-1 Behavior:** `transferOp3D 0` projects onto constants, `φ₀ ≡ 1`, `λ₀ = 1`, `T_0 f = 0` on `1^⊥`. -/
theorem transferOp3D_beta_zero_apply (f : C(SpatialConfig3D Lx Ly Lz, ℝ)) (U : SpatialConfig3D Lx Ly Lz) :
    transferOp3D 0 f U = ∫ V, f V ∂(spatialHaar3D Lx Ly Lz) := by simp [transferOp3D_apply, wilsonKernel3D_beta_zero]
theorem wilsonVacuum3D_beta_zero :
    wilsonVacuum3D (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 = 1 ∧ wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 = 1 := by
  have h := wilsonVacuum3D_unique_pos (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 (ψ := (1 : C(SpatialConfig3D Lx Ly Lz, ℝ)))
    (ev := 1) (fun _ => zero_lt_one) (by simp) (by ext U; simp [wilsonKernel3D_beta_zero])
  exact ⟨h.1.symm, h.2.symm⟩
theorem transferOp3D_beta_zero_orth {f : C(SpatialConfig3D Lx Ly Lz, ℝ)}
    (horth : ∫ U, f U * wilsonVacuum3D 0 U ∂(spatialHaar3D Lx Ly Lz) = 0) : transferOp3D 0 f = 0 := by
  rw [wilsonVacuum3D_beta_zero.1] at horth
  ext U; simp only [transferOp3D_beta_zero_apply, ContinuousMap.zero_apply]; simpa using horth
/-- **Strict Finite-Volume Spectral Contraction on `φ₀^⊥`** for every `β : ℝ` and finite `(Lx, Ly, Lz)`. -/
theorem transferOp3D_orth_contraction (β : ℝ) {f : C(SpatialConfig3D Lx Ly Lz, ℝ)}
    (horth : ∫ U, f U * wilsonVacuum3D β U ∂(spatialHaar3D Lx Ly Lz) = 0) (n : ℕ) :
    Real.sqrt (∫ U, ((transferOp3D β)^[n] f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz)) ≤
      (spectralContraction3D β Lx Ly Lz) ^ n * (wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β) ^ n *
        Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz)) :=
  kernelOpC_iterate_decay _ _ (wilsonKernel3D_symm β) _ _ _ _ horth n

/-- **Universal Strictly Positive Finite-Volume Exponential Decay Rate** for ALL `β ≥ 0` and ALL finite `(Lx, Ly, Lz)`. -/
theorem transferOp3D_exists_strict_gap_lower_bound (β : ℝ) :
    ∃ γ > 0, ∀ f : C(SpatialConfig3D Lx Ly Lz, ℝ),
      (∫ U, f U * wilsonVacuum3D β U ∂(spatialHaar3D Lx Ly Lz) = 0) →
      ∀ n : ℕ, Real.sqrt (∫ U, ((transferOp3D β)^[n] f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz)) ≤
        Real.exp (-((n : ℝ) * γ)) * (wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β) ^ n *
          Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz)) := by
  by_cases hpos : 0 < spectralContraction3D β Lx Ly Lz
  · refine ⟨finiteVolGapLowerBound3D β Lx Ly Lz,
      neg_pos.mpr (Real.log_neg hpos (spectralContraction3D_lt_one β Lx Ly Lz)), fun f horth n => ?_⟩
    rw [show Real.exp (-((n : ℝ) * finiteVolGapLowerBound3D β Lx Ly Lz)) = (spectralContraction3D β Lx Ly Lz) ^ n by
      unfold finiteVolGapLowerBound3D
      rw [show -((n : ℝ) * -Real.log (spectralContraction3D β Lx Ly Lz)) =
          (n : ℝ) * Real.log (spectralContraction3D β Lx Ly Lz) by ring, Real.exp_nat_mul, Real.exp_log hpos]]
    exact transferOp3D_orth_contraction β horth n
  · have hzero : spectralContraction3D β Lx Ly Lz = 0 :=
      le_antisymm (not_lt.mp hpos) (spectralContraction3D_nonneg β Lx Ly Lz)
    refine ⟨1, zero_lt_one, fun f horth n => ?_⟩
    have hdec := transferOp3D_orth_contraction β horth n
    rw [hzero] at hdec
    cases n with
    | zero => simp at hdec ⊢
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), zero_mul] at hdec
      have hlam : 0 ≤ wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β :=
        (lt_of_lt_of_le (wilsonKernelMin_pos β Lx Ly Lz) (wilsonTopEig3D_bounds β).1).le
      exact hdec.trans (by positivity)

/-- **Exponential Decay of Connected Temporal Correlators** with explicit Doeblin rate
`finiteVolGapLowerBound3D β Lx Ly Lz > 0` for every `β ≠ 0` and nontrivial finite `(Lx, Ly, Lz)`. -/
theorem transferOp3D_connected_correlator_exp_decay {β : ℝ} (hβ : β ≠ 0)
    (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) (f : C(SpatialConfig3D Lx Ly Lz, ℝ))
    {g : C(SpatialConfig3D Lx Ly Lz, ℝ)}
    (horth : ∫ U, g U * wilsonVacuum3D β U ∂(spatialHaar3D Lx Ly Lz) = 0) (n : ℕ) :
    |∫ U, f U * ((transferOp3D β)^[n] g U) ∂(spatialHaar3D Lx Ly Lz)| /
        (wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β) ^ n ≤
      Real.exp (-((n : ℝ) * finiteVolGapLowerBound3D β Lx Ly Lz)) *
        Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz)) *
        Real.sqrt (∫ U, (g U) ^ 2 ∂(spatialHaar3D Lx Ly Lz)) := by
  rw [exp_neg_finiteVolGapLowerBound3D hβ hL n]
  exact kernelOpC_connected_correlator_decay _ _ (wilsonKernel3D_symm β) _ _ _ _ f horth n

/-- **Exact Nonnegative Subleading Eigenvalue Gap (`β ≥ 0`):** every eigenvalue `ev ≠ λ₀` of
`transferOp3D β` satisfies `0 ≤ ev ≤ spectralContraction3D β Lx Ly Lz * λ₀ < λ₀`. -/
theorem transferOp3D_subleading_eig_bounds {β : ℝ} (hβ : 0 ≤ β)
    {ψ : C(SpatialConfig3D Lx Ly Lz, ℝ)} {ev : ℝ} (hψ : ψ ≠ 0)
    (heig : transferOp3D β ψ = ev • ψ)
    (hne : ev ≠ wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β) :
    0 ≤ ev ∧ ev ≤ spectralContraction3D β Lx Ly Lz * wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β := by
  have habs := kernelOpC_subleading_eig_le _ _ (wilsonKernel3D_symm β) _ _ _ _ hψ heig hne
  have hpd := transferOp3D_pos_def hβ ψ; rw [heig] at hpd
  have heq : (∫ U, ψ U * (ev • ψ) U ∂(spatialHaar3D Lx Ly Lz)) =
      ev * ∫ U, (ψ U) ^ 2 ∂(spatialHaar3D Lx Ly Lz) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
      change ψ U * (ev * ψ U) = _; ring)
  rw [heq] at hpd
  have hnorm_pos : 0 < ∫ U, (ψ U) ^ 2 ∂(spatialHaar3D Lx Ly Lz) :=
    lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
      (fun h0 => hψ (continuous_eq_zero_of_integral_sq_zero h0.symm))
  exact ⟨nonneg_of_mul_nonneg_left hpd hnorm_pos, (le_abs_self ev).trans habs⟩

/-- **Master Theorem: 4D Finite-Volume `SU(2)` Wilson Lattice Transfer Operator, Ground State & Strict Spectral Gap.** -/
theorem lattice_su2_d4_transfer_gap_master {β : ℝ} (hβ : 0 ≤ β) :
    (∀ f g : Lp ℝ 2 (spatialHaar3D Lx Ly Lz), ⟪f, transferOpL2_3D β g⟫_ℝ = ⟪transferOpL2_3D β f, g⟫_ℝ) ∧
    (∀ f : Lp ℝ 2 (spatialHaar3D Lx Ly Lz), 0 ≤ ⟪f, transferOpL2_3D β f⟫_ℝ) ∧
    (∀ f : Lp ℝ 2 (spatialHaar3D Lx Ly Lz), ‖transferOpL2_3D β f‖ ≤ wilsonKernelMax β Lx Ly Lz * ‖f‖) ∧
    (∀ U, 0 < wilsonVacuum3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β U) ∧
    (∫ U, (wilsonVacuum3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β U) ^ 2 ∂(spatialHaar3D Lx Ly Lz) = 1) ∧
    (transferOp3D β (wilsonVacuum3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β) =
      wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β • wilsonVacuum3D β) ∧
    (spectralContraction3D β Lx Ly Lz < 1) ∧
    (∃ γ > 0, ∀ f : C(SpatialConfig3D Lx Ly Lz, ℝ), (∫ U, f U * wilsonVacuum3D β U ∂(spatialHaar3D Lx Ly Lz) = 0) →
      ∀ n : ℕ, Real.sqrt (∫ U, ((transferOp3D β)^[n] f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz)) ≤
        Real.exp (-((n : ℝ) * γ)) * (wilsonTopEig3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β) ^ n *
          Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz))) :=
  ⟨transferOpL2_3D_symm β, transferOpL2_3D_pos_def hβ, transferOpL2_3D_norm_le β, wilsonVacuum3D_pos β,
   wilsonVacuum3D_norm_sq β, wilsonVacuum3D_eig β, spectralContraction3D_lt_one β Lx Ly Lz, transferOp3D_exists_strict_gap_lower_bound β⟩
/-- Concrete `1 × 1 × 1` sanity checks at `β = 0` (exact rank-1 projection) and `β = 1` (`finiteVolGapLowerBound3D > 0`). -/
example : wilsonVacuum3D (Lx := 1) (Ly := 1) (Lz := 1) 0 = 1 ∧ wilsonTopEig3D (Lx := 1) (Ly := 1) (Lz := 1) 0 = 1 ∧
    0 < finiteVolGapLowerBound3D 1 1 1 1 ∧ spectralContraction3D 1 1 1 1 < 1 :=
  ⟨wilsonVacuum3D_beta_zero.1, wilsonVacuum3D_beta_zero.2,
   finiteVolGapLowerBound3D_pos (by norm_num) (Or.inl Nat.zero_lt_one), spectralContraction3D_lt_one 1 1 1 1⟩

end WilsonTransferGap4D
end
end EverythingIsALie.LatticeGauge.SU2D4
