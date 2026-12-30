/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.OneParticleSubspace4D
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# 1-Particle 4D Bisognano–Wichmann Theorem & 1-Particle Haag Wedge Duality

Proves the complete one-particle (real-standard-subspace) 4D Bisognano–Wichmann theorem for the
free massive Klein–Gordon scalar field (`m > 0`) on `L²(H_m⁺, d³p / (2 ω_m(p)))`:

1. **Exact Modular Identification (`wedgeRealSubspace_eq_bwFixedSubspace`):** Proves
   `K(W_R) = {h ∈ dom(δ^{1/2}) | j₁ (δ^{1/2} h) = h}` via Gaussian mollification of the boost
   group `δ^{it} = u(Λ₁(-2π t))`.
2. **1-Particle Haag Wedge Duality (`oneParticle_haag_wedge_duality`):** Proves
   `K(W_R)' = K(W_L)`.
3. **Genuine 1-Particle Tomita Operator (`oneParticle_bisognano_wichmann`):** Defines the
   genuine antilinear Tomita involution `s₀(h₁ + i h₂) := h₁ - i h₂` on `K(W_R) + i K(W_R)`
   (NOT defined by boosts) and proves `closure(graph(s₀₀)) = graph(s₀) = graph(j₁ · δ^{1/2})`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Exact Maximality `K(W_R) = H_BW` & 1-Particle Haag Wedge Duality -/

/-- Real-orthogonal projection onto a closed `ℝ`-submodule of `L²(H_m⁺)` via the parallelogram law. -/
private lemma exists_real_orth_decomp {m : ℝ} (K : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)))
    (hK : IsClosed (K : Set (Lp ℂ 2 (onShellMeasure m)))) (w : Lp ℂ 2 (onShellMeasure m)) :
    ∃ k ∈ K, ∀ h ∈ K, (⟪h, w - k⟫_ℂ).re = 0 := by
  set S : Set ℝ := { r | ∃ y ∈ K, r = ‖w - y‖ }
  have hSne : S.Nonempty := ⟨‖w - 0‖, 0, K.zero_mem, rfl⟩
  have hSbd : BddBelow S := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  set d : ℝ := sInf S
  have hd_le : ∀ y ∈ K, d ≤ ‖w - y‖ := fun y hy => csInf_le hSbd ⟨y, hy, rfl⟩
  have hseq : ∀ n : ℕ, ∃ y ∈ K, ‖w - y‖ < d + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := Real.lt_sInf_add_pos hSne (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    exact ⟨y, hy, hr⟩
  choose ys hysK hys_lt using hseq
  have hpar (a b : Lp ℂ 2 (onShellMeasure m)) :
      ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a - b))
    have h2 := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a + b))
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) b] at h1
    rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) b] at h2
    simp only [Complex.sub_re, Complex.add_re, Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at h1 h2
    linarith
  have hd0 : 0 ≤ d := Real.sInf_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ norm_nonneg _
  have hcauchy : CauchySeq ys := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (16 * (d + 1) / ε ^ 2) (4 / ε))
    refine ⟨N, fun i hi j hj => ?_⟩
    have hmid : ((1 / 2 : ℝ) • (ys i + ys j)) ∈ K := K.smul_mem (1 / 2 : ℝ) (K.add_mem (hysK i) (hysK j))
    have hsum : (w - ys i) + (w - ys j) = (2 : ℂ) • (w - (1 / 2 : ℝ) • (ys i + ys j)) := by
      change (w - ys i) + (w - ys j) = (2 : ℂ) • (w - ((1 / 2 : ℝ) : ℂ) • (ys i + ys j))
      rw [smul_sub, smul_smul]; norm_num; module
    have hsub : (w - ys i) - (w - ys j) = ys j - ys i := by abel
    have hge : 4 * d ^ 2 ≤ ‖(w - ys i) + (w - ys j)‖ ^ 2 := by
      rw [hsum, norm_smul, Complex.norm_ofNat, mul_pow]
      nlinarith [pow_le_pow_left₀ hd0 (hd_le _ hmid) 2]
    have hsq_le : ‖ys i - ys j‖ ^ 2 ≤ 2 * ‖w - ys i‖ ^ 2 + 2 * ‖w - ys j‖ ^ 2 - 4 * d ^ 2 := by
      rw [norm_sub_rev, ← hsub]; linarith [hpar (w - ys i) (w - ys j)]
    have h1n (n : ℕ) (hn : N ≤ n) : 1 / ((n : ℝ) + 1) < min (ε ^ 2 / (16 * (d + 1))) (ε / 4) := by
      have hNp : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (Nat.lt_succ_of_le hn)
      have hN1 : 16 * (d + 1) / ε ^ 2 < (N : ℝ) := (le_max_left _ _).trans_lt hN
      have hN2 : 4 / ε < (N : ℝ) := (le_max_right _ _).trans_lt hN
      refine lt_min ?_ ?_
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h1 : 16 * (d + 1) < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (by positivity)).mp hN1
        nlinarith [hNp, h1, sq_pos_of_pos hε]
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h2 : 4 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN2
        nlinarith [hNp, h2]
    have hlt_sq (n : ℕ) (hn : N ≤ n) : ‖w - ys n‖ ^ 2 - d ^ 2 < ε ^ 2 / 4 := by
      have ha : ‖w - ys n‖ < d + 1 / ((n : ℝ) + 1) := hys_lt n
      have hδ := h1n n hn
      have hδ1 : 1 / ((n : ℝ) + 1) < ε ^ 2 / (16 * (d + 1)) := lt_of_lt_of_le hδ (min_le_left _ _)
      have hδ2 : 1 / ((n : ℝ) + 1) < ε / 4 := lt_of_lt_of_le hδ (min_le_right _ _)
      have hδ_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hsq : ‖w - ys n‖ ^ 2 < (d + 1 / ((n : ℝ) + 1)) ^ 2 := by nlinarith [norm_nonneg (w - ys n)]
      have h2d : 2 * d * (1 / ((n : ℝ) + 1)) < ε ^ 2 / 8 := by
        have h3 : (1 / ((n : ℝ) + 1)) * (16 * (d + 1)) < ε ^ 2 := (lt_div_iff₀ (by positivity)).mp hδ1
        nlinarith
      nlinarith
    rw [dist_eq_norm]
    have hsq_lt : ‖ys i - ys j‖ ^ 2 < ε ^ 2 := by linarith [hlt_sq i hi, hlt_sq j hj]
    nlinarith [norm_nonneg (ys i - ys j)]
  obtain ⟨k, hk_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hk : k ∈ K := hK.mem_of_tendsto hk_lim (Eventually.of_forall hysK)
  have hmin : ∀ y ∈ K, ‖w - k‖ ≤ ‖w - y‖ := fun y hy => by
    have hlim_n : Tendsto (fun n => ‖w - ys n‖) atTop (𝓝 ‖w - k‖) :=
      (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp hk_lim
    have hlim_d : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle_d : ‖w - k‖ ≤ d := le_of_tendsto_of_tendsto hlim_n hlim_d (Eventually.of_forall fun n => (hys_lt n).le)
    exact hle_d.trans (hd_le y hy)
  refine ⟨k, hk, fun h hh => ?_⟩
  set v := w - k
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * ‖h‖ ^ 2 - 2 * t * (⟪h, v⟫_ℂ).re := by
    have hle : ‖v‖ ≤ ‖v - (t : ℂ) • h‖ := by
      have h1 : ‖w - k‖ ≤ ‖w - (k + t • h)‖ := hmin _ (K.add_mem hk (K.smul_mem t hh))
      have h2 : w - (k + t • h) = v - (t : ℂ) • h := by
        simp only [v]; change w - (k + (t : ℂ) • h) = _; abel
      exact h2 ▸ h1
    have hsq : ‖v‖ ^ 2 ≤ ‖v - (t : ℂ) • h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hexp : ‖v - (t : ℂ) • h‖ ^ 2 = ‖v‖ ^ 2 - 2 * t * (⟪h, v⟫_ℂ).re + t ^ 2 * ‖h‖ ^ 2 := by
      have hre := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v - (t : ℂ) • h))
      rw [inner_sub_left, inner_sub_right v v ((t : ℂ) • h), inner_sub_right ((t : ℂ) • h) v ((t : ℂ) • h),
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h, Complex.conj_ofReal] at hre
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      rw [show (⟪v, h⟫_ℂ).re = (⟪h, v⟫_ℂ).re from by rw [← inner_conj_symm h v, Complex.conj_re]] at hre
      linarith
    linarith
  by_contra hne
  set r := (⟪h, v⟫_ℂ).re
  by_cases hh0 : ‖h‖ = 0
  · exact hne (by simp [r, norm_eq_zero.mp hh0])
  · have hpos : 0 < ‖h‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)) 2
    have hval := hquad (r / ‖h‖ ^ 2)
    have hcalc : (r / ‖h‖ ^ 2) ^ 2 * ‖h‖ ^ 2 - 2 * (r / ‖h‖ ^ 2) * r = -(r ^ 2 / ‖h‖ ^ 2) := by
      field_simp [hpos.ne']; ring
    rw [hcalc] at hval
    have hneg : 0 < r ^ 2 / ‖h‖ ^ 2 := div_pos (sq_pos_of_ne_zero hne) hpos
    linarith

/-- Gaussian Fourier identity `∫ t : ℝ, exp(-t²) * exp(4π² i t K) dt = √π * exp(-4π⁴ K²)`. -/
lemma gaussian_boost_fourier (K : ℝ) :
    (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * K : ℝ) : ℂ) * I)) =
      ((Real.sqrt Real.pi * Real.exp (-4 * Real.pi ^ 4 * K ^ 2) : ℝ) : ℂ) := by
  have h1 := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) ((4 * Real.pi ^ 2 * K : ℝ) : ℂ)
  have hlhs : (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * K : ℝ) : ℂ) * I)) =
      ∫ x : ℝ, Complex.exp (I * ((4 * Real.pi ^ 2 * K : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) :=
    integral_congr_ae (ae_of_all _ fun t => by
      dsimp only; rw [mul_comm, Complex.ofReal_exp]; congr 2 <;> (push_cast; ring))
  rw [hlhs, h1, div_one, mul_one]
  conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  · congr 1; push_cast; ring

/-- Strictly positive bounded Gaussian-modular multiplier `M(K) = √π e^{-4π⁴ K²} (1 + e^{4π² K})`. -/
def gaussModWeight (K : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.exp (-4 * Real.pi ^ 4 * K ^ 2) * (1 + Real.exp (4 * Real.pi ^ 2 * K))

lemma gaussModWeight_pos (K : ℝ) : 0 < gaussModWeight K := by
  unfold gaussModWeight; positivity

lemma gaussModWeight_le (K : ℝ) : gaussModWeight K ≤ Real.sqrt Real.pi * (1 + Real.exp 1) := by
  unfold gaussModWeight
  have h1 : Real.exp (-4 * Real.pi ^ 4 * K ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi ^ 2 * K)])
  have h2 : Real.exp (-4 * Real.pi ^ 4 * K ^ 2) * Real.exp (4 * Real.pi ^ 2 * K) ≤ Real.exp 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (2 * Real.pi ^ 2 * K - 1)])
  have hsp : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  nlinarith

/-- **Exact 1-Particle Modular Identification (`K(W_R) = H_BW`):**
Every vector `w ∈ dom(δ^{1/2})` fixed by `j₁ · δ^{1/2}` lies in `K(W_R)`. -/
theorem wedgeRealSubspace_eq_bwFixedSubspace {m : ℝ} (hm : 0 < m) :
    wedgeRealSubspace hm = bwFixedSubspace hm := by
  refine le_antisymm (wedgeRealSubspace_le_bwFixedSubspace hm) fun w hw => ?_
  obtain ⟨k, hk, horth⟩ := exists_real_orth_decomp (wedgeRealSubspace hm)
    (isClosed_wedgeRealSubspace hm) w
  set v := w - k
  have hv_bw : v ∈ bwFixedSubspace hm := (bwFixedSubspace hm).sub_mem hw (wedgeRealSubspace_le_bwFixedSubspace hm hk)
  obtain ⟨hvd, hveq⟩ := hv_bw
  have hv_zero : v = 0 := by
    set φv := rapidityFourier1 hm v
    have hM_mem : MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) => (gaussModWeight (ξ 0) : ℂ) * φv ξ) 2 volume :=
      ((Lp.memLp φv).norm.const_mul (Real.sqrt Real.pi * (1 + Real.exp 1))).mono'
        ((Complex.continuous_ofReal.comp (by
          unfold gaussModWeight; fun_prop)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φv))
        (ae_of_all _ fun ξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussModWeight_pos _).le]
          exact mul_le_mul_of_nonneg_right (gaussModWeight_le _) (norm_nonneg _))
    set Tv : Lp ℂ 2 (onShellMeasure m) := (rapidityFourier1 hm).symm (hM_mem.toLp _)
    have hTv_zero : Tv = 0 := by
      refine eq_zero_of_orth_dense_span (oneParticle_reeh_schlieder_cyclicity hm) fun h hh => ?_
      obtain ⟨hhd, hheq⟩ := wedgeRealSubspace_le_bwFixedSubspace hm hh
      set φh := rapidityFourier1 hm h
      have hre_t (t : ℝ) : ⟪h, deltaOneIt hm t v⟫_ℂ + star ⟪h, deltaOneIt hm t v⟫_ℂ = 0 := by
        have h0 := horth (deltaOneIt hm (-t) h) (deltaOneIt_preserves_wedgeRealSubspace hm (-t) hh)
        have hshift : ⟪deltaOneIt hm (-t) h, v⟫_ℂ = ⟪h, deltaOneIt hm t v⟫_ℂ := by
          change ⟪boostOneParticle hm (-2 * Real.pi * (-t)) h, v⟫_ℂ = ⟪h, boostOneParticle hm (-2 * Real.pi * t) v⟫_ℂ
          rw [← (boostOneParticle hm (-2 * Real.pi * t)).inner_map_map, ← boostOneParticle_add]
          have : -2 * Real.pi * t + -2 * Real.pi * -t = 0 := by ring
          rw [this, boostOneParticle_zero]
        rw [hshift] at h0
        apply Complex.ext
        · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re]; linarith
        · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.zero_im]; ring
      have hpt_pair : (fun ξ : EuclideanSpace ℝ (Fin 3) =>
          (star (φh (flipCoord0 ξ)) * φv (flipCoord0 ξ))) =ᵐ[volume]
          fun ξ => ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (φh ξ * star (φv ξ)) := by
        have h_ae (u : Lp ℂ 2 (onShellMeasure m)) (hud : u ∈ deltaOneHalfDomain hm)
            (hueq : wedgeConjOneParticle hm (deltaOneHalf hm ⟨u, hud⟩) = u) :
            (fun ξ => ((deltaOneHalfWeight ξ : ℝ) : ℂ) * rapidityFourier1 hm u ξ) =ᵐ[volume]
              fun ξ => star (rapidityFourier1 hm u (flipCoord0 ξ)) := by
          have hδu : deltaOneHalf hm ⟨u, hud⟩ = wedgeConjOneParticle hm u := by
            simpa [wedgeConjOneParticle_involutive] using congr_arg (wedgeConjOneParticle hm) hueq
          filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨u, hud⟩,
            rapidityFourier1_wedgeConj hm u] with ξ h1 h2
          rw [← h1, hδu, h2]
        filter_upwards [h_ae h hhd hheq, h_ae v hvd hveq] with ξ hh1 hv1
        have h1 : star (φh (flipCoord0 ξ)) = (deltaOneHalfWeight ξ : ℂ) * φh ξ := hh1.symm
        have h2 : φv (flipCoord0 ξ) = (deltaOneHalfWeight ξ : ℂ) * star (φv ξ) := by
          have := congr_arg star hv1.symm; simpa [Complex.star_def, Complex.conj_ofReal] using this
        rw [h1, h2]; unfold deltaOneHalfWeight
        rw [show ((Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * φh ξ *
            (((Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * star (φv ξ)) =
            ((Real.exp (2 * Real.pi ^ 2 * ξ 0) * Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) *
              (φh ξ * star (φv ξ)) by push_cast; ring, ← Real.exp_add]
        congr 2; ring_nf
      have hpair_t (t : ℝ) : ⟪h, deltaOneIt hm t v⟫_ℂ + star ⟪h, deltaOneIt hm t v⟫_ℂ =
          ∫ ξ : EuclideanSpace ℝ (Fin 3), Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
            ((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh ξ) * φv ξ) := by
        have hI1 : ⟪h, deltaOneIt hm t v⟫_ℂ = ∫ ξ, Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
            (star (φh ξ) * φv ξ) := by
          rw [← (rapidityFourier1 hm).inner_map_map, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [rapidityFourier1_deltaOneIt hm t v] with ξ hξ
          rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring
        have hI2 : star ⟪h, deltaOneIt hm t v⟫_ℂ = ∫ ξ, Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
            (((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh ξ) * φv ξ)) := by
          rw [hI1, Complex.star_def, ← integral_conj]
          rw [← flipCoord0.measurePreserving.integral_comp flipCoord0.toHomeomorph.toMeasurableEquiv.measurableEmbedding
            (fun ξ => (starRingEnd ℂ) (Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) * ((starRingEnd ℂ) (φh ξ) * φv ξ)))]
          refine integral_congr_ae ?_
          filter_upwards [hpt_pair] with ξ hξ
          have h0 : (flipCoord0 ξ) 0 = -(ξ 0) := by simp [flipCoord0, flipTransverse3]
          rw [h0, show (starRingEnd ℂ) (φh (flipCoord0 ξ)) * φv (flipCoord0 ξ) =
              ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (φh ξ * star (φv ξ)) from hξ,
            map_mul, map_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def, star_star]
          have hexp : ((4 * Real.pi ^ 2 * t * -(ξ 0) : ℝ) : ℂ) * -I = ((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [hexp]
        have hint1 : Integrable (fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
            (star (φh ξ) * φv ξ)) volume :=
          ((L2.integrable_inner (𝕜 := ℂ) φh φv).norm).mono'
            ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
              (EuclideanSpace.proj 0).continuous)).mul continuous_const)).aestronglyMeasurable.mul
              ((Lp.aestronglyMeasurable φh).star.mul (Lp.aestronglyMeasurable φv)))
            (ae_of_all _ fun ξ => by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.inner_apply, ← Complex.star_def, mul_comm])
        have hint2 : Integrable (fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
            (((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh ξ) * φv ξ))) volume := by
          have hδint : Integrable (fun ξ => ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh ξ) * φv ξ)) volume := by
            refine (L2.integrable_inner (𝕜 := ℂ) (rapidityFourier1 hm (deltaOneHalf hm ⟨h, hhd⟩))
              (rapidityFourier1 hm (deltaOneHalf hm ⟨v, hvd⟩))).congr ?_
            filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨h, hhd⟩,
              rapidityFourier1_deltaOneHalf hm ⟨v, hvd⟩] with ξ h1 h2
            rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]
            unfold deltaOneHalfWeight
            rw [show ((Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * φv ξ *
                (((Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * star (φh ξ)) =
                ((Real.exp (2 * Real.pi ^ 2 * ξ 0) * Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) *
                  (star (φh ξ) * φv ξ) by push_cast; ring, ← Real.exp_add]
            congr 2; ring_nf
          exact hδint.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (EuclideanSpace.proj 0).continuous)).mul continuous_const)).aestronglyMeasurable.mul
            hδint.aestronglyMeasurable) (ae_of_all _ fun ξ => by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
        rw [hI2, hI1, ← integral_add hint1 hint2]
        exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; push_cast; ring)
      have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (Real.exp (-p.1 ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * p.1 * p.2 0 : ℝ) : ℂ) * I) *
            ((1 + Real.exp (4 * Real.pi ^ 2 * p.2 0) : ℝ) : ℂ) * (star (φh p.2) * φv p.2))
          ((volume : Measure ℝ).prod volume) := by
        have hg1 : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
          simpa using integrable_exp_neg_mul_sq one_pos
        have hg2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) =>
            (1 + Real.exp (4 * Real.pi ^ 2 * ξ 0)) * ‖star (φh ξ) * φv ξ‖) volume := by
          have ha : Integrable (fun ξ => ‖star (φh ξ) * φv ξ‖) volume :=
            (L2.integrable_inner (𝕜 := ℂ) φh φv).norm.congr (ae_of_all _ fun ξ => by
              dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm])
          have hb : Integrable (fun ξ => Real.exp (4 * Real.pi ^ 2 * ξ 0) * ‖star (φh ξ) * φv ξ‖) volume := by
            refine (L2.integrable_inner (𝕜 := ℂ) (rapidityFourier1 hm (deltaOneHalf hm ⟨h, hhd⟩))
              (rapidityFourier1 hm (deltaOneHalf hm ⟨v, hvd⟩))).norm.congr ?_
            filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨h, hhd⟩,
              rapidityFourier1_deltaOneHalf hm ⟨v, hvd⟩] with ξ h1 h2
            rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]
            unfold deltaOneHalfWeight
            rw [show ((Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * φv ξ *
                (((Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * star (φh ξ)) =
                ((Real.exp (2 * Real.pi ^ 2 * ξ 0) * Real.exp (2 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) *
                  (star (φh ξ) * φv ξ) by push_cast; ring, ← Real.exp_add, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            congr 2; ring
          exact (ha.add hb).congr (ae_of_all _ fun ξ => by dsimp only [Pi.add_apply]; ring)
        refine (hg1.mul_prod hg2).mono' ?_ (ae_of_all _ fun p => ?_)
        · have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
              (Real.exp (-p.1 ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * p.1 * p.2 0 : ℝ) : ℂ) * I) *
                ((1 + Real.exp (4 * Real.pi ^ 2 * p.2 0) : ℝ) : ℂ) := by fun_prop
          exact hc.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable φh).star.mul
            (Lp.aestronglyMeasurable φv)).comp_snd)
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 1 + Real.exp (4 * Real.pi ^ 2 * p.2 0)), mul_assoc]
      have h0 : (0 : ℂ) = ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * (⟪h, deltaOneIt hm t v⟫_ℂ + star ⟪h, deltaOneIt hm t v⟫_ℂ) := by
        simp only [hre_t, mul_zero, integral_zero]
      have hswap : (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * (⟪h, deltaOneIt hm t v⟫_ℂ + star ⟪h, deltaOneIt hm t v⟫_ℂ)) =
          ∫ ξ : EuclideanSpace ℝ (Fin 3), (gaussModWeight (ξ 0) : ℂ) * (star (φh ξ) * φv ξ) := by
        have hstep1 : (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * (⟪h, deltaOneIt hm t v⟫_ℂ + star ⟪h, deltaOneIt hm t v⟫_ℂ)) =
            ∫ t : ℝ, ∫ ξ : EuclideanSpace ℝ (Fin 3),
              (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
                ((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh ξ) * φv ξ) :=
          integral_congr_ae (ae_of_all _ fun t => by
            dsimp only; rw [hpair_t t, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; ring))
        rw [hstep1, integral_integral_swap hprod_int]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only
        have hf1 : (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
              ((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh ξ) * φv ξ)) =
            (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I)) *
              (((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh ξ) * φv ξ)) := by
          rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; ring)
        rw [hf1, gaussian_boost_fourier (ξ 0)]; unfold gaussModWeight; push_cast; ring
      have hinn : ⟪Tv, h⟫_ℂ = star ⟪h, Tv⟫_ℂ := (inner_conj_symm Tv h).symm
      rw [hinn, show ⟪h, Tv⟫_ℂ = 0 from by
        rw [← (rapidityFourier1 hm).inner_map_map, L2.inner_def]
        have hTv_ae : (rapidityFourier1 hm Tv : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
            fun ξ => (gaussModWeight (ξ 0) : ℂ) * φv ξ := by
          dsimp only [Tv]; rw [(rapidityFourier1 hm).apply_symm_apply]; exact hM_mem.coeFn_toLp
        rw [integral_congr_ae (g := fun ξ : EuclideanSpace ℝ (Fin 3) => (gaussModWeight (ξ 0) : ℂ) * (star (φh ξ) * φv ξ))
              (by filter_upwards [hTv_ae] with ξ hξ
                  rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring),
            ← hswap, ← h0], star_zero]
    have hφv0 : φv = 0 := Lp.ext (by
      have hT0 : hM_mem.toLp _ = 0 := by
        have := congr_arg (rapidityFourier1 hm) hTv_zero
        rwa [map_zero, (rapidityFourier1 hm).apply_symm_apply] at this
      filter_upwards [hM_mem.coeFn_toLp, Lp.ext_iff.mp hT0,
        Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ h1 h2 h3
      have hmul0 : (gaussModWeight (ξ 0) : ℂ) * φv ξ = 0 := by rw [← h1, h2, h3]; rfl
      exact ((mul_eq_zero.mp hmul0).resolve_left (Complex.ofReal_ne_zero.mpr (gaussModWeight_pos _).ne')).trans h3.symm)
    exact (rapidityFourier1 hm).injective (hφv0.trans (map_zero _).symm)
  rwa [show w = k from sub_eq_zero.mp hv_zero]

/-- **1-Particle Haag Wedge Duality (`K(W_R)' = K(W_L)`):** -/
theorem oneParticle_haag_wedge_duality {m : ℝ} (hm : 0 < m) :
    sympCompl (wedgeRealSubspace hm) = leftWedgeRealSubspace hm := by
  refine le_antisymm ?_ (leftWedgeRealSubspace_le_sympCompl hm)
  intro v hv
  suffices hjv : wedgeConjOneParticle hm v ∈ bwFixedSubspace hm by
    rw [← wedgeRealSubspace_eq_bwFixedSubspace hm] at hjv
    have := (wedgeConjOneParticle_mem_left_iff hm (wedgeConjOneParticle hm v)).mpr hjv
    rwa [wedgeConjOneParticle_involutive] at this
  have hadj : ∀ ψ : deltaOneHalfDomain hm, ⟪deltaOneHalf hm ψ, wedgeConjOneParticle hm v⟫_ℂ = ⟪ψ.1, v⟫_ℂ := fun ψ => by
    have hmem_plus : ψ.1 + wedgeConjOneParticle hm (deltaOneHalf hm ψ) ∈ bwFixedSubspace hm := by
      obtain ⟨hd2, he2⟩ := wedgeConj_deltaOneHalf_mem hm ψ
      refine ⟨(deltaOneHalfDomain hm).add_mem ψ.2 hd2, ?_⟩
      change wedgeConjOneParticle hm (deltaOneHalf hm (ψ + ⟨_, hd2⟩)) = _
      rw [map_add, map_add, he2, wedgeConjOneParticle_involutive, add_comm]
    have hmem_i : I • ψ.1 - I • wedgeConjOneParticle hm (deltaOneHalf hm ψ) ∈ bwFixedSubspace hm := by
      obtain ⟨hd2, he2⟩ := wedgeConj_deltaOneHalf_mem hm ψ
      refine ⟨(deltaOneHalfDomain hm).sub_mem ((deltaOneHalfDomain hm).smul_mem I ψ.2)
        ((deltaOneHalfDomain hm).smul_mem I hd2), ?_⟩
      change wedgeConjOneParticle hm (deltaOneHalf hm (I • ψ - I • ⟨_, hd2⟩)) = _
      rw [map_sub, map_smul, map_smul, map_sub, map_smulₛₗ, map_smulₛₗ, Complex.conj_I, he2,
        wedgeConjOneParticle_involutive, neg_smul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
    rw [← wedgeRealSubspace_eq_bwFixedSubspace hm] at hmem_plus hmem_i
    have h1 := hv _ hmem_plus
    have h2 := hv _ hmem_i
    have hw : ⟪wedgeConjOneParticle hm (deltaOneHalf hm ψ), v⟫_ℂ =
        (starRingEnd ℂ) ⟪deltaOneHalf hm ψ, wedgeConjOneParticle hm v⟫_ℂ := by
      rw [inner_conj_symm]
      simpa [wedgeConjOneParticle_involutive] using
        wedgeConjOneParticle_inner hm (deltaOneHalf hm ψ) (wedgeConjOneParticle hm v)
    rw [inner_add_left, hw, Complex.add_im, Complex.conj_im] at h1
    rw [inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_I, hw,
      Complex.sub_im, Complex.mul_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] at h2
    apply Complex.ext
    · linarith
    · linarith
  obtain ⟨hmem, heq⟩ := deltaOneHalf_selfAdjoint hm hadj
  exact ⟨hmem, by rw [heq]⟩

/-! ### Section 2: Genuine 1-Particle Tomita Operator `s₀` & Bisognano–Wichmann Theorem -/

/-- Every `ψ ∈ dom(δ^{1/2})` decomposes uniquely as `h₁ + i h₂` with `h₁, h₂ ∈ K(W_R)`. -/
lemma mem_oneParticleTomitaDomain_iff_mem_deltaOneHalfDomain {m : ℝ} (hm : 0 < m)
    (ψ : Lp ℂ 2 (onShellMeasure m)) :
    (∃ h₁ ∈ wedgeRealSubspace hm, ∃ h₂ ∈ wedgeRealSubspace hm, ψ = h₁ + I • h₂) ↔
      ψ ∈ deltaOneHalfDomain hm := by
  constructor
  · rintro ⟨h₁, hh1, h₂, hh2, rfl⟩
    exact (deltaOneHalfDomain hm).add_mem (wedgeRealSubspace_le_bwFixedSubspace hm hh1).1
      ((deltaOneHalfDomain hm).smul_mem I (wedgeRealSubspace_le_bwFixedSubspace hm hh2).1)
  · intro hψ
    obtain ⟨hd2, he2⟩ := wedgeConj_deltaOneHalf_mem hm ⟨ψ, hψ⟩
    let h₁ : Lp ℂ 2 (onShellMeasure m) := ((1 / 2 : ℝ) : ℂ) • (ψ + wedgeConjOneParticle hm (deltaOneHalf hm ⟨ψ, hψ⟩))
    let h₂ : Lp ℂ 2 (onShellMeasure m) := (-I / 2 : ℂ) • (ψ - wedgeConjOneParticle hm (deltaOneHalf hm ⟨ψ, hψ⟩))
    have hh1 : h₁ ∈ bwFixedSubspace hm := by
      refine ⟨(deltaOneHalfDomain hm).smul_mem _ ((deltaOneHalfDomain hm).add_mem hψ hd2), ?_⟩
      change wedgeConjOneParticle hm (deltaOneHalf hm (((1 / 2 : ℝ) : ℂ) • (⟨ψ, hψ⟩ + ⟨_, hd2⟩))) = _
      rw [map_smul, map_add, map_smulₛₗ, map_add, Complex.conj_ofReal, he2, wedgeConjOneParticle_involutive, add_comm]
    have hh2 : h₂ ∈ bwFixedSubspace hm := by
      refine ⟨(deltaOneHalfDomain hm).smul_mem _ ((deltaOneHalfDomain hm).sub_mem hψ hd2), ?_⟩
      change wedgeConjOneParticle hm (deltaOneHalf hm ((-I / 2 : ℂ) • (⟨ψ, hψ⟩ - ⟨_, hd2⟩))) = _
      rw [map_smul, map_sub, map_smulₛₗ, map_sub, map_div₀, map_neg, Complex.conj_I, map_ofNat, he2,
        wedgeConjOneParticle_involutive]
      have hscal : -(-I) / 2 = -(-I / 2 : ℂ) := by ring
      rw [hscal, neg_smul, ← smul_neg, neg_sub]
    rw [← wedgeRealSubspace_eq_bwFixedSubspace hm] at hh1 hh2
    refine ⟨h₁, hh1, h₂, hh2, ?_⟩
    dsimp only [h₁, h₂]
    rw [smul_smul, smul_add, smul_sub, show I * (-I / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
      push_cast; linear_combination -(1 / 2 : ℂ) * Complex.I_sq]
    module

/-- **Genuine 1-Particle Tomita Operator `s₀(h₁ + i h₂) := h₁ - i h₂`:**
Defined solely from the real standard subspace `K(W_R)` (NOT from boosts or `j₁`), well-defined
on `K(W_R) + i K(W_R)` by `wedgeRealSubspace_separating`. -/
def oneParticleTomitaGraph {m : ℝ} (hm : 0 < m) :
    Set (Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m)) :=
  { p | ∃ h₁ ∈ wedgeRealSubspace hm, ∃ h₂ ∈ wedgeRealSubspace hm, p.1 = h₁ + I • h₂ ∧ p.2 = h₁ - I • h₂ }

def oneParticleTomitaPreGraph {m : ℝ} (hm : 0 < m) :
    Set (Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m)) :=
  { p | ∃ h₁ ∈ wedgeRealSubspace0 hm, ∃ h₂ ∈ wedgeRealSubspace0 hm, p.1 = h₁ + I • h₂ ∧ p.2 = h₁ - I • h₂ }

theorem oneParticleTomitaGraph_functional {m : ℝ} (hm : 0 < m) {u v₁ v₂ : Lp ℂ 2 (onShellMeasure m)}
    (h1 : (u, v₁) ∈ oneParticleTomitaGraph hm) (h2 : (u, v₂) ∈ oneParticleTomitaGraph hm) : v₁ = v₂ := by
  rcases h1 with ⟨a₁, ha1, b₁, hb1, hu1, rfl⟩
  rcases h2 with ⟨a₂, ha2, b₂, hb2, hu2, rfl⟩
  have hdiff : a₁ - a₂ = I • (b₂ - b₁) := by
    have hsum : a₁ + I • b₁ = a₂ + I • b₂ := hu1.symm.trans hu2
    rw [smul_sub]
    calc a₁ - a₂ = (a₁ + I • b₁) - (a₂ + I • b₁) := by abel
      _ = (a₂ + I • b₂) - (a₂ + I • b₁) := by rw [hsum]
      _ = I • b₂ - I • b₁ := by abel
  have hb0 : b₂ - b₁ = 0 := wedgeRealSubspace_separating hm ((wedgeRealSubspace hm).sub_mem hb2 hb1)
    (by rw [← hdiff]; exact (wedgeRealSubspace hm).sub_mem ha1 ha2)
  have ha0 : a₁ - a₂ = 0 := by rw [hdiff, hb0, smul_zero]
  rw [sub_eq_zero.mp ha0, sub_eq_zero.mp hb0]

/-- **1-Particle Bisognano–Wichmann Theorem:**
The graph of the genuine Tomita involution `s₀(h₁ + i h₂) = h₁ - i h₂` on `K(W_R) + i K(W_R)`
equals the graph of `j₁ · δ^{1/2}` identically, and coincides with the closure of the pre-Tomita
graph `s₀₀` on `K₀(W_R) + i K₀(W_R)`. -/
theorem oneParticle_bisognano_wichmann {m : ℝ} (hm : 0 < m) :
    oneParticleTomitaGraph hm =
      { p : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) |
        ∃ hh : p.1 ∈ deltaOneHalfDomain hm, wedgeConjOneParticle hm (deltaOneHalf hm ⟨p.1, hh⟩) = p.2 } ∧
    closure (oneParticleTomitaPreGraph hm) = oneParticleTomitaGraph hm := by
  have hgraph : oneParticleTomitaGraph hm =
      { p : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) |
        ∃ hh : p.1 ∈ deltaOneHalfDomain hm, wedgeConjOneParticle hm (deltaOneHalf hm ⟨p.1, hh⟩) = p.2 } := by
    ext ⟨u, v⟩; constructor
    · rintro ⟨h₁, hh1, h₂, hh2, rfl, rfl⟩
      obtain ⟨hd1, he1⟩ := wedgeRealSubspace_le_bwFixedSubspace hm hh1
      obtain ⟨hd2, he2⟩ := wedgeRealSubspace_le_bwFixedSubspace hm hh2
      have hmem : h₁ + I • h₂ ∈ deltaOneHalfDomain hm :=
        (deltaOneHalfDomain hm).add_mem hd1 ((deltaOneHalfDomain hm).smul_mem I hd2)
      have hsub : (⟨h₁ + I • h₂, hmem⟩ : deltaOneHalfDomain hm) =
          (⟨h₁, hd1⟩ : deltaOneHalfDomain hm) + I • (⟨h₂, hd2⟩ : deltaOneHalfDomain hm) :=
        Subtype.ext (by rw [Submodule.coe_add, Submodule.coe_smul])
      refine ⟨hmem, ?_⟩
      rw [hsub, map_add, map_smul, map_add, map_smulₛₗ, Complex.conj_I, he1, he2, neg_smul, sub_eq_add_neg]
    · rintro ⟨hu, hv⟩
      dsimp only at hu hv; subst hv
      obtain ⟨h₁, hh1, h₂, hh2, heq⟩ := (mem_oneParticleTomitaDomain_iff_mem_deltaOneHalfDomain hm u).mpr hu
      obtain ⟨hd1, he1⟩ := wedgeRealSubspace_le_bwFixedSubspace hm hh1
      obtain ⟨hd2, he2⟩ := wedgeRealSubspace_le_bwFixedSubspace hm hh2
      refine ⟨h₁, hh1, h₂, hh2, heq, ?_⟩
      have hdom_eq : (⟨u, hu⟩ : deltaOneHalfDomain hm) = ⟨h₁, hd1⟩ + I • ⟨h₂, hd2⟩ := Subtype.ext heq
      rw [hdom_eq, map_add, map_smul, map_add, map_smulₛₗ, Complex.conj_I, he1, he2, neg_smul, sub_eq_add_neg]
  refine ⟨hgraph, le_antisymm ?_ ?_⟩
  · refine closure_minimal ?_ (by rw [hgraph]; exact wedgeConj_deltaOneHalf_closed hm)
    rintro ⟨u, v⟩ ⟨h₁, hh1, h₂, hh2, hu, hv⟩
    exact ⟨h₁, Submodule.le_topologicalClosure _ hh1, h₂, Submodule.le_topologicalClosure _ hh2, hu, hv⟩
  · rintro ⟨u, v⟩ ⟨h₁, hh1, h₂, hh2, rfl, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha, hda⟩ := Metric.mem_closure_iff.mp hh1 (ε / 2) (half_pos hε)
    obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.mp hh2 (ε / 2) (half_pos hε)
    refine ⟨(a + I • b, a - I • b), ⟨a, ha, b, hb, rfl, rfl⟩, ?_⟩
    rw [Prod.dist_eq]; refine max_lt ?_ ?_
    · rw [dist_eq_norm, show (h₁ + I • h₂) - (a + I • b) = (h₁ - a) + I • (h₂ - b) by module]
      exact (norm_add_le _ _).trans_lt (by rw [norm_smul, Complex.norm_I, one_mul]; rw [dist_eq_norm] at hda hdb; linarith)
    · rw [dist_eq_norm, show (h₁ - I • h₂) - (a - I • b) = (h₁ - a) - I • (h₂ - b) by module]
      exact (norm_sub_le _ _).trans_lt (by rw [norm_smul, Complex.norm_I, one_mul]; rw [dist_eq_norm] at hda hdb; linarith)

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
