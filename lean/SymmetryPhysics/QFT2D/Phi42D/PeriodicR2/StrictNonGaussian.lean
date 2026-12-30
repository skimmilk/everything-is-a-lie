/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.UniformMoments
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.InfiniteVolumeR2

/-!
# Strict Non-Gaussianity (`u₄ < 0`) of Infinite-Volume `ℝ²` Interacting `φ⁴₂`

Combines the exact continuum torus connected 4-point moment upper bound `torus_u4_le_of_four_moments`
(`Phi42DU4Identity`) with the four volume-uniform (`k`-independent) interacting moment bounds
(`Phi42DUniformMoments`) to prove for EVERY mass `m > 0` and EVERY coupling `lam > 0`:

1. `torus_u4_uniform_neg`: an explicit test function `h₀ = (scaledBumpR2 ε₀).massiveLap m` with
   `torusSchwinger k hm hlam 4 ![h₀, h₀, h₀, h₀] - 3 * (torusSchwinger k hm hlam 2 ![h₀, h₀]) ^ 2 ≤ -12 * lam * bumpL4 * ε₀ ^ (-6 : ℝ) < 0`
   uniformly for all `k ≥ 3`.
2. `phi4R2_connected4_strict_neg`: passing `k_j → ∞` via `tendsto_torusSchwinger_subseq`,
   `∃ h : TestFnR2, phi4R2Schwinger m hm lam hlam 4 ![h, h, h, h] - 3 * (phi4R2Schwinger m hm lam hlam 2 ![h, h]) ^ 2 < 0`.
3. `phi4R2_not_gaussian_any_covariance`: rules out EVERY Gaussian field of ANY covariance
   `G : TestFnR2 → TestFnR2 → ℝ` (not merely the free field of mass `m`).
4. `phi4R2_strict_nonGaussian_master`: packages strict negative `u₄`, exclusion of all Gaussian
   covariances, strict non-triviality (`phi4R2Schwinger2_pos`), and the infinite-volume 2-point
   and 4-point Schwinger–Dyson identities.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Combined `k`-independent error-term coefficient for the connected 4-point upper bound. -/
def u4ErrConst (m lam : ℝ) : ℝ :=
  24 * lam * Real.sqrt (momentConst1 m lam) * (momentConst3 m lam) ^ ((1 : ℝ) / 4) +
  12 * lam * (momentConst2 m lam) ^ ((1 : ℝ) / 4) * (momentConst3 m lam) ^ ((1 : ℝ) / 4) *
    (momentConstH m lam) ^ ((1 : ℝ) / 4) +
  4 * lam * Real.sqrt (momentConst3 m lam) * Real.sqrt (momentConstH m lam)

theorem u4ErrConst_nonneg {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) : 0 ≤ u4ErrConst m lam := by
  have hH := momentConstH_nonneg m lam
  have h1 := momentConst1_nonneg hm lam
  have h2 := momentConst2_nonneg hm lam
  have h3 := momentConst3_nonneg hm lam
  unfold u4ErrConst; positivity

/-- Explicit scale `ε₀(m, lam) ∈ (0, 1]` at which the leading `-24 lam ∫ g_ε⁴` term dominates all
three higher-order error terms uniformly in the torus size `2^k` (`k ≥ 3`). -/
def u4Scale (m lam : ℝ) : ℝ := min 1 (3 * bumpL4 / (u4ErrConst m lam + 1))

theorem u4Scale_pos {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) : 0 < u4Scale m lam := by
  have hE := u4ErrConst_nonneg hm hlam
  have h4 := bumpL4_pos
  exact lt_min zero_lt_one (div_pos (by positivity) (by linarith))

theorem u4Scale_le_one (m lam : ℝ) : u4Scale m lam ≤ 1 := min_le_left _ _

/-- **Volume-Uniform Connected 4-Point Bound on `T²_{2^k}`:**
for every `k ≥ 3`, `m > 0`, `lam > 0`, and `ε ∈ (0, 1]`, letting `h_ε = (scaledBumpR2 ε hε0).massiveLap m`,
`u₄^{(k)}(h_ε) ≤ -4 * lam * (6 * bumpL4 * ε⁻⁶ - u4ErrConst m lam * ε⁻⁹/²)`. -/
theorem torus_u4_le_eps {k : ℕ} (hk3 : 3 ≤ k) {m lam ε : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let h := (scaledBumpR2 ε hε0).massiveLap m
    torusSchwinger k hm hlam 4 ![h, h, h, h] - 3 * (torusSchwinger k hm hlam 2 ![h, h]) ^ 2 ≤
      -4 * lam * (6 * bumpL4 * ε ^ (-(6 : ℝ)) - u4ErrConst m lam * ε ^ (-(9 : ℝ) / 2)) := by
  intro h
  let g := scaledBumpR2 ε hε0
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  have hk4 : 2 * 1 + 2 ≤ 2 ^ k := by have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3; omega
  have hbase := torus_u4_le_of_four_moments hk4 hm hlam g (scaledBumpR2_supportedIn hε0 hε1)
  have hH := torus_moment_phi_massiveLap_le hk3 hm hlam hε0 hε1
  have h1 := torus_moment_phi_cube_le hk3 hm hlam hε0 hε1
  have h2 := torus_moment_quad_sq_le hk3 hm hlam hε0 hε1
  have h3 := torus_moment_cubic_le hk3 hm hlam hε0 hε1
  have hmH := momentConstH_nonneg m lam; have hm1 := momentConst1_nonneg hm lam
  have hm2 := momentConst2_nonneg hm lam; have hm3 := momentConst3_nonneg hm lam
  -- Bound each moment root/quarter-power
  have hH_s : Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ≤ Real.sqrt (momentConstH m lam) * ε ^ (-(4 : ℝ)) := by
    calc Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ)
        ≤ Real.sqrt (momentConstH m lam * ε ^ (-(8 : ℝ))) := Real.sqrt_le_sqrt hH
      _ = Real.sqrt (momentConstH m lam) * Real.sqrt (ε ^ (-(8 : ℝ))) := Real.sqrt_mul hmH _
      _ = Real.sqrt (momentConstH m lam) * ε ^ (-(4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow (ε ^ (-(8 : ℝ))), ← Real.rpow_mul hε0.le]; norm_num
  have hH_q : (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      (momentConstH m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ)) := by
    calc (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)
        ≤ (momentConstH m lam * ε ^ (-(8 : ℝ))) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hH (by norm_num)
      _ = (momentConstH m lam) ^ ((1 : ℝ) / 4) * (ε ^ (-(8 : ℝ))) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow hmH (Real.rpow_nonneg hε0.le _)
      _ = (momentConstH m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_mul hε0.le]; norm_num
  have h1_s : Real.sqrt (∫ ω, (phiTorusFn k hm (g * g * g) ω) ^ 2 ∂μ) ≤
      Real.sqrt (momentConst1 m lam) * ε ^ (-(4 : ℝ) - 1 / 12) := by
    calc Real.sqrt (∫ ω, (phiTorusFn k hm (g * g * g) ω) ^ 2 ∂μ)
        ≤ Real.sqrt (momentConst1 m lam * ε ^ (-(8 : ℝ) - 1 / 6)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (momentConst1 m lam) * Real.sqrt (ε ^ (-(8 : ℝ) - 1 / 6)) := Real.sqrt_mul hm1 _
      _ = Real.sqrt (momentConst1 m lam) * ε ^ (-(4 : ℝ) - 1 / 12) := by
          rw [Real.sqrt_eq_rpow (ε ^ (-(8 : ℝ) - 1 / 6)), ← Real.rpow_mul hε0.le]; norm_num
  have h2_q : (∫ ω, (quadTorusFn k hm (g * g) ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      (momentConst2 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ) - 1 / 6) := by
    calc (∫ ω, (quadTorusFn k hm (g * g) ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)
        ≤ (momentConst2 m lam * ε ^ (-(8 : ℝ) - 2 / 3)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h2 (by norm_num)
      _ = (momentConst2 m lam) ^ ((1 : ℝ) / 4) * (ε ^ (-(8 : ℝ) - 2 / 3)) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow hm2 (Real.rpow_nonneg hε0.le _)
      _ = (momentConst2 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ) - 1 / 6) := by
          rw [← Real.rpow_mul hε0.le]; norm_num
  have h3_s : Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ≤
      Real.sqrt (momentConst3 m lam) * ε ^ (-(1 : ℝ) / 2) := by
    calc Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ)
        ≤ Real.sqrt (momentConst3 m lam * ε ^ (-(1 : ℝ))) := Real.sqrt_le_sqrt h3
      _ = Real.sqrt (momentConst3 m lam) * Real.sqrt (ε ^ (-(1 : ℝ))) := Real.sqrt_mul hm3 _
      _ = Real.sqrt (momentConst3 m lam) * ε ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow (ε ^ (-(1 : ℝ))), ← Real.rpow_mul hε0.le]; norm_num
  have h3_q : (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      (momentConst3 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(1 : ℝ) / 4) := by
    calc (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)
        ≤ (momentConst3 m lam * ε ^ (-(1 : ℝ))) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h3 (by norm_num)
      _ = (momentConst3 m lam) ^ ((1 : ℝ) / 4) * (ε ^ (-(1 : ℝ))) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow hm3 (Real.rpow_nonneg hε0.le _)
      _ = (momentConst3 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(1 : ℝ) / 4) := by
          rw [← Real.rpow_mul hε0.le]; norm_num
  -- Bound the three error terms by `ε ^ (-9/2)` using `0 < ε ≤ 1`
  have he1 : ε ^ (-(4 : ℝ) - 1 / 12) * ε ^ (-(1 : ℝ) / 4) ≤ ε ^ (-(9 : ℝ) / 2) := by
    rw [← Real.rpow_add hε0]; exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
  have he2 : ε ^ (-(2 : ℝ) - 1 / 6) * ε ^ (-(1 : ℝ) / 4) * ε ^ (-(2 : ℝ)) ≤ ε ^ (-(9 : ℝ) / 2) := by
    rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]; exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
  have he3 : ε ^ (-(1 : ℝ) / 2) * ε ^ (-(4 : ℝ)) = ε ^ (-(9 : ℝ) / 2) := by
    rw [← Real.rpow_add hε0]; norm_num
  have ht2 : 24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm (g * g * g) ω) ^ 2 ∂μ) *
      (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      24 * lam * Real.sqrt (momentConst1 m lam) * (momentConst3 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(9 : ℝ) / 2) := by
    have hp := mul_le_mul h1_s h3_q (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 24 * lam)
    calc _ ≤ 24 * lam * (Real.sqrt (momentConst1 m lam) * ε ^ (-(4 : ℝ) - 1 / 12) *
          ((momentConst3 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(1 : ℝ) / 4))) := by simpa only [mul_assoc] using hmul
      _ = 24 * lam * Real.sqrt (momentConst1 m lam) * (momentConst3 m lam) ^ ((1 : ℝ) / 4) *
          (ε ^ (-(4 : ℝ) - 1 / 12) * ε ^ (-(1 : ℝ) / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he1 (by positivity)
  have ht3 : 12 * lam * (∫ ω, (quadTorusFn k hm (g * g) ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) *
      (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) *
      (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      12 * lam * (momentConst2 m lam) ^ ((1 : ℝ) / 4) * (momentConst3 m lam) ^ ((1 : ℝ) / 4) *
        (momentConstH m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(9 : ℝ) / 2) := by
    have hp1 := mul_le_mul h2_q h3_q (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
    have hp2 := mul_le_mul hp1 hH_q (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ 12 * lam)
    calc _ ≤ 12 * lam * (((momentConst2 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ) - 1 / 6)) *
          ((momentConst3 m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(1 : ℝ) / 4)) *
          ((momentConstH m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ)))) := by simpa only [mul_assoc] using hmul
      _ = 12 * lam * (momentConst2 m lam) ^ ((1 : ℝ) / 4) * (momentConst3 m lam) ^ ((1 : ℝ) / 4) *
          (momentConstH m lam) ^ ((1 : ℝ) / 4) * (ε ^ (-(2 : ℝ) - 1 / 6) * ε ^ (-(1 : ℝ) / 4) * ε ^ (-(2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he2 (by positivity)
  have ht5 : 4 * lam * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) *
      Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ≤
      4 * lam * Real.sqrt (momentConst3 m lam) * Real.sqrt (momentConstH m lam) * ε ^ (-(9 : ℝ) / 2) := by
    have hp := mul_le_mul h3_s hH_s (Real.sqrt_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 4 * lam)
    calc _ ≤ 4 * lam * ((Real.sqrt (momentConst3 m lam) * ε ^ (-(1 : ℝ) / 2)) *
          (Real.sqrt (momentConstH m lam) * ε ^ (-(4 : ℝ)))) := by simpa only [mul_assoc] using hmul
      _ = 4 * lam * Real.sqrt (momentConst3 m lam) * Real.sqrt (momentConstH m lam) *
          (ε ^ (-(1 : ℝ) / 2) * ε ^ (-(4 : ℝ))) := by ring
      _ = _ := by rw [he3]
  dsimp only [h, g, μ] at hbase ht2 ht3 ht5 ⊢
  rw [scaledBumpR2_integral_four hε0] at hbase
  refine hbase.trans ?_
  unfold u4ErrConst; nlinarith [ht2, ht3, ht5, hlam]

/-- **Uniform Strict Negativity of `u₄` on Every Dyadic Torus `T²_{2^k}` (`k ≥ 3`):**
for every `m > 0`, `lam > 0`, and `k ≥ 3`, with `h₀ = (scaledBumpR2 (u4Scale m lam) ...).massiveLap m`,
`u₄^{(k)}(h₀) ≤ -12 * lam * bumpL4 * (u4Scale m lam) ^ (-6 : ℝ) < 0`. -/
theorem torus_u4_uniform_neg {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    let ε₀ := u4Scale m lam
    let h₀ := (scaledBumpR2 ε₀ (u4Scale_pos hm hlam)).massiveLap m
    ∀ k : ℕ, 3 ≤ k →
      torusSchwinger k hm hlam 4 ![h₀, h₀, h₀, h₀] - 3 * (torusSchwinger k hm hlam 2 ![h₀, h₀]) ^ 2 ≤
        -12 * lam * bumpL4 * ε₀ ^ (-(6 : ℝ)) := by
  intro ε₀ h₀ k hk3
  have hε0 : 0 < ε₀ := u4Scale_pos hm hlam
  have hε1 : ε₀ ≤ 1 := u4Scale_le_one m lam
  have hE_nn : 0 ≤ u4ErrConst m lam := u4ErrConst_nonneg hm hlam
  have h32 : ε₀ ^ ((3 : ℝ) / 2) ≤ 3 * bumpL4 / (u4ErrConst m lam + 1) := by
    calc ε₀ ^ ((3 : ℝ) / 2) ≤ ε₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
      _ = ε₀ := Real.rpow_one ε₀
      _ ≤ 3 * bumpL4 / (u4ErrConst m lam + 1) := min_le_right _ _
  have herr_le : u4ErrConst m lam * ε₀ ^ (-(9 : ℝ) / 2) ≤ 3 * bumpL4 * ε₀ ^ (-(6 : ℝ)) := by
    have hsplit : ε₀ ^ (-(9 : ℝ) / 2) = ε₀ ^ ((3 : ℝ) / 2) * ε₀ ^ (-(6 : ℝ)) := by
      rw [← Real.rpow_add hε0]; norm_num
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε0.le _)
    calc u4ErrConst m lam * ε₀ ^ ((3 : ℝ) / 2)
        ≤ (u4ErrConst m lam + 1) * (3 * bumpL4 / (u4ErrConst m lam + 1)) :=
          mul_le_mul (by linarith) h32 (Real.rpow_nonneg hε0.le _) (by linarith)
      _ = 3 * bumpL4 := mul_div_cancel₀ _ (by linarith)
  exact (torus_u4_le_eps hk3 hm hlam hε0 hε1).trans (by nlinarith [herr_le, hlam])

/-- **Strict Negativity of the Infinite-Volume `ℝ²` Connected 4-Point Function (`u₄ < 0`):**
for EVERY mass `m > 0` and EVERY coupling `lam > 0`, there exists `h : TestFnR2` such that
`S₄(h, h, h, h) - 3 * S₂(h, h)² < 0`. -/
theorem phi4R2_connected4_strict_neg (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    ∃ h : TestFnR2,
      phi4R2Schwinger m hm lam hlam 4 ![h, h, h, h] -
        3 * (phi4R2Schwinger m hm lam hlam 2 ![h, h]) ^ 2 < 0 := by
  let ε₀ := u4Scale m lam
  have hε0 : 0 < ε₀ := u4Scale_pos hm hlam
  let h₀ := (scaledBumpR2 ε₀ hε0).massiveLap m
  refine ⟨h₀, ?_⟩
  have hlim : Tendsto (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 4 ![h₀, h₀, h₀, h₀] -
      3 * (torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 2 ![h₀, h₀]) ^ 2) atTop
      (nhds (phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] -
        3 * (phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀]) ^ 2)) :=
    (tendsto_torusSchwinger_subseq m hm lam hlam 4 ![h₀, h₀, h₀, h₀]).sub
      (((tendsto_torusSchwinger_subseq m hm lam hlam 2 ![h₀, h₀]).pow 2).const_mul 3)
  have hev : ∀ᶠ j in atTop,
      torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 4 ![h₀, h₀, h₀, h₀] -
        3 * (torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 2 ![h₀, h₀]) ^ 2 ≤
        -12 * lam * bumpL4 * ε₀ ^ (-(6 : ℝ)) :=
    (eventually_ge_atTop 3).mono fun j hj =>
      torus_u4_uniform_neg hm hlam (phi4R2Subseq m hm lam hlam j)
        (hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j))
  have hle := le_of_tendsto hlim hev
  have hneg : -12 * lam * bumpL4 * ε₀ ^ (-(6 : ℝ)) < 0 := by
    have h4 := bumpL4_pos; have hp : 0 < ε₀ ^ (-(6 : ℝ)) := Real.rpow_pos_of_pos hε0 _
    nlinarith [mul_pos (mul_pos hlam h4) hp]
  exact hle.trans_lt hneg

/-- **Exclusion of Every Gaussian Field of Any Covariance (`phi4R2_not_gaussian_any_covariance`):**
for EVERY `m > 0`, EVERY `lam > 0`, and EVERY covariance kernel `G : TestFnR2 → TestFnR2 → ℝ`,
the infinite-volume `ℝ²` interacting `φ⁴₂` Schwinger functions cannot satisfy the Gaussian
2-point/4-point Wick relation `S₂(f, g) = G(f, g)` and `S₄(f, f, f, f) = 3 G(f, f)²`. -/
theorem phi4R2_not_gaussian_any_covariance (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (G : TestFnR2 → TestFnR2 → ℝ) :
    ¬ ((∀ f g : TestFnR2, phi4R2Schwinger m hm lam hlam 2 ![f, g] = G f g) ∧
       (∀ f : TestFnR2, phi4R2Schwinger m hm lam hlam 4 ![f, f, f, f] = 3 * (G f f) ^ 2)) := by
  rintro ⟨h2, h4⟩
  obtain ⟨h, hlt⟩ := phi4R2_connected4_strict_neg m hm lam hlam
  rw [h4 h, h2 h h] at hlt; linarith

/-- **Master Strict Non-Gaussianity Theorem for Infinite-Volume `ℝ²` Interacting `φ⁴₂`:**
for EVERY mass `m > 0` and EVERY coupling `lam > 0`, packages:
1. Strict negative connected 4-point function `u₄(h, h, h, h) < 0` (`phi4R2_connected4_strict_neg`);
2. Exclusion of every Gaussian field of any covariance `G` (`phi4R2_not_gaussian_any_covariance`);
3. Strict non-triviality `0 < S₂(f, f)` for every nonzero `f` (`phi4R2Schwinger2_pos`);
4. Infinite-volume 2-point and 4-point Schwinger–Dyson equations (`phi4R2_schwinger_dyson_2pt`,
   `phi4R2_schwinger_dyson_4pt`). -/
theorem phi4R2_strict_nonGaussian_master (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    (∃ h : TestFnR2,
      phi4R2Schwinger m hm lam hlam 4 ![h, h, h, h] -
        3 * (phi4R2Schwinger m hm lam hlam 2 ![h, h]) ^ 2 < 0) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, phi4R2Schwinger m hm lam hlam 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, phi4R2Schwinger m hm lam hlam 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) ∧
    (∀ f : TestFnR2, (∃ x, f.toFun x ≠ 0) → 0 < phi4R2Schwinger m hm lam hlam 2 ![f, f]) ∧
    (∀ f g : TestFnR2,
      phi4R2Schwinger m hm lam hlam 2 ![f.massiveLap m, g] +
        4 * lam * phi4R2Cubic1 m hm lam hlam f g = TestFnR2.l2Inner f g) ∧
    (∀ f g : TestFnR2,
      phi4R2Schwinger m hm lam hlam 4 ![f.massiveLap m, g, g, g] +
        4 * lam * phi4R2Cubic3 m hm lam hlam f g =
        3 * TestFnR2.l2Inner f g * phi4R2Schwinger m hm lam hlam 2 ![g, g]) :=
  ⟨phi4R2_connected4_strict_neg m hm lam hlam,
   phi4R2_not_gaussian_any_covariance m hm lam hlam,
   fun _ hne => phi4R2Schwinger2_pos m hm lam hlam hne,
   phi4R2_schwinger_dyson_2pt m hm lam hlam,
   phi4R2_schwinger_dyson_4pt m hm lam hlam⟩

end

end SymmetryPhysics.QFT2D.Phi42D
