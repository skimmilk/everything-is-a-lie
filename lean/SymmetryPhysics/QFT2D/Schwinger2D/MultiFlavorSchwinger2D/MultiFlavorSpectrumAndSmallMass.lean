/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorBosonSpectrum

/-!
# Multi-Flavor `QED₂` Fixed-Volume Truncated Flux Expansion & Infinite-Volume Small-Mass Scaling

Establishes fixed-volume mass-expansion derivatives at `m_f = 0` for the truncated flux-sector
model sum and contrasts them with the infinite-volume non-analytic small-mass scaling
`m_f^{(N_f - 1) / (N_f + 1)}` for `N_f ≥ 2`:

1. **Fixed-Volume `m_f = 0` Truncated Flux-Sector Sum & Derivatives
   (`multiFlavorTruncatedFluxPartition`, `multiFlavorCoincidentInstantonCoeff`,
   `multiFlavorOscGreen_le_pointVar`, `twoFlavorSeparatedOsc_le_coincident`,
   `multiFlavorTruncatedFluxPartition_fixedVol_derivs`):**
   analyzes the shortened/truncated flux-sector model sum (`Q = 0` massless flat-connection
   constant plus the leading `m_f^{N_f |Q|}` zero-mode powers in `Q ≠ 0`, NOT the full massive
   partition function `Z_{full}(m_f)`):
   - proves absolute summability over `Q ∈ ℤ` and exact vanishing of the fixed-volume first
     derivative `∂_{m_f}|_0 = 0` for every `N_f ≥ 2`;
   - proves that for this truncated sum, `(Z_trunc(m_f) - Z_trunc(0)) / m_f^{N_f}` tends to the
     coincident-point `Q = ±1` model coefficient `multiFlavorCoincidentInstantonCoeff` (carrying
     `cos θ`), and proves `multiFlavorOscGreen ≤ multiFlavorOscPointVar` so that the
     coincident-point oscillating factor bounds the separated-point `N_f = 2` factor from above.
   - *Scope note:* `multiFlavorTruncatedFluxPartition` omits the `θ`-independent `O(m_f²)` term
     of the `Q = 0` sector (which has the same order as `Q = ±1` at `N_f = 2` and dominates
     `m_f^{N_f}` for `N_f ≥ 3`, so `(Z_full(m_f) - Z_full(0)) / m_f^{N_f}` of the full massive
     partition function has no finite limit for `N_f ≥ 3`). In addition,
     `multiFlavorCoincidentInstantonCoeff` uses the coincident-point oscillating average rather
     than the integral over `N_f` separate points (which is strictly smaller at finite `e · L`
     for `N_f ≥ 2`), serving as a coincident-point model value / upper bound.
2. **Infinite-Volume Non-Analytic Small-Mass Scaling & Order-of-Limits Contrast
   (`wzwMassOpDim`, `massGapScalingExp`, `condensateScalingExp`,
   `not_hasDerivWithinAt_condensate_scaling`, `order_of_limits_small_mass_contrast`):**
   *Input structure:* takes the `SU(N_f)_1` WZW mass-operator scaling dimension
   `Δ(N_f) = 1 - 1 / N_f` and the 2D RG scaling relations (`M_gap ~ m_f^{1 / (2 - Δ)}`,
   `ℰ ~ M_gap²`, `⟨ψ̄ ψ⟩ ~ ∂ℰ / ∂m_f`) as assumed RG scaling inputs (not proved from a
   non-perturbative massive multi-flavor measure construction). From those assumed scaling
   relations, Lean proves the exact algebraic reduction to `N_f / (N_f + 1)` and
   `(N_f - 1) / (N_f + 1)` (`0` at `N_f = 1`, `1 / 3` at `N_f = 2`, `1 / 2` at `N_f = 3`),
   exact dimensional homogeneity, non-differentiability of `m_f ↦ C m_f^{(N_f - 1) / (N_f + 1)}`
   at `m_f = 0⁺` for every `N_f ≥ 2`, and the explicit contrast between the two orders of limits
   (`m_f → 0` at fixed volume vs `L → ∞` first, then `m_f → 0⁺`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Fixed-Volume `m_f = 0` Truncated Flux-Sector Sum (`∂_{m_f}|_0 = 0` for `N_f ≥ 2`) -/

/-- Truncated flux-sector model weight in the `N_f`-flavor theory on `T²(L₁, L₂)` (retaining ONLY
the massless `Q = 0` constant and the leading `m_f^{N_f |Q|}` zero-mode power in `Q ≠ 0`, NOT the
full massive partition function):
- `Q = 0`: massless flat-connection constant `multiFlavorFlatPartitionRect L₁ L₂ Nf` (explicitly
  omitting the `θ`-independent `O(m_f²)` perturbative mass insertion in `Q = 0`);
- `|Q| = 1`: coincident-point `m_f^{N_f}` zero-mode model weight
  `exp(-S_M(1)) m_f^{N_f} (det'_ζ(D_1))^{N_f} multiFlavorOscZeroModeAvg` (an upper-bound
  coincident-point model value rather than the `N_f`-separate-point spatial average);
- `|Q| ≥ 2`: lowest zero-mode power `exp(-S_M(Q)) m_f^{N_f |Q|} (det'_ζ(D_Q))^{N_f}`. -/
def multiFlavorTruncatedFluxWeight (L₁ L₂ e : ℝ) (Nf : ℕ) (m_f : ℝ) (Q : ℤ) : ℝ :=
  if Q = 0 then multiFlavorFlatPartitionRect L₁ L₂ Nf
  else if Q.natAbs = 1 then
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e Q) * m_f ^ Nf *
      (primedDetZeta (L₁ * L₂) Q) ^ Nf * multiFlavorOscZeroModeAvg L₁ L₂ e Nf
  else
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e Q) * m_f ^ (Nf * Q.natAbs) *
      (primedDetZeta (L₁ * L₂) Q) ^ Nf

/-- Fixed-volume truncated flux-sector model sum (`Q = 0` massless constant + `Q ≠ 0` leading
zero-mode powers; NOT the full massive partition function, since the `θ`-independent `O(m_f²)`
term in `Q = 0` is omitted and the `|Q| = 1` factor uses the coincident-point average). -/
def multiFlavorTruncatedFluxPartition (L₁ L₂ e θ : ℝ) (Nf : ℕ) (m_f : ℝ) : ℂ :=
  ∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) *
    (multiFlavorTruncatedFluxWeight L₁ L₂ e Nf m_f Q : ℂ)

/-- Coincident-point `Q = ±1` order-`m_f^{N_f}` model coefficient on `T²(L₁, L₂)`:
`2 cos(θ) exp(-2π² / (e² A)) (√(A / 2))^{N_f} exp(2 N_f² e² K_{N_f})`.
Uses the coincident-point oscillating average `multiFlavorOscZeroModeAvg` rather than the
`N_f`-separate-point spatial integral (which is strictly smaller at finite `e · L` for `N_f ≥ 2`),
hence serves as a coincident-point model value / upper bound. -/
def multiFlavorCoincidentInstantonCoeff (L₁ L₂ e θ : ℝ) (Nf : ℕ) : ℝ :=
  2 * Real.cos θ * Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
    (Real.sqrt (L₁ * L₂ / 2)) ^ Nf * multiFlavorOscZeroModeAvg L₁ L₂ e Nf

/-- **Coincident-Point Upper Bound on the Oscillating Covariance:**
for every `L₁, L₂ > 0`, `e : ℝ`, `Nf : ℕ`, and displacement `d ∈ ℝ²`,
`multiFlavorOscGreen L₁ L₂ e Nf d ≤ multiFlavorOscPointVar L₁ L₂ e Nf`. -/
theorem multiFlavorOscGreen_le_pointVar {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) (d : ℝ × ℝ) :
    multiFlavorOscGreen L₁ L₂ e Nf d ≤ multiFlavorOscPointVar L₁ L₂ e Nf := by
  unfold multiFlavorOscGreen multiFlavorOscPointVar
  refine le_of_tendsto_of_tendsto
    (tendsto_oscGreenTrunc hL₁ hL₂ (multiFlavorEffCoupling e Nf) d)
    (tendsto_oscPointVarTrunc hL₁ hL₂ (multiFlavorEffCoupling e Nf))
    (Eventually.of_forall fun N => ?_)
  unfold oscGreenTrunc oscPointVarTrunc
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (Real.cos_le_one _)

/-- **Coincident-Point Upper Bound for the Separated `N_f = 2` Oscillating Factor:**
at every finite volume `T²(L₁, L₂)` and every displacement `d ∈ ℝ²`, the separated-point `N_f = 2`
oscillating exponential `exp(4 e² (K₂ + G₂(d)))` is bounded above by the coincident-point average
`multiFlavorOscZeroModeAvg L₁ L₂ e 2 = exp(8 e² K₂)`. -/
theorem twoFlavorSeparatedOsc_le_coincident {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (d : ℝ × ℝ) :
    Real.exp (4 * e ^ 2 * (multiFlavorOscPointVar L₁ L₂ e 2 + multiFlavorOscGreen L₁ L₂ e 2 d)) ≤
      multiFlavorOscZeroModeAvg L₁ L₂ e 2 := by
  rw [multiFlavorOscZeroModeAvg_eq_exp hL₁ hL₂ e 2]
  refine Real.exp_le_exp.mpr ?_
  have hle := multiFlavorOscGreen_le_pointVar hL₁ hL₂ e 2 d
  push_cast
  nlinarith [sq_nonneg e]

private lemma norm_multiFlavorTruncatedFluxWeight_ge2_le {L₁ L₂ e M : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (Nf : ℕ) (hM : 0 ≤ M)
    {m_f : ℝ} (hm : |m_f| ≤ M) {Q : ℤ} (hQ : 2 ≤ Q.natAbs) :
    |multiFlavorTruncatedFluxWeight L₁ L₂ e Nf m_f Q| ≤
      Real.exp (-fluxMaxwellActionRect L₁ L₂ e Q) *
        ((M * Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Nf) ^ Q.natAbs := by
  have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
  have hQ1 : Q.natAbs ≠ 1 := by omega
  unfold multiFlavorTruncatedFluxWeight
  rw [if_neg hQ0, if_neg hQ1, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
    abs_of_pos (pow_pos (primedDetZeta_pos (mul_pos hL₁ hL₂) hQ0) Nf), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hdet : primedDetZeta (L₁ * L₂) Q ≤ (Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Q.natAbs := by
    unfold primedDetZeta
    have hq1 : (1 : ℝ) ≤ (Q.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ Q.natAbs by omega)
    have hbase : L₁ * L₂ / (2 * (Q.natAbs : ℝ)) ≤ max (L₁ * L₂ / 2) 1 :=
      (div_le_div_of_nonneg_left (mul_pos hL₁ hL₂).le (by norm_num) (by linarith)).trans (le_max_left _ _)
    have hpos : 0 < L₁ * L₂ / (2 * (Q.natAbs : ℝ)) := div_pos (mul_pos hL₁ hL₂) (by positivity)
    calc (L₁ * L₂ / (2 * (Q.natAbs : ℝ))) ^ ((Q.natAbs : ℝ) / 2)
        ≤ (max (L₁ * L₂ / 2) 1) ^ ((Q.natAbs : ℝ) / 2) := Real.rpow_le_rpow hpos.le hbase (by positivity)
      _ = (Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Q.natAbs := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hdet_pow : (primedDetZeta (L₁ * L₂) Q) ^ Nf ≤
      ((Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Nf) ^ Q.natAbs := by
    rw [← pow_mul, mul_comm Nf Q.natAbs, pow_mul]
    exact pow_le_pow_left₀ (primedDetZeta_pos (mul_pos hL₁ hL₂) hQ0).le hdet Nf
  rw [mul_pow, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg m_f) hm _) hdet_pow
    (pow_nonneg (primedDetZeta_pos (mul_pos hL₁ hL₂) hQ0).le _) (by positivity)

/-- Absolute summability of the truncated flux-sector model sum `multiFlavorTruncatedFluxPartition`
over all `Q ∈ ℤ`. -/
theorem summable_multiFlavorTruncatedFluxPartition_terms {L₁ L₂ e : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (he : e ≠ 0) (Nf : ℕ) (θ m_f : ℝ) :
    Summable (fun Q : ℤ =>
      ‖Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) *
        (multiFlavorTruncatedFluxWeight L₁ L₂ e Nf m_f Q : ℂ)‖) := by
  set c : ℝ := 2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))
  have hc : 0 < c := by dsimp [c]; positivity
  set K : ℝ := (|m_f| * Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Nf
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let S₀ : Finset ℤ := {0, 1, -1}
  have hdom : Summable (fun Q : ℤ =>
      (if Q ∈ S₀ then |multiFlavorTruncatedFluxWeight L₁ L₂ e Nf m_f Q| else 0) +
        Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) :=
    (summable_of_ne_finset_zero (s := S₀) fun Q hQ => if_neg hQ).add
      (summable_instanton_gaussian_mul_pow hc hK)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Q => ?_) hdom
  have hphase : ‖Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * (θ : ℂ) * (Q : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im]
    rw [hre, Real.exp_zero]
  rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hQ : Q ∈ S₀
  · rw [if_pos hQ]; linarith [show 0 ≤ Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs by positivity]
  · rw [if_neg hQ, zero_add]
    have hge2 : 2 ≤ Q.natAbs := by
      have h0 : Q ≠ 0 := fun h => hQ (by simp [S₀, h])
      have h1 : Q ≠ 1 := fun h => hQ (by simp [S₀, h])
      have hm1 : Q ≠ -1 := fun h => hQ (by simp [S₀, h])
      omega
    have hle := norm_multiFlavorTruncatedFluxWeight_ge2_le (e := e) hL₁ hL₂ Nf (abs_nonneg m_f) le_rfl hge2
    have hc_eq : -fluxMaxwellActionRect L₁ L₂ e Q = -c * (Q : ℝ) ^ 2 := by
      dsimp [fluxMaxwellActionRect, c]; ring
    rwa [hc_eq] at hle

/-- Exact order-`m_f^{N_f}` fixed-volume expansion of the truncated flux-sector model sum
`multiFlavorTruncatedFluxPartition` with uniform `O(|m_f|^{2 N_f})` remainder for `|m_f| ≤ 1`. -/
theorem multiFlavorTruncatedFluxPartition_expansion {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (Nf : ℕ) (θ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m_f : ℝ, |m_f| ≤ 1 →
      ‖multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
        ((multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) +
          (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ))‖ ≤
        B * |m_f| ^ (2 * Nf) := by
  set c : ℝ := 2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))
  have hc : 0 < c := by dsimp [c]; positivity
  set K : ℝ := (Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Nf
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum_B : Summable (fun Q : ℤ => Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) :=
    summable_instanton_gaussian_mul_pow hc hK
  refine ⟨∑' Q : ℤ, Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs,
    tsum_nonneg fun _ => by positivity, fun m_f hm => ?_⟩
  let f : ℤ → ℂ := fun Q =>
    Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (multiFlavorTruncatedFluxWeight L₁ L₂ e Nf m_f Q : ℂ)
  let S₀ : Finset ℤ := {0, 1, -1}
  have hsplit : (∑' Q : ℤ, f Q) = (∑ Q ∈ S₀, f Q) + ∑' Q : ℤ, if Q ∈ S₀ then 0 else f Q := by
    have hf_sub : Summable (fun Q : ℤ => if Q ∈ S₀ then 0 else f Q) :=
      (summable_multiFlavorTruncatedFluxPartition_terms hL₁ hL₂ he Nf θ m_f).of_norm_bounded_eventually
        (Eventually.of_forall fun Q => by split_ifs <;> [simp; exact le_rfl])
    have hf_fin : Summable (fun Q : ℤ => if Q ∈ S₀ then f Q else 0) :=
      summable_of_ne_finset_zero (s := S₀) fun Q hQ => if_neg hQ
    have hadd := (hf_fin.tsum_add hf_sub).symm
    have hfun : (fun Q : ℤ => (if Q ∈ S₀ then f Q else 0) + (if Q ∈ S₀ then 0 else f Q)) = f :=
      funext fun Q => by by_cases h : Q ∈ S₀ <;> simp [h]
    rw [hfun] at hadd
    rw [← hadd, tsum_eq_sum (s := S₀) (fun Q hQ => if_neg hQ),
      Finset.sum_congr rfl fun Q hQ => if_pos hQ]
  have hS₀_eval : (∑ Q ∈ S₀, f Q) =
      (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) +
        (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ) := by
    have h01 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
    have h1m : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
    change ∑ Q ∈ insert (0 : ℤ) (insert (1 : ℤ) {-1}), f Q = _
    rw [Finset.sum_insert h01, Finset.sum_insert h1m, Finset.sum_singleton]
    have hf0 : f 0 = (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) := by
      simp [f, multiFlavorTruncatedFluxWeight]
    have hact_neg : fluxMaxwellActionRect L₁ L₂ e (-1) = fluxMaxwellActionRect L₁ L₂ e 1 := by
      unfold fluxMaxwellActionRect; simp
    have hdet1 : primedDetZeta (L₁ * L₂) 1 = Real.sqrt (L₁ * L₂ / 2) := primedDetZeta_one (L₁ * L₂)
    have hf1 : f 1 = Complex.exp (Complex.I * (θ : ℂ)) *
        ((Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) * m_f ^ Nf *
          Real.sqrt (L₁ * L₂ / 2) ^ Nf * multiFlavorOscZeroModeAvg L₁ L₂ e Nf : ℝ) : ℂ) := by
      simp [f, multiFlavorTruncatedFluxWeight, hdet1]
    have hfm1 : f (-1) = Complex.exp (-(Complex.I * (θ : ℂ))) *
        ((Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) * m_f ^ Nf *
          Real.sqrt (L₁ * L₂ / 2) ^ Nf * multiFlavorOscZeroModeAvg L₁ L₂ e Nf : ℝ) : ℂ) := by
      simp only [f, multiFlavorTruncatedFluxWeight, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte,
        Int.cast_neg, Int.cast_one, mul_neg_one, Int.natAbs_neg, Int.natAbs_one, hact_neg,
        primedDetZeta_neg, hdet1]
    rw [hf0, hf1, hfm1]; unfold multiFlavorCoincidentInstantonCoeff; push_cast; rw [Complex.cos]
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
    have he2 : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-(Complex.I * (θ : ℂ))) := by ring_nf
    rw [he1, he2]; ring
  have hsub : multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
      ((multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) +
        (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ)) =
      ∑' Q : ℤ, if Q ∈ S₀ then 0 else f Q := by
    change (∑' Q : ℤ, f Q) - _ = _; rw [hsplit, hS₀_eval, add_sub_cancel_left]
  rw [hsub]
  have hterm_le : ∀ Q : ℤ, ‖if Q ∈ S₀ then 0 else f Q‖ ≤
      |m_f| ^ (2 * Nf) * (Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) := fun Q => by
    split_ifs with hQ
    · rw [norm_zero]; positivity
    · have hQge2 : 2 ≤ Q.natAbs := by
        have h0 : Q ≠ 0 := fun h => hQ (by simp [S₀, h])
        have h1 : Q ≠ 1 := fun h => hQ (by simp [S₀, h])
        have hm1 : Q ≠ -1 := fun h => hQ (by simp [S₀, h])
        omega
      have hphase : ‖Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (Complex.I * (θ : ℂ) * (Q : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.intCast_re, Complex.intCast_im]
        rw [hre, Real.exp_zero]
      dsimp [f]; rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle := norm_multiFlavorTruncatedFluxWeight_ge2_le (e := e) hL₁ hL₂ Nf (abs_nonneg m_f) le_rfl hQge2
      have hc_eq : -fluxMaxwellActionRect L₁ L₂ e Q = -c * (Q : ℝ) ^ 2 := by
        dsimp [fluxMaxwellActionRect, c]; ring
      rw [hc_eq, mul_pow, mul_pow, ← pow_mul] at hle
      have hpow : |m_f| ^ (Nf * Q.natAbs) ≤ |m_f| ^ (2 * Nf) := by
        have hge : 2 * Nf ≤ Nf * Q.natAbs := by rw [mul_comm 2 Nf]; exact Nat.mul_le_mul_left Nf hQge2
        have hsp : Nf * Q.natAbs = 2 * Nf + (Nf * Q.natAbs - 2 * Nf) := by omega
        rw [hsp, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg m_f) _) (pow_le_one₀ (abs_nonneg m_f) hm)
      calc |multiFlavorTruncatedFluxWeight L₁ L₂ e Nf m_f Q|
          ≤ Real.exp (-c * (Q : ℝ) ^ 2) * (|m_f| ^ (Nf * Q.natAbs) * K ^ Q.natAbs) := hle
        _ ≤ Real.exp (-c * (Q : ℝ) ^ 2) * (|m_f| ^ (2 * Nf) * K ^ Q.natAbs) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg hK _)) (Real.exp_pos _).le
        _ = |m_f| ^ (2 * Nf) * (Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) := by ring
  have hsum_norm : Summable (fun Q : ℤ => ‖if Q ∈ S₀ then 0 else f Q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hsum_B.mul_left (|m_f| ^ (2 * Nf)))
  calc ‖∑' Q : ℤ, if Q ∈ S₀ then 0 else f Q‖
      ≤ ∑' Q : ℤ, ‖if Q ∈ S₀ then 0 else f Q‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' Q : ℤ, |m_f| ^ (2 * Nf) * (Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) :=
        hsum_norm.tsum_le_tsum hterm_le (hsum_B.mul_left (|m_f| ^ (2 * Nf)))
    _ = (∑' Q : ℤ, Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) * |m_f| ^ (2 * Nf) := by
        rw [tsum_mul_left, mul_comm]

/-- **Fixed-Volume Mass Derivatives of the Truncated Flux-Sector Sum at `m_f = 0` for `N_f ≥ 2`:**
1. At `m_f = 0`, `multiFlavorTruncatedFluxPartition` equals `multiFlavorFlatPartitionRect`;
2. For EVERY `N_f ≥ 2`, the fixed-volume first derivative at `m_f = 0` vanishes identically
   (`HasDerivAt (fun m_f => Z_trunc(m_f)) 0 0`);
3. For this truncated sum (which omits the `θ`-independent `O(m_f²)` term of `Q = 0`), the
   order-`m_f^{N_f}` instanton ratio `(Z_trunc(m_f) - Z_trunc(0)) / m_f^{N_f}` tends to the
   coincident-point model coefficient `multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf` as
   `m_f → 0`, carrying `cos θ` with opposite signs at `θ = 0` (`> 0`) and `θ = π` (`< 0`). -/
theorem multiFlavorTruncatedFluxPartition_fixedVol_derivs {L₁ L₂ e : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (he : e ≠ 0) {Nf : ℕ} (hNf : 2 ≤ Nf) (θ : ℝ) :
    multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf 0 = (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) ∧
    HasDerivAt (fun m_f : ℝ => multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f) 0 0 ∧
    Tendsto (fun m_f : ℝ =>
        (multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
          multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf 0) / (m_f : ℂ) ^ Nf)
      (𝓝[≠] (0 : ℝ)) (nhds (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ)) ∧
    multiFlavorCoincidentInstantonCoeff L₁ L₂ e Real.pi Nf =
      -multiFlavorCoincidentInstantonCoeff L₁ L₂ e 0 Nf ∧
    0 < multiFlavorCoincidentInstantonCoeff L₁ L₂ e 0 Nf := by
  obtain ⟨B, hB0, hB⟩ := multiFlavorTruncatedFluxPartition_expansion hL₁ hL₂ he Nf θ
  have hZ0 : multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf 0 = (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) := by
    have h0 := hB 0 (by simp)
    rw [abs_zero, zero_pow (by omega : 2 * Nf ≠ 0), mul_zero, Complex.ofReal_zero,
      zero_pow (by omega : Nf ≠ 0), zero_mul, add_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hderiv : HasDerivAt (fun m_f : ℝ => multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f) 0 0 := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set C : ℝ := |multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf| + B + 1
    have hC : 0 < C := by dsimp [C]; positivity
    refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / C), lt_min zero_lt_one (div_pos hc hC), fun m_f hm => ?_⟩
    rw [Real.dist_eq, sub_zero] at hm
    have hm1 : |m_f| ≤ 1 := (lt_of_lt_of_le hm (min_le_left _ _)).le
    have hmc : |m_f| < c / C := lt_of_lt_of_le hm (min_le_right _ _)
    rw [hZ0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    have htri : ‖multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f - (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ)‖ ≤
        |multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf| * |m_f| ^ Nf + B * |m_f| ^ (2 * Nf) := by
      have h1 := norm_add_le
        (multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
          ((multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) +
            (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ)))
        ((m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ))
      have hrew : multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
          ((multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) +
            (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ)) +
          (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ) =
          multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f - (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) := by ring
      rw [hrew, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at h1
      linarith [hB m_f hm1]
    have hp1 : |m_f| ^ Nf ≤ |m_f| ^ 2 := by
      have hsp : Nf = 2 + (Nf - 2) := by omega
      rw [hsp, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg m_f) hm1)
    have hp2 : |m_f| ^ (2 * Nf) ≤ |m_f| ^ 2 := by
      have hsp : 2 * Nf = 2 + (2 * Nf - 2) := by omega
      rw [hsp, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg m_f) hm1)
    calc ‖multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f - (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ)‖
        ≤ |multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf| * |m_f| ^ 2 + B * |m_f| ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hp1 (abs_nonneg (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf)),
            mul_le_mul_of_nonneg_left hp2 hB0]
      _ ≤ C * |m_f| * |m_f| := by dsimp [C]; nlinarith [sq_nonneg |m_f|, abs_nonneg m_f]
      _ ≤ C * (c / C) * |m_f| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmc.le hC.le) (abs_nonneg m_f)
      _ = c * |m_f| := by field_simp [hC.ne']
  have hord : Tendsto (fun m_f : ℝ =>
      (multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
        multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf 0) / (m_f : ℂ) ^ Nf)
      (𝓝[≠] (0 : ℝ)) (nhds (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < min 1 (ε / (B + 1)) := lt_min zero_lt_one (div_pos hε (by linarith))
    refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨min 1 (ε / (B + 1)), hpos, fun m_f hm hm0 => ?_⟩)
    rw [Real.dist_eq, sub_zero] at hm
    have hm_ne : m_f ≠ 0 := Set.mem_compl_singleton_iff.mp hm0
    have hm1 : |m_f| ≤ 1 := (lt_of_lt_of_le hm (min_le_left _ _)).le
    have hme : |m_f| < ε / (B + 1) := lt_of_lt_of_le hm (min_le_right _ _)
    have hmC : (m_f : ℂ) ^ Nf ≠ 0 := pow_ne_zero Nf (Complex.ofReal_ne_zero.mpr hm_ne)
    rw [dist_eq_norm, hZ0]
    have hrew : (multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f - (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ)) /
        (m_f : ℂ) ^ Nf - (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ) =
        (multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
          ((multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) +
            (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ))) / (m_f : ℂ) ^ Nf := by
      field_simp [hmC]; ring
    rw [hrew, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hdiv : B * |m_f| ^ (2 * Nf) / |m_f| ^ Nf = B * |m_f| ^ Nf := by
      rw [two_mul, pow_add]; field_simp [pow_ne_zero Nf (abs_ne_zero.mpr hm_ne)]
    have hpow1 : |m_f| ^ Nf ≤ |m_f| := by
      have hsp : Nf = 1 + (Nf - 1) := by omega
      rw [hsp, pow_add, pow_one]
      exact mul_le_of_le_one_right (abs_nonneg m_f) (pow_le_one₀ (abs_nonneg m_f) hm1)
    calc ‖multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f -
            ((multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) +
              (m_f : ℂ) ^ Nf * (multiFlavorCoincidentInstantonCoeff L₁ L₂ e θ Nf : ℂ))‖ / |m_f| ^ Nf
        ≤ B * |m_f| ^ (2 * Nf) / |m_f| ^ Nf :=
          div_le_div_of_nonneg_right (hB m_f hm1) (pow_nonneg (abs_nonneg m_f) Nf)
      _ = B * |m_f| ^ Nf := hdiv
      _ ≤ B * |m_f| := mul_le_mul_of_nonneg_left hpow1 hB0
      _ ≤ (B + 1) * |m_f| := by nlinarith [abs_nonneg m_f]
      _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hme (by linarith)
      _ = ε := by field_simp [show B + 1 ≠ 0 by linarith]
  have hpi : multiFlavorCoincidentInstantonCoeff L₁ L₂ e Real.pi Nf =
      -multiFlavorCoincidentInstantonCoeff L₁ L₂ e 0 Nf := by
    unfold multiFlavorCoincidentInstantonCoeff; rw [Real.cos_pi, Real.cos_zero]; ring
  have h0_pos : 0 < multiFlavorCoincidentInstantonCoeff L₁ L₂ e 0 Nf := by
    unfold multiFlavorCoincidentInstantonCoeff
    rw [Real.cos_zero]
    have hosc := multiFlavorOscZeroModeAvg_pos hL₁ hL₂ e Nf
    positivity
  exact ⟨hZ0, hderiv, hord, hpi, h0_pos⟩

/-! ### 2. Infinite-Volume Non-Analytic Small-Mass Scaling `m_f^{(N_f - 1) / (N_f + 1)}` & Order of Limits -/

/-- Assumed `SU(N_f)_1` WZW scaling dimension input `Δ(N_f) = 1 - 1 / N_f` of the mass operator
`ψ̄_{L,a} ψ_{R,a}` (matches half the proved large-distance decay exponent `2 (1 - 1 / N_f)` of
`infVolMultiFlavorTwoPtOpp`). -/
def wzwMassOpDim (Nf : ℕ) : ℝ :=
  1 - 1 / (Nf : ℝ)

/-- Mass-gap scaling exponent defined by the assumed 2D RG scaling relation
`M_gap ~ m_f^{1 / (2 - Δ(N_f))}` from the input scaling dimension `Δ(N_f) = 1 - 1 / N_f`. -/
def massGapScalingExp (Nf : ℕ) : ℝ :=
  1 / (2 - wzwMassOpDim Nf)

/-- Vacuum-energy scaling exponent defined by the assumed 2D RG scaling relation
`ℰ ~ M_gap²` (twice `massGapScalingExp Nf`). -/
def vacuumEnergyScalingExp (Nf : ℕ) : ℝ :=
  2 * massGapScalingExp Nf

/-- Condensate scaling exponent defined by the assumed 2D RG scaling relation
`⟨ψ̄ ψ⟩ = -∂ℰ / ∂m_f ~ m_f^{vacuumEnergyScalingExp Nf - 1}` from `Δ(N_f) = 1 - 1 / N_f`. -/
def condensateScalingExp (Nf : ℕ) : ℝ :=
  vacuumEnergyScalingExp Nf - 1

theorem massGapScalingExp_eq {Nf : ℕ} (hNf : 1 ≤ Nf) :
    massGapScalingExp Nf = (Nf : ℝ) / ((Nf : ℝ) + 1) := by
  have hN : (Nf : ℝ) ≠ 0 := by exact_mod_cast (show Nf ≠ 0 by omega)
  unfold massGapScalingExp wzwMassOpDim
  have hden : 2 - (1 - 1 / (Nf : ℝ)) = ((Nf : ℝ) + 1) / (Nf : ℝ) := by field_simp [hN]; ring
  rw [hden, one_div_div]

theorem vacuumEnergyScalingExp_eq {Nf : ℕ} (hNf : 1 ≤ Nf) :
    vacuumEnergyScalingExp Nf = 2 * (Nf : ℝ) / ((Nf : ℝ) + 1) := by
  unfold vacuumEnergyScalingExp; rw [massGapScalingExp_eq hNf]; ring

theorem condensateScalingExp_eq {Nf : ℕ} (hNf : 1 ≤ Nf) :
    condensateScalingExp Nf = ((Nf : ℝ) - 1) / ((Nf : ℝ) + 1) := by
  have hN1 : (Nf : ℝ) + 1 ≠ 0 := by positivity
  unfold condensateScalingExp
  rw [vacuumEnergyScalingExp_eq hNf]
  field_simp [hN1]; ring

/-- Exact special-case exponents (`N_f = 1 ↦ 0`, `N_f = 2 ↦ 1/3`, `N_f = 3 ↦ 1/2`) and exact
dimensional homogeneity `[M_gap] = [m_f]^{N_f/(N_f+1)} [m_γ]^{1/(N_f+1)} = 1`,
`[⟨ψ̄ψ⟩] = [m_f]^{(N_f-1)/(N_f+1)} [m_γ]^{2/(N_f+1)} = 1`. -/
theorem scaling_exponents_values_and_homogeneity {Nf : ℕ} (hNf : 1 ≤ Nf) :
    condensateScalingExp 1 = 0 ∧
    condensateScalingExp 2 = 1 / 3 ∧
    condensateScalingExp 3 = 1 / 2 ∧
    massGapScalingExp 2 = 2 / 3 ∧
    massGapScalingExp Nf + 1 / ((Nf : ℝ) + 1) = 1 ∧
    condensateScalingExp Nf + 2 / ((Nf : ℝ) + 1) = 1 := by
  have hN1 : (Nf : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condensateScalingExp_eq le_rfl]; norm_num
  · rw [condensateScalingExp_eq (by norm_num)]; norm_num
  · rw [condensateScalingExp_eq (by norm_num)]; norm_num
  · rw [massGapScalingExp_eq (by norm_num)]; norm_num
  · rw [massGapScalingExp_eq hNf]; field_simp [hN1]
  · rw [condensateScalingExp_eq hNf]; field_simp [hN1]; ring

theorem condensateScalingExp_mem_Ioo {Nf : ℕ} (hNf : 2 ≤ Nf) :
    0 < condensateScalingExp Nf ∧ condensateScalingExp Nf < 1 := by
  rw [condensateScalingExp_eq (by omega)]
  have h2 : (2 : ℝ) ≤ (Nf : ℝ) := by exact_mod_cast hNf
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- **Non-Analyticity / Infinite Slope at `m_f = 0⁺` for EVERY `N_f ≥ 2`:**
for every `N_f ≥ 2` and `C > 0`, the infinite-volume light-mass scaling law
`m ↦ C * m ^ ((N_f - 1) / (N_f + 1))` has diverging slope `(C m^α - 0) / m → +∞` as `m → 0⁺`,
hence is strictly NOT right-differentiable at `m = 0`. -/
theorem not_hasDerivWithinAt_condensate_scaling {Nf : ℕ} (hNf : 2 ≤ Nf) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun m : ℝ => (C * m ^ condensateScalingExp Nf - 0) / m) (𝓝[>] (0 : ℝ)) atTop ∧
    ∀ L : ℝ, ¬ HasDerivWithinAt (fun m : ℝ => C * m ^ condensateScalingExp Nf) L (Set.Ici 0) 0 := by
  set α : ℝ := condensateScalingExp Nf
  obtain ⟨hα0, hα1⟩ := condensateScalingExp_mem_Ioo hNf
  have hsub_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hblow : Tendsto (fun m : ℝ => (C * m ^ α - 0) / m) (𝓝[>] (0 : ℝ)) atTop := by
    have hinv : Tendsto (fun m : ℝ => m⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hrpow : Tendsto (fun m : ℝ => C * (m⁻¹) ^ (1 - α)) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop hC ((tendsto_rpow_atTop hsub_pos).comp hinv)
    refine hrpow.congr' (eventually_nhdsWithin_of_forall fun m hm => ?_)
    have hm0 : 0 < m := hm
    dsimp only
    rw [sub_zero, Real.inv_rpow hm0.le, ← Real.rpow_neg hm0.le, mul_div_assoc,
      show m ^ α / m = m ^ α * m ^ (-1 : ℝ) by rw [Real.rpow_neg_one, div_eq_mul_inv],
      ← Real.rpow_add hm0]
    congr 2; ring
  refine ⟨hblow, fun L hL => ?_⟩
  have hlimL : Tendsto (fun m : ℝ => (C * m ^ α - 0) / m) (𝓝[>] (0 : ℝ)) (nhds L) := by
    have hsub_s : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) \ {(0 : ℝ)} := fun x hx =>
      ⟨(Set.mem_Ioi.mp hx).le, (Set.mem_Ioi.mp hx).ne'⟩
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hL).mono_left (nhdsWithin_mono 0 hsub_s)
    refine h1.congr' (eventually_nhdsWithin_of_forall fun m _ => ?_)
    have h0r : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα0.ne'
    simp only [slope_def_field, sub_zero]
    rw [h0r, mul_zero, sub_zero]
  exact not_tendsto_nhds_of_tendsto_atTop hblow L hlimL

/-- **Explicit Order-of-Limits Contrast (`N_f ≥ 2`):**
- Order A (`m_f → 0` at fixed torus `T²(L₁, L₂)` first): the truncated flux-sector sum
  `multiFlavorTruncatedFluxPartition` is differentiable at `m_f = 0` with vanishing first
  derivative `∂_{m_f}|_0 = 0`, and the massless single-flavor chiral condensate vanishes
  identically (`= 0`).
- Order B (`L → ∞` first, then `m_f → 0⁺`): under the assumed `SU(N_f)_1` WZW scaling dimension
  `Δ = 1 - 1 / N_f` and 2D RG scaling relations, the condensate scaling exponent reduces to
  `(N_f - 1) / (N_f + 1) ∈ (0, 1)` (`1 / 3` for `N_f = 2`), so `m ↦ C m^{(N_f - 1) / (N_f + 1)}`
  is NOT right-differentiable at `m = 0⁺`. -/
theorem order_of_limits_small_mass_contrast {L₁ L₂ e C : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (hC : 0 < C) {Nf : ℕ} (hNf : 2 ≤ Nf) (θ : ℝ) :
    HasDerivAt (fun m_f : ℝ => multiFlavorTruncatedFluxPartition L₁ L₂ e θ Nf m_f) 0 0 ∧
    multiFlavorSingleChiralCondPlus L₁ L₂ e θ Nf = 0 ∧
    condensateScalingExp Nf = ((Nf : ℝ) - 1) / ((Nf : ℝ) + 1) ∧
    (0 < condensateScalingExp Nf ∧ condensateScalingExp Nf < 1) ∧
    ∀ L : ℝ, ¬ HasDerivWithinAt (fun m : ℝ => C * m ^ condensateScalingExp Nf) L (Set.Ici 0) 0 :=
  ⟨(multiFlavorTruncatedFluxPartition_fixedVol_derivs hL₁ hL₂ he hNf θ).2.1,
    ((multiFlavorSingleChiralCondPlus_dichotomy hL₁ hL₂ e θ).2 Nf hNf).1,
    condensateScalingExp_eq (by omega),
    condensateScalingExp_mem_Ioo hNf,
    (not_hasDerivWithinAt_condensate_scaling hNf hC).2⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
