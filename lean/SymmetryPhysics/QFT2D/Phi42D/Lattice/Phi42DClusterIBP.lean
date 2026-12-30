/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticePhi4UniformBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Lattice Large-Bare-Mass `φ⁴` Regime, Single-Site Variance, and Schwinger–Dyson IBP

Provides the lattice definitions, explicit lattice large-bare-mass / small-hopping regime
`IsSmallHopping2D` (`0 < a`, `0 < lam`, `0 ≤ β`, `4 * β < a`, valid for arbitrary quartic coupling
`lam > 0`), 1D `φ⁴` integration by parts, single-site variance bound `β * σ₂(a, lam) < 1 / 8`, and
finite-volume multi-site Schwinger–Dyson moment and covariance inequalities on arbitrary finite
subsets `Λ : Finset (ℤ × ℤ)`.

Note on physical scaling: in 2D lattice `φ⁴` with lattice spacing `ε`, nearest-neighbor hopping
`β = 1 / 2`, and Wick-renormalized bare mass coefficient `a = 2 + ε² (m² / 2 - 6 λ C_ε)` where
`C_ε ~ log(1 / ε) / (2 π)` diverges as `ε → 0`, the condition `4 * β < a` holds in the lattice
large-bare-mass / small-hopping regime (`m² > 12 λ C_ε` at fixed `ε`) and does not persist to the
`ε → 0` continuum limit for fixed `λ > 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. 2D Lattice Definitions and Small-Hopping Regime -/

/-- Taxicab (`L¹`) graph distance on the 2D integer lattice `ℤ × ℤ`. -/
def l1Dist (u v : ℤ × ℤ) : ℕ :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

/-- Square finite box `[-N, N]² ⊆ ℤ²`. -/
def latticeBox (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- Bond-reflection-symmetric rectangular box `[-N - 1, N] × [-L, L] ⊆ ℤ²`, invariant under
`(t, s) ↦ (-1 - t, s)`. -/
def symmLatticeBox (N L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ) - 1) (N : ℤ)) ×ˢ (Finset.Icc (-(L : ℤ)) (L : ℤ))

/-- Explicit lattice large-bare-mass / small-hopping regime for 2D ferromagnetic lattice `φ⁴`:
`a > 0`, `lam > 0` (arbitrary quartic coupling), `0 ≤ β`, and bare mass condition `4 * β < a`
(equivalently `2a - 8β > 0`). -/
def IsSmallHopping2D (a lam β : ℝ) : Prop :=
  0 < a ∧ 0 < lam ∧ 0 ≤ β ∧ 4 * β < a

/-- Geometric decay ratio `r = 4 * β / a ∈ [0, 1)` in the small-hopping regime. -/
def smallHoppingRatio (a β : ℝ) : ℝ := 4 * β / a

/-- Explicit mass-gap lower bound `μ = -log (4 * β / a) > 0` for `0 < β < a / 4`. -/
def smallHoppingGap (a β : ℝ) : ℝ := -Real.log (4 * β / a)

/-- Single-site `φ⁴` variance `σ₂(a, lam) = ∫ t² dν_{a, lam}(t)`. -/
def phi4SiteVariance (a lam : ℝ) : ℝ :=
  ∫ t : ℝ, t ^ 2 ∂(phi4SiteMeasure a lam)

/-- Finite-volume 2D lattice `φ⁴` moment `⟨x^α⟩_Λ` for `α : ↥Λ → ℕ`. -/
def latMoment (a lam β : ℝ) (Λ : Finset (ℤ × ℤ)) (α : ↥Λ → ℕ) : ℝ :=
  ferroMoment (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1) α

/-- Finite-volume 2D lattice `φ⁴` connected covariance `⟨x^{α + γ}⟩_Λ - ⟨x^α⟩_Λ ⟨x^γ⟩_Λ`. -/
def clusterLatCov (a lam β : ℝ) (Λ : Finset (ℤ × ℤ)) (α γ : ↥Λ → ℕ) : ℝ :=
  latMoment a lam β Λ (α + γ) - latMoment a lam β Λ α * latMoment a lam β Λ γ

theorem l1Dist_self (u : ℤ × ℤ) : l1Dist u u = 0 := by simp [l1Dist]
theorem l1Dist_symm (u v : ℤ × ℤ) : l1Dist u v = l1Dist v u := by
  unfold l1Dist; rw [← Int.natAbs_neg (u.1 - v.1), ← Int.natAbs_neg (u.2 - v.2), neg_sub, neg_sub]
theorem l1Dist_eq_zero_iff (u v : ℤ × ℤ) : l1Dist u v = 0 ↔ u = v := by
  constructor
  · intro h; unfold l1Dist at h
    exact Prod.ext (sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega)))
      (sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega)))
  · rintro rfl; exact l1Dist_self u
theorem nnCoupling_eq_ite_l1Dist (β : ℝ) (u v : ℤ × ℤ) :
    nnCoupling β u v = if l1Dist u v = 1 then β else 0 := by
  unfold nnCoupling l1Dist
  have hiff : |u.1 - v.1| + |u.2 - v.2| = 1 ↔ (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 := by
    rw [← Int.natCast_natAbs (u.1 - v.1), ← Int.natCast_natAbs (u.2 - v.2)]; omega
  by_cases h : |u.1 - v.1| + |u.2 - v.2| = 1
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]
theorem smallHoppingRatio_nonneg {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    0 ≤ smallHoppingRatio a β := div_nonneg (by linarith [h.2.2.1]) h.1.le
theorem smallHoppingRatio_lt_one {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    smallHoppingRatio a β < 1 := (div_lt_one h.1).mpr h.2.2.2
theorem smallHoppingGap_pos {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (hβ : 0 < β) :
    0 < smallHoppingGap a β := by
  unfold smallHoppingGap
  linarith [Real.log_neg (div_pos (by linarith : 0 < 4 * β) h.1) ((div_lt_one h.1).mpr h.2.2.2)]
theorem smallHoppingRatio_pow_eq_exp {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (hβ : 0 < β) (d : ℕ) :
    (smallHoppingRatio a β) ^ d = Real.exp (-smallHoppingGap a β * (d : ℝ)) := by
  unfold smallHoppingRatio smallHoppingGap
  rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (div_pos (by linarith) h.1)]

/-! ### 2. 1D `φ⁴` Integration by Parts and Single-Site Variance Bound -/

private lemma abs_pow_mul_exp_quartic_linear_le {lam : ℝ} (hlam : 0 < lam) (a h : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      |t ^ k * Real.exp (-lam * t ^ 4 - a * t ^ 2 + h * t)| ≤ C * Real.exp (-(t ^ 2)) := by
  obtain ⟨C₀, hC₀, hC₀bd⟩ := abs_pow_le_const_mul_exp_sq (show (0 : ℝ) < 1 by norm_num) k
  let b : ℝ := |a| + |h| + 2
  let M : ℝ := b ^ 2 / (4 * lam) + |h|
  refine ⟨C₀ * Real.exp M, by positivity, fun t => ?_⟩
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hht : h * t ≤ |h| * t ^ 2 + |h| := by
    have h1 : |t| ≤ t ^ 2 + 1 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    calc h * t ≤ |h * t| := le_abs_self _
      _ = |h| * |t| := abs_mul h t
      _ ≤ |h| * (t ^ 2 + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg h)
      _ = |h| * t ^ 2 + |h| := by ring
  have hat : -a * t ^ 2 ≤ |a| * t ^ 2 := by nlinarith [neg_le_abs a, sq_nonneg t]
  have hsq : 0 ≤ lam * (t ^ 2 - b / (2 * lam)) ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  have hexp : lam * (t ^ 2 - b / (2 * lam)) ^ 2 = lam * t ^ 4 - b * t ^ 2 + b ^ 2 / (4 * lam) := by
    field_simp [hlam.ne']; ring
  calc |t| ^ k * Real.exp (-lam * t ^ 4 - a * t ^ 2 + h * t)
      ≤ (C₀ * Real.exp (1 * t ^ 2)) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + h * t) :=
        mul_le_mul_of_nonneg_right (hC₀bd t) (Real.exp_pos _).le
    _ = C₀ * Real.exp (1 * t ^ 2 + (-lam * t ^ 4 - a * t ^ 2 + h * t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ C₀ * Real.exp (M + -(t ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [b, M] at *; linarith)) hC₀
    _ = C₀ * Real.exp M * Real.exp (-(t ^ 2)) := by rw [Real.exp_add, mul_assoc]

private lemma integrable_pow_mul_exp_quartic_linear {lam : ℝ} (hlam : 0 < lam) (a h : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-lam * t ^ 4 - a * t ^ 2 + h * t)) volume := by
  obtain ⟨C, _, hC⟩ := abs_pow_mul_exp_quartic_linear_le hlam a h k
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul C).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs, one_mul] using hC t)

private lemma tendsto_pow_mul_exp_quartic_linear_zero {lam : ℝ} (hlam : 0 < lam) (a h : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-lam * t ^ 4 - a * t ^ 2 + h * t)) atTop (nhds 0) ∧
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-lam * t ^ 4 - a * t ^ 2 + h * t)) atBot (nhds 0) := by
  obtain ⟨C, _, hC⟩ := abs_pow_mul_exp_quartic_linear_le hlam a h k
  have hsq_top : Tendsto (fun t : ℝ => -(t ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hsq_bot : Tendsto (fun t : ℝ => -(t ^ 2)) atBot atBot := by
    have : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
      have h1 : (fun t : ℝ => t ^ 2) = (fun s : ℝ => s ^ 2) ∘ Neg.neg := funext fun t => by simp
      rw [h1]; exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    exact tendsto_neg_atTop_atBot.comp this
  have hexp_top : Tendsto (fun t : ℝ => C * Real.exp (-(t ^ 2))) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hsq_top).const_mul C
  have hexp_bot : Tendsto (fun t : ℝ => C * Real.exp (-(t ^ 2))) atBot (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hsq_bot).const_mul C
  exact ⟨squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using hC t) hexp_top,
    squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using hC t) hexp_bot⟩

/-- **1D `φ⁴` Integration-by-Parts Identity (`phi4_1d_ibp`):**
for `lam > 0`, any `a, h : ℝ`, and any exponent `k : ℕ`,
`2 a ∫ t^{k+1} ρ(t) + 4 lam ∫ t^{k+3} ρ(t) = k ∫ t^{k-1} ρ(t) + h ∫ t^k ρ(t)`,
where `ρ(t) = exp(-lam * t⁴ - a * t² + h * t)`. -/
theorem phi4_1d_ibp {lam : ℝ} (hlam : 0 < lam) (a h : ℝ) (k : ℕ) :
    let ρ : ℝ → ℝ := fun t => Real.exp (-lam * t ^ 4 - a * t ^ 2 + h * t)
    2 * a * (∫ t : ℝ, t ^ (k + 1) * ρ t) + 4 * lam * (∫ t : ℝ, t ^ (k + 3) * ρ t) =
      (if k = 0 then 0 else (k : ℝ) * (∫ t : ℝ, t ^ (k - 1) * ρ t)) +
        h * (∫ t : ℝ, t ^ k * ρ t) := by
  intro ρ
  let dTerm : ℝ → ℝ := fun t => (if k = 0 then 0 else (k : ℝ) * t ^ (k - 1)) * ρ t
  let hTerm : ℝ → ℝ := fun t => h * (t ^ k * ρ t)
  let aTerm : ℝ → ℝ := fun t => 2 * a * (t ^ (k + 1) * ρ t)
  let lTerm : ℝ → ℝ := fun t => 4 * lam * (t ^ (k + 3) * ρ t)
  let F' : ℝ → ℝ := fun t => dTerm t + hTerm t - aTerm t - lTerm t
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => s ^ k * ρ s) (F' t) t := fun t => by
    have hρ : HasDerivAt ρ ((-4 * lam * t ^ 3 - 2 * a * t + h) * ρ t) t := by
      have hp : HasDerivAt (fun s : ℝ => -lam * s ^ 4 - a * s ^ 2 + h * s)
          (-4 * lam * t ^ 3 - 2 * a * t + h) t := by
        have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact (((h4.const_mul (-lam)).sub (h2.const_mul a)).add ((hasDerivAt_id t).const_mul h)).congr_deriv (by ring)
      simpa only [mul_comm] using hp.exp
    have hpow : HasDerivAt (fun s : ℝ => s ^ k)
        (if k = 0 then 0 else (k : ℝ) * t ^ (k - 1)) t := by
      cases k with
      | zero => simpa using hasDerivAt_const t (1 : ℝ)
      | succ m => simpa using hasDerivAt_pow (m + 1) t
    exact (hpow.mul hρ).congr_deriv (by dsimp only [F', dTerm, hTerm, aTerm, lTerm]; ring)
  have hint_k : ∀ n : ℕ, Integrable (fun t : ℝ => t ^ n * ρ t) volume :=
    integrable_pow_mul_exp_quartic_linear hlam a h
  have hint_d : Integrable dTerm volume := by
    dsimp only [dTerm]; by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, mul_assoc]; exact (hint_k (k - 1)).const_mul _
  have hint_h : Integrable hTerm volume := (hint_k k).const_mul h
  have hint_a : Integrable aTerm volume := (hint_k (k + 1)).const_mul (2 * a)
  have hint_l : Integrable lTerm volume := (hint_k (k + 3)).const_mul (4 * lam)
  have hF'_int : Integrable F' volume := ((hint_d.add hint_h).sub hint_a).sub hint_l
  have hlim := tendsto_pow_mul_exp_quartic_linear_zero hlam a h k
  have hftc : ∫ t : ℝ, F' t = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hF'_int hlim.2 hlim.1
  have hsplit : ∫ t : ℝ, F' t = (∫ t, dTerm t) + (∫ t, hTerm t) - (∫ t, aTerm t) - (∫ t, lTerm t) := by
    have h1 := integral_sub ((hint_d.add hint_h).sub hint_a) hint_l
    have h2 := integral_sub (hint_d.add hint_h) hint_a
    have h3 := integral_add hint_d hint_h
    simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3
    change ∫ t, (dTerm t + hTerm t - aTerm t) - lTerm t = _; rw [h1, h2, h3]
  have hd_eq : ∫ t : ℝ, dTerm t = if k = 0 then 0 else (k : ℝ) * ∫ t : ℝ, t ^ (k - 1) * ρ t := by
    dsimp only [dTerm]; by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, mul_assoc, integral_const_mul]
  have hh_eq : ∫ t : ℝ, hTerm t = h * ∫ t : ℝ, t ^ k * ρ t := integral_const_mul h _
  have ha_eq : ∫ t : ℝ, aTerm t = 2 * a * ∫ t : ℝ, t ^ (k + 1) * ρ t := integral_const_mul (2 * a) _
  have hl_eq : ∫ t : ℝ, lTerm t = 4 * lam * ∫ t : ℝ, t ^ (k + 3) * ρ t := integral_const_mul (4 * lam) _
  linarith

/-- Single-site `φ⁴` Schwinger–Dyson identity: `2 a σ₂ + 4 lam ⟨t⁴⟩ = 1`. -/
theorem phi4SiteVariance_ibp (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    2 * a * phi4SiteVariance a lam + 4 * lam * (∫ t : ℝ, t ^ 4 ∂(phi4SiteMeasure a lam)) = 1 := by
  have h1 := phi4_1d_ibp hlam a 0 1
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, zero_mul,
    add_zero] at h1
  have h1' : 2 * a * (∫ t : ℝ, t ^ 2 * phi4SiteDensity a lam t) +
      4 * lam * (∫ t : ℝ, t ^ 4 * phi4SiteDensity a lam t) = phi4SitePartition a lam := by
    simpa only [phi4SiteDensity, phi4SitePartition, show (1 : ℕ) + 1 = 2 by rfl,
      show (1 : ℕ) + 3 = 4 by rfl] using h1
  have hZpos : 0 < phi4SitePartition a lam := phi4SitePartition_pos a hlam
  rw [phi4SiteVariance, integral_phi4SiteMeasure_eq a hlam, integral_phi4SiteMeasure_eq a hlam,
    integral_congr_ae (Eventually.of_forall fun t => mul_comm (phi4SiteDensity a lam t) (t ^ 2)),
    integral_congr_ae (Eventually.of_forall fun t => mul_comm (phi4SiteDensity a lam t) (t ^ 4))]
  calc 2 * a * ((phi4SitePartition a lam)⁻¹ * ∫ t, t ^ 2 * phi4SiteDensity a lam t) +
        4 * lam * ((phi4SitePartition a lam)⁻¹ * ∫ t, t ^ 4 * phi4SiteDensity a lam t)
      = (phi4SitePartition a lam)⁻¹ *
          (2 * a * (∫ t, t ^ 2 * phi4SiteDensity a lam t) +
           4 * lam * (∫ t, t ^ 4 * phi4SiteDensity a lam t)) := by ring
    _ = (phi4SitePartition a lam)⁻¹ * phi4SitePartition a lam := by rw [h1']
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

/-- Strict positivity of every even moment `∫ t^(2m) dν_{a, lam}(t) > 0`. -/
theorem phi4SiteMeasure_integral_even_pow_pos (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    0 < ∫ t : ℝ, t ^ (2 * m) ∂(phi4SiteMeasure a lam) := by
  have hint : Integrable (fun t : ℝ => t ^ (2 * m)) (phi4SiteMeasure a lam) :=
    integrable_pow_of_integrable_exp_sq zero_lt_one (phi4SiteMeasure_integrable_exp_sq a hlam 1) _
  rw [integral_pos_iff_support_of_nonneg (fun t => by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) m) hint]
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Function.support (fun t : ℝ => t ^ (2 * m)) := fun t ht =>
    (pow_pos (by linarith [ht.1]) _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [phi4SiteMeasure, Measure.smul_apply, withDensity_apply _ measurableSet_Icc, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (phi4SitePartition_pos a hlam))).ne' ?_
  let c : ℝ := Real.exp (-lam * 16 - |a| * 4)
  have hle : ∀ t ∈ Set.Icc (1 : ℝ) 2, ENNReal.ofReal c ≤ ENNReal.ofReal (phi4SiteDensity a lam t) :=
    fun t ht => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 ≤ 16 := by
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ ≤ 4 ^ 2 := by nlinarith [sq_nonneg t]
          _ = 16 := by norm_num
      have ha : -|a| * 4 ≤ -a * t ^ 2 := by nlinarith [neg_le_neg (le_abs_self a), sq_nonneg t, abs_nonneg a]
      nlinarith))
  have hconst : ENNReal.ofReal c * volume (Set.Icc (1 : ℝ) 2) ≤
      ∫⁻ t in Set.Icc (1 : ℝ) 2, ENNReal.ofReal (phi4SiteDensity a lam t) := by
    calc ENNReal.ofReal c * volume (Set.Icc (1 : ℝ) 2)
        = ∫⁻ _t in Set.Icc (1 : ℝ) 2, ENNReal.ofReal c := by rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hle
  have hpos : 0 < ENNReal.ofReal c * volume (Set.Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact (hpos.trans_le hconst).ne'

/-- **Single-Site Variance Bound (`phi4SiteVariance_lt`):**
for `a > 0` and `lam > 0`, `0 < phi4SiteVariance a lam < (2 * a)⁻¹`. -/
theorem phi4SiteVariance_lt {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    0 < phi4SiteVariance a lam ∧ phi4SiteVariance a lam < (2 * a)⁻¹ := by
  have h2pos : 0 < phi4SiteVariance a lam := phi4SiteMeasure_integral_even_pow_pos a hlam 1
  have h4pos : 0 < ∫ t : ℝ, t ^ 4 ∂(phi4SiteMeasure a lam) :=
    phi4SiteMeasure_integral_even_pow_pos a hlam 2
  have hibp := phi4SiteVariance_ibp a hlam
  refine ⟨h2pos, ?_⟩
  rw [← one_div, lt_div_iff₀ (by linarith : 0 < 2 * a)]
  nlinarith

/-- In the small-hopping regime `IsSmallHopping2D a lam β`, `β * σ₂(a, lam) < 1 / 8`. -/
theorem isSmallHopping2D_beta_mul_var_lt {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    β * phi4SiteVariance a lam < 1 / 8 := by
  obtain ⟨_, hvar⟩ := phi4SiteVariance_lt h.1 h.2.1
  rcases h.2.2.1.eq_or_lt with rfl | hβ
  · norm_num
  · calc β * phi4SiteVariance a lam
        < β * (2 * a)⁻¹ := mul_lt_mul_of_pos_left hvar hβ
      _ = β / (2 * a) := by rw [div_eq_mul_inv]
      _ < 1 / 8 := by rw [div_lt_div_iff₀ (by linarith [h.1]) (by norm_num)]; linarith [h.2.2.2]

/-! ### 3. Multi-Site Lattice `φ⁴` Schwinger–Dyson IBP Identities -/

private lemma pairEnergy_split_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ι → ι → ℝ} (hSymm : ∀ u v, J u v = J v u) (hDiag : ∀ u, J u u = 0)
    (i : ι) (x : ι → ℝ) :
    pairEnergy J x = (2 * ∑ j : {j : ι // j ≠ i}, J i j.1 * x j.1) * x i +
      ∑ u : {u : ι // u ≠ i}, ∑ v : {v : ι // v ≠ i}, J u.1 v.1 * x u.1 * x v.1 := by
  unfold pairEnergy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsub_ne : ∀ f : ι → ℝ, ∑ j ∈ Finset.univ.erase i, f j = ∑ j : {j : ι // j ≠ i}, f j.1 :=
    fun f => Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp) f
  have hrow : ∑ j : ι, J i j * x i * x j = (∑ j : {j : ι // j ≠ i}, J i j.1 * x j.1) * x i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hDiag i, zero_mul, zero_mul, zero_add,
      hsub_ne, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrest : ∑ u ∈ Finset.univ.erase i, ∑ v : ι, J u v * x u * x v =
      (∑ j : {j : ι // j ≠ i}, J i j.1 * x j.1) * x i +
      ∑ u : {u : ι // u ≠ i}, ∑ v : {v : ι // v ≠ i}, J u.1 v.1 * x u.1 * x v.1 := by
    have hsplit : ∀ u ∈ Finset.univ.erase i, ∑ v : ι, J u v * x u * x v =
        J i u * x u * x i + ∑ v ∈ Finset.univ.erase i, J u v * x u * x v := fun u _ => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hSymm u i]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsub_ne, hsub_ne, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun u _ => hsub_ne _
  rw [hrow, hrest]; ring

/-- **Multi-Site Lattice `φ⁴` Schwinger–Dyson IBP Identity (`phi4_lattice_ibp_moment`):**
for any finite `Λ ⊆ ℤ²`, `lam > 0`, `a, β : ℝ`, `i : ↥Λ`, and multi-index `α : ↥Λ → ℕ`:
`2 a ⟨x_i x^α⟩ + 4 lam ⟨x_i³ x^α⟩ = α_i ⟨x^{α - δ_i}⟩ + 2 β ∑_{k ~ i} ⟨x_k x^α⟩`. -/
theorem phi4_lattice_ibp_moment (Λ : Finset (ℤ × ℤ)) (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    (i : ↥Λ) (α : ↥Λ → ℕ) :
    2 * a * latMoment a lam β Λ (α + Pi.single i 1) +
      4 * lam * latMoment a lam β Λ (α + Pi.single i 3) =
      (if α i = 0 then 0 else (α i : ℝ) * latMoment a lam β Λ (Function.update α i (α i - 1))) +
        2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
          latMoment a lam β Λ (α + Pi.single k 1) := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  have hν_int : FerroIntegrable (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1) :=
    ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥Λ => ℝ) (fun j : ↥Λ => j = i)
  let e2 := (MeasurableEquiv.piUnique (fun _ : {j : ↥Λ // j = i} => ℝ)).prodCongr
    (MeasurableEquiv.refl ({j : ↥Λ // j ≠ i} → ℝ))
  let e : (↥Λ → ℝ) ≃ᵐ ℝ × ({j : ↥Λ // j ≠ i} → ℝ) := e1.trans e2
  have hmp : MeasurePreserving e (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)
      ((phi4SiteMeasure a lam).prod (Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam)) := by
    have h1 : MeasurePreserving e1 (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)
        ((Measure.pi fun _ : {j : ↥Λ // j = i} => phi4SiteMeasure a lam).prod
          (Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam)) := by
      convert measurePreserving_piEquivPiSubtypeProd (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun j : ↥Λ => j = i)
    have h2 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {j : ↥Λ // j = i} => ℝ))
        (Measure.pi fun _ : {j : ↥Λ // j = i} => phi4SiteMeasure a lam) (phi4SiteMeasure a lam) :=
      measurePreserving_piUnique (fun _ : {j : ↥Λ // j = i} => phi4SiteMeasure a lam)
    exact (h2.prod (MeasurePreserving.id _)).comp h1
  have he_symm_eq : ∀ (t : ℝ) (y : {j : ↥Λ // j ≠ i} → ℝ) (j : ↥Λ),
      e.symm (t, y) j = if h : j = i then t else y ⟨j, h⟩ := fun t y j => by
    change e1.symm (e2.symm (t, y)) j = _
    have h2_1 : (e2.symm (t, y)).1 = fun _ => t := rfl
    have h2_2 : (e2.symm (t, y)).2 = y := rfl
    by_cases h : j = i
    · subst h; simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, h2_1]
    · simp [e1, h, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, h2_2]
  let hField : ({j : ↥Λ // j ≠ i} → ℝ) → ℝ :=
    fun y => 2 * ∑ j : {j : ↥Λ // j ≠ i}, nnCoupling β i.1 j.1.1 * y j
  let Erest : ({j : ↥Λ // j ≠ i} → ℝ) → ℝ :=
    fun y => ∑ u : {u : ↥Λ // u ≠ i}, ∑ v : {v : ↥Λ // v ≠ i}, nnCoupling β u.1.1 v.1.1 * y u * y v
  let Mrest : ({j : ↥Λ // j ≠ i} → ℝ) → ℝ := fun y => ∏ j : {j : ↥Λ // j ≠ i}, (y j) ^ (α j.1)
  have hE_symm : ∀ (t : ℝ) (y : {j : ↥Λ // j ≠ i} → ℝ),
      pairEnergy (fun u v : ↥Λ => nnCoupling β u.1 v.1) (e.symm (t, y)) = hField y * t + Erest y := fun t y => by
    rw [pairEnergy_split_at (fun u v => nnCoupling_symm β u.1 v.1) (fun u => nnCoupling_self β u.1) i]
    have hi : e.symm (t, y) i = t := by simp [he_symm_eq]
    have hne : ∀ j : {j : ↥Λ // j ≠ i}, e.symm (t, y) j.1 = y j := fun j => by simp [he_symm_eq, j.2]
    simp_rw [hi, hne]; rfl
  have hM_symm : ∀ (γ : ↥Λ → ℕ) (t : ℝ) (y : {j : ↥Λ // j ≠ i} → ℝ),
      monomial γ (e.symm (t, y)) = t ^ (γ i) * ∏ j : {j : ↥Λ // j ≠ i}, (y j) ^ (γ j.1) := fun γ t y => by
    unfold monomial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he_symm_eq, dif_pos rfl]
    congr 1
    rw [Finset.prod_subtype (p := fun j : ↥Λ => j ≠ i) (Finset.univ.erase i) (fun j => by simp)]
    exact Finset.prod_congr rfl fun j _ => by rw [he_symm_eq, dif_neg j.2]
  have hM_inner : ∀ (γ : ↥Λ → ℕ) (y : {j : ↥Λ // j ≠ i} → ℝ),
      ∫ t : ℝ, monomial γ (e.symm (t, y)) * ferroWeight (fun u v : ↥Λ => nnCoupling β u.1 v.1) (e.symm (t, y))
        ∂(phi4SiteMeasure a lam) =
        ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * ∏ j : {j : ↥Λ // j ≠ i}, (y j) ^ (γ j.1)) *
          (∫ t : ℝ, t ^ (γ i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t)) := fun γ y => by
    rw [integral_phi4SiteMeasure_eq a hlam]
    have hrew : (fun t : ℝ => phi4SiteDensity a lam t *
        (monomial γ (e.symm (t, y)) * ferroWeight (fun u v : ↥Λ => nnCoupling β u.1 v.1) (e.symm (t, y)))) =
        fun t => (Real.exp (Erest y) * ∏ j : {j : ↥Λ // j ≠ i}, (y j) ^ (γ j.1)) *
          (t ^ (γ i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t)) := funext fun t => by
      rw [hM_symm, ferroWeight, hE_symm, phi4SiteDensity, Real.exp_add, Real.exp_add]; ring
    rw [hrew, integral_const_mul]; ring
  have hM_prod_int : ∀ γ : ↥Λ → ℕ, Integrable (fun p : ℝ × ({j : ↥Λ // j ≠ i} → ℝ) =>
      monomial γ (e.symm p) * ferroWeight (fun u v : ↥Λ => nnCoupling β u.1 v.1) (e.symm p))
      ((phi4SiteMeasure a lam).prod (Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam)) := fun γ =>
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_monomial_mul_ferroWeight hν_int γ)
  have hUnnorm_eq : ∀ (γ : ↥Λ → ℕ),
      ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1) (monomial γ) =
        ∫ y : {j : ↥Λ // j ≠ i} → ℝ,
          ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) *
            ∏ j : {j : ↥Λ // j ≠ i}, (y j) ^ (γ j.1)) *
          (∫ t : ℝ, t ^ (γ i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t))
          ∂(Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam) := fun γ => by
    unfold ferroUnnormExpect
    rw [← hmp.symm.integral_comp', integral_prod_symm _ (hM_prod_int γ)]
    exact integral_congr_ae (Eventually.of_forall (hM_inner γ))
  have hint_y : ∀ (γ : ↥Λ → ℕ), Integrable (fun y : {j : ↥Λ // j ≠ i} → ℝ =>
      ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * ∏ j : {j : ↥Λ // j ≠ i}, (y j) ^ (γ j.1)) *
      (∫ t : ℝ, t ^ (γ i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t)))
      (Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam) := fun γ =>
    (hM_prod_int γ).integral_prod_right.congr (Eventually.of_forall (hM_inner γ))
  let gField : (↥Λ → ℝ) → ℝ := fun x =>
    (2 * ∑ j : {j : ↥Λ // j ≠ i}, nnCoupling β i.1 j.1.1 * x j.1) *
      (monomial α x * ferroWeight (fun u v : ↥Λ => nnCoupling β u.1 v.1) x)
  have hgField_eq : gField = fun x => 2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
      (monomial (α + Pi.single k 1) x * ferroWeight (fun u v : ↥Λ => nnCoupling β u.1 v.1) x) := funext fun x => by
    dsimp only [gField]
    have h1 : ∑ j : {j : ↥Λ // j ≠ i}, nnCoupling β i.1 j.1.1 * x j.1 =
        β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), x k := by
      have hsub : ∑ j ∈ Finset.univ.erase i, nnCoupling β i.1 j.1 * x j =
          ∑ j : {j : ↥Λ // j ≠ i}, nnCoupling β i.1 j.1.1 * x j.1 :=
        Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp) _
      rw [← hsub]
      have h0 : nnCoupling β i.1 i.1 * x i = 0 := by simp [nnCoupling_self]
      have htot := Finset.add_sum_erase Finset.univ (fun j : ↥Λ => nnCoupling β i.1 j.1 * x j) (Finset.mem_univ i)
      rw [h0, zero_add] at htot
      rw [htot, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by rw [nnCoupling_eq_ite_l1Dist]; split_ifs <;> ring
    rw [h1, show 2 * (β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), x k) *
        (monomial α x * ferroWeight (fun u v : ↥Λ => nnCoupling β u.1 v.1) x) =
        2 * β * ((∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), x k) *
          (monomial α x * ferroWeight (fun u v : ↥Λ => nnCoupling β u.1 v.1) x)) by ring,
      Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [monomial_add, monomial_single_one]; ring
  have hgField_int : Integrable gField (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) := by
    rw [hgField_eq]
    exact (integrable_finsetSum _ fun k _ => integrable_monomial_mul_ferroWeight hν_int _).const_mul _
  have hgp_int : Integrable (fun p : ℝ × ({j : ↥Λ // j ≠ i} → ℝ) => gField (e.symm p))
      ((phi4SiteMeasure a lam).prod (Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam)) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hgField_int
  have hgp_inner : ∀ y : {j : ↥Λ // j ≠ i} → ℝ,
      ∫ t : ℝ, gField (e.symm (t, y)) ∂(phi4SiteMeasure a lam) =
        ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * Mrest y) *
          (hField y * ∫ t : ℝ, t ^ (α i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t)) := fun y => by
    rw [integral_phi4SiteMeasure_eq a hlam]
    have hrew : (fun t : ℝ => phi4SiteDensity a lam t * gField (e.symm (t, y))) =
        fun t => (Real.exp (Erest y) * Mrest y * hField y) *
          (t ^ (α i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t)) := funext fun t => by
      dsimp only [gField]
      have hne : ∀ j : {j : ↥Λ // j ≠ i}, e.symm (t, y) j.1 = y j := fun j => by simp [he_symm_eq, j.2]
      simp_rw [hne]
      rw [hM_symm, ferroWeight, hE_symm, phi4SiteDensity, Real.exp_add, Real.exp_add]
      dsimp only [hField, Mrest]; ring
    rw [hrew, integral_const_mul]; ring
  have hField_sum : ∫ y : {j : ↥Λ // j ≠ i} → ℝ,
      ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * Mrest y) *
        (hField y * ∫ t : ℝ, t ^ (α i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t))
        ∂(Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam) =
      2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
        ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam)
          (fun u v : ↥Λ => nnCoupling β u.1 v.1) (monomial (α + Pi.single k 1)) := by
    have hL : ∫ x : ↥Λ → ℝ, gField x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) =
        2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
          ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam)
            (fun u v : ↥Λ => nnCoupling β u.1 v.1) (monomial (α + Pi.single k 1)) := by
      rw [hgField_eq, integral_const_mul,
        integral_finsetSum _ fun k _ => integrable_monomial_mul_ferroWeight hν_int _]; rfl
    rw [← hL, ← hmp.symm.integral_comp', integral_prod_symm _ hgp_int]
    exact integral_congr_ae (Eventually.of_forall fun y => (hgp_inner y).symm)
  have hint_h : Integrable (fun y : {j : ↥Λ // j ≠ i} → ℝ =>
      ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * Mrest y) *
        (hField y * ∫ t : ℝ, t ^ (α i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t)))
      (Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam) :=
    hgp_int.integral_prod_right.congr (Eventually.of_forall hgp_inner)
  have hUnnorm_ibp :
      2 * a * ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1)
          (monomial (α + Pi.single i 1)) +
        4 * lam * ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1)
          (monomial (α + Pi.single i 3)) =
      (if α i = 0 then 0 else (α i : ℝ) *
        ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1)
          (monomial (Function.update α i (α i - 1)))) +
        2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
          ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1)
            (monomial (α + Pi.single k 1)) := by
    rw [hUnnorm_eq (α + Pi.single i 1), hUnnorm_eq (α + Pi.single i 3), ← hField_sum,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_y _).const_mul _) ((hint_y _).const_mul _)]
    have hR : (if α i = 0 then 0 else (α i : ℝ) *
          ferroUnnormExpect (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1)
            (monomial (Function.update α i (α i - 1)))) +
        ∫ y : {j : ↥Λ // j ≠ i} → ℝ,
          ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * Mrest y) *
            (hField y * ∫ t : ℝ, t ^ (α i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t))
          ∂(Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam) =
        ∫ y : {j : ↥Λ // j ≠ i} → ℝ,
          ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * Mrest y) *
            ((if α i = 0 then 0 else (α i : ℝ) * ∫ t : ℝ, t ^ (α i - 1) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t)) +
             hField y * ∫ t : ℝ, t ^ (α i) * Real.exp (-lam * t ^ 4 - a * t ^ 2 + hField y * t))
          ∂(Measure.pi fun _ : {j : ↥Λ // j ≠ i} => phi4SiteMeasure a lam) := by
      by_cases h0 : α i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [hUnnorm_eq (Function.update α i (α i - 1)), ← integral_const_mul,
          ← integral_add ((hint_y _).const_mul _) hint_h]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have hupd : ∀ j : {j : ↥Λ // j ≠ i}, Function.update α i (α i - 1) j.1 = α j.1 :=
          fun j => Function.update_of_ne j.2 _ α
        simp only [Function.update_self, hupd, Mrest]; ring
    rw [hR]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h1 : ∀ j : {j : ↥Λ // j ≠ i}, (α + (Pi.single i 1 : ↥Λ → ℕ)) j.1 = α j.1 := fun j => by
      rw [Pi.add_apply, Pi.single_eq_of_ne j.2, add_zero]
    have h3 : ∀ j : {j : ↥Λ // j ≠ i}, (α + (Pi.single i 3 : ↥Λ → ℕ)) j.1 = α j.1 := fun j => by
      rw [Pi.add_apply, Pi.single_eq_of_ne j.2, add_zero]
    have hi1 : (α + (Pi.single i 1 : ↥Λ → ℕ)) i = α i + 1 := by rw [Pi.add_apply, Pi.single_eq_same]
    have hi3 : (α + (Pi.single i 3 : ↥Λ → ℕ)) i = α i + 3 := by rw [Pi.add_apply, Pi.single_eq_same]
    simp only [h1, h3, hi1, hi3, Mrest]
    have h1d := phi4_1d_ibp hlam a (hField y) (α i)
    linear_combination ((phi4SitePartition a lam)⁻¹ * Real.exp (Erest y) * Mrest y) * h1d
  set Z := ferroPartition (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1)
  simp only [latMoment, ferroMoment, integral_ferroMeasure_eq hν_int]
  change 2 * a * (Z⁻¹ * ferroUnnormExpect _ _ (monomial (α + Pi.single i 1))) +
      4 * lam * (Z⁻¹ * ferroUnnormExpect _ _ (monomial (α + Pi.single i 3))) =
    (if α i = 0 then 0 else (α i : ℝ) * (Z⁻¹ *
      ferroUnnormExpect _ _ (monomial (Function.update α i (α i - 1))))) +
    2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
      (Z⁻¹ * ferroUnnormExpect _ _ (monomial (α + Pi.single k 1)))
  rw [← Finset.mul_sum]
  by_cases h0 : α i = 0
  · simp only [h0, ↓reduceIte] at hUnnorm_ibp ⊢; linear_combination Z⁻¹ * hUnnorm_ibp
  · simp only [h0, ↓reduceIte] at hUnnorm_ibp ⊢; linear_combination Z⁻¹ * hUnnorm_ibp

/-- **Lattice `φ⁴` Covariance Schwinger–Dyson Inequality (`phi4_lattice_cov_le`):**
subtracting `⟨x^γ⟩` times the single-observable IBP from the joint IBP and dropping the
GKS-II-nonnegative quartic covariance `4 * lam * Cov(x_i³ x^α, x^γ) ≥ 0`. -/
theorem phi4_lattice_cov_le (Λ : Finset (ℤ × ℤ)) (a : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {β : ℝ} (hβ : 0 ≤ β) (i : ↥Λ) (α γ : ↥Λ → ℕ) :
    2 * a * clusterLatCov a lam β Λ (α + Pi.single i 1) γ ≤
      (if α i = 0 then 0 else (α i : ℝ) * clusterLatCov a lam β Λ (Function.update α i (α i - 1)) γ) +
      (if γ i = 0 then 0 else (γ i : ℝ) * latMoment a lam β Λ (α + Function.update γ i (γ i - 1))) +
      2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
        clusterLatCov a lam β Λ (α + Pi.single k 1) γ := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  have hν_int : FerroIntegrable (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun u v : ↥Λ => nnCoupling β u.1 v.1) :=
    ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _
  have h1 := phi4_lattice_ibp_moment Λ a hlam β i (α + γ)
  have h2 := phi4_lattice_ibp_moment Λ a hlam β i α
  have hcov3 : 0 ≤ clusterLatCov a lam β Λ (α + Pi.single i 3) γ :=
    @gks2_cov_nonneg ↥Λ _ (fun _ => phi4SiteMeasure a lam) (fun _ => hprob)
      (fun _ => phi4SiteMeasure_even a hlam) (fun u v => nnCoupling β u.1 v.1)
      (fun u v => nnCoupling_nonneg hβ u.1 v.1) hν_int (α + Pi.single i 3) γ
  rw [add_right_comm α γ (Pi.single i 1), add_right_comm α γ (Pi.single i 3)] at h1
  simp_rw [add_right_comm α γ (Pi.single _ 1)] at h1
  have hderiv_split :
      (if (α + γ) i = 0 then 0 else ((α + γ) i : ℝ) * latMoment a lam β Λ (Function.update (α + γ) i ((α + γ) i - 1))) -
      (if α i = 0 then 0 else (α i : ℝ) * latMoment a lam β Λ (Function.update α i (α i - 1))) * latMoment a lam β Λ γ =
      (if α i = 0 then 0 else (α i : ℝ) * clusterLatCov a lam β Λ (Function.update α i (α i - 1)) γ) +
      (if γ i = 0 then 0 else (γ i : ℝ) * latMoment a lam β Λ (α + Function.update γ i (γ i - 1))) := by
    have hupd_l : α i ≠ 0 → Function.update (α + γ) i ((α + γ) i - 1) = Function.update α i (α i - 1) + γ := by
      intro hne; ext j; by_cases hj : j = i
      · subst hj; simp only [Function.update_self, Pi.add_apply]; omega
      · simp [Function.update_of_ne hj]
    have hupd_r : γ i ≠ 0 → Function.update (α + γ) i ((α + γ) i - 1) = α + Function.update γ i (γ i - 1) := by
      intro hne; ext j; by_cases hj : j = i
      · subst hj; simp only [Function.update_self, Pi.add_apply]; omega
      · simp [Function.update_of_ne hj]
    by_cases ha0 : α i = 0 <;> by_cases hg0 : γ i = 0
    · simp [ha0, hg0]
    · have hne : (α + γ) i ≠ 0 := by simp [ha0, hg0]
      rw [if_neg hne, hupd_r hg0]
      simp only [Pi.add_apply, ha0, hg0, ↓reduceIte, zero_add]; ring
    · have hne : (α + γ) i ≠ 0 := by simp [ha0, hg0]
      rw [if_neg hne, hupd_l ha0]
      simp only [Pi.add_apply, ha0, hg0, ↓reduceIte, add_zero, clusterLatCov]; ring
    · have hne : (α + γ) i ≠ 0 := by simp [Pi.add_apply]; omega
      rw [if_neg hne, hupd_l ha0]
      have hsame : Function.update α i (α i - 1) + γ = α + Function.update γ i (γ i - 1) := by
        rw [← hupd_l ha0, hupd_r hg0]
      simp only [Pi.add_apply, ha0, hg0, ↓reduceIte, Nat.cast_add, clusterLatCov, hsame]; ring
  have hsum_sub :
      (∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), latMoment a lam β Λ (α + Pi.single k 1 + γ)) -
      (∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), latMoment a lam β Λ (α + Pi.single k 1)) *
        latMoment a lam β Λ γ =
      ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), clusterLatCov a lam β Λ (α + Pi.single k 1) γ := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hsub : 2 * a * clusterLatCov a lam β Λ (α + Pi.single i 1) γ +
        4 * lam * clusterLatCov a lam β Λ (α + Pi.single i 3) γ =
      (if α i = 0 then 0 else (α i : ℝ) * clusterLatCov a lam β Λ (Function.update α i (α i - 1)) γ) +
      (if γ i = 0 then 0 else (γ i : ℝ) * latMoment a lam β Λ (α + Function.update γ i (γ i - 1))) +
      2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
        clusterLatCov a lam β Λ (α + Pi.single k 1) γ := by
    rw [← hderiv_split, ← hsum_sub]
    change 2 * a * (latMoment a lam β Λ (α + Pi.single i 1 + γ) -
        latMoment a lam β Λ (α + Pi.single i 1) * latMoment a lam β Λ γ) +
      4 * lam * (latMoment a lam β Λ (α + Pi.single i 3 + γ) -
        latMoment a lam β Λ (α + Pi.single i 3) * latMoment a lam β Λ γ) = _
    linear_combination h1 - latMoment a lam β Λ γ * h2
  have h4nn : 0 ≤ 4 * lam * clusterLatCov a lam β Λ (α + Pi.single i 3) γ :=
    mul_nonneg (by linarith [hlam]) hcov3
  exact (le_add_of_nonneg_right h4nn).trans hsub.le

end

end SymmetryPhysics.QFT2D.Phi42D
