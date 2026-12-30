/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeCosineModel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# 1D Laplace, Barrier, Well, and Domino-Flip Estimates at `θ = π`

Provides the explicit non-circular 1D and 2D integral estimates for the shifted `θ = π` potential
`U(t) = (1/2) m_γ² t² + μ (1 + cos(β t)) = cosineSitePot m_γ μ β π t + μ` (`m_γ > 0`, `β > 0`,
`μ ≥ 1`):

1. **Laplace 1D upper bound (`integral_exp_neg_shiftedCosPot_le`):** via Jordan's inequality
   `1 + cos(β((2k+1)π/β + s)) ≥ (2/π²) β² s²` on each period,
   `∫ exp(-U(t)) dt ≤ laplaceConst m_γ β / (β √μ)`.
2. **Barrier 1D upper bound (`setIntegral_barrier_exp_neg_shiftedCosPot_le`):**
   `∫_{|t| ≤ π/(2β)} exp(-U(t)) dt ≤ (π / β) exp(-μ)`.
3. **Shifted partition-function well lower bound (`latCosineZ_shifted_ge`):** restricting every
   site to `[π/β - 1/(β √μ), π/β + 1/(β √μ)]` yields
   `exp(N² μ) Z_N ≥ (wellLowerConst m_γ β / (β √μ))^{N²}` for `μ ≥ max 1 (4 κ / β²)`.
4. **Domino-flip 2D upper bound (`integral_domino_flip_le`):** splitting `{u v ≤ 0}` into the
   barrier strips and opposite-well pairs (`|u - v| > π / β`) yields a ratio over `I_well²` in
   which both `exp(μ)` and `1 / (β √μ)` cancel identically.
5. **Classical vs. quantum `θ = π` threshold separation (`classical_vs_quantum_cp_threshold_separation`):**
   certifies `1 / (2 e^γ √π) < 1 / 5 < 3335 / 10000`, showing that the classical tree-level
   curvature sign-change `m_γ / (2 e^γ) = e / (2 e^γ √π) ≈ 0.1586 e` is strictly below the known
   continuum `QED₂` critical point `m_f ≈ 0.3335 e` (`arXiv:2311.04738`) and is not the true
   quantum phase-transition threshold.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Shifted `θ = π` Single-Site Potential and Elementary Trigonometric Bounds -/

/-- Shifted `θ = π` single-site potential `U(t) = (1/2) m_γ² t² + μ (1 + cos(β t)) ≥ 0`. -/
def shiftedCosPot (m_γ μ β t : ℝ) : ℝ :=
  (1 / 2) * m_γ ^ 2 * t ^ 2 + μ * (1 + Real.cos (β * t))

lemma shiftedCosPot_eq (m_γ μ β t : ℝ) :
    shiftedCosPot m_γ μ β t = cosineSitePot m_γ μ β Real.pi t + μ := by
  unfold shiftedCosPot cosineSitePot
  rw [Real.cos_sub_pi]; ring

lemma shiftedCosPot_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (m_γ β t : ℝ) :
    0 ≤ shiftedCosPot m_γ μ β t := by
  unfold shiftedCosPot
  have hcos : -1 ≤ Real.cos (β * t) := Real.neg_one_le_cos _
  nlinarith [sq_nonneg m_γ, sq_nonneg t]

/-- `1 - cos x ≤ x² / 2` for all `x ∈ ℝ`. -/
lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h2
    simpa [sq, sq_abs] using this
  linarith

/-- Jordan's inequality lower bound: for `|x| ≤ π`, `1 - cos x ≥ (2 / π²) * x²`. -/
lemma one_sub_cos_ge_jordan {x : ℝ} (hx : |x| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : (2 / Real.pi) * (|x| / 2) ≤ Real.sin (|x| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h3 : Real.sin (|x| / 2) = |Real.sin (x / 2)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h]))]
    · have hsin_le : Real.sin (x / 2) ≤ 0 := by
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(x / 2)) (by linarith [abs_of_nonpos h])
        rw [Real.sin_neg] at hsn; linarith
      rw [abs_of_nonpos h, neg_div, Real.sin_neg, abs_of_nonpos hsin_le]
  rw [h3] at h2
  have h4 := mul_self_le_mul_self (by positivity) h2
  rw [← sq, ← sq, sq_abs] at h4
  have hrew : ((2 / Real.pi) * (|x| / 2)) ^ 2 = (1 / Real.pi ^ 2) * x ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]; ring
  rw [hrew] at h4
  linarith [show 2 * (1 / Real.pi ^ 2 * x ^ 2) = 2 / Real.pi ^ 2 * x ^ 2 by ring]

/-! ### 2. Explicit 1D Laplace, Barrier, and Tilt Upper Bounds -/

/-- Explicit `μ`- and `κ`-independent Laplace constant `C_lap(m_γ, β)`. -/
def laplaceConst (m_γ β : ℝ) : ℝ :=
  (3 + 2 / (1 - Real.exp (-(m_γ ^ 2 * Real.pi ^ 2 / (2 * β ^ 2))))) *
    (Real.pi * Real.sqrt (Real.pi / 2))

lemma laplaceConst_pos {m_γ β : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) : 0 < laplaceConst m_γ β := by
  unfold laplaceConst
  have hq : Real.exp (-(m_γ ^ 2 * Real.pi ^ 2 / (2 * β ^ 2))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have h1 : 0 < 1 - Real.exp (-(m_γ ^ 2 * Real.pi ^ 2 / (2 * β ^ 2))) := by linarith
  have h2 : 0 < Real.pi * Real.sqrt (Real.pi / 2) := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  positivity

/-- Integrability of `exp(-shiftedCosPot m_γ μ β t)`. -/
lemma integrable_exp_neg_shiftedCosPot {m_γ : ℝ} (hm : 0 < m_γ) {μ : ℝ} (hμ : 0 ≤ μ) (β : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-shiftedCosPot m_γ μ β t)) volume := by
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < m_γ ^ 2 / 2)).mono'
    (by unfold shiftedCosPot; fun_prop : Continuous (fun t => Real.exp (-shiftedCosPot m_γ μ β t))).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  unfold shiftedCosPot
  have hcos : 0 ≤ μ * (1 + Real.cos (β * t)) := mul_nonneg hμ (by linarith [Real.neg_one_le_cos (β * t)])
  exact Real.exp_le_exp.mpr (by linarith)

/-- **1D Laplace Upper Bound (`integral_exp_neg_shiftedCosPot_le`):**
for all `m_γ > 0`, `β > 0`, `μ ≥ 1`:
`∫ t, exp(-U(t)) dt ≤ laplaceConst m_γ β / (β * √μ)`. -/
theorem integral_exp_neg_shiftedCosPot_le {m_γ β μ : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) (hμ : 1 ≤ μ) :
    ∫ t : ℝ, Real.exp (-shiftedCosPot m_γ μ β t) ≤ laplaceConst m_γ β / (β * Real.sqrt μ) := by
  have hμ_pos : 0 < μ := by linarith
  set a : ℝ := m_γ ^ 2 * Real.pi ^ 2 / (2 * β ^ 2)
  have ha : 0 < a := by positivity
  set q : ℝ := Real.exp (-a)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set G : ℝ := Real.pi * Real.sqrt (Real.pi / 2) / (β * Real.sqrt μ)
  -- Partition `ℝ` into disjoint periods `I_k = [2k π/β, (2k+2)π/β)` (`k : ℤ`)
  let I : ℤ → Set ℝ := fun k => Set.Ico ((2 * (k : ℝ)) * Real.pi / β) ((2 * (k : ℝ) + 2) * Real.pi / β)
  have hI_meas : ∀ k : ℤ, MeasurableSet (I k) := fun _ => measurableSet_Ico
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    have hlt : k₁ < k₂ ∨ k₂ < k₁ := lt_or_gt_of_ne hne
    rcases hlt with h | h
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
      have h1 : (2 * (k₁ : ℝ) + 2) * Real.pi / β ≤ (2 * (k₂ : ℝ)) * Real.pi / β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) hβ.le
      linarith [ht₁.2, ht₂.1]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
      have h1 : (2 * (k₂ : ℝ) + 2) * Real.pi / β ≤ (2 * (k₁ : ℝ)) * Real.pi / β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) hβ.le
      linarith [ht₁.1, ht₂.2]
  have hI_univ : (⋃ k : ℤ, I k) = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, I, Set.mem_Ico]
    let k : ℤ := ⌊t * β / (2 * Real.pi)⌋
    refine ⟨k, ?_, ?_⟩
    · have hfl := Int.floor_le (t * β / (2 * Real.pi))
      rw [div_le_iff₀ hβ]
      have hmul := mul_le_mul_of_nonneg_right hfl (by positivity : 0 ≤ 2 * Real.pi)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
    · have hfl := Int.lt_floor_add_one (t * β / (2 * Real.pi))
      rw [lt_div_iff₀ hβ]
      have hmul := mul_lt_mul_of_pos_right hfl (by positivity : 0 < 2 * Real.pi)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
  -- Bound the integral over each period `I k`
  have hperiod_le : ∀ k : ℤ, ∫ t in I k, Real.exp (-shiftedCosPot m_γ μ β t) ≤
      (if 1 ≤ k then q ^ k.natAbs else if k ≤ -2 then q ^ (-(k + 1)).natAbs else 1) * G := by
    intro k
    let c : ℝ := (2 * (k : ℝ) + 1) * Real.pi / β
    -- Pointwise lower bound on `shiftedCosPot` inside `I k`
    have hlow : ∀ t ∈ I k,
        (if 1 ≤ k then (k.natAbs : ℝ) * a else if k ≤ -2 then ((-(k + 1)).natAbs : ℝ) * a else 0) +
          (2 / Real.pi ^ 2) * μ * β ^ 2 * (t - c) ^ 2 ≤ shiftedCosPot m_γ μ β t := fun t ht => by
      have hts : |t - c| ≤ Real.pi / β := by
        rw [abs_le]; constructor
        · have := ht.1; dsimp [c]; linarith [show (2 * (k : ℝ)) * Real.pi / β = c - Real.pi / β by dsimp [c]; ring]
        · have := ht.2; dsimp [c]; linarith [show (2 * (k : ℝ) + 2) * Real.pi / β = c + Real.pi / β by dsimp [c]; ring]
      have hcos_eq : 1 + Real.cos (β * t) = 1 - Real.cos (β * (t - c)) := by
        have harg : β * t = β * (t - c) + Real.pi + (k : ℝ) * (2 * Real.pi) := by
          dsimp only [c]; field_simp [hβ.ne']; ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]; ring
      have hβs : |β * (t - c)| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos hβ]; exact (mul_le_mul_of_nonneg_left hts hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')
      have hjor := one_sub_cos_ge_jordan hβs
      have hcos_ge : (2 / Real.pi ^ 2) * μ * β ^ 2 * (t - c) ^ 2 ≤ μ * (1 + Real.cos (β * t)) := by
        rw [hcos_eq]
        have hmul := mul_le_mul_of_nonneg_left hjor hμ_pos.le
        exact hmul.trans_eq' (by ring)
      have hquad_ge : (if 1 ≤ k then (k.natAbs : ℝ) * a else if k ≤ -2 then ((-(k + 1)).natAbs : ℝ) * a else 0) ≤
          (1 / 2) * m_γ ^ 2 * t ^ 2 := by
        split_ifs with h1 h2
        · have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ k.natAbs by omega)
          have hkeq : (k : ℝ) = (k.natAbs : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
          have ht_ge : (k.natAbs : ℝ) * Real.pi / β ≤ t := by
            have := ht.1; rw [hkeq] at this
            have h0 : 0 ≤ (k.natAbs : ℝ) * Real.pi / β := by positivity
            linarith [show 2 * (k.natAbs : ℝ) * Real.pi / β = 2 * ((k.natAbs : ℝ) * Real.pi / β) by ring]
          have hsq : ((k.natAbs : ℝ) * Real.pi / β) ^ 2 ≤ t ^ 2 := by nlinarith [show 0 ≤ (k.natAbs : ℝ) * Real.pi / β by positivity]
          have hk2 : (k.natAbs : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by nlinarith
          have ha_eq : (k.natAbs : ℝ) * a = (1 / 2) * m_γ ^ 2 * ((k.natAbs : ℝ) * (Real.pi / β) ^ 2) := by
            dsimp only [a]; field_simp [hβ.ne']
          rw [ha_eq]
          have hmul : (k.natAbs : ℝ) * (Real.pi / β) ^ 2 ≤ ((k.natAbs : ℝ) * Real.pi / β) ^ 2 := by
            rw [mul_div_assoc, mul_pow]; exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (hmul.trans hsq) (by positivity)
        · let n : ℕ := (-(k + 1)).natAbs
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          have hneq : (-(k + 1) : ℝ) = (n : ℝ) := by
            dsimp only [n]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]; push_cast; ring
          have ht_le : t ≤ -((n : ℝ) * Real.pi / β) := by
            have := ht.2
            have hrew : (2 * (k : ℝ) + 2) * Real.pi / β = -2 * ((n : ℝ) * Real.pi / β) := by
              have : 2 * (k : ℝ) + 2 = -2 * (-(k + 1) : ℝ) := by ring
              rw [this, hneq]; ring
            rw [hrew] at this
            have h0 : 0 ≤ (n : ℝ) * Real.pi / β := by positivity
            linarith
          have hsq : ((n : ℝ) * Real.pi / β) ^ 2 ≤ t ^ 2 := by nlinarith [show 0 ≤ (n : ℝ) * Real.pi / β by positivity]
          have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have ha_eq : (n : ℝ) * a = (1 / 2) * m_γ ^ 2 * ((n : ℝ) * (Real.pi / β) ^ 2) := by
            dsimp only [a]; field_simp [hβ.ne']
          rw [ha_eq]
          have hmul : (n : ℝ) * (Real.pi / β) ^ 2 ≤ ((n : ℝ) * Real.pi / β) ^ 2 := by
            rw [mul_div_assoc, mul_pow]; exact mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (hmul.trans hsq) (by positivity)
        · positivity
      unfold shiftedCosPot; linarith
    set b : ℝ := (2 / Real.pi ^ 2) * μ * β ^ 2
    have hb : 0 < b := by positivity
    set w : ℝ := if 1 ≤ k then q ^ k.natAbs else if k ≤ -2 then q ^ (-(k + 1)).natAbs else 1
    have hw_eq : w = Real.exp (-(if 1 ≤ k then (k.natAbs : ℝ) * a else if k ≤ -2 then ((-(k + 1)).natAbs : ℝ) * a else 0)) := by
      dsimp only [w, q]; split_ifs <;> simp [← Real.exp_nat_mul]
    have hdom_int : Integrable (fun t : ℝ => w * Real.exp (-b * (t - c) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq hb).comp_sub_right c).const_mul w
    have hset_le : ∫ t in I k, Real.exp (-shiftedCosPot m_γ μ β t) ≤
        ∫ t in I k, w * Real.exp (-b * (t - c) ^ 2) :=
      setIntegral_mono_on (integrable_exp_neg_shiftedCosPot hm hμ_pos.le β).integrableOn
        hdom_int.integrableOn (hI_meas k) fun t ht => by
          rw [hw_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hlow t ht])
    have hfull := setIntegral_le_integral (s := I k) hdom_int (Eventually.of_forall fun t => by
      have hw_nn : 0 ≤ w := by rw [hw_eq]; exact (Real.exp_pos _).le
      positivity)
    have hgauss : ∫ t : ℝ, w * Real.exp (-b * (t - c) ^ 2) = w * G := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun s : ℝ => Real.exp (-b * s ^ 2)) c,
        integral_gaussian b]
      congr 1; dsimp only [G, b]
      rw [show Real.pi / (2 / Real.pi ^ 2 * μ * β ^ 2) = (Real.pi / 2) * (Real.pi / (β * Real.sqrt μ)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt hμ_pos.le]; field_simp [hβ.ne', hμ_pos.ne', Real.pi_pos.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    exact (hset_le.trans hfull).trans_eq hgauss
  -- Sum over `k : ℤ` via `ENNReal` `lintegral_iUnion` and geometric series
  have hG_nn : 0 ≤ G := by positivity
  have hint := integrable_exp_neg_shiftedCosPot hm hμ_pos.le β
  have hsum_enn : ENNReal.ofReal (∫ t : ℝ, Real.exp (-shiftedCosPot m_γ μ β t)) ≤
      ENNReal.ofReal (laplaceConst m_γ β / (β * Real.sqrt μ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      ← setLIntegral_univ, ← hI_univ, lintegral_iUnion hI_meas hI_disj]
    have hterm : ∀ k : ℤ, ∫⁻ t in I k, ENNReal.ofReal (Real.exp (-shiftedCosPot m_γ μ β t)) ≤
        ENNReal.ofReal ((if 1 ≤ k then q ^ k.natAbs else if k ≤ -2 then q ^ (-(k + 1)).natAbs else 1) * G) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hperiod_le k)
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    -- Split `∑' k : ℤ` into `k ≥ 0` and `k < 0` (`-(n+1)`) via `ENNReal.tsum_add` + `Function.Injective.tsum_eq`
    have hsplit_int : (∑' k : ℤ, ENNReal.ofReal
        ((if 1 ≤ k then q ^ k.natAbs else if k ≤ -2 then q ^ (-(k + 1)).natAbs else 1) * G)) =
        (∑' n : ℕ, ENNReal.ofReal ((if 1 ≤ (n : ℤ) then q ^ n else 1) * G)) +
        (∑' n : ℕ, ENNReal.ofReal ((if (-(n + 1 : ℕ) : ℤ) ≤ -2 then q ^ n else 1) * G)) := by
      let F : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal
        ((if 1 ≤ k then q ^ k.natAbs else if k ≤ -2 then q ^ (-(k + 1)).natAbs else 1) * G)
      have hdecomp : F = fun k => (if 0 ≤ k then F k else 0) + (if 0 ≤ k then 0 else F k) :=
        funext fun k => by by_cases hk : 0 ≤ k <;> simp [hk]
      change ∑' k : ℤ, F k = _
      rw [hdecomp, ENNReal.tsum_add]
      congr 1
      · have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
        rw [← hinj.tsum_eq (f := fun k : ℤ => if 0 ≤ k then F k else 0) fun k hk => by
          simp only [Function.mem_support] at hk
          by_cases h0 : 0 ≤ k
          · exact ⟨k.toNat, Int.toNat_of_nonneg h0⟩
          · simp [h0] at hk]
        refine tsum_congr fun n => ?_
        have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
        have hnot : ¬ ((n : ℤ) ≤ -2) := by omega
        dsimp only [F]; rw [if_pos hnn]
        congr 1; by_cases h1 : (1 : ℤ) ≤ (n : ℤ) <;> simp [h1, hnot]
      · have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by
          have : (a : ℤ) = (b : ℤ) := by linarith
          exact_mod_cast this
        rw [← hinj.tsum_eq (f := fun k : ℤ => if 0 ≤ k then 0 else F k) fun k hk => by
          simp only [Function.mem_support] at hk
          by_cases h0 : 0 ≤ k
          · simp [h0] at hk
          · exact ⟨(-k - 1).toNat, by dsimp; omega⟩]
        refine tsum_congr fun n => ?_
        have hneg : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
        have hnot1 : ¬ (1 : ℤ) ≤ -((n : ℤ) + 1) := by omega
        have hnat : (-((-((n : ℤ) + 1)) + 1)).natAbs = n := by omega
        dsimp only [F]; rw [if_neg hneg, if_neg hnot1, hnat]
        have h2eq : (-((n : ℤ) + 1) ≤ -2) ↔ ((-(n + 1 : ℕ) : ℤ) ≤ -2) := by push_cast; rfl
        simp only [h2eq]
    rw [hsplit_int]
    have hgeom : ∑' n : ℕ, ENNReal.ofReal (q ^ n * G) = ENNReal.ofReal ((1 / (1 - q)) * G) := by
      have hhs : HasSum (fun n : ℕ => q ^ n * G) ((1 - q)⁻¹ * G) :=
        (hasSum_geometric_of_lt_one hq_nn hq_lt1).mul_right G
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hhs.summable, hhs.tsum_eq, one_div]
    have hsum_half : ∀ P : ℕ → Prop, [DecidablePred P] → (∀ n, n ≠ 0 → P n) →
        (∑' n : ℕ, ENNReal.ofReal ((if P n then q ^ n else 1) * G)) ≤
          ENNReal.ofReal ((1 + 1 / (1 - q)) * G) := fun P _ hP => by
      have hle : ∀ n : ℕ, ENNReal.ofReal ((if P n then q ^ n else 1) * G) ≤
          ENNReal.ofReal (q ^ n * G) + ENNReal.ofReal ((if n = 0 then 1 else 0) * G) := fun n => by
        rw [← ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hn : n = 0
        · subst hn; split_ifs <;> simp [hG_nn]
        · simp [hP n hn, hn]
      refine (ENNReal.tsum_le_tsum hle).trans ?_
      rw [ENNReal.tsum_add, hgeom, tsum_eq_single 0 (fun n hn => by simp [hn]), if_pos rfl, one_mul,
        ← ENNReal.ofReal_add (by positivity) hG_nn]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; linarith)
    have hsum1 := hsum_half (fun n : ℕ => (1 : ℤ) ≤ (n : ℤ)) fun n hn => by omega
    have hsum2 := hsum_half (fun n : ℕ => (-(n + 1 : ℕ) : ℤ) ≤ -2) fun n hn => by omega
    refine (add_le_add hsum1 hsum2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold laplaceConst; dsimp only [G, q, a]
    have hrew : ((1 + 1 / (1 - Real.exp (-(m_γ ^ 2 * Real.pi ^ 2 / (2 * β ^ 2))))) *
        (Real.pi * Real.sqrt (Real.pi / 2) / (β * Real.sqrt μ)) +
      (1 + 1 / (1 - Real.exp (-(m_γ ^ 2 * Real.pi ^ 2 / (2 * β ^ 2))))) *
        (Real.pi * Real.sqrt (Real.pi / 2) / (β * Real.sqrt μ))) =
      (2 + 2 / (1 - Real.exp (-(m_γ ^ 2 * Real.pi ^ 2 / (2 * β ^ 2))))) *
        (Real.pi * Real.sqrt (Real.pi / 2)) / (β * Real.sqrt μ) := by ring
    rw [hrew]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (laplaceConst_pos hm hβ).le (by positivity))).mp hsum_enn

/-- **Tilted 1D Laplace Upper Bound:**
`∫ exp((m_γ² / 4) t² - U(t)) dt ≤ laplaceConst (m_γ / √2) β / (β √μ)`. -/
theorem integral_exp_tilt_neg_shiftedCosPot_le {m_γ β μ : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) (hμ : 1 ≤ μ) :
    ∫ t : ℝ, Real.exp ((m_γ ^ 2 / 4) * t ^ 2 - shiftedCosPot m_γ μ β t) ≤
      laplaceConst (m_γ / Real.sqrt 2) β / (β * Real.sqrt μ) := by
  have heq : (fun t : ℝ => Real.exp ((m_γ ^ 2 / 4) * t ^ 2 - shiftedCosPot m_γ μ β t)) =
      fun t => Real.exp (-shiftedCosPot (m_γ / Real.sqrt 2) μ β t) := funext fun t => by
    unfold shiftedCosPot; congr 1
    rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  rw [heq]
  exact integral_exp_neg_shiftedCosPot_le (div_pos hm (Real.sqrt_pos.mpr zero_lt_two)) hβ hμ

/-- **1D Barrier Upper Bound:**
`∫_{|t| ≤ π/(2β)} exp(-U(t)) dt ≤ (π / β) exp(-μ)`. -/
theorem setIntegral_barrier_exp_neg_shiftedCosPot_le {m_γ β μ : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) (hμ : 0 ≤ μ) :
    ∫ t in Set.Icc (-(Real.pi / (2 * β))) (Real.pi / (2 * β)), Real.exp (-shiftedCosPot m_γ μ β t) ≤
      (Real.pi / β) * Real.exp (-μ) := by
  have hlow : ∀ t ∈ Set.Icc (-(Real.pi / (2 * β))) (Real.pi / (2 * β)),
      Real.exp (-shiftedCosPot m_γ μ β t) ≤ Real.exp (-μ) := fun t ht => by
    have hβt : β * t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · have h1 := mul_le_mul_of_nonneg_left ht.1 hβ.le
        rwa [mul_neg, show β * (Real.pi / (2 * β)) = Real.pi / 2 by field_simp [hβ.ne']] at h1
      · have h1 := mul_le_mul_of_nonneg_left ht.2 hβ.le
        rwa [show β * (Real.pi / (2 * β)) = Real.pi / 2 by field_simp [hβ.ne']] at h1
    have hcos : 0 ≤ Real.cos (β * t) := Real.cos_nonneg_of_mem_Icc hβt
    unfold shiftedCosPot
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg m_γ, sq_nonneg t])
  have hfin : volume (Set.Icc (-(Real.pi / (2 * β))) (Real.pi / (2 * β))) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hmono := setIntegral_mono_on (integrable_exp_neg_shiftedCosPot hm hμ β).integrableOn
    (integrableOn_const hfin) measurableSet_Icc hlow
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    show Real.pi / (2 * β) - -(Real.pi / (2 * β)) = Real.pi / β by ring,
    ENNReal.toReal_ofReal (by positivity)] at hmono
  exact hmono

/-! ### 3. Shifted Partition-Function Well Lower Bound and 2D Domino-Flip Upper Bound -/

/-- Explicit `μ`- and `κ`-independent well lower-bound constant `C_well(m_γ, β)`. -/
def wellLowerConst (m_γ β : ℝ) : ℝ :=
  2 * Real.exp (-(2 * m_γ ^ 2 * Real.pi ^ 2 / β ^ 2 + 3 / 2))

lemma wellLowerConst_pos (m_γ β : ℝ) : 0 < wellLowerConst m_γ β := by
  unfold wellLowerConst; positivity

/-- **Shifted Partition-Function Well Lower Bound (`latCosineZ_shifted_ge`):**
for all `N : ℕ`, `κ ≥ 0`, `m_γ > 0`, `β > 0`, and `μ ≥ max 1 (4 * κ / β²)`:
`(wellLowerConst m_γ β / (β √μ))^{N²} ≤ exp(-N² μ) * latCosineZ N κ m_γ μ β π`. -/
theorem latCosineZ_shifted_ge (N : ℕ) {κ m_γ β μ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β)
    (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ) :
    (wellLowerConst m_γ β / (β * Real.sqrt μ)) ^ Fintype.card (Lat2D N) ≤
      Real.exp (-((Fintype.card (Lat2D N) : ℝ) * μ)) * latCosineZ N κ m_γ μ β Real.pi := by
  have hμ_pos : 0 < μ := by linarith
  set δ : ℝ := 1 / (β * Real.sqrt μ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ Real.pi / β := by
    dsimp only [δ]
    have h1 : 1 ≤ Real.sqrt μ := by simpa using Real.sqrt_le_sqrt hμ1
    have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    rw [div_le_div_iff₀ (by positivity) hβ]
    have h2 : β ≤ β * Real.sqrt μ := le_mul_of_one_le_right hβ.le h1
    nlinarith
  let box : Set (LatField N) := Set.univ.pi fun _ => Set.Icc (Real.pi / β - δ) (Real.pi / β + δ)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_vol : (volume : Measure (LatField N)) box = ENNReal.ofReal (2 * δ) ^ Fintype.card (Lat2D N) := by
    have hvol : (volume : Measure (LatField N)) = Measure.pi (fun _ : Lat2D N => (volume : Measure ℝ)) := rfl
    rw [hvol, Measure.pi_pi]
    simp only [Real.volume_Icc, show Real.pi / β + δ - (Real.pi / β - δ) = 2 * δ by ring,
      Finset.prod_const, Finset.card_univ]
  set c_site : ℝ := Real.exp (-(2 * m_γ ^ 2 * Real.pi ^ 2 / β ^ 2 + 3 / 2))
  have hlow : ∀ φ ∈ box, c_site ^ Fintype.card (Lat2D N) ≤
      Real.exp (-((Fintype.card (Lat2D N) : ℝ) * μ)) * latCosineWeight κ m_γ μ β Real.pi φ := fun φ hφ => by
    have hφ_in : ∀ x : Lat2D N, |φ x - Real.pi / β| ≤ δ := fun x => by
      have hx := hφ x (Set.mem_univ x); rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hkin_le : latKinAction κ φ ≤ (Fintype.card (Lat2D N) : ℝ) := by
      unfold latKinAction
      have hterm : ∀ x : Lat2D N, (φ (finSuccMod x.1, x.2) - φ x) ^ 2 + (φ (x.1, finSuccMod x.2) - φ x) ^ 2 ≤ 8 * δ ^ 2 := fun x => by
        have h1 : |φ (finSuccMod x.1, x.2) - φ x| ≤ 2 * δ := by
          have := abs_sub_le (φ (finSuccMod x.1, x.2)) (Real.pi / β) (φ x)
          rw [abs_sub_comm (Real.pi / β)] at this; linarith [hφ_in (finSuccMod x.1, x.2), hφ_in x]
        have h2 : |φ (x.1, finSuccMod x.2) - φ x| ≤ 2 * δ := by
          have := abs_sub_le (φ (x.1, finSuccMod x.2)) (Real.pi / β) (φ x)
          rw [abs_sub_comm (Real.pi / β)] at this; linarith [hφ_in (x.1, finSuccMod x.2), hφ_in x]
        nlinarith [sq_abs (φ (finSuccMod x.1, x.2) - φ x), sq_abs (φ (x.1, finSuccMod x.2) - φ x),
          abs_nonneg (φ (finSuccMod x.1, x.2) - φ x), abs_nonneg (φ (x.1, finSuccMod x.2) - φ x)]
      have h4κ : 4 * κ * δ ^ 2 ≤ 1 := by
        dsimp only [δ]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hμ_pos.le]
        have h1 : 4 * κ ≤ μ * β ^ 2 := (div_le_iff₀ (sq_pos_of_pos hβ)).mp hμκ
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc (κ / 2) * ∑ x : Lat2D N, ((φ (finSuccMod x.1, x.2) - φ x) ^ 2 + (φ (x.1, finSuccMod x.2) - φ x) ^ 2)
          ≤ (κ / 2) * ∑ _x : Lat2D N, (8 * δ ^ 2) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) (by linarith)
        _ = (4 * κ * δ ^ 2) * (Fintype.card (Lat2D N) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (Fintype.card (Lat2D N) : ℝ) := mul_le_mul_of_nonneg_right h4κ (Nat.cast_nonneg _)
        _ = (Fintype.card (Lat2D N) : ℝ) := one_mul _
    have hpot_le : ∑ x : Lat2D N, shiftedCosPot m_γ μ β (φ x) ≤
        (2 * m_γ ^ 2 * Real.pi ^ 2 / β ^ 2 + 1 / 2) * (Fintype.card (Lat2D N) : ℝ) := by
      calc ∑ x : Lat2D N, shiftedCosPot m_γ μ β (φ x)
          ≤ ∑ _x : Lat2D N, (2 * m_γ ^ 2 * Real.pi ^ 2 / β ^ 2 + 1 / 2) := Finset.sum_le_sum fun x _ => by
            unfold shiftedCosPot
            have hx_abs : |φ x| ≤ 2 * Real.pi / β := by
              have hx := hφ x (Set.mem_univ x)
              have hx1 : Real.pi / β - δ ≤ φ x := hx.1
              have hx2 : φ x ≤ Real.pi / β + δ := hx.2
              have hpi0 : 0 ≤ Real.pi / β := by positivity
              rw [abs_le]; constructor <;> linarith [show 2 * Real.pi / β = Real.pi / β + Real.pi / β by ring]
            have hx_sq : (φ x) ^ 2 ≤ (2 * Real.pi / β) ^ 2 := by
              have := mul_self_le_mul_self (abs_nonneg _) hx_abs; simpa [sq, sq_abs] using this
            have hcos_eq : 1 + Real.cos (β * φ x) = 1 - Real.cos (β * (φ x - Real.pi / β)) := by
              have harg : β * φ x = β * (φ x - Real.pi / β) + Real.pi := by field_simp [hβ.ne']; ring
              rw [harg, Real.cos_add_pi]; ring
            have hcos_le : μ * (1 + Real.cos (β * φ x)) ≤ 1 / 2 := by
              rw [hcos_eq]
              have h1 := one_sub_cos_le_half_sq (β * (φ x - Real.pi / β))
              have h2 : (β * (φ x - Real.pi / β)) ^ 2 ≤ 1 / μ := by
                have h3 : |β * (φ x - Real.pi / β)| ≤ 1 / Real.sqrt μ := by
                  rw [abs_mul, abs_of_pos hβ]
                  exact (mul_le_mul_of_nonneg_left (hφ_in x) hβ.le).trans_eq (by dsimp [δ]; field_simp [hβ.ne'])
                have h4 := mul_self_le_mul_self (abs_nonneg _) h3
                rw [← sq, sq_abs, ← sq, div_pow, one_pow, Real.sq_sqrt hμ_pos.le] at h4; exact h4
              have h5 : μ * ((β * (φ x - Real.pi / β)) ^ 2 / 2) ≤ 1 / 2 := by
                have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 zero_le_two) hμ_pos.le
                rwa [show μ * (1 / μ / 2) = 1 / 2 by field_simp [hμ_pos.ne']] at this
              exact (mul_le_mul_of_nonneg_left h1 hμ_pos.le).trans h5
            have hquad : (1 / 2) * m_γ ^ 2 * (φ x) ^ 2 ≤ 2 * m_γ ^ 2 * Real.pi ^ 2 / β ^ 2 := by
              calc (1 / 2) * m_γ ^ 2 * (φ x) ^ 2
                  ≤ (1 / 2) * m_γ ^ 2 * (2 * Real.pi / β) ^ 2 := mul_le_mul_of_nonneg_left hx_sq (by positivity)
                _ = 2 * m_γ ^ 2 * Real.pi ^ 2 / β ^ 2 := by rw [div_pow, mul_pow]; ring
            linarith
        _ = (2 * m_γ ^ 2 * Real.pi ^ 2 / β ^ 2 + 1 / 2) * (Fintype.card (Lat2D N) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hwt_eq : Real.exp (-((Fintype.card (Lat2D N) : ℝ) * μ)) * latCosineWeight κ m_γ μ β Real.pi φ =
        Real.exp (-(latKinAction κ φ + ∑ x : Lat2D N, shiftedCosPot m_γ μ β (φ x))) := by
      unfold latCosineWeight latCosineAction; rw [← Real.exp_add]; congr 1
      have hsum : ∑ x : Lat2D N, shiftedCosPot m_γ μ β (φ x) =
          (∑ x : Lat2D N, cosineSitePot m_γ μ β Real.pi (φ x)) + (Fintype.card (Lat2D N) : ℝ) * μ := by
        simp_rw [shiftedCosPot_eq]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    rw [hwt_eq]; dsimp only [c_site]; rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint := (integrable_latCosineWeight (N := N) hκ hm μ β Real.pi).const_mul (Real.exp (-((Fintype.card (Lat2D N) : ℝ) * μ)))
  have hfin : (volume : Measure (LatField N)) box ≠ ⊤ := by rw [hbox_vol]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hmono := setIntegral_mono_on (integrableOn_const hfin) hint.integrableOn hbox_meas hlow
  have hfull := setIntegral_le_integral (s := box) hint (Eventually.of_forall fun φ =>
    mul_nonneg (Real.exp_pos _).le (latCosineWeight_pos _ _ _ _ _ _).le)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hbox_vol, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ← mul_pow] at hmono
  have hlhs : (wellLowerConst m_γ β / (β * Real.sqrt μ)) ^ Fintype.card (Lat2D N) =
      (2 * δ * c_site) ^ Fintype.card (Lat2D N) := by
    congr 1; unfold wellLowerConst; dsimp only [δ, c_site]; ring
  rw [hlhs]; refine (hmono.trans hfull).trans_eq ?_
  unfold latCosineZ; rw [integral_const_mul]

/-- **2D Domino-Flip Upper Bound (`integral_domino_flip_le`):**
`∫∫_{u v ≤ 0} exp(-(κ/2)(u - v)² - U(u) - U(v)) du dv ≤ 2 I_bar I_all + exp(-(κ/2)(π/β)²) I_all²`. -/
theorem integral_domino_flip_le {κ m_γ β μ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ : 1 ≤ μ) :
    ∫ p : ℝ × ℝ, (if p.1 * p.2 ≤ 0 then
        Real.exp (-(κ / 2) * (p.1 - p.2) ^ 2 - shiftedCosPot m_γ μ β p.1 - shiftedCosPot m_γ μ β p.2) else 0) ≤
      2 * ((Real.pi / β) * Real.exp (-μ)) * (laplaceConst m_γ β / (β * Real.sqrt μ)) +
        Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) * (laplaceConst m_γ β / (β * Real.sqrt μ)) ^ 2 := by
  have hμ_pos : 0 < μ := by linarith
  let B : Set ℝ := Set.Icc (-(Real.pi / (2 * β))) (Real.pi / (2 * β))
  let f1 : ℝ → ℝ := fun u => Real.exp (-shiftedCosPot m_γ μ β u)
  let gB : ℝ → ℝ := B.indicator f1
  have hf1_int : Integrable f1 volume := integrable_exp_neg_shiftedCosPot hm hμ_pos.le β
  have hgB_int : Integrable gB volume := hf1_int.indicator measurableSet_Icc
  let dom : ℝ × ℝ → ℝ := fun p =>
    gB p.1 * f1 p.2 + f1 p.1 * gB p.2 + Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) * (f1 p.1 * f1 p.2)
  have hdom_int : Integrable dom (volume.prod volume) :=
    ((hgB_int.mul_prod hf1_int).add (hf1_int.mul_prod hgB_int)).add ((hf1_int.mul_prod hf1_int).const_mul _)
  have hpt : ∀ p : ℝ × ℝ,
      (if p.1 * p.2 ≤ 0 then
        Real.exp (-(κ / 2) * (p.1 - p.2) ^ 2 - shiftedCosPot m_γ μ β p.1 - shiftedCosPot m_γ μ β p.2) else 0) ≤
      dom p := fun ⟨u, v⟩ => by
    have hf1_nn : ∀ t, 0 ≤ f1 t := fun _ => (Real.exp_pos _).le
    have hgB_nn : ∀ t, 0 ≤ gB t := fun t => Set.indicator_nonneg (fun _ _ => hf1_nn _) t
    split_ifs with huv
    · have hexp_split : Real.exp (-(κ / 2) * (u - v) ^ 2 - shiftedCosPot m_γ μ β u - shiftedCosPot m_γ μ β v) =
          Real.exp (-(κ / 2) * (u - v) ^ 2) * (f1 u * f1 v) := by
        dsimp only [f1]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hkin1 : Real.exp (-(κ / 2) * (u - v) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u - v)])
      by_cases hu : u ∈ B
      · have hle1 : Real.exp (-(κ / 2) * (u - v) ^ 2) * (f1 u * f1 v) ≤ gB u * f1 v := by
          rw [show gB u = f1 u from Set.indicator_of_mem hu f1]
          exact mul_le_of_le_one_left (mul_nonneg (hf1_nn u) (hf1_nn v)) hkin1
        rw [hexp_split]; dsimp only [dom]
        nlinarith [mul_nonneg (hf1_nn u) (hgB_nn v), mul_nonneg (Real.exp_pos (-(κ / 2) * (Real.pi / β) ^ 2)).le (mul_nonneg (hf1_nn u) (hf1_nn v))]
      · by_cases hv : v ∈ B
        · have hle2 : Real.exp (-(κ / 2) * (u - v) ^ 2) * (f1 u * f1 v) ≤ f1 u * gB v := by
            rw [show gB v = f1 v from Set.indicator_of_mem hv f1]
            exact mul_le_of_le_one_left (mul_nonneg (hf1_nn u) (hf1_nn v)) hkin1
          rw [hexp_split]; dsimp only [dom]
          nlinarith [mul_nonneg (hgB_nn u) (hf1_nn v), mul_nonneg (Real.exp_pos (-(κ / 2) * (Real.pi / β) ^ 2)).le (mul_nonneg (hf1_nn u) (hf1_nn v))]
        · -- Both `|u| > π/(2β)` and `|v| > π/(2β)` with `u * v ≤ 0` ⇒ `|u - v| = |u| + |v| > π / β`!
          have hu_gt : Real.pi / (2 * β) < |u| := by
            by_contra hle; push Not at hle; exact hu (abs_le.mp hle)
          have hv_gt : Real.pi / (2 * β) < |v| := by
            by_contra hle; push Not at hle; exact hv (abs_le.mp hle)
          have hsep : Real.pi / β ≤ |u - v| := by
            have hhalf_pos : 0 < Real.pi / (2 * β) := by positivity
            have hhalf_add : Real.pi / (2 * β) + Real.pi / (2 * β) = Real.pi / β := by ring
            rcases le_total 0 u with hu0 | hu0
            · rw [abs_of_nonneg hu0] at hu_gt
              have hu_pos : 0 < u := hhalf_pos.trans hu_gt
              have hv0 : v ≤ 0 := by
                by_contra hvpos; push Not at hvpos; nlinarith
              rw [abs_of_nonpos hv0] at hv_gt
              rw [abs_of_nonneg (by linarith : 0 ≤ u - v)]; linarith
            · rw [abs_of_nonpos hu0] at hu_gt
              have hu_neg : u < 0 := by linarith
              have hv0 : 0 ≤ v := by
                by_contra hvneg; push Not at hvneg; nlinarith
              rw [abs_of_nonneg hv0] at hv_gt
              rw [abs_of_nonpos (by linarith : u - v ≤ 0)]; linarith
          have hsq : (Real.pi / β) ^ 2 ≤ (u - v) ^ 2 := by
            have := mul_self_le_mul_self (by positivity) hsep; simpa [sq, sq_abs] using this
          have hkin2 : Real.exp (-(κ / 2) * (u - v) ^ 2) ≤ Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          rw [hexp_split]; dsimp only [dom]
          have hle3 := mul_le_mul_of_nonneg_right hkin2 (mul_nonneg (hf1_nn u) (hf1_nn v))
          nlinarith [mul_nonneg (hgB_nn u) (hf1_nn v), mul_nonneg (hf1_nn u) (hgB_nn v)]
    · dsimp only [dom]
      exact add_nonneg (add_nonneg (mul_nonneg (hgB_nn u) (hf1_nn v)) (mul_nonneg (hf1_nn u) (hgB_nn v)))
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf1_nn u) (hf1_nn v)))
  have hlhs_int : Integrable (fun p : ℝ × ℝ => if p.1 * p.2 ≤ 0 then
      Real.exp (-(κ / 2) * (p.1 - p.2) ^ 2 - shiftedCosPot m_γ μ β p.1 - shiftedCosPot m_γ μ β p.2) else 0)
      (volume.prod volume) := by
    refine hdom_int.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hmeas : Measurable (fun p : ℝ × ℝ => if p.1 * p.2 ≤ 0 then
          Real.exp (-(κ / 2) * (p.1 - p.2) ^ 2 - shiftedCosPot m_γ μ β p.1 - shiftedCosPot m_γ μ β p.2) else 0) :=
        Measurable.ite (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const)
          (by unfold shiftedCosPot; fun_prop) measurable_const
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])]; exact hpt p
  have hmono := integral_mono hlhs_int hdom_int hpt
  have hdom_eval : ∫ p : ℝ × ℝ, dom p ∂(volume.prod volume) =
      2 * (∫ u in B, f1 u) * (∫ v, f1 v) + Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) * (∫ u, f1 u) ^ 2 := by
    have ha1 : Integrable (fun p : ℝ × ℝ => gB p.1 * f1 p.2 + f1 p.1 * gB p.2) (volume.prod volume) :=
      (hgB_int.mul_prod hf1_int).add (hf1_int.mul_prod hgB_int)
    dsimp only [dom]
    rw [integral_add ha1 ((hf1_int.mul_prod hf1_int).const_mul _),
      integral_add (hgB_int.mul_prod hf1_int) (hf1_int.mul_prod hgB_int),
      integral_const_mul,
      integral_prod_mul (f := gB) (g := f1), integral_prod_mul (f := f1) (g := gB),
      integral_prod_mul (f := f1) (g := f1),
      integral_indicator measurableSet_Icc]
    ring
  rw [hdom_eval] at hmono
  have hbar := setIntegral_barrier_exp_neg_shiftedCosPot_le hm hβ hμ_pos.le
  have hall := integral_exp_neg_shiftedCosPot_le hm hβ hμ
  have hbar_nn : 0 ≤ ∫ u in B, f1 u := integral_nonneg fun _ => (Real.exp_pos _).le
  have hall_nn : 0 ≤ ∫ u, f1 u := integral_nonneg fun _ => (Real.exp_pos _).le
  have h1 : 2 * (∫ u in B, f1 u) * (∫ v, f1 v) ≤
      2 * ((Real.pi / β) * Real.exp (-μ)) * (laplaceConst m_γ β / (β * Real.sqrt μ)) := by
    have := mul_le_mul hbar hall hall_nn (by positivity)
    linarith
  have h2 : (∫ u, f1 u) ^ 2 ≤ (laplaceConst m_γ β / (β * Real.sqrt μ)) ^ 2 := by
    have := mul_self_le_mul_self hall_nn hall; simpa [sq] using this
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(κ / 2) * (Real.pi / β) ^ 2)).le
  exact hmono.trans (add_le_add h1 h3)

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

