/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNLowGenusBoxInt

/-!
# Weyl-Integration Small-Ball Boltzmann Lower Bound for All-`N` (`N ≥ 2`) `SU(N)`

Combines the real Weyl integration formula and denominator upper bound of `SUNLowGenusBoxInt`
with an explicit well-separated sub-box `Q_κ ⊂ [-π, π]^{N-1}` to prove that the continuous
near-identity cutoff `suNSmallBallCutoff r₀ κ (N - Re Tr U)` carries uniformly positive
probability mass and `κ * (N - Re Tr U)` expectation under the single-plaquette Wilson Boltzmann
measure for all sufficiently large `κ`.
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.Lie SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.GrossWittenWadia

noncomputable section

/-- Continuous piecewise-linear bump function supported on `[0, r₀ / κ]` and equal to `1` on
`[0, r₀ / (2 κ)]`. -/
def suNSmallBallCutoff (r₀ κ t : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * κ * t / r₀))

lemma continuous_suNSmallBallCutoff (r₀ κ : ℝ) : Continuous (suNSmallBallCutoff r₀ κ) := by
  unfold suNSmallBallCutoff; fun_prop

lemma suNSmallBallCutoff_nonneg (r₀ κ t : ℝ) : 0 ≤ suNSmallBallCutoff r₀ κ t := le_max_left _ _

lemma suNSmallBallCutoff_le_one (r₀ κ t : ℝ) : suNSmallBallCutoff r₀ κ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma suNSmallBallCutoff_eq_zero_of_ge {r₀ κ t : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ) (ht : r₀ / κ ≤ t) :
    suNSmallBallCutoff r₀ κ t = 0 := by
  unfold suNSmallBallCutoff
  have hle : 2 - 2 * κ * t / r₀ ≤ 0 := by
    have h1 : r₀ ≤ κ * t := by have := (div_le_iff₀ hκ).mp ht; linarith
    have h2 : 1 ≤ κ * t / r₀ := (one_le_div hr₀).mpr h1
    linarith [show 2 * κ * t / r₀ = 2 * (κ * t / r₀) by ring]
  exact max_eq_left ((min_le_right _ _).trans hle)

lemma suNSmallBallCutoff_eq_one_of_le {r₀ κ t : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ)
    (ht : t ≤ r₀ / (2 * κ)) : suNSmallBallCutoff r₀ κ t = 1 := by
  unfold suNSmallBallCutoff
  have hge : 1 ≤ 2 - 2 * κ * t / r₀ := by
    have h1 : 2 * κ * t ≤ r₀ := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * κ)).mp ht; linarith
    have h2 : 2 * κ * t / r₀ ≤ 1 := (div_le_one hr₀).mpr h1
    linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

/-- **Weyl-Integration Small-Ball Boltzmann Lower Bound (`N ≥ 2`):**
for any `r₀ > 0`, the continuous cutoff `suNSmallBallCutoff r₀ κ (N - Re Tr U)` supported on
`D(U) ≤ r₀ / κ` carries uniformly positive probability mass and `κ * D(U)` expectation under
`exp(κ Re Tr U) dμ / Z(N κ)` for all sufficiently large `κ`. -/
theorem suN_boltzmann_smallBall_lower {N : ℕ} (hN : 2 ≤ N) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c₁ c₂ κ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ κ₀ ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
      c₁ ≤ (κ / linkPartition N ((N : ℝ) * κ)) *
          ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
            suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re)
              ∂(suNHaarMeasure N) ∧
      c₂ ≤ (1 / linkPartition N ((N : ℝ) * κ)) *
          ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
            suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let d : ℕ := N - 1
  let M : ℕ := N * (N - 1) / 2
  have h2M : 2 * M = N * (N - 1) := by
    have heven : Even (N * (N - 1)) := by
      rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    rcases heven with ⟨t, ht⟩; dsimp only [M]; omega
  have hdim_eq : (2 * (M : ℝ) + (d : ℝ)) / 2 = ((N : ℝ) ^ 2 - 1) / 2 := by
    have h1 : ((2 * M : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      rw [h2M, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h2 : (d : ℝ) = (N : ℝ) - 1 := by
      dsimp only [d]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    push_cast at h1; linarith
  obtain ⟨C_den, hCden_pos, hden_upper⟩ := suN_weyl_den_upper hN
  let η : ℝ := Real.sqrt r₀ / (4 * (N : ℝ) ^ 3)
  have hη_pos : 0 < η := by positivity
  let κ₀ : ℝ := max 1 ((4 * (N : ℝ) ^ 2 * η / Real.pi) ^ 2)
  have hκ0_ge1 : 1 ≤ κ₀ := le_max_left _ _
  let c_box : ℝ := Real.exp (-r₀ / 2) * (4 * η ^ 2 / Real.pi ^ 2) ^ M * η ^ d
  have hcbox_pos : 0 < c_box := by positivity
  refine ⟨(2 * η ^ 2 / Real.pi ^ 2) * c_box / C_den, c_box / C_den, κ₀, by positivity, by positivity, hκ0_ge1, fun {κ} hκ => ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (hκ0_ge1.trans hκ)
  have hZ_pos : 0 < linkPartition N ((N : ℝ) * κ) := linkPartition_pos N ((N : ℝ) * κ)
  have htr_conj (V U : CompactSU N) : (V * U * V⁻¹).1.trace = U.1.trace := by
    change (V.1 * U.1 * V⁻¹.1).trace = U.1.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
  have hD_torus (θ : Fin d → ℝ) :
      (N : ℝ) - ((suNTorus N θ).1.trace).re = ∑ i : Fin N, (1 - Real.cos (suNAngle N θ i)) := by
    have hre : ((suNTorus N θ).1.trace).re = ∑ i : Fin N, Real.cos (suNAngle N θ i) := by
      simp only [suNTorus, Matrix.trace_diagonal, Complex.re_sum, suNTorusDiag_eq, Complex.exp_ofReal_mul_I_re]
    rw [hre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  let w_norm : ℝ := 1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ d)
  have hwn_pos : 0 < w_norm := by
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N); positivity
  have hZ_le : Real.exp (-(κ * (N : ℝ))) * linkPartition N ((N : ℝ) * κ) ≤
      w_norm * (C_den * κ ^ (-((N : ℝ) ^ 2 - 1) / 2)) := by
    have hlhs : Real.exp (-(κ * (N : ℝ))) * linkPartition N ((N : ℝ) * κ) =
        ∫ U : CompactSU N, Real.exp (-κ * ((N : ℝ) - (U.1.trace).re)) ∂(suNHaarMeasure N) := by
      unfold linkPartition linkWeight suNReTr
      rw [mul_div_cancel_left₀ _ hN0, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
        dsimp only; rw [← Real.exp_add]; congr 1; ring)
    have hweyl := suN_weyl_integral_real hN (fun U : CompactSU N => Real.exp (-κ * ((N : ℝ) - (U.1.trace).re)))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (suNReTr_continuous N))))
      (fun V U => by rw [htr_conj])
    rw [hlhs, hweyl]
    exact mul_le_mul_of_nonneg_left (hden_upper hκ_pos) hwn_pos.le
  let lo : Fin d → ℝ := fun j => ((2 * (j.1 : ℝ) + 1) * η) / Real.sqrt κ
  let hi : Fin d → ℝ := fun j => ((2 * (j.1 : ℝ) + 2) * η) / Real.sqrt κ
  have h4N2_le : 4 * (N : ℝ) ^ 2 * η / Real.sqrt κ ≤ Real.pi := by
    have hsq : (4 * (N : ℝ) ^ 2 * η / Real.pi) ^ 2 ≤ κ := (le_max_right _ _).trans hκ
    have h1 : 4 * (N : ℝ) ^ 2 * η / Real.pi ≤ Real.sqrt κ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (N : ℝ) ^ 2 * η / Real.pi)]
      exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hκ_pos)]
    have h2 := (div_le_iff₀ Real.pi_pos).mp h1; linarith
  have hord (j : Fin d) : -Real.pi ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ Real.pi := by
    have hj_le : 2 * (j.1 : ℝ) + 2 ≤ 4 * (N : ℝ) ^ 2 := by
      have h1 : (j.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j.1 ≤ N)
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    refine ⟨by linarith [Real.pi_pos, show 0 ≤ lo j by positivity],
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg κ),
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le hη_pos.le) (Real.sqrt_nonneg κ)).trans h4N2_le⟩
  have hbox_vol : ∏ i : Fin d, (hi i - lo i) = η ^ d * κ ^ (-(d : ℝ) / 2) := by
    have hstep (i : Fin d) : hi i - lo i = η / Real.sqrt κ := by dsimp only [hi, lo]; ring
    simp_rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (κ ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul hκ_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hκ_pos.le]; congr 2; ring
  have hbox_props (θ : Fin d → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (lo i) (hi i)) :
      (2 * η ^ 2 / Real.pi ^ 2) / κ ≤ (N : ℝ) - ((suNTorus N θ).1.trace).re ∧
      (N : ℝ) - ((suNTorus N θ).1.trace).re ≤ r₀ / (2 * κ) ∧
      (4 * η ^ 2 / Real.pi ^ 2) ^ M * κ ^ (-(M : ℝ)) ≤ suNWeylDensity N θ := by
    have hθ_hi (j : Fin d) : θ j ≤ (2 * (N : ℝ) * η) / Real.sqrt κ := by
      refine (hθ j).2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hη_pos.le) (Real.sqrt_nonneg κ))
      have : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ N)
      linarith
    have hθ_lo (j : Fin d) : η / Real.sqrt κ ≤ θ j :=
      (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j.1]) (Real.sqrt_nonneg κ)).trans (hθ j).1
    have hD_lo : (2 * η ^ 2 / Real.pi ^ 2) / κ ≤ (N : ℝ) - ((suNTorus N θ).1.trace).re := by
      rw [hD_torus]
      have h1 : 1 - Real.cos (θ ⟨0, by omega⟩) ≤ ∑ i : Fin N, (1 - Real.cos (suNAngle N θ i)) := by
        have := Finset.single_le_sum (fun i _ => sub_nonneg.mpr (Real.cos_le_one (suNAngle N θ i)))
          (Finset.mem_univ (⟨0, by omega⟩ : Fin N))
        simpa [suNAngle, show 0 < N - 1 by omega] using this
      have h0_pi : |θ ⟨0, by omega⟩| ≤ Real.pi := by
        rw [abs_of_nonneg (le_trans (by positivity) (hθ_lo ⟨0, by omega⟩))]
        exact (hθ ⟨0, by omega⟩).2.trans (hord ⟨0, by omega⟩).2.2
      have hge_η : (η / Real.sqrt κ) ^ 2 ≤ θ ⟨0, by omega⟩ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hθ_lo ⟨0, by omega⟩) 2
      rw [div_pow, Real.sq_sqrt hκ_pos.le] at hge_η
      have h2 : (2 * η ^ 2 / Real.pi ^ 2) / κ ≤ (2 / Real.pi ^ 2) * θ ⟨0, by omega⟩ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hge_η (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)
        linarith [show (2 / Real.pi ^ 2) * (η ^ 2 / κ) = (2 * η ^ 2 / Real.pi ^ 2) / κ by ring]
      exact h2.trans ((one_sub_cos_ge_sq_lg h0_pi).trans h1)
    have hD_hi : (N : ℝ) - ((suNTorus N θ).1.trace).re ≤ r₀ / (2 * κ) := by
      rw [hD_torus]
      have h1cos (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
        have hsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (Real.abs_sin_le_abs (x := x / 2))
        rw [sq_abs, sq_abs] at hsq
        have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
          rw [show Real.cos x = Real.cos (2 * (x / 2)) from congrArg Real.cos (by ring),
            Real.cos_two_mul', Real.cos_sq']; ring
        linarith
      have hlast_le : |suNAngle N θ ⟨d, by omega⟩| ≤ (2 * (N : ℝ) ^ 2 * η) / Real.sqrt κ := by
        have hsum : suNAngle N θ ⟨d, by omega⟩ = -∑ j : Fin d, θ j := by simp [suNAngle, d]
        rw [hsum, abs_neg]
        calc |∑ j : Fin d, θ j| ≤ ∑ j : Fin d, |θ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, (2 * (N : ℝ) * η) / Real.sqrt κ := Finset.sum_le_sum fun j _ => by
              rw [abs_of_nonneg (le_trans (by positivity) (hθ_lo j))]; exact hθ_hi j
          _ = (d : ℝ) * ((2 * (N : ℝ) * η) / Real.sqrt κ) := by simp [Finset.sum_const]
          _ ≤ (N : ℝ) * ((2 * (N : ℝ) * η) / Real.sqrt κ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d ≤ N)) (by positivity)
          _ = (2 * (N : ℝ) ^ 2 * η) / Real.sqrt κ := by ring
      have hang_sq (i : Fin N) : suNAngle N θ i ^ 2 ≤ (4 * (N : ℝ) ^ 4 * η ^ 2) / κ := by
        by_cases hi : i.1 < d
        · have h1 : |suNAngle N θ i| ≤ (2 * (N : ℝ) ^ 2 * η) / Real.sqrt κ := by
            have heq : suNAngle N θ i = θ ⟨i.1, hi⟩ := by simp [suNAngle, d, hi]
            rw [heq, abs_of_nonneg (le_trans (by positivity) (hθ_lo ⟨i.1, hi⟩))]
            exact (hθ_hi ⟨i.1, hi⟩).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith [hN1R]) hη_pos.le) (Real.sqrt_nonneg κ))
          have h2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
          rwa [sq_abs, div_pow, Real.sq_sqrt hκ_pos.le,
            show (2 * (N : ℝ) ^ 2 * η) ^ 2 = 4 * (N : ℝ) ^ 4 * η ^ 2 by ring] at h2
        · have hi_eq : i = ⟨d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
          rw [hi_eq]
          have h2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlast_le
          rwa [sq_abs, div_pow, Real.sq_sqrt hκ_pos.le,
            show (2 * (N : ℝ) ^ 2 * η) ^ 2 = 4 * (N : ℝ) ^ 4 * η ^ 2 by ring] at h2
      calc ∑ i : Fin N, (1 - Real.cos (suNAngle N θ i))
          ≤ ∑ i : Fin N, suNAngle N θ i ^ 2 / 2 := Finset.sum_le_sum fun i _ => h1cos _
        _ ≤ ∑ _i : Fin N, ((4 * (N : ℝ) ^ 4 * η ^ 2) / κ) / 2 :=
            Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hang_sq i) zero_le_two
        _ = (2 * (N : ℝ) ^ 5 * η ^ 2) / κ := by simp [Finset.sum_const]; ring
        _ ≤ r₀ / (2 * κ) := by
            have hη2 : η ^ 2 = r₀ / (16 * (N : ℝ) ^ 6) := by
              dsimp only [η]; rw [div_pow, Real.sq_sqrt hr₀.le]; ring
            rw [hη2, show 2 * (N : ℝ) ^ 5 * (r₀ / (16 * (N : ℝ) ^ 6)) / κ = r₀ / (8 * (N : ℝ) * κ) by
              field_simp [hN0, hκ_pos.ne']; ring]
            exact div_le_div_of_nonneg_left hr₀.le (by positivity) (by nlinarith)
    have hdens_lo : (4 * η ^ 2 / Real.pi ^ 2) ^ M * κ ^ (-(M : ℝ)) ≤ suNWeylDensity N θ := by
      rw [suNWeylDensity_eq_sin_sq, show (4 * η ^ 2 / Real.pi ^ 2) ^ M * κ ^ (-(M : ℝ)) =
          ((4 * η ^ 2 / Real.pi ^ 2) / κ) ^ M by
        rw [Real.rpow_neg hκ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow],
        show M = (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card from
          (card_upperPairs_lg N).symm, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
      have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
      have hp1_d : p.1.1 < d := by have := p.2.isLt; dsimp [d]; omega
      have hdiff_bounds : η / Real.sqrt κ ≤ |suNAngle N θ p.1 - suNAngle N θ p.2| ∧
          |suNAngle N θ p.1 - suNAngle N θ p.2| ≤ Real.pi := by
        by_cases hp2_d : p.2.1 < d
        · have heq1 : suNAngle N θ p.1 = θ ⟨p.1.1, hp1_d⟩ := by simp [suNAngle, d, hp1_d]
          have heq2 : suNAngle N θ p.2 = θ ⟨p.2.1, hp2_d⟩ := by simp [suNAngle, d, hp2_d]
          rw [heq1, heq2]
          have hgap : η / Real.sqrt κ ≤ θ ⟨p.2.1, hp2_d⟩ - θ ⟨p.1.1, hp1_d⟩ := by
            have h1 := (hθ ⟨p.2.1, hp2_d⟩).1; have h2 := (hθ ⟨p.1.1, hp1_d⟩).2
            have hle : (p.1.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast hlt
            have hsub : η / Real.sqrt κ ≤ lo ⟨p.2.1, hp2_d⟩ - hi ⟨p.1.1, hp1_d⟩ := by
              dsimp only [lo, hi]; rw [← sub_div]
              exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg κ)
            linarith
          have htop : θ ⟨p.2.1, hp2_d⟩ - θ ⟨p.1.1, hp1_d⟩ ≤ Real.pi := by
            have h2 := (hθ ⟨p.2.1, hp2_d⟩).2.trans (hord ⟨p.2.1, hp2_d⟩).2.2
            have h1 := le_trans (by positivity : (0 : ℝ) ≤ η / Real.sqrt κ) (hθ_lo ⟨p.1.1, hp1_d⟩)
            linarith
          rw [abs_sub_comm, abs_of_nonneg (le_trans (by positivity) hgap)]; exact ⟨hgap, htop⟩
        · have heq1 : suNAngle N θ p.1 = θ ⟨p.1.1, hp1_d⟩ := by simp [suNAngle, d, hp1_d]
          have heq2 : suNAngle N θ p.2 = -∑ j : Fin d, θ j := by simp [suNAngle, d, hp2_d]
          rw [heq1, heq2, sub_neg_eq_add]
          have hsum_nn : 0 ≤ ∑ j : Fin d, θ j := Finset.sum_nonneg fun j _ => le_trans (by positivity) (hθ_lo j)
          have hgap : η / Real.sqrt κ ≤ θ ⟨p.1.1, hp1_d⟩ + ∑ j : Fin d, θ j := by linarith [hθ_lo ⟨p.1.1, hp1_d⟩]
          have htop : θ ⟨p.1.1, hp1_d⟩ + ∑ j : Fin d, θ j ≤ Real.pi := by
            have hsum_le : ∑ j : Fin d, θ j ≤ (d : ℝ) * ((2 * (N : ℝ) * η) / Real.sqrt κ) :=
              (Finset.sum_le_sum fun j _ => hθ_hi j).trans_eq (by simp [Finset.sum_const])
            have htot : θ ⟨p.1.1, hp1_d⟩ + ∑ j : Fin d, θ j ≤ (2 * (N : ℝ) ^ 2 * η) / Real.sqrt κ := by
              have hdN : (1 : ℝ) + (d : ℝ) = (N : ℝ) := by
                dsimp only [d]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
              calc θ ⟨p.1.1, hp1_d⟩ + ∑ j : Fin d, θ j
                  ≤ (2 * (N : ℝ) * η) / Real.sqrt κ + (d : ℝ) * ((2 * (N : ℝ) * η) / Real.sqrt κ) :=
                    add_le_add (hθ_hi _) hsum_le
                _ = ((1 : ℝ) + (d : ℝ)) * ((2 * (N : ℝ) * η) / Real.sqrt κ) := by ring
                _ = (2 * (N : ℝ) ^ 2 * η) / Real.sqrt κ := by rw [hdN]; ring
            exact htot.trans ((div_le_div_of_nonneg_right
              (show 2 * (N : ℝ) ^ 2 * η ≤ 4 * (N : ℝ) ^ 2 * η by
                linarith [show 0 ≤ (N : ℝ) ^ 2 * η by positivity])
              (Real.sqrt_nonneg κ)).trans h4N2_le)
          rw [abs_of_nonneg (le_trans (by positivity) hgap)]; exact ⟨hgap, htop⟩
      have hsq : η ^ 2 / κ ≤ (suNAngle N θ p.1 - suNAngle N θ p.2) ^ 2 := by
        have h := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hdiff_bounds.1
        rwa [div_pow, Real.sq_sqrt hκ_pos.le, sq_abs] at h
      have h1 : (4 * η ^ 2 / Real.pi ^ 2) / κ ≤ (4 / Real.pi ^ 2) * (suNAngle N θ p.1 - suNAngle N θ p.2) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 / Real.pi ^ 2)
        linarith [show (4 / Real.pi ^ 2) * (η ^ 2 / κ) = (4 * η ^ 2 / Real.pi ^ 2) / κ by ring]
      exact h1.trans (four_sin_sq_half_ge hdiff_bounds.2)
    exact ⟨hD_lo, hD_hi, hdens_lo⟩
  have hκ_comb : κ ^ (-(M : ℝ)) * κ ^ (-(d : ℝ) / 2) = κ ^ (-((N : ℝ) ^ 2 - 1) / 2) := by
    rw [← Real.rpow_add hκ_pos]; congr 1; linarith [hdim_eq]
  have hnum2_ge : w_norm * (c_box * κ ^ (-((N : ℝ) ^ 2 - 1) / 2)) ≤
      Real.exp (-(κ * (N : ℝ))) * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N) := by
    have hrew : Real.exp (-(κ * (N : ℝ))) * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N) =
        ∫ U : CompactSU N, Real.exp (-κ * ((N : ℝ) - (U.1.trace).re)) *
          suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
        dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hweyl := suN_weyl_integral_real hN
      (fun U : CompactSU N => Real.exp (-κ * ((N : ℝ) - (U.1.trace).re)) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re))
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (suNReTr_continuous N)))).mul
        ((continuous_suNSmallBallCutoff r₀ κ).comp (continuous_const.sub (suNReTr_continuous N))))
      (fun V U => by rw [htr_conj])
    rw [hrew, hweyl]
    refine mul_le_mul_of_nonneg_left ?_ hwn_pos.le
    have hsub := boxIntegralR_subbox_lower d lo hi
      (f := fun θ => Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - ((suNTorus N θ).1.trace).re) * suNWeylDensity N θ)
      (Real.exp (-r₀ / 2) * ((4 * η ^ 2 / Real.pi ^ 2) ^ M * κ ^ (-(M : ℝ))))
      hord
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        ((suNReTr_continuous N).comp (continuous_suNTorus N))))).mul
        ((continuous_suNSmallBallCutoff r₀ κ).comp (continuous_const.sub
          ((suNReTr_continuous N).comp (continuous_suNTorus N))))).mul (continuous_suNWeylDensity_lg N))
      (fun θ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (suNSmallBallCutoff_nonneg _ _ _))
        (by unfold suNWeylDensity; positivity))
      fun θ hθ => by
        obtain ⟨_, hD_hi, hdens_lo⟩ := hbox_props θ hθ
        rw [suNSmallBallCutoff_eq_one_of_le hr₀ hκ_pos hD_hi, mul_one]
        have hexp_ge : Real.exp (-r₀ / 2) ≤ Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) := by
          apply Real.exp_le_exp.mpr
          have h1 := (le_div_iff₀ (by positivity : 0 < 2 * κ)).mp hD_hi; linarith
        exact mul_le_mul hexp_ge hdens_lo (by positivity) (Real.exp_pos _).le
    rw [hbox_vol] at hsub
    refine (le_of_eq ?_).trans hsub
    dsimp only [c_box]; rw [← hκ_comb]; ring
  have hnum1_ge : w_norm * ((2 * η ^ 2 / Real.pi ^ 2) * c_box * κ ^ (-((N : ℝ) ^ 2 - 1) / 2)) ≤
      Real.exp (-(κ * (N : ℝ))) * (κ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N)) := by
    have hrew : Real.exp (-(κ * (N : ℝ))) * (κ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N)) =
        ∫ U : CompactSU N, κ * Real.exp (-κ * ((N : ℝ) - (U.1.trace).re)) *
          suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
        dsimp only
        have h1 : Real.exp (-(κ * (N : ℝ))) * Real.exp (κ * (U.1.trace).re) =
            Real.exp (-κ * ((N : ℝ) - (U.1.trace).re)) := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-(κ * (N : ℝ))) * (κ * (Real.exp (κ * (U.1.trace).re) *
              suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re)))
            = κ * (Real.exp (-(κ * (N : ℝ))) * Real.exp (κ * (U.1.trace).re)) *
              suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re) := by ring
          _ = _ := by rw [h1])
    have hweyl := suN_weyl_integral_real hN
      (fun U : CompactSU N => κ * Real.exp (-κ * ((N : ℝ) - (U.1.trace).re)) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re))
      ((((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (suNReTr_continuous N))))).mul
        ((continuous_suNSmallBallCutoff r₀ κ).comp (continuous_const.sub (suNReTr_continuous N))))).mul
        (continuous_const.sub (suNReTr_continuous N)))
      (fun V U => by rw [htr_conj])
    rw [hrew, hweyl]
    refine mul_le_mul_of_nonneg_left ?_ hwn_pos.le
    have hsub := boxIntegralR_subbox_lower d lo hi
      (f := fun θ => κ * Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) *
        suNSmallBallCutoff r₀ κ ((N : ℝ) - ((suNTorus N θ).1.trace).re) *
        ((N : ℝ) - ((suNTorus N θ).1.trace).re) * suNWeylDensity N θ)
      ((2 * η ^ 2 / Real.pi ^ 2) * (Real.exp (-r₀ / 2) * ((4 * η ^ 2 / Real.pi ^ 2) ^ M * κ ^ (-(M : ℝ)))))
      hord
      (((((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        ((suNReTr_continuous N).comp (continuous_suNTorus N)))))).mul
        ((continuous_suNSmallBallCutoff r₀ κ).comp (continuous_const.sub
          ((suNReTr_continuous N).comp (continuous_suNTorus N))))).mul
        (continuous_const.sub ((suNReTr_continuous N).comp (continuous_suNTorus N))))).mul
        (continuous_suNWeylDensity_lg N))
      (fun θ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ_pos.le (Real.exp_pos _).le)
        (suNSmallBallCutoff_nonneg _ _ _)) (sub_nonneg.mpr ((abs_le.mp (abs_suNReTr_le N (suNTorus N θ))).2)))
        (by unfold suNWeylDensity; positivity))
      fun θ hθ => by
        obtain ⟨hD_lo, hD_hi, hdens_lo⟩ := hbox_props θ hθ
        rw [suNSmallBallCutoff_eq_one_of_le hr₀ hκ_pos hD_hi, mul_one]
        have hexp_ge : Real.exp (-r₀ / 2) ≤ Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) := by
          apply Real.exp_le_exp.mpr
          have h1 := (le_div_iff₀ (by positivity : 0 < 2 * κ)).mp hD_hi; linarith
        have hκD : 2 * η ^ 2 / Real.pi ^ 2 ≤ κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re) := by
          have h1 := mul_le_mul_of_nonneg_left hD_lo hκ_pos.le
          rwa [mul_div_cancel₀ _ hκ_pos.ne'] at h1
        calc (2 * η ^ 2 / Real.pi ^ 2) * (Real.exp (-r₀ / 2) * ((4 * η ^ 2 / Real.pi ^ 2) ^ M * κ ^ (-(M : ℝ))))
            ≤ (κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) *
                (Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) * suNWeylDensity N θ) :=
              mul_le_mul hκD (mul_le_mul hexp_ge hdens_lo (by positivity) (Real.exp_pos _).le)
                (by positivity) (mul_nonneg hκ_pos.le (sub_nonneg.mpr ((abs_le.mp (abs_suNReTr_le N (suNTorus N θ))).2)))
          _ = _ := by ring
    rw [hbox_vol] at hsub
    refine (le_of_eq ?_).trans hsub
    dsimp only [c_box]; rw [← hκ_comb]; ring
  have hden_pos : 0 < Real.exp (-(κ * (N : ℝ))) * linkPartition N ((N : ℝ) * κ) :=
    mul_pos (Real.exp_pos _) hZ_pos
  have hcancel : ∀ a : ℝ, 0 ≤ a →
      a / C_den = (w_norm * (a * κ ^ (-((N : ℝ) ^ 2 - 1) / 2))) /
        (w_norm * (C_den * κ ^ (-((N : ℝ) ^ 2 - 1) / 2))) := fun a _ => by
    have hpow_ne : κ ^ (-((N : ℝ) ^ 2 - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hκ_pos _).ne'
    field_simp [hwn_pos.ne', hCden_pos.ne', hpow_ne]
  have hpow_nn : 0 ≤ κ ^ (-((N : ℝ) ^ 2 - 1) / 2) := (Real.rpow_pos_of_pos hκ_pos _).le
  constructor
  · have hnn1 : 0 ≤ w_norm * ((2 * η ^ 2 / Real.pi ^ 2) * c_box * κ ^ (-((N : ℝ) ^ 2 - 1) / 2)) :=
      mul_nonneg hwn_pos.le (mul_nonneg (mul_nonneg (by positivity) hcbox_pos.le) hpow_nn)
    have hstep := div_le_div₀ (hnn1.trans hnum1_ge) hnum1_ge hden_pos hZ_le
    rw [← hcancel _ (mul_nonneg (by positivity) hcbox_pos.le)] at hstep
    refine hstep.trans_eq ?_
    field_simp [(Real.exp_pos _).ne', hZ_pos.ne']
  · have hnn2 : 0 ≤ w_norm * (c_box * κ ^ (-((N : ℝ) ^ 2 - 1) / 2)) :=
      mul_nonneg hwn_pos.le (mul_nonneg hcbox_pos.le hpow_nn)
    have hstep := div_le_div₀ (hnn2.trans hnum2_ge) hnum2_ge hden_pos hZ_le
    rw [← hcancel _ hcbox_pos.le] at hstep
    refine hstep.trans_eq ?_
    field_simp [(Real.exp_pos _).ne', hZ_pos.ne']

end
end SymmetryPhysics.YangMills2D.SUN
