/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletMomentsFree
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.U4Identity

/-!
# Exact Continuum Half-Dirichlet 3-Step Stein Identity and Local-Wick-Bound Non-Gaussianity

Proves:
1. **Unconditional exact finite-volume Half-Dirichlet connected 4-point identity
   (`dirHD_u4_exact_identity`):**
   for every `m > 0`, `lam > 0`, `L > 0`, `R : ℕ`, `(R : ℝ) < L / 2`, `g : TestFnR2` supported in `R`,
   and `h = (-Δ + m²) g`, expresses `u₄^{HD, L}(h) = S₄^{HD, L}(h, h, h, h) - 3 (S₂^{HD, L}(h, h))²`
   as the exact 6-term Stein / Schwinger–Dyson identity with `hdQuadDirSquare (g * g)` and
   `hdCubicDirSquare g`.
2. **Unconditional Cauchy–Schwarz / Hölder moment upper bounds (`dirHD_u4_le_of_moments`,
   `dirHD_u4_le_of_four_moments`):**
   drops the two nonnegative terms and bounds the three error terms solely in terms of `L²`/`L⁴`
   moments of `phiDirSquare h`, `phiDirSquare (g³)`, `hdQuadDirSquare (g²)`, and `hdCubicDirSquare g`.
3. **All-`lam > 0` strict non-Gaussianity from `DirichletLocalWickMoments`
   (`phi4R2HD_connected4_strict_neg_of_local_wick_bounds`,
   `phi4R2HD_not_gaussian_any_covariance_of_local_wick_bounds`):**
   combines `dirHD_u4_le_of_four_moments`, exponential `δC_L → 0` decay
   (`dirWickShiftUnit_interior_exp_le`, `dirHD_moment_shiftLin_le`), unconditional linear moments
   (`dirHD_moment_phi_cube_le`, `dirHD_moment_phi_massiveLap_le`), and the explicit hypothesis
   `DirichletLocalWickMoments m hm lam hlam.le` (shown non-vacuous at `lam = 0` by
   `dirichletLocalWickMoments_free`) to prove `u₄^{HD, ∞}(h) < 0` and exclude every Gaussian field
   of any covariance `G : TestFnR2 → TestFnR2 → ℝ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Exact Continuum Half-Dirichlet `u₄` Identity -/

/-- **Unconditional Exact Continuum Half-Dirichlet Connected 4-Point Identity:**
on every Dirichlet square `dirSquare 0 (0, 0) L` (`(R : ℝ) < L / 2`), for every `m > 0`,
`lam > 0`, `g : TestFnR2` supported in `R`, and `h = (-Δ + m²) g`, the connected 4-point function
`u₄^{HD, L}(h) = S₄^{HD, L}(h, h, h, h) - 3 (S₂^{HD, L}(h, h))²` satisfies the exact 6-term
3-step Stein / Schwinger–Dyson identity. -/
theorem dirHD_u4_exact_identity {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam.le
    let h := g.massiveLap m
    let g2 := g * g
    let g3 := g * g * g
    dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![h, h, h, h] -
        3 * (dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 2 ![h, h]) ^ 2 =
      -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * (∫ ω, phiDirSquare m hm 0 (0, 0) L hL g3 ω * hdCubicDirSquare m hm L hL g ω ∂μ)
        + 4 * lam * TestFnR2.l2Inner g h * (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ)
        - 12 * lam * (∫ ω, hdQuadDirSquare m hm L hL g2 ω * hdCubicDirSquare m hm L hL g ω *
            phiDirSquare m hm 0 (0, 0) L hL h ω ∂μ)
        - 4 * lam * (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 *
            (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ)
        + 12 * lam * (∫ ω, hdCubicDirSquare m hm L hL g ω * phiDirSquare m hm 0 (0, 0) L hL h ω ∂μ) ^ 2) := by
  intro μ h g2 g3
  have hsd2 := dirHD_schwinger_dyson_2pt hL R hLR hm hlam.le g hg
  have hsd4 := dirHD_schwinger_dyson_4pt hL R hLR hm hlam.le g hg
  have ha := dirHD_stein_hdCubic_linear hL R hLR hm hlam.le g hg
  have hb := dirHD_stein_hdCubic_linear_sq hL R hLR hm hlam.le g hg
  have hc := dirHD_stein_hdQuad_linear hL R hLR hm hlam.le g hg
  have hd := dirHD_stein_linear_cube hL R hLR hm hlam.le g hg
  dsimp only at hsd2 hsd4 ha hb hc hd
  have hS2_eq : dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 2 ![h, h] =
      ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ := by
    unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hS4_eq : dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![h, h, h, h] =
      ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ := by
    unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hC1_sym : ∫ ω, hdCubicDirSquare m hm L hL g ω * phiDirSquare m hm 0 (0, 0) L hL h ω ∂μ =
      ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * hdCubicDirSquare m hm L hL g ω ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hS2_eq] at hsd2 hsd4 ⊢; rw [hS4_eq] at hsd4 ⊢; rw [hC1_sym]
  have hS4 : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ =
      3 * TestFnR2.l2Inner g h * ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ -
      4 * lam * ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 3 * hdCubicDirSquare m hm L hL g ω ∂μ := by
    linarith [hsd4]
  have hS2 : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ =
      TestFnR2.l2Inner g h -
      4 * lam * ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * hdCubicDirSquare m hm L hL g ω ∂μ := by
    linarith [hsd2]
  dsimp only [μ, h, g2, g3] at hS4 hS2 ha hb hc hd ⊢
  rw [hS4, hS2, hb, hc, hd]
  linear_combination 4 * lam * TestFnR2.l2Inner g h * ha

/-! ### 2. Unconditional Cauchy–Schwarz / Hölder Moment Upper Bounds -/

/-- **Unconditional Cauchy–Schwarz / Hölder Upper Bound on `u₄^{HD, L}(h)`:**
drops the two nonnegative terms and bounds the three error terms by `L²`/`L⁴` moments. -/
theorem dirHD_u4_le_of_moments {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam.le
    let h := g.massiveLap m
    let g2 := g * g
    let g3 := g * g * g
    dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![h, h, h, h] -
        3 * (dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 2 ![h, h]) ^ 2 ≤
      -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g3 ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ)
        - 12 * lam * ((∫ ω, (hdQuadDirSquare m hm L hL g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ)
        - 4 * lam * Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ)) := by
  intro μ h g2 g3
  rw [dirHD_u4_exact_identity hL R hLR hm hlam g hg]
  have h1 := integral_mul_le_sqrt_mul_sqrt (measurable_phiDirSquare m hm 0 (0, 0) L hL g3)
    (measurable_hdCubicDirSquare m hm L hL g)
    (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le g3 2)
    (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam.le g 2)
  have h2 := integral_triple_le_rpow_quarter (measurable_hdQuadDirSquare m hm L hL g2)
    (measurable_hdCubicDirSquare m hm L hL g) (measurable_phiDirSquare m hm 0 (0, 0) L hL h)
    (integrable_dirHDMeasure_pow_hdQuadDirSquare hm hL hlam.le g2 4)
    (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam.le g 4)
    (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le h 2)
  have h3 : ∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 * (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ ≤
      Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) *
        Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt ((measurable_hdCubicDirSquare m hm L hL g).pow_const 2)
      ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 2)
      ((integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam.le g 4).congr (Eventually.of_forall fun _ => by ring))
      ((integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le h 4).congr (Eventually.of_forall fun _ => by ring))
    have ha : (fun ω => ((hdCubicDirSquare m hm L hL g ω) ^ 2) ^ 2) = fun ω => (hdCubicDirSquare m hm L hL g ω) ^ 4 :=
      funext fun _ => by ring
    have hb : (fun ω => ((phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2) ^ 2) = fun ω => (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 :=
      funext fun _ => by ring
    rwa [ha, hb] at hcs
  have hpos1 : 0 ≤ 4 * lam * TestFnR2.l2Inner g h * (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ) :=
    mul_nonneg (mul_nonneg (by positivity) (l2Inner_massiveLap_nonneg hm g)) (integral_nonneg fun _ => sq_nonneg _)
  have hpos2 : 0 ≤ 12 * lam * (∫ ω, hdCubicDirSquare m hm L hL g ω * phiDirSquare m hm 0 (0, 0) L hL h ω ∂μ) ^ 2 := by
    positivity
  have hinner :
      6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g3 ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ)
        - 12 * lam * ((∫ ω, (hdQuadDirSquare m hm L hL g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ)
        - 4 * lam * Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ≤
      6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * (∫ ω, phiDirSquare m hm 0 (0, 0) L hL g3 ω * hdCubicDirSquare m hm L hL g ω ∂μ)
        + 4 * lam * TestFnR2.l2Inner g h * (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ)
        - 12 * lam * (∫ ω, hdQuadDirSquare m hm L hL g2 ω * hdCubicDirSquare m hm L hL g ω *
            phiDirSquare m hm 0 (0, 0) L hL h ω ∂μ)
        - 4 * lam * (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 *
            (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ)
        + 12 * lam * (∫ ω, hdCubicDirSquare m hm L hL g ω * phiDirSquare m hm 0 (0, 0) L hL h ω ∂μ) ^ 2 := by
    dsimp only [μ, h, g2, g3] at h1 h2 h3 hpos1 hpos2 ⊢
    nlinarith [h1, h2, h3, hpos1, hpos2, hlam]
  dsimp only [μ, h, g2, g3] at hinner ⊢
  nlinarith [hinner, hlam]

/-- **Unconditional Four-Moment Upper Bound on `u₄^{HD, L}(h)`:**
depends solely on `∫ φ(h)⁴`, `∫ φ(g³)²`, `∫ (hdQuadDirSquare g²)⁴`, and `∫ (hdCubicDirSquare g)⁴`. -/
theorem dirHD_u4_le_of_four_moments {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam.le
    let h := g.massiveLap m
    let g2 := g * g
    let g3 := g * g * g
    dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![h, h, h, h] -
        3 * (dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 2 ![h, h]) ^ 2 ≤
      -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g3 ω) ^ 2 ∂μ) *
            ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
        - 12 * lam * ((∫ ω, (hdQuadDirSquare m hm L hL g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
        - 4 * lam * Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ)) := by
  intro μ h g2 g3
  have hbase := dirHD_u4_le_of_moments hL R hLR hm hlam g hg
  have hc := sqrt_integral_sq_le_rpow_quarter (μ := μ) (measurable_hdCubicDirSquare m hm L hL g)
    (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam.le g 4)
  have hp := sqrt_integral_sq_le_rpow_quarter (μ := μ) (measurable_phiDirSquare m hm 0 (0, 0) L hL h)
    (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le h 4)
  have ht1 : Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g3 ω) ^ 2 ∂μ) *
        Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g3 ω) ^ 2 ∂μ) *
        ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
  have ht2 : ((∫ ω, (hdQuadDirSquare m hm L hL g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ) ≤
      ((∫ ω, (hdQuadDirSquare m hm L hL g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hp (mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))
  have ht1' : 24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g3 ω) ^ 2 ∂μ) *
        Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ) ≤
      24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL g3 ω) ^ 2 ∂μ) *
        ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 24 * lam)
  have ht2' : 12 * lam * ((∫ ω, (hdQuadDirSquare m hm L hL g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 2 ∂μ) ≤
      12 * lam * ((∫ ω, (hdQuadDirSquare m hm L hL g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 12 * lam)
  nlinarith [hbase, ht1', ht2', hlam]

/-! ### 3. Strict Non-Gaussianity of `phi4R2HDSchwinger` from `DirichletLocalWickMoments` -/

/-- Combined error coefficient for the Half-Dirichlet `u₄` bound given local Wick constants `C2, C3`. -/
def dirU4ErrConst (m lam C2 C3 : ℝ) : ℝ :=
  24 * lam * Real.sqrt (momentConst1 m lam) * (8 * C3 + 1) ^ ((1 : ℝ) / 4) +
  12 * lam * (8 * C2 + 1) ^ ((1 : ℝ) / 4) * (8 * C3 + 1) ^ ((1 : ℝ) / 4) *
    (dirMomentConstH m lam) ^ ((1 : ℝ) / 4) +
  4 * lam * Real.sqrt (8 * C3 + 1) * Real.sqrt (dirMomentConstH m lam)

theorem dirU4ErrConst_nonneg {m lam C2 C3 : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) : 0 ≤ dirU4ErrConst m lam C2 C3 := by
  have hH := dirMomentConstH_nonneg hm lam
  have h1 := momentConst1_nonneg hm lam
  unfold dirU4ErrConst; positivity

/-- Explicit scale `ε₀ ∈ (0, 1/2]` at which the leading `-24 lam ∫ g_ε⁴` dominates the error terms. -/
def dirU4Scale (m lam C2 C3 : ℝ) : ℝ :=
  min (1 / 2) (3 * bumpL4 / (dirU4ErrConst m lam C2 C3 + 1))

theorem dirU4Scale_pos {m lam C2 C3 : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) :
    0 < dirU4Scale m lam C2 C3 := by
  have hE := dirU4ErrConst_nonneg hm hlam hC2 hC3
  have h4 := bumpL4_pos
  exact lt_min (by norm_num) (div_pos (by positivity) (by linarith))

private lemma dirHD_hdWick_moments_of_local {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (W : DirichletLocalWickMoments m hm lam hlam.le) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (Lnat : ℕ) (hLnat4 : 4 ≤ Lnat)
    (hq_exp : 8 * (dirShiftExpConst m * (bumpL2 / ε ^ 2)) ^ 4 * Real.exp (-((Lnat : ℝ) * m)) ≤ ε ^ (-(8 : ℝ) - 2 / 3))
    (hc_exp : 648 * dirShiftMomentConst m lam * ε ^ (-(1 : ℝ) / 3) * Real.exp (-((Lnat : ℝ) * m)) ≤ ε ^ (-(1 : ℝ))) :
    let L : ℝ := (Lnat : ℝ)
    have hL : 0 < L := by positivity
    let μ := dirHDMeasure m hm L hL lam hlam.le
    let g := scaledBumpR2 ε hε0
    (∫ ω, (hdQuadDirSquare m hm L hL (g * g) ω) ^ 4 ∂μ ≤ (8 * W.C2 + 1) * ε ^ (-(8 : ℝ) - 2 / 3)) ∧
    (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ ≤ (8 * W.C3 + 1) * ε ^ (-(1 : ℝ))) := by
  intro L hL μ g
  have hL4 : (4 : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast hLnat4
  have hε1 : ε ≤ 1 := by linarith
  have hg_supp : g.SupportedIn 1 := scaledBumpR2_supportedIn hε0 hε1
  have hQ_raw := W.quad_moment_le Lnat hLnat4 hε0 hε_half
  have hC_raw := W.cubic_moment_le Lnat hLnat4 hε0 hε_half
  have hShift := dirHD_moment_shiftLin_le hm hlam hL4 hε0 hε1
  let c_L : ℝ := L ^ 2 * ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L (g * g) x
  have hcL_bd : |c_L| ≤ dirShiftExpConst m * (bumpL2 / ε ^ 2) * Real.exp (-(L * m) / 4) := by
    have hsupp : ∀ y : ℝ × ℝ, dirPullback 0 (0, 0) L (g * g) y ≠ 0 →
        y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun y hy => by
      unfold dirPullback unitToDirSquare euclidIsom at hy; simp only [rot2D_zero] at hy
      by_contra hnot; apply hy; apply TestFnR2.supportedIn_mul hg_supp
      simp only [Set.mem_prod, Set.mem_Icc] at hnot; push Not at hnot
      by_cases h1' : y.1 < 1 / 4
      · exact Or.inl (by nlinarith)
      · by_cases h2' : 3 / 4 < y.1
        · exact Or.inr (Or.inl (by nlinarith))
        · push Not at h1' h2'; have h3' := hnot ⟨h1', h2'⟩
          by_cases h4' : y.2 < 1 / 4
          · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
          · push Not at h4'; exact Or.inr (Or.inr (Or.inr (by nlinarith [h3' h4'])))
    have hpb_nn : ∀ y, 0 ≤ dirPullback 0 (0, 0) L (g * g) y := fun y =>
      mul_nonneg (scaledBumpR2_nonneg hε0 _) (scaledBumpR2_nonneg hε0 _)
    have hpt_le : ∀ y ∈ unitSquare,
        0 ≤ dirWickShiftUnit (L * m) y * dirPullback 0 (0, 0) L (g * g) y ∧
        dirWickShiftUnit (L * m) y * dirPullback 0 (0, 0) L (g * g) y ≤
          (dirShiftExpConst m * Real.exp (-(L * m) / 4)) * dirPullback 0 (0, 0) L (g * g) y := fun y _ => by
      by_cases h0 : dirPullback 0 (0, 0) L (g * g) y = 0
      · simp [h0]
      · have hb := dirWickShiftUnit_interior_exp_le hm (L := L) (by linarith) (hsupp y h0)
        exact ⟨mul_nonneg hb.1 (hpb_nn y), mul_le_mul_of_nonneg_right hb.2 (hpb_nn y)⟩
    have hcL_nn : 0 ≤ c_L := mul_nonneg (sq_nonneg L) (setIntegral_nonneg measurableSet_unitSquare fun y hy => (hpt_le y hy).1)
    rw [abs_of_nonneg hcL_nn]
    have hint_gg : L ^ 2 * ∫ y in unitSquare, dirPullback 0 (0, 0) L (g * g) y = bumpL2 / ε ^ 2 := by
      have h1' := integral_dirPullback_mul_eq_l2Inner hL 1 (by linarith) g g hg_supp hg_supp
      have heq : (fun y => dirPullback 0 (0, 0) L (g * g) y) = fun y => dirPullback 0 (0, 0) L g y * dirPullback 0 (0, 0) L g y := rfl
      rw [heq, h1']; unfold TestFnR2.l2Inner
      rw [show (fun x => g.toFun x * g.toFun x) = fun x => (g.toFun x) ^ 2 from funext fun _ => (sq _).symm]
      exact scaledBumpR2_integral_sq hε0
    have hmon := setIntegral_mono_on (dirPullback_shift_L2 hm hL (g * g)).2.1
      ((integrableOn_dirPullback 0 (0, 0) L (g * g)).1.const_mul _) measurableSet_unitSquare fun y hy => (hpt_le y hy).2
    rw [integral_const_mul] at hmon
    calc c_L ≤ L ^ 2 * ((dirShiftExpConst m * Real.exp (-(L * m) / 4)) * ∫ y in unitSquare, dirPullback 0 (0, 0) L (g * g) y) :=
          mul_le_mul_of_nonneg_left hmon (sq_nonneg L)
      _ = (dirShiftExpConst m * Real.exp (-(L * m) / 4)) * (L ^ 2 * ∫ y in unitSquare, dirPullback 0 (0, 0) L (g * g) y) := by ring
      _ = _ := by rw [hint_gg]; ring
  constructor
  · have hint_q := integrable_dirHDMeasure_pow_quadDirSquare hm hL hlam.le (g * g) 4
    have hint_hq := integrable_dirHDMeasure_pow_hdQuadDirSquare hm hL hlam.le (g * g) 4
    have hpt := integral_mono hint_hq ((hint_q.add (integrable_const (c_L ^ 4))).const_mul 8)
      (fun ω => sub_pow_four_le (quadDirSquare m hm L hL (g * g) ω) c_L)
    rw [integral_const_mul] at hpt; dsimp only [Pi.add_apply] at hpt
    rw [integral_add hint_q (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul] at hpt
    have hc4 : 8 * c_L ^ 4 ≤ 8 * (dirShiftExpConst m * (bumpL2 / ε ^ 2)) ^ 4 * Real.exp (-(L * m)) := by
      have hle := pow_le_pow_left₀ (abs_nonneg c_L) hcL_bd 4
      have hsq4 : |c_L| ^ 4 = c_L ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have hrhs4 : (dirShiftExpConst m * (bumpL2 / ε ^ 2) * Real.exp (-(L * m) / 4)) ^ 4 =
          (dirShiftExpConst m * (bumpL2 / ε ^ 2)) ^ 4 * Real.exp (-(L * m)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [hsq4, hrhs4] at hle; linarith
    dsimp only [L] at hQ_raw ⊢; linarith
  · have hint_c := integrable_dirHDMeasure_pow_cubicDirSquare hm hL hlam.le g 4
    have hint_s := integrable_dirHDMeasure_pow_shiftLinDirSquare hm hL hlam.le g 4
    have hint_hc := integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam.le g 4
    have hpt := integral_mono hint_hc ((hint_c.add (hint_s.const_mul 81)).const_mul 8)
      (fun ω => by
        have h := sub_pow_four_le (cubicDirSquare m hm L hL g ω) (3 * shiftLinDirSquare m hm L hL g ω)
        simpa [hdCubicDirSquare, mul_pow, show (3 : ℝ) ^ 4 = 81 by norm_num] using h)
    rw [integral_const_mul] at hpt; dsimp only [Pi.add_apply] at hpt
    rw [integral_add hint_c (hint_s.const_mul _), integral_const_mul] at hpt
    dsimp only [L] at hC_raw hShift ⊢; linarith

private lemma sqrt_mul_rpow_le' {x C ε a b : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : x ≤ C * ε ^ a) (hab : a * (1 / 2) = b) :
    Real.sqrt x ≤ Real.sqrt C * ε ^ b := by
  calc Real.sqrt x ≤ Real.sqrt (C * ε ^ a) := Real.sqrt_le_sqrt hx
    _ = Real.sqrt C * Real.sqrt (ε ^ a) := Real.sqrt_mul hC _
    _ = Real.sqrt C * ε ^ b := by rw [Real.sqrt_eq_rpow (ε ^ a), ← Real.rpow_mul hε.le, hab]

private lemma rpow_quarter_mul_le' {x C ε a b : ℝ} (hx0 : 0 ≤ x) (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : x ≤ C * ε ^ a) (hab : a * (1 / 4) = b) :
    x ^ ((1 : ℝ) / 4) ≤ C ^ ((1 : ℝ) / 4) * ε ^ b := by
  calc x ^ ((1 : ℝ) / 4) ≤ (C * ε ^ a) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx (by norm_num)
    _ = C ^ ((1 : ℝ) / 4) * (ε ^ a) ^ ((1 : ℝ) / 4) := Real.mul_rpow hC (Real.rpow_nonneg hε.le _)
    _ = C ^ ((1 : ℝ) / 4) * ε ^ b := by rw [← Real.rpow_mul hε.le, hab]

private lemma dirHD_u4_le_of_local_wick_step {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (W : DirichletLocalWickMoments m hm lam hlam.le) (Lnat : ℕ) (hLnat4 : 4 ≤ Lnat)
    (hq_exp : 8 * (dirShiftExpConst m * (bumpL2 / (dirU4Scale m lam W.C2 W.C3) ^ 2)) ^ 4 *
      Real.exp (-((Lnat : ℝ) * m)) ≤ (dirU4Scale m lam W.C2 W.C3) ^ (-(8 : ℝ) - 2 / 3))
    (hc_exp : 648 * dirShiftMomentConst m lam * (dirU4Scale m lam W.C2 W.C3) ^ (-(1 : ℝ) / 3) *
      Real.exp (-((Lnat : ℝ) * m)) ≤ (dirU4Scale m lam W.C2 W.C3) ^ (-(1 : ℝ))) :
    let ε : ℝ := dirU4Scale m lam W.C2 W.C3
    have hε0 : 0 < ε := dirU4Scale_pos hm hlam W.hC2_nonneg W.hC3_nonneg
    let h : TestFnR2 := (scaledBumpR2 ε hε0).massiveLap m
    let L : ℝ := (Lnat : ℝ)
    have hL : 0 < L := by positivity
    dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![h, h, h, h] -
      3 * (dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 2 ![h, h]) ^ 2 ≤
      -12 * lam * bumpL4 * ε ^ (-(6 : ℝ)) := by
  intro ε hε0 h L hL
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε ≤ 1 := by linarith
  have hL4 : (4 : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast hLnat4
  let g := scaledBumpR2 ε hε0
  let μ := dirHDMeasure m hm L hL lam hlam.le
  have hbase := dirHD_u4_le_of_four_moments hL 1 (by linarith) hm hlam g (scaledBumpR2_supportedIn hε0 hε1)
  have h1 := dirHD_moment_phi_cube_le hm hlam hL4 hε0 hε1
  have hH := dirHD_moment_phi_massiveLap_le hm hlam hL4 hε0 hε_half
  obtain ⟨hQ, hC⟩ := dirHD_hdWick_moments_of_local hm hlam W hε0 hε_half Lnat hLnat4 hq_exp hc_exp
  have hm1 := momentConst1_nonneg hm lam; have hmH := dirMomentConstH_nonneg hm lam
  have hmQ : 0 ≤ 8 * W.C2 + 1 := by linarith [W.hC2_nonneg]
  have hmC : 0 ≤ 8 * W.C3 + 1 := by linarith [W.hC3_nonneg]
  have h1_s := sqrt_mul_rpow_le' hm1 hε0 h1 (by norm_num : (-(8 : ℝ) - 1 / 6) * (1 / 2) = -(4 : ℝ) - 1 / 12)
  have hH_s := sqrt_mul_rpow_le' hmH hε0 hH (by norm_num : (-(8 : ℝ) - 1 / 3) * (1 / 2) = -(4 : ℝ) - 1 / 6)
  have hH_q := rpow_quarter_mul_le' (integral_nonneg fun _ => by positivity) hmH hε0 hH
    (by norm_num : (-(8 : ℝ) - 1 / 3) * (1 / 4) = -(2 : ℝ) - 1 / 12)
  have hQ_q := rpow_quarter_mul_le' (integral_nonneg fun _ => by positivity) hmQ hε0 hQ
    (by norm_num : (-(8 : ℝ) - 2 / 3) * (1 / 4) = -(2 : ℝ) - 1 / 6)
  have hC_s := sqrt_mul_rpow_le' hmC hε0 hC (by norm_num : (-(1 : ℝ)) * (1 / 2) = -(1 : ℝ) / 2)
  have hC_q := rpow_quarter_mul_le' (integral_nonneg fun _ => by positivity) hmC hε0 hC
    (by norm_num : (-(1 : ℝ)) * (1 / 4) = -(1 : ℝ) / 4)
  have he1 : ε ^ (-(4 : ℝ) - 1 / 12) * ε ^ (-(1 : ℝ) / 4) ≤ ε ^ (-(14 : ℝ) / 3) := by
    rw [← Real.rpow_add hε0]; exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
  have he2 : ε ^ (-(2 : ℝ) - 1 / 6) * ε ^ (-(1 : ℝ) / 4) * ε ^ (-(2 : ℝ) - 1 / 12) ≤ ε ^ (-(14 : ℝ) / 3) := by
    rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]; exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
  have he3 : ε ^ (-(1 : ℝ) / 2) * ε ^ (-(4 : ℝ) - 1 / 6) = ε ^ (-(14 : ℝ) / 3) := by
    rw [← Real.rpow_add hε0]; norm_num
  have ht1 : 24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω) ^ 2 ∂μ) *
      (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      24 * lam * Real.sqrt (momentConst1 m lam) * (8 * W.C3 + 1) ^ ((1 : ℝ) / 4) * ε ^ (-(14 : ℝ) / 3) := by
    have hp := mul_le_mul h1_s hC_q (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
    have hm' := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 24 * lam)
    calc _ ≤ 24 * lam * (Real.sqrt (momentConst1 m lam) * ε ^ (-(4 : ℝ) - 1 / 12) *
          ((8 * W.C3 + 1) ^ ((1 : ℝ) / 4) * ε ^ (-(1 : ℝ) / 4))) := by simpa only [mul_assoc] using hm'
      _ = 24 * lam * Real.sqrt (momentConst1 m lam) * (8 * W.C3 + 1) ^ ((1 : ℝ) / 4) *
          (ε ^ (-(4 : ℝ) - 1 / 12) * ε ^ (-(1 : ℝ) / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he1 (by positivity)
  have ht2 : 12 * lam * (∫ ω, (hdQuadDirSquare m hm L hL (g * g) ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) *
      (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) *
      (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      12 * lam * (8 * W.C2 + 1) ^ ((1 : ℝ) / 4) * (8 * W.C3 + 1) ^ ((1 : ℝ) / 4) *
        (dirMomentConstH m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(14 : ℝ) / 3) := by
    have hp1 := mul_le_mul hQ_q hC_q (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
    have hp2 := mul_le_mul hp1 hH_q (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
    have hm' := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ 12 * lam)
    calc _ ≤ 12 * lam * (((8 * W.C2 + 1) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ) - 1 / 6)) *
          ((8 * W.C3 + 1) ^ ((1 : ℝ) / 4) * ε ^ (-(1 : ℝ) / 4)) *
          ((dirMomentConstH m lam) ^ ((1 : ℝ) / 4) * ε ^ (-(2 : ℝ) - 1 / 12))) := by simpa only [mul_assoc] using hm'
      _ = 12 * lam * (8 * W.C2 + 1) ^ ((1 : ℝ) / 4) * (8 * W.C3 + 1) ^ ((1 : ℝ) / 4) *
          (dirMomentConstH m lam) ^ ((1 : ℝ) / 4) *
          (ε ^ (-(2 : ℝ) - 1 / 6) * ε ^ (-(1 : ℝ) / 4) * ε ^ (-(2 : ℝ) - 1 / 12)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he2 (by positivity)
  have ht3 : 4 * lam * Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) *
      Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ≤
      4 * lam * Real.sqrt (8 * W.C3 + 1) * Real.sqrt (dirMomentConstH m lam) * ε ^ (-(14 : ℝ) / 3) := by
    have hp := mul_le_mul hC_s hH_s (Real.sqrt_nonneg _) (by positivity)
    have hm' := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 4 * lam)
    calc _ ≤ 4 * lam * (Real.sqrt (8 * W.C3 + 1) * ε ^ (-(1 : ℝ) / 2) *
          (Real.sqrt (dirMomentConstH m lam) * ε ^ (-(4 : ℝ) - 1 / 6))) := by simpa only [mul_assoc] using hm'
      _ = 4 * lam * Real.sqrt (8 * W.C3 + 1) * Real.sqrt (dirMomentConstH m lam) *
          (ε ^ (-(1 : ℝ) / 2) * ε ^ (-(4 : ℝ) - 1 / 6)) := by ring
      _ = _ := by rw [he3]
  have herr : dirU4ErrConst m lam W.C2 W.C3 * ε ^ (-(14 : ℝ) / 3) ≤ 3 * bumpL4 * ε ^ (-(6 : ℝ)) := by
    have hE_nn := dirU4ErrConst_nonneg hm hlam W.hC2_nonneg W.hC3_nonneg
    have hε_le : ε ≤ 3 * bumpL4 / (dirU4ErrConst m lam W.C2 W.C3 + 1) := min_le_right _ _
    have hE_mul : dirU4ErrConst m lam W.C2 W.C3 * ε ≤ 3 * bumpL4 := by
      have h1' : (dirU4ErrConst m lam W.C2 W.C3 + 1) * ε ≤ 3 * bumpL4 :=
        (le_div_iff₀ (by linarith)).mp hε_le |> fun h' => by linarith
      nlinarith
    have hpow_le : ε ^ ((4 : ℝ) / 3) ≤ ε := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
    have hsplit : ε ^ (-(14 : ℝ) / 3) = ε ^ ((4 : ℝ) / 3) * ε ^ (-(6 : ℝ)) := by
      rw [← Real.rpow_add hε0]; norm_num
    rw [hsplit]
    calc dirU4ErrConst m lam W.C2 W.C3 * (ε ^ ((4 : ℝ) / 3) * ε ^ (-(6 : ℝ)))
        = (dirU4ErrConst m lam W.C2 W.C3 * ε ^ ((4 : ℝ) / 3)) * ε ^ (-(6 : ℝ)) := by ring
      _ ≤ (dirU4ErrConst m lam W.C2 W.C3 * ε) * ε ^ (-(6 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hE_nn) (Real.rpow_nonneg hε0.le _)
      _ ≤ (3 * bumpL4) * ε ^ (-(6 : ℝ)) := mul_le_mul_of_nonneg_right hE_mul (Real.rpow_nonneg hε0.le _)
  have hg4 : ∫ x : ℝ × ℝ, (g.toFun x) ^ 4 = bumpL4 * ε ^ (-(6 : ℝ)) := scaledBumpR2_integral_four hε0
  rw [hg4] at hbase
  have hinner : 3 * bumpL4 * ε ^ (-(6 : ℝ)) ≤
      6 * (bumpL4 * ε ^ (-(6 : ℝ)))
      - 24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω) ^ 2 ∂μ) *
          ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
      - 12 * lam * ((∫ ω, (hdQuadDirSquare m hm L hL (g * g) ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
          ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
          ((∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
      - 4 * lam * Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) *
          Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) := by
    unfold dirU4ErrConst at herr; linarith [ht1, ht2, ht3, herr]
  have hmul : -4 * lam * (6 * (bumpL4 * ε ^ (-(6 : ℝ)))
      - 24 * lam * Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω) ^ 2 ∂μ) *
          ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
      - 12 * lam * ((∫ ω, (hdQuadDirSquare m hm L hL (g * g) ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
          ((∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
          ((∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
      - 4 * lam * Real.sqrt (∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 4 ∂μ) *
          Real.sqrt (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ)) ≤
      -12 * lam * bumpL4 * ε ^ (-(6 : ℝ)) := by
    calc _ ≤ -4 * lam * (3 * bumpL4 * ε ^ (-(6 : ℝ))) :=
          mul_le_mul_of_nonpos_left hinner (by linarith)
      _ = _ := by ring
  exact hbase.trans hmul

/-- **All-`lam > 0` Strict Non-Gaussianity of `phi4R2HDSchwinger` from `DirichletLocalWickMoments`:**
for every `m > 0`, `lam > 0`, given `W : DirichletLocalWickMoments m hm lam hlam.le` (verified
non-vacuous at `lam = 0` by `dirichletLocalWickMoments_free`), there exists an explicit test
function `h = (scaledBumpR2 ε₀).massiveLap m` with `u₄^{HD, ∞}(h) < 0`. -/
theorem phi4R2HD_connected4_strict_neg_of_local_wick_bounds {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (W : DirichletLocalWickMoments m hm lam hlam.le) :
    ∃ h : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0 := by
  let ε : ℝ := dirU4Scale m lam W.C2 W.C3
  have hε0 : 0 < ε := dirU4Scale_pos hm hlam W.hC2_nonneg W.hC3_nonneg
  let h : TestFnR2 := (scaledBumpR2 ε hε0).massiveLap m
  let A_q : ℝ := 8 * (dirShiftExpConst m * (bumpL2 / ε ^ 2)) ^ 4
  let A_c : ℝ := 648 * dirShiftMomentConst m lam * ε ^ (-(1 : ℝ) / 3)
  have hexp0 : Tendsto (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) * m))) atTop (𝓝 (0 : ℝ)) := by
    have htop : Tendsto (fun k : ℕ => -(((k + 1 : ℕ) : ℝ) * m)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hm)
    exact Real.tendsto_exp_atBot.comp htop
  have hev_q : ∀ᶠ k : ℕ in atTop, A_q * Real.exp (-(((k + 1 : ℕ) : ℝ) * m)) ≤ ε ^ (-(8 : ℝ) - 2 / 3) := by
    have hlim : Tendsto (fun k : ℕ => A_q * Real.exp (-(((k + 1 : ℕ) : ℝ) * m))) atTop (𝓝 (0 : ℝ)) := by
      simpa using hexp0.const_mul A_q
    exact (hlim.eventually (Iio_mem_nhds (Real.rpow_pos_of_pos hε0 (-(8 : ℝ) - 2 / 3)))).mono fun _ hk => le_of_lt hk
  have hev_c : ∀ᶠ k : ℕ in atTop, A_c * Real.exp (-(((k + 1 : ℕ) : ℝ) * m)) ≤ ε ^ (-(1 : ℝ)) := by
    have hlim : Tendsto (fun k : ℕ => A_c * Real.exp (-(((k + 1 : ℕ) : ℝ) * m))) atTop (𝓝 (0 : ℝ)) := by
      simpa using hexp0.const_mul A_c
    exact (hlim.eventually (Iio_mem_nhds (Real.rpow_pos_of_pos hε0 (-(1 : ℝ))))).mono fun _ hk => le_of_lt hk
  let Λ : ℕ → Set (ℝ × ℝ) := fun k => dirSquare 0 (0, 0) (((k + 1 : ℕ) : ℝ))
  have hΛ_eq : Λ = fun k : ℕ => dirSquare 0 (0, 0) ((k : ℝ) + 1) := by
    funext k; dsimp only [Λ]; push_cast; rfl
  have hsq : ∀ k, IsDirSquare (Λ k) := fun k => ⟨0, (0, 0), ((k + 1 : ℕ) : ℝ), by positivity, rfl⟩
  have hcof : IsCofinalRegions (0 : ℝ × ℝ) Λ := by rw [hΛ_eq]; exact isCofinal_dirSquare_seq 0 (0, 0)
  have hlim := (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam.le hsq hcof 4 ![h, h, h, h]).sub
    (((phi4R2HDSchwinger_tendsto_of_cofinal hm hlam.le hsq hcof 2 ![h, h]).pow 2).const_mul 3)
  have hinf_le : phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
      3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 ≤ -12 * lam * bumpL4 * ε ^ (-(6 : ℝ)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 4, hev_q, hev_c] with k hk4 hq hc
    have hstep := dirHD_u4_le_of_local_wick_step hm hlam W (k + 1) (by omega) hq hc
    simpa only [Λ, dirHDSchwingerSet_dirSquare m hm lam hlam.le 0 (0, 0) (((k + 1 : ℕ) : ℝ)) (by positivity)] using hstep
  refine ⟨h, hinf_le.trans_lt ?_⟩
  have hpos : 0 < 12 * lam * bumpL4 * ε ^ (-(6 : ℝ)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hlam) bumpL4_pos) (Real.rpow_pos_of_pos hε0 _)
  linarith

/-- **Exclusion of Every Gaussian Covariance (`phi4R2HD_not_gaussian_any_covariance_of_local_wick_bounds`):**
under `DirichletLocalWickMoments m hm lam hlam.le`, no Gaussian covariance `G : TestFnR2 → TestFnR2 → ℝ`
can reproduce the 2-point and 4-point Schwinger functions of `phi4R2HDSchwinger`. -/
theorem phi4R2HD_not_gaussian_any_covariance_of_local_wick_bounds {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (W : DirichletLocalWickMoments m hm lam hlam.le) :
    ¬ ∃ G : TestFnR2 → TestFnR2 → ℝ,
      (∀ f₁ f₂, phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₂] = G f₁ f₂) ∧
      (∀ f₁ f₂ f₃ f₄, phi4R2HDSchwinger m hm lam hlam.le 4 ![f₁, f₂, f₃, f₄] =
        G f₁ f₂ * G f₃ f₄ + G f₁ f₃ * G f₂ f₄ + G f₁ f₄ * G f₂ f₃) := by
  rintro ⟨G, hG2, hG4⟩
  obtain ⟨h, hh⟩ := phi4R2HD_connected4_strict_neg_of_local_wick_bounds hm hlam W
  rw [hG4 h h h h, hG2 h h] at hh
  linarith

end

end SymmetryPhysics.QFT2D.Phi42D
