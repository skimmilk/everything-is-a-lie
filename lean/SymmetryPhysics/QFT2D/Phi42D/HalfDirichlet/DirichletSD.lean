/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletSDBase
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.QuadWick

/-!
# Four Exact Continuum Half-Dirichlet `φ⁴₂` Stein Identities

Specializes `dirHD_stein_wick_mul_pow` and `dirHD_stein_const_mul_pow` (`DirichletSDBase`) to
derive the four continuum Half-Dirichlet Stein identities on every Dirichlet square
`dirSquare 0 (0, 0) L` (`R < L / 2`, `m > 0`, `lam ≥ 0`, `g : TestFnR2` supported in `R`,
`h = g.massiveLap m`):

1. `dirHD_stein_hdCubic_linear`: `E[φ(h) C_g] = 3 E[Q_{g²}] - 4 lam E[C_g²]`
2. `dirHD_stein_hdCubic_linear_sq`: `E[φ(h)³ C_g] = 3 E[φ(h)² Q_{g²}] + 2 ⟨g, h⟩ E[φ(h) C_g] - 4 lam E[φ(h)² C_g²]`
3. `dirHD_stein_hdQuad_linear`: `E[φ(h)² Q_{g²}] = 2 E[φ(h) φ(g³)] + ⟨g, h⟩ E[Q_{g²}] - 4 lam E[Q_{g²} C_g φ(h)]`
4. `dirHD_stein_linear_cube`: `E[φ(h) φ(g³)] = ∫ g⁴ - 4 lam E[φ(g³) C_g]`

Every Half-Dirichlet diagonal covariance shift `δC_L` cancels identically inside `Q_{g²}` and `C_g`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- **(a) Linear-times-`hdCubic` Stein identity (`p = 0`):**
`E[φ(h) C_g] = 3 E[Q_{g²}] - 4 lam E[C_g²]`. -/
theorem dirHD_stein_hdCubic_linear {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam
    let h := g.massiveLap m
    ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * hdCubicDirSquare m hm L hL g ω ∂μ =
      3 * (∫ ω, hdQuadDirSquare m hm L hL (g * g) ω ∂μ) -
        4 * lam * ∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ := by
  intro μ h
  let W3 := dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3)
    (measurable_dirPullback 0 (0, 0) L g) (integrableOn_dirPullback 0 (0, 0) L g).1
    (integrableOn_dirPullback 0 (0, 0) L g).2
  let W1 := dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 1)
    (dirPullback_shift_L2 hm hL g).1 (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2
  have h3 := dirHD_stein_wick_mul_pow hL R hLR hm hlam (n := 3) (by omega) (by omega) 0
    (measurable_dirPullback 0 (0, 0) L g) (integrableOn_dirPullback 0 (0, 0) L g).1
    (integrableOn_dirPullback 0 (0, 0) L g).2 g hg
  have h1 := dirHD_stein_wick_mul_pow hL R hLR hm hlam (n := 1) (by omega) (by omega) 0
    (dirPullback_shift_L2 hm hL g).1 (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2 g hg
  dsimp only at h3 h1
  simp only [zero_add, pow_zero, pow_one, one_mul, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, Nat.cast_ofNat] at h3 h1
  rw [dif_pos (by omega : 1 ≤ 3 - 1)] at h3
  rw [dif_neg (by omega : ¬(1 ≤ 1 - 1))] at h1
  have hmul3 := congrArg (L ^ 2 * ·) h3
  have hmul1 := congrArg ((3 * L ^ 2) * ·) h1
  have hrep2 : ∀ hm' hi' hs' ω,
      L ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3 - 1)
        (g := fun x => dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω =
        quadDirSquare m hm L hL (g * g) ω := fun hm' hi' hs' ω => by unfold quadDirSquare; congr 1
  have hshift_eq : ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x =
      ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L (g * g) x :=
    setIntegral_congr_fun measurableSet_unitSquare fun x _ => by
      rw [mul_assoc, show dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x = dirPullback 0 (0, 0) L (g * g) x from rfl]
  have hΦC : Integrable (fun ω => phiDirSquare m hm 0 (0, 0) L hL h ω * cubicDirSquare m hm L hL g ω) μ :=
    integrable_mul_of_sq' (measurable_phiDirSquare m hm 0 (0, 0) L hL h) (measurable_cubicDirSquare m hm L hL g)
      (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 2) (integrable_dirHDMeasure_pow_cubicDirSquare hm hL hlam g 2)
  have hΦS : Integrable (fun ω => phiDirSquare m hm 0 (0, 0) L hL h ω * (3 * shiftLinDirSquare m hm L hL g ω)) μ :=
    integrable_mul_of_sq' (measurable_phiDirSquare m hm 0 (0, 0) L hL h)
      ((measurable_shiftLinDirSquare m hm L hL g).const_mul 3)
      (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 2)
      (((integrable_dirHDMeasure_pow_shiftLinDirSquare hm hL hlam g 2).const_mul 9).congr (Eventually.of_forall fun _ => by ring))
  have hCC : Integrable (fun ω => cubicDirSquare m hm L hL g ω * hdCubicDirSquare m hm L hL g ω) μ :=
    integrable_mul_of_sq' (measurable_cubicDirSquare m hm L hL g) (measurable_hdCubicDirSquare m hm L hL g)
      (integrable_dirHDMeasure_pow_cubicDirSquare hm hL hlam g 2) (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam g 2)
  have hSC : Integrable (fun ω => (3 * shiftLinDirSquare m hm L hL g ω) * hdCubicDirSquare m hm L hL g ω) μ :=
    integrable_mul_of_sq' ((measurable_shiftLinDirSquare m hm L hL g).const_mul 3)
      (measurable_hdCubicDirSquare m hm L hL g)
      (((integrable_dirHDMeasure_pow_shiftLinDirSquare hm hL hlam g 2).const_mul 9).congr (Eventually.of_forall fun _ => by ring))
      (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam g 2)
  have hsub1 : ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * hdCubicDirSquare m hm L hL g ω ∂μ =
      (∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * cubicDirSquare m hm L hL g ω ∂μ) -
      ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * (3 * shiftLinDirSquare m hm L hL g ω) ∂μ := by
    rw [← integral_sub hΦC hΦS]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdCubicDirSquare]; ring)
  have hsub2 : ∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ =
      (∫ ω, cubicDirSquare m hm L hL g ω * hdCubicDirSquare m hm L hL g ω ∂μ) -
      ∫ ω, (3 * shiftLinDirSquare m hm L hL g ω) * hdCubicDirSquare m hm L hL g ω ∂μ := by
    rw [← integral_sub hCC hSC]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdCubicDirSquare]; ring)
  have hsub3 : ∫ ω, hdQuadDirSquare m hm L hL (g * g) ω ∂μ =
      (∫ ω, quadDirSquare m hm L hL (g * g) ω ∂μ) -
        L ^ 2 * ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L (g * g) x := by
    unfold hdQuadDirSquare
    rw [integral_sub ((integrable_dirHDMeasure_pow_quadDirSquare hm hL hlam (g * g) 1).congr (Eventually.of_forall fun _ => pow_one _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
  have hr1 : L ^ 2 * ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * W3 ω ∂μ =
      ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * cubicDirSquare m hm L hL g ω ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [cubicDirSquare, W3]; ring)
  have hr2 : L ^ 2 * (4 * lam * ∫ ω, W3 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      4 * lam * ∫ ω, cubicDirSquare m hm L hL g ω * hdCubicDirSquare m hm L hL g ω ∂μ := by
    let I := ∫ ω, W3 ω * hdCubicDirSquare m hm L hL g ω ∂μ
    change L ^ 2 * (4 * lam * I) = _
    rw [show L ^ 2 * (4 * lam * I) = 4 * lam * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [cubicDirSquare, W3]; ring)
  have hr3 : ∀ hm' hi' hs',
      L ^ 2 * ((3 : ℝ) * ∫ ω, dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3 - 1)
        (g := fun x => dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω ∂μ) =
      3 * ∫ ω, quadDirSquare m hm L hL (g * g) ω ∂μ := fun hm' hi' hs' => by
    let I := ∫ ω, dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3 - 1)
      (g := fun x => dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω ∂μ
    change L ^ 2 * ((3 : ℝ) * I) = _
    rw [show L ^ 2 * ((3 : ℝ) * I) = 3 * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1
  have hs1 : (3 * L ^ 2) * ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * W1 ω ∂μ =
      ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * (3 * shiftLinDirSquare m hm L hL g ω) ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [shiftLinDirSquare, W1]; ring)
  have hs2 : (3 * L ^ 2) * (4 * lam * ∫ ω, W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      4 * lam * ∫ ω, (3 * shiftLinDirSquare m hm L hL g ω) * hdCubicDirSquare m hm L hL g ω ∂μ := by
    let I := ∫ ω, W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ
    change (3 * L ^ 2) * (4 * lam * I) = _
    rw [show (3 * L ^ 2) * (4 * lam * I) = 4 * lam * ((3 * L ^ 2) * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [shiftLinDirSquare, W1]; ring)
  change L ^ 2 * ((∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * W3 ω ∂μ) +
      4 * lam * ∫ ω, W3 ω * hdCubicDirSquare m hm L hL g ω ∂μ) = _ at hmul3
  change (3 * L ^ 2) * ((∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * W1 ω ∂μ) +
      4 * lam * ∫ ω, W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ) = _ at hmul1
  rw [mul_add, hr1, hr2, hr3] at hmul3
  rw [mul_add, hs1, hs2, integral_const, probReal_univ, one_smul, hshift_eq] at hmul1
  rw [hsub1, hsub2, hsub3]; linarith

/-- **(b) Cubic-linear-times-`hdCubic` Stein identity (`p = 2`):**
`E[φ(h)³ C_g] = 3 E[φ(h)² Q_{g²}] + 2 ⟨g, h⟩ E[φ(h) C_g] - 4 lam E[φ(h)² C_g²]`. -/
theorem dirHD_stein_hdCubic_linear_sq {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam
    let h := g.massiveLap m
    let Φ := phiDirSquare m hm 0 (0, 0) L hL h
    ∫ ω, (Φ ω) ^ 3 * hdCubicDirSquare m hm L hL g ω ∂μ =
      3 * (∫ ω, (Φ ω) ^ 2 * hdQuadDirSquare m hm L hL (g * g) ω ∂μ) +
        2 * TestFnR2.l2Inner g h * (∫ ω, Φ ω * hdCubicDirSquare m hm L hL g ω ∂μ) -
        4 * lam * ∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 * (Φ ω) ^ 2 ∂μ := by
  intro μ h Φ
  let W3 := dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3)
    (measurable_dirPullback 0 (0, 0) L g) (integrableOn_dirPullback 0 (0, 0) L g).1
    (integrableOn_dirPullback 0 (0, 0) L g).2
  let W1 := dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 1)
    (dirPullback_shift_L2 hm hL g).1 (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2
  have h3 := dirHD_stein_wick_mul_pow hL R hLR hm hlam (n := 3) (by omega) (by omega) 2
    (measurable_dirPullback 0 (0, 0) L g) (integrableOn_dirPullback 0 (0, 0) L g).1
    (integrableOn_dirPullback 0 (0, 0) L g).2 g hg
  have h1 := dirHD_stein_wick_mul_pow hL R hLR hm hlam (n := 1) (by omega) (by omega) 2
    (dirPullback_shift_L2 hm hL g).1 (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2 g hg
  dsimp only at h3 h1
  simp only [show 2 + 1 = 3 by rfl, show 2 - 1 = 1 by rfl, Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat] at h3 h1
  rw [dif_pos (by omega : 1 ≤ 3 - 1)] at h3
  rw [dif_neg (by omega : ¬(1 ≤ 1 - 1))] at h1
  have hmul3 := congrArg (L ^ 2 * ·) h3
  have hmul1 := congrArg ((3 * L ^ 2) * ·) h1
  have hrep2 : ∀ hm' hi' hs' ω,
      L ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3 - 1)
        (g := fun x => dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω =
        quadDirSquare m hm L hL (g * g) ω := fun hm' hi' hs' ω => by unfold quadDirSquare; congr 1
  have hshift_eq : ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x =
      ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L (g * g) x :=
    setIntegral_congr_fun measurableSet_unitSquare fun x _ => by
      rw [mul_assoc, show dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x = dirPullback 0 (0, 0) L (g * g) x from rfl]
  have hΦ6 : Integrable (fun ω => ((Φ ω) ^ 3) ^ 2) μ :=
    (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 6).congr (Eventually.of_forall fun _ => by ring)
  have hΦ4 : Integrable (fun ω => ((Φ ω) ^ 2) ^ 2) μ :=
    (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 4).congr (Eventually.of_forall fun _ => by ring)
  have hΦ2 : Integrable (fun ω => (Φ ω) ^ 2) μ := integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 2
  have hS2 : Integrable (fun ω => (3 * shiftLinDirSquare m hm L hL g ω) ^ 2) μ :=
    ((integrable_dirHDMeasure_pow_shiftLinDirSquare hm hL hlam g 2).const_mul 9).congr (Eventually.of_forall fun _ => by ring)
  have hS4 : Integrable (fun ω => ((3 * shiftLinDirSquare m hm L hL g ω) ^ 2) ^ 2) μ :=
    ((integrable_dirHDMeasure_pow_shiftLinDirSquare hm hL hlam g 4).const_mul 81).congr (Eventually.of_forall fun _ => by ring)
  have hC4 : Integrable (fun ω => ((cubicDirSquare m hm L hL g ω) ^ 2) ^ 2) μ :=
    (integrable_dirHDMeasure_pow_cubicDirSquare hm hL hlam g 4).congr (Eventually.of_forall fun _ => by ring)
  have hsub1 : ∫ ω, (Φ ω) ^ 3 * hdCubicDirSquare m hm L hL g ω ∂μ =
      (∫ ω, (Φ ω) ^ 3 * cubicDirSquare m hm L hL g ω ∂μ) -
      ∫ ω, (Φ ω) ^ 3 * (3 * shiftLinDirSquare m hm L hL g ω) ∂μ := by
    rw [← integral_sub
      (integrable_mul_of_sq' ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 3)
        (measurable_cubicDirSquare m hm L hL g) hΦ6 (integrable_dirHDMeasure_pow_cubicDirSquare hm hL hlam g 2))
      (integrable_mul_of_sq' ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 3)
        ((measurable_shiftLinDirSquare m hm L hL g).const_mul 3) hΦ6 hS2)]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdCubicDirSquare]; ring)
  have hsub2 : ∫ ω, (hdCubicDirSquare m hm L hL g ω) ^ 2 * (Φ ω) ^ 2 ∂μ =
      (∫ ω, (Φ ω) ^ 2 * cubicDirSquare m hm L hL g ω * hdCubicDirSquare m hm L hL g ω ∂μ) -
      ∫ ω, (Φ ω) ^ 2 * (3 * shiftLinDirSquare m hm L hL g ω) * hdCubicDirSquare m hm L hL g ω ∂μ := by
    have hi_a : Integrable (fun ω => (Φ ω) ^ 2 * cubicDirSquare m hm L hL g ω * hdCubicDirSquare m hm L hL g ω) μ :=
      integrable_mul_of_sq'
        (((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 2).mul (measurable_cubicDirSquare m hm L hL g))
        (measurable_hdCubicDirSquare m hm L hL g)
        ((integrable_mul_of_sq' ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 4)
          ((measurable_cubicDirSquare m hm L hL g).pow_const 2)
          ((integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 8).congr (Eventually.of_forall fun _ => by ring)) hC4).congr
          (Eventually.of_forall fun _ => by dsimp only; ring))
        (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam g 2)
    have hi_b : Integrable (fun ω => (Φ ω) ^ 2 * (3 * shiftLinDirSquare m hm L hL g ω) * hdCubicDirSquare m hm L hL g ω) μ :=
      integrable_mul_of_sq'
        (((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 2).mul
          ((measurable_shiftLinDirSquare m hm L hL g).const_mul 3))
        (measurable_hdCubicDirSquare m hm L hL g)
        ((integrable_mul_of_sq' ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 4)
          (((measurable_shiftLinDirSquare m hm L hL g).const_mul 3).pow_const 2)
          ((integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 8).congr (Eventually.of_forall fun _ => by ring)) hS4).congr
          (Eventually.of_forall fun _ => by dsimp only; ring))
        (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam g 2)
    rw [← integral_sub hi_a hi_b]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdCubicDirSquare]; ring)
  have hsub3 : ∫ ω, (Φ ω) ^ 2 * hdQuadDirSquare m hm L hL (g * g) ω ∂μ =
      (∫ ω, (Φ ω) ^ 2 * quadDirSquare m hm L hL (g * g) ω ∂μ) -
      (L ^ 2 * ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L (g * g) x) *
        ∫ ω, (Φ ω) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_sub
      (integrable_mul_of_sq' ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 2)
        (measurable_quadDirSquare m hm L hL (g * g)) hΦ4 (integrable_dirHDMeasure_pow_quadDirSquare hm hL hlam (g * g) 2))
      (hΦ2.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdQuadDirSquare]; ring)
  have hsub4 : ∫ ω, Φ ω * hdCubicDirSquare m hm L hL g ω ∂μ =
      (∫ ω, Φ ω * cubicDirSquare m hm L hL g ω ∂μ) -
      ∫ ω, Φ ω * (3 * shiftLinDirSquare m hm L hL g ω) ∂μ := by
    rw [← integral_sub
      (integrable_mul_of_sq' (measurable_phiDirSquare m hm 0 (0, 0) L hL h)
        (measurable_cubicDirSquare m hm L hL g) hΦ2 (integrable_dirHDMeasure_pow_cubicDirSquare hm hL hlam g 2))
      (integrable_mul_of_sq' (measurable_phiDirSquare m hm 0 (0, 0) L hL h)
        ((measurable_shiftLinDirSquare m hm L hL g).const_mul 3) hΦ2 hS2)]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdCubicDirSquare]; ring)
  have hr1 : L ^ 2 * ∫ ω, (Φ ω) ^ 3 * W3 ω ∂μ = ∫ ω, (Φ ω) ^ 3 * cubicDirSquare m hm L hL g ω ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [cubicDirSquare, W3]; ring)
  have hr2 : L ^ 2 * (4 * lam * ∫ ω, (Φ ω) ^ 2 * W3 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      4 * lam * ∫ ω, (Φ ω) ^ 2 * cubicDirSquare m hm L hL g ω * hdCubicDirSquare m hm L hL g ω ∂μ := by
    let I := ∫ ω, (Φ ω) ^ 2 * W3 ω * hdCubicDirSquare m hm L hL g ω ∂μ
    change L ^ 2 * (4 * lam * I) = _
    rw [show L ^ 2 * (4 * lam * I) = 4 * lam * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [cubicDirSquare, W3]; ring)
  have hr3 : ∀ hm' hi' hs',
      L ^ 2 * ((3 : ℝ) * ∫ ω, (Φ ω) ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3 - 1)
        (g := fun x => dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω ∂μ) =
      3 * ∫ ω, (Φ ω) ^ 2 * quadDirSquare m hm L hL (g * g) ω ∂μ := fun hm' hi' hs' => by
    let I := ∫ ω, (Φ ω) ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3 - 1)
      (g := fun x => dirPullback 0 (0, 0) L g x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω ∂μ
    change L ^ 2 * ((3 : ℝ) * I) = _
    rw [show L ^ 2 * ((3 : ℝ) * I) = 3 * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← hrep2 hm' hi' hs' ω]; ring)
  have hr4 : L ^ 2 * (2 * TestFnR2.l2Inner g h * ∫ ω, Φ ω * W3 ω ∂μ) =
      2 * TestFnR2.l2Inner g h * ∫ ω, Φ ω * cubicDirSquare m hm L hL g ω ∂μ := by
    let I := ∫ ω, Φ ω * W3 ω ∂μ
    change L ^ 2 * (2 * TestFnR2.l2Inner g h * I) = _
    rw [show L ^ 2 * (2 * TestFnR2.l2Inner g h * I) = (2 * TestFnR2.l2Inner g h) * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [cubicDirSquare, W3]; ring)
  have hs1 : (3 * L ^ 2) * ∫ ω, (Φ ω) ^ 3 * W1 ω ∂μ =
      ∫ ω, (Φ ω) ^ 3 * (3 * shiftLinDirSquare m hm L hL g ω) ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [shiftLinDirSquare, W1]; ring)
  have hs2 : (3 * L ^ 2) * (4 * lam * ∫ ω, (Φ ω) ^ 2 * W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      4 * lam * ∫ ω, (Φ ω) ^ 2 * (3 * shiftLinDirSquare m hm L hL g ω) * hdCubicDirSquare m hm L hL g ω ∂μ := by
    let I := ∫ ω, (Φ ω) ^ 2 * W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ
    change (3 * L ^ 2) * (4 * lam * I) = _
    rw [show (3 * L ^ 2) * (4 * lam * I) = 4 * lam * ((3 * L ^ 2) * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [shiftLinDirSquare, W1]; ring)
  have hs3 : (3 * L ^ 2) * ∫ ω, (Φ ω) ^ 2 * (∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L g x *
        dirPullback 0 (0, 0) L g x) ∂μ =
      3 * ((L ^ 2 * ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L (g * g) x) * ∫ ω, (Φ ω) ^ 2 ∂μ) := by
    rw [integral_mul_const, hshift_eq]; ring
  have hs4 : (3 * L ^ 2) * (2 * TestFnR2.l2Inner g h * ∫ ω, Φ ω * W1 ω ∂μ) =
      2 * TestFnR2.l2Inner g h * ∫ ω, Φ ω * (3 * shiftLinDirSquare m hm L hL g ω) ∂μ := by
    let I := ∫ ω, Φ ω * W1 ω ∂μ
    change (3 * L ^ 2) * (2 * TestFnR2.l2Inner g h * I) = _
    rw [show (3 * L ^ 2) * (2 * TestFnR2.l2Inner g h * I) = (2 * TestFnR2.l2Inner g h) * ((3 * L ^ 2) * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [shiftLinDirSquare, W1]; ring)
  change L ^ 2 * ((∫ ω, (Φ ω) ^ 3 * W3 ω ∂μ) + 4 * lam * ∫ ω, (Φ ω) ^ 2 * W3 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      L ^ 2 * (3 * _ + 2 * TestFnR2.l2Inner g h * ∫ ω, Φ ω * W3 ω ∂μ) at hmul3
  change (3 * L ^ 2) * ((∫ ω, (Φ ω) ^ 3 * W1 ω ∂μ) + 4 * lam * ∫ ω, (Φ ω) ^ 2 * W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      (3 * L ^ 2) * ((∫ ω, (Φ ω) ^ 2 * _ ∂μ) + 2 * TestFnR2.l2Inner g h * ∫ ω, Φ ω * W1 ω ∂μ) at hmul1
  rw [mul_add, mul_add, hr1, hr2, hr3, hr4] at hmul3
  rw [mul_add, mul_add, hs1, hs2, hs3, hs4] at hmul1
  rw [hsub1, hsub2, hsub3, hsub4]; linarith

/-- **(c) Quadratic-times-linear Stein identity (`p = 1`):**
`E[φ(h)² Q_{g²}] = 2 E[φ(h) φ(g³)] + ⟨g, h⟩ E[Q_{g²}] - 4 lam E[Q_{g²} C_g φ(h)]`. -/
theorem dirHD_stein_hdQuad_linear {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam
    let h := g.massiveLap m
    let Φ := phiDirSquare m hm 0 (0, 0) L hL h
    ∫ ω, (Φ ω) ^ 2 * hdQuadDirSquare m hm L hL (g * g) ω ∂μ =
      2 * (∫ ω, Φ ω * phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω ∂μ) +
        TestFnR2.l2Inner g h * (∫ ω, hdQuadDirSquare m hm L hL (g * g) ω ∂μ) -
        4 * lam * ∫ ω, hdQuadDirSquare m hm L hL (g * g) ω * hdCubicDirSquare m hm L hL g ω * Φ ω ∂μ := by
  intro μ h Φ
  let W2 := dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 2)
    (measurable_dirPullback 0 (0, 0) L (g * g)) (integrableOn_dirPullback 0 (0, 0) L (g * g)).1
    (integrableOn_dirPullback 0 (0, 0) L (g * g)).2
  have h2 := dirHD_stein_wick_mul_pow hL R hLR hm hlam (n := 2) (by omega) (by omega) 1
    (measurable_dirPullback 0 (0, 0) L (g * g)) (integrableOn_dirPullback 0 (0, 0) L (g * g)).1
    (integrableOn_dirPullback 0 (0, 0) L (g * g)).2 g hg
  have h0 := dirHD_stein_const_mul_pow hL R hLR hm hlam 1 g hg
  dsimp only at h2 h0
  simp only [Nat.sub_self, pow_zero, pow_one, one_mul, Nat.cast_one, Nat.cast_ofNat] at h2 h0
  rw [dif_pos (by omega : 1 ≤ 2 - 1)] at h2
  let c : ℝ := L ^ 2 * ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L (g * g) x
  have hmul2 := congrArg (L ^ 2 * ·) h2
  have hmul0 := congrArg (c * ·) h0
  have hrep1 : ∀ hm' hi' hs' ω,
      L ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 2 - 1)
        (g := fun x => dirPullback 0 (0, 0) L (g * g) x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω =
        phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω := fun hm' hi' hs' ω => by unfold phiDirSquare phiDirUnit; congr 1
  have hΦ2 : Integrable (fun ω => (Φ ω) ^ 2) μ := integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 2
  have hΦ4 : Integrable (fun ω => ((Φ ω) ^ 2) ^ 2) μ :=
    (integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam h 4).congr (Eventually.of_forall fun _ => by ring)
  have hQ4 : Integrable (fun ω => ((quadDirSquare m hm L hL (g * g) ω) ^ 2) ^ 2) μ :=
    (integrable_dirHDMeasure_pow_quadDirSquare hm hL hlam (g * g) 4).congr (Eventually.of_forall fun _ => by ring)
  have hsub1 : ∫ ω, (Φ ω) ^ 2 * hdQuadDirSquare m hm L hL (g * g) ω ∂μ =
      (∫ ω, (Φ ω) ^ 2 * quadDirSquare m hm L hL (g * g) ω ∂μ) - c * ∫ ω, (Φ ω) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_sub
      (integrable_mul_of_sq' ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 2)
        (measurable_quadDirSquare m hm L hL (g * g)) hΦ4 (integrable_dirHDMeasure_pow_quadDirSquare hm hL hlam (g * g) 2))
      (hΦ2.const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdQuadDirSquare, c]; ring)
  have hsub2 : ∫ ω, hdQuadDirSquare m hm L hL (g * g) ω * hdCubicDirSquare m hm L hL g ω * Φ ω ∂μ =
      (∫ ω, Φ ω * quadDirSquare m hm L hL (g * g) ω * hdCubicDirSquare m hm L hL g ω ∂μ) -
      c * ∫ ω, Φ ω * hdCubicDirSquare m hm L hL g ω ∂μ := by
    have hi_a : Integrable (fun ω => Φ ω * quadDirSquare m hm L hL (g * g) ω * hdCubicDirSquare m hm L hL g ω) μ :=
      integrable_mul_of_sq'
        ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).mul (measurable_quadDirSquare m hm L hL (g * g)))
        (measurable_hdCubicDirSquare m hm L hL g)
        ((integrable_mul_of_sq' ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const 2)
          ((measurable_quadDirSquare m hm L hL (g * g)).pow_const 2) hΦ4 hQ4).congr (Eventually.of_forall fun _ => by ring))
        (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam g 2)
    have hi_b : Integrable (fun ω => c * (Φ ω * hdCubicDirSquare m hm L hL g ω)) μ :=
      (integrable_mul_of_sq' (measurable_phiDirSquare m hm 0 (0, 0) L hL h) (measurable_hdCubicDirSquare m hm L hL g)
        hΦ2 (integrable_dirHDMeasure_pow_hdCubicDirSquare hm hL hlam g 2)).const_mul c
    rw [← integral_const_mul, ← integral_sub hi_a hi_b]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [hdQuadDirSquare, c]; ring)
  have hsub3 : ∫ ω, hdQuadDirSquare m hm L hL (g * g) ω ∂μ =
      (∫ ω, quadDirSquare m hm L hL (g * g) ω ∂μ) - c := by
    unfold hdQuadDirSquare
    rw [integral_sub ((integrable_dirHDMeasure_pow_quadDirSquare hm hL hlam (g * g) 1).congr (Eventually.of_forall fun _ => pow_one _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
  have hr1 : L ^ 2 * ∫ ω, (Φ ω) ^ 2 * W2 ω ∂μ = ∫ ω, (Φ ω) ^ 2 * quadDirSquare m hm L hL (g * g) ω ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [quadDirSquare, W2]; ring)
  have hr2 : L ^ 2 * (4 * lam * ∫ ω, Φ ω * W2 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      4 * lam * ∫ ω, Φ ω * quadDirSquare m hm L hL (g * g) ω * hdCubicDirSquare m hm L hL g ω ∂μ := by
    let I := ∫ ω, Φ ω * W2 ω * hdCubicDirSquare m hm L hL g ω ∂μ
    change L ^ 2 * (4 * lam * I) = _
    rw [show L ^ 2 * (4 * lam * I) = 4 * lam * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [quadDirSquare, W2]; ring)
  have hr3 : ∀ hm' hi' hs',
      L ^ 2 * ((2 : ℝ) * ∫ ω, Φ ω * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 2 - 1)
        (g := fun x => dirPullback 0 (0, 0) L (g * g) x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω ∂μ) =
      2 * ∫ ω, Φ ω * phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω ∂μ := fun hm' hi' hs' => by
    let I := ∫ ω, Φ ω * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 2 - 1)
      (g := fun x => dirPullback 0 (0, 0) L (g * g) x * dirPullback 0 (0, 0) L g x) hm' hi' hs' ω ∂μ
    change L ^ 2 * ((2 : ℝ) * I) = _
    rw [show L ^ 2 * ((2 : ℝ) * I) = 2 * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← hrep1 hm' hi' hs' ω]; ring)
  have hr4 : L ^ 2 * (TestFnR2.l2Inner g h * ∫ ω, W2 ω ∂μ) =
      TestFnR2.l2Inner g h * ∫ ω, quadDirSquare m hm L hL (g * g) ω ∂μ := by
    let I := ∫ ω, W2 ω ∂μ
    change L ^ 2 * (TestFnR2.l2Inner g h * I) = _
    rw [show L ^ 2 * (TestFnR2.l2Inner g h * I) = TestFnR2.l2Inner g h * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1
  change L ^ 2 * ((∫ ω, (Φ ω) ^ 2 * W2 ω ∂μ) + 4 * lam * ∫ ω, Φ ω * W2 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      L ^ 2 * (2 * _ + TestFnR2.l2Inner g h * ∫ ω, W2 ω ∂μ) at hmul2
  rw [mul_add, mul_add, hr1, hr2, hr3, hr4] at hmul2
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one, mul_add] at hmul0
  rw [hsub1, hsub2, hsub3]; linarith

/-- **(d) Linear-times-`φ(g³)` Stein identity (`p = 0`):**
`E[φ(h) φ(g³)] = ∫ g⁴ - 4 lam E[φ(g³) C_g]`. -/
theorem dirHD_stein_linear_cube {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := dirHDMeasure m hm L hL lam hlam
    let h := g.massiveLap m
    ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω ∂μ =
      (∫ x : ℝ × ℝ, (g.toFun x) ^ 4) -
        4 * lam * ∫ ω, phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω * hdCubicDirSquare m hm L hL g ω ∂μ := by
  intro μ h
  let W1 := dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 1)
    (measurable_dirPullback 0 (0, 0) L (g * g * g)) (integrableOn_dirPullback 0 (0, 0) L (g * g * g)).1
    (integrableOn_dirPullback 0 (0, 0) L (g * g * g)).2
  have h1 := dirHD_stein_wick_mul_pow hL R hLR hm hlam (n := 1) (by omega) (by omega) 0
    (measurable_dirPullback 0 (0, 0) L (g * g * g)) (integrableOn_dirPullback 0 (0, 0) L (g * g * g)).1
    (integrableOn_dirPullback 0 (0, 0) L (g * g * g)).2 g hg
  dsimp only at h1
  simp only [zero_add, pow_zero, pow_one, one_mul, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one] at h1
  rw [dif_neg (by omega : ¬(1 ≤ 1 - 1))] at h1
  have hmul := congrArg (L ^ 2 * ·) h1
  have hg3_supp : (g * g * g).SupportedIn R :=
    TestFnR2.supportedIn_mul (TestFnR2.supportedIn_mul hg)
  have hl4 : L ^ 2 * ∫ x in unitSquare, dirPullback 0 (0, 0) L (g * g * g) x * dirPullback 0 (0, 0) L g x =
      ∫ x : ℝ × ℝ, (g.toFun x) ^ 4 := by
    rw [integral_dirPullback_mul_eq_l2Inner hL R hLR (g * g * g) g hg3_supp hg]
    unfold TestFnR2.l2Inner
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change ((g.toFun x * g.toFun x) * g.toFun x) * g.toFun x = (g.toFun x) ^ 4; ring)
  have hr1 : L ^ 2 * ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * W1 ω ∂μ =
      ∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [phiDirSquare, phiDirUnit, W1]; ring)
  have hr2 : L ^ 2 * (4 * lam * ∫ ω, W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ) =
      4 * lam * ∫ ω, phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω * hdCubicDirSquare m hm L hL g ω ∂μ := by
    let I := ∫ ω, W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ
    change L ^ 2 * (4 * lam * I) = _
    rw [show L ^ 2 * (4 * lam * I) = 4 * lam * (L ^ 2 * I) from by ring]
    dsimp only [I]; rw [← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only [phiDirSquare, phiDirUnit, W1]; ring)
  change L ^ 2 * ((∫ ω, phiDirSquare m hm 0 (0, 0) L hL h ω * W1 ω ∂μ) +
      4 * lam * ∫ ω, W1 ω * hdCubicDirSquare m hm L hL g ω ∂μ) = _ at hmul
  rw [mul_add, hr1, hr2, integral_const, probReal_univ, one_smul, hl4] at hmul
  linarith

end

end SymmetryPhysics.QFT2D.Phi42D
