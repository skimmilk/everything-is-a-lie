/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DQuadWick

/-!
# Exact Continuum Torus 3-Step Stein Identity and Moment Bound for `u₄`

Combines `torus_schwinger_dyson_2pt`, `torus_schwinger_dyson_4pt`, and the four continuum
torus Stein identities from `Phi42DQuadWick` to prove on every dyadic periodic torus `T²_{2^k}`
(`2 * R + 2 ≤ 2 ^ k`, `m > 0`, `lam > 0`, `g : TestFnR2` supported in `R`, `h = g.massiveLap m`):

1. **Nonnegativity of the massive Dirichlet energy (`l2Inner_massiveLap_nonneg`):**
   `0 ≤ TestFnR2.l2Inner g (g.massiveLap m)`.
2. **Exact continuum torus connected 4-point identity (`torus_u4_exact_identity`):**
   expresses `u₄^{(k)}(h, h, h, h) = S₄^{(k)}(h, h, h, h) - 3 (S₂^{(k)}(h, h))²` as
   `-4 lam (6 ∫ g⁴ - 24 lam ⟨φ(g³) :φ³:(g)⟩ + 4 lam ⟨g, h⟩ ⟨:φ³:(g)²⟩ - 12 lam ⟨:φ²:(g²) :φ³:(g) φ(h)⟩ - 4 lam ⟨:φ³:(g)² φ(h)²⟩ + 12 lam ⟨:φ³:(g) φ(h)⟩²)`.
3. **Cauchy–Schwarz / Hölder moment upper bounds (`torus_u4_le_of_moments`,
   `torus_u4_le_of_four_moments`):** drops the two nonnegative terms and bounds the three error
   terms by `L²`/`L⁴` moments of `φ(h)`, `φ(g³)`, `:φ²:(g²)`, and `:φ³:(g)`.
4. **Free-field (`lam = 0`) sanity checks (`freeTorus_u4_eq_zero`,
   `freeTorus_stein_cancellation_eq_six_l4`):** verifies Gaussian vanishing of `u₄` and exact
   cancellation of `C₃ - 3 ⟨g, h⟩ C₁ = 6 ∫ g⁴` at `lam = 0`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Nonnegativity of `⟨g, (-Δ + m²) g⟩_{L²}` and Elementary Moment Inequalities -/

/-- Nonnegativity of the massive Dirichlet energy `⟨g, (-Δ + m²) g⟩_{L²(ℝ²)} ≥ 0` for `m > 0`. -/
theorem l2Inner_massiveLap_nonneg {m : ℝ} (hm : 0 < m) (g : TestFnR2) :
    0 ≤ TestFnR2.l2Inner g (g.massiveLap m) := by
  let R : ℕ := g.suppRadius
  let L : ℕ := 2 * R + 2
  have hL : 1 ≤ L := by omega
  have hmL : 0 < torusMass L m := torusMass_pos hL hm
  have hlim := tendsto_sum_fourierCoeff2D_mul L R le_rfl g (g.massiveLap m)
    g.supportedIn_suppRadius (TestFnR2.massiveLap_supportedIn m g.supportedIn_suppRadius)
  refine ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have hibp := fourierCoeff2D_torusEmbed_massiveLap L R le_rfl m g g.supportedIn_suppRadius j
  have heq : (L : ℝ) ^ 2 * (fourierCoeff2D (torusEmbed L g.toFun) j *
      fourierCoeff2D (torusEmbed L (g.massiveLap m).toFun) j) =
      gffEig (torusMass L m) j * (fourierCoeff2D (torusEmbed L g.toFun) j) ^ 2 := by
    calc (L : ℝ) ^ 2 * (fourierCoeff2D (torusEmbed L g.toFun) j *
          fourierCoeff2D (torusEmbed L (g.massiveLap m).toFun) j)
        = fourierCoeff2D (torusEmbed L g.toFun) j *
          ((L : ℝ) ^ 2 * fourierCoeff2D (torusEmbed L (g.massiveLap m).toFun) j) := by ring
      _ = fourierCoeff2D (torusEmbed L g.toFun) j *
          (gffEig (torusMass L m) j * fourierCoeff2D (torusEmbed L g.toFun) j) := by rw [hibp]
      _ = gffEig (torusMass L m) j * (fourierCoeff2D (torusEmbed L g.toFun) j) ^ 2 := by ring
  rw [heq]
  exact mul_nonneg (gffEig_pos hmL j).le (sq_nonneg _)

private lemma sqrt_sqrt_eq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX_m : Measurable X) (hY_m : Measurable Y)
    (hX2 : Integrable (fun ω => (X ω) ^ 2) μ) (hY2 : Integrable (fun ω => (Y ω) ^ 2) μ) :
    ∫ ω, X ω * Y ω ∂μ ≤ Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ) := by
  have hcs := integral_mul_cauchy_schwarz hX_m hY_m hX2 hY2
  have habs : |∫ ω, X ω * Y ω ∂μ| ≤ Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  exact (le_abs_self _).trans habs

private lemma integral_triple_le_rpow_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : Ω → ℝ} (hX_m : Measurable X) (hY_m : Measurable Y) (hZ_m : Measurable Z)
    (hX4 : Integrable (fun ω => (X ω) ^ 4) μ) (hY4 : Integrable (fun ω => (Y ω) ^ 4) μ)
    (hZ2 : Integrable (fun ω => (Z ω) ^ 2) μ) :
    ∫ ω, X ω * Y ω * Z ω ∂μ ≤
      ((∫ ω, (X ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) * ((∫ ω, (Y ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        Real.sqrt (∫ ω, (Z ω) ^ 2 ∂μ) := by
  have hXY2_int : Integrable (fun ω => (X ω * Y ω) ^ 2) μ :=
    (integrable_mul_of_sq' (hX_m.pow_const 2) (hY_m.pow_const 2)
      (hX4.congr (Eventually.of_forall fun _ => by ring))
      (hY4.congr (Eventually.of_forall fun _ => by ring))).congr (Eventually.of_forall fun _ => by ring)
  have h1 := integral_mul_le_sqrt_mul_sqrt (hX_m.mul hY_m) hZ_m hXY2_int hZ2
  have h2 := integral_mul_le_sqrt_mul_sqrt (hX_m.pow_const 2) (hY_m.pow_const 2)
    (hX4.congr (Eventually.of_forall fun _ => by ring))
    (hY4.congr (Eventually.of_forall fun _ => by ring))
  have hsq_eq : ∫ ω, (X ω * Y ω) ^ 2 ∂μ = ∫ ω, (X ω) ^ 2 * (Y ω) ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have h4X : (fun ω => ((X ω) ^ 2) ^ 2) = fun ω => (X ω) ^ 4 := funext fun _ => by ring
  have h4Y : (fun ω => ((Y ω) ^ 2) ^ 2) = fun ω => (Y ω) ^ 4 := funext fun _ => by ring
  rw [h4X, h4Y] at h2
  have hsqrt : Real.sqrt (∫ ω, (X ω * Y ω) ^ 2 ∂μ) ≤
      ((∫ ω, (X ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) * ((∫ ω, (Y ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := by
    rw [hsq_eq]
    calc Real.sqrt (∫ ω, (X ω) ^ 2 * (Y ω) ^ 2 ∂μ)
        ≤ Real.sqrt (Real.sqrt (∫ ω, (X ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (Y ω) ^ 4 ∂μ)) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (Real.sqrt (∫ ω, (X ω) ^ 4 ∂μ)) * Real.sqrt (Real.sqrt (∫ ω, (Y ω) ^ 4 ∂μ)) :=
          Real.sqrt_mul (Real.sqrt_nonneg _) _
      _ = ((∫ ω, (X ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) * ((∫ ω, (Y ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := by
          rw [sqrt_sqrt_eq_rpow_quarter (integral_nonneg fun _ => by positivity),
            sqrt_sqrt_eq_rpow_quarter (integral_nonneg fun _ => by positivity)]
  exact h1.trans (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))

private lemma sqrt_integral_sq_le_rpow_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_m : Measurable X)
    (hX4 : Integrable (fun ω => (X ω) ^ 4) μ) :
    Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) ≤ (∫ ω, (X ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) := by
  have hcs := integral_mul_cauchy_schwarz (Y := fun _ => (1 : ℝ)) (hX_m.pow_const 2) measurable_const
    (hX4.congr (Eventually.of_forall fun _ => by ring)) (integrable_const _)
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  have h4 : (fun ω => ((X ω) ^ 2) ^ 2) = fun ω => (X ω) ^ 4 := funext fun _ => by ring
  rw [h4] at hcs
  have h2 : ∫ ω, (X ω) ^ 2 ∂μ ≤ Real.sqrt (∫ ω, (X ω) ^ 4 ∂μ) := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  rw [← sqrt_sqrt_eq_rpow_quarter (integral_nonneg fun _ => by positivity)]
  exact Real.sqrt_le_sqrt h2

/-! ### 2. Exact Continuum Torus 3-Step Stein Identity for `u₄` -/

/-- **Exact Continuum Torus Connected 4-Point Identity:**
on every dyadic periodic torus `T²_{2^k}` (`2 * R + 2 ≤ 2 ^ k`), for every `m > 0`, `lam > 0`,
`g : TestFnR2` supported in `R`, and `h = (-Δ + m²) g`, the connected 4-point function
`u₄^{(k)}(h, h, h, h) = S₄^{(k)}(h, h, h, h) - 3 (S₂^{(k)}(h, h))²` satisfies the exact 3-step
Stein / Schwinger–Dyson identity. -/
theorem torus_u4_exact_identity {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
    let h := g.massiveLap m
    let g2 := g * g
    let g3 := g * g * g
    torusSchwinger k hm hlam 4 ![h, h, h, h] - 3 * (torusSchwinger k hm hlam 2 ![h, h]) ^ 2 =
      -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * (∫ ω, phiTorusFn k hm g3 ω * cubicTorusFn k hm g ω ∂μ)
        + 4 * lam * TestFnR2.l2Inner g h * (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ)
        - 12 * lam * (∫ ω, quadTorusFn k hm g2 ω * cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ)
        - 4 * lam * (∫ ω, (cubicTorusFn k hm g ω) ^ 2 * (phiTorusFn k hm h ω) ^ 2 ∂μ)
        + 12 * lam * (∫ ω, cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ) ^ 2) := by
  intro μ h g2 g3
  have hh_supp : h.SupportedIn R := TestFnR2.massiveLap_supportedIn m hg
  have hsd2 := torus_schwinger_dyson_2pt hk hm hlam g h hg hh_supp
  have hsd4 := torus_schwinger_dyson_4pt hk hm hlam g h hg hh_supp
  have ha := torus_stein_cubic_linear hk hm hlam.le g hg
  have hb := torus_stein_cubic_linear_sq hk hm hlam.le g hg
  have hc := torus_stein_quad_linear hk hm hlam.le g hg
  have hd := torus_stein_linear_cube hk hm hlam.le g hg
  dsimp only at ha hb hc hd
  have hC1_eq : torusCubic1 k hm hlam g h = ∫ ω, phiTorusFn k hm h ω * cubicTorusFn k hm g ω ∂μ := by
    unfold torusCubic1; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hC1_sym : ∫ ω, cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ =
      ∫ ω, phiTorusFn k hm h ω * cubicTorusFn k hm g ω ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hC3_eq : torusCubic3 k hm hlam g h =
      ∫ ω, phiTorusFn k hm h ω * (cubicTorusFn k hm g ω * (phiTorusFn k hm h ω) ^ 2) ∂μ := by
    unfold torusCubic3; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hQ2_eq : ∫ ω, quadTorusFn k hm g2 ω * (phiTorusFn k hm h ω) ^ 2 ∂μ =
      ∫ ω, phiTorusFn k hm h ω * (quadTorusFn k hm g2 ω * phiTorusFn k hm h ω) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hL31_eq : ∫ ω, phiTorusFn k hm g3 ω * phiTorusFn k hm h ω ∂μ =
      ∫ ω, phiTorusFn k hm h ω * phiTorusFn k hm g3 ω ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hC1_eq] at hsd2
  rw [hC3_eq] at hsd4
  rw [hC1_sym] at hb ⊢
  rw [hQ2_eq] at hb
  rw [hL31_eq] at hc
  have hS4 : torusSchwinger k hm hlam 4 ![h, h, h, h] =
      3 * TestFnR2.l2Inner g h * torusSchwinger k hm hlam 2 ![h, h] -
      4 * lam * ∫ ω, phiTorusFn k hm h ω * (cubicTorusFn k hm g ω * (phiTorusFn k hm h ω) ^ 2) ∂μ := by
    linarith [hsd4]
  have hS2 : torusSchwinger k hm hlam 2 ![h, h] =
      TestFnR2.l2Inner g h - 4 * lam * ∫ ω, phiTorusFn k hm h ω * cubicTorusFn k hm g ω ∂μ := by
    linarith [hsd2]
  rw [hS4, hS2, hb, hc, hd, ha]
  ring

/-! ### 3. Clean Cauchy–Schwarz / Hölder Moment Upper Bounds on `u₄` -/

/-- **Cauchy–Schwarz / Hölder Upper Bound on `u₄^{(k)}(h, h, h, h)`:**
drops the two nonnegative terms (`4 lam ⟨g, h⟩ ∫ :φ³:(g)² ≥ 0` and `12 lam C₁² ≥ 0`) and bounds
the remaining three error terms via `L²`/`L⁴` moments. -/
theorem torus_u4_le_of_moments {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
    let h := g.massiveLap m
    let g2 := g * g
    let g3 := g * g * g
    torusSchwinger k hm hlam 4 ![h, h, h, h] - 3 * (torusSchwinger k hm hlam 2 ![h, h]) ^ 2 ≤
      -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ)
        - 12 * lam * ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ)
        - 4 * lam * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ)) := by
  intro μ h g2 g3
  rw [torus_u4_exact_identity hk hm hlam g hg]
  have h1 : ∫ ω, phiTorusFn k hm g3 ω * cubicTorusFn k hm g ω ∂μ ≤
      Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ) :=
    integral_mul_le_sqrt_mul_sqrt (measurable_phiTorusFn k hm g3) (measurable_cubicTorusFn k hm g)
      (integrable_phiTorusFn_pow k hm hlam.le g3 2) (integrable_cubicTorusFn_pow k hm hlam.le g 2)
  have h2 : ∫ ω, quadTorusFn k hm g2 ω * cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ ≤
      ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ) :=
    integral_triple_le_rpow_quarter (measurable_quadTorusFn k hm g2) (measurable_cubicTorusFn k hm g)
      (measurable_phiTorusFn k hm h) (integrable_quadTorusFn_pow k hm hlam.le g2 4)
      (integrable_cubicTorusFn_pow k hm hlam.le g 4) (integrable_phiTorusFn_pow k hm hlam.le h 2)
  have h3 : ∫ ω, (cubicTorusFn k hm g ω) ^ 2 * (phiTorusFn k hm h ω) ^ 2 ∂μ ≤
      Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt ((measurable_cubicTorusFn k hm g).pow_const 2)
      ((measurable_phiTorusFn k hm h).pow_const 2)
      ((integrable_cubicTorusFn_pow k hm hlam.le g 4).congr (Eventually.of_forall fun _ => by ring))
      ((integrable_phiTorusFn_pow k hm hlam.le h 4).congr (Eventually.of_forall fun _ => by ring))
    have ha : (fun ω => ((cubicTorusFn k hm g ω) ^ 2) ^ 2) = fun ω => (cubicTorusFn k hm g ω) ^ 4 := funext fun _ => by ring
    have hb : (fun ω => ((phiTorusFn k hm h ω) ^ 2) ^ 2) = fun ω => (phiTorusFn k hm h ω) ^ 4 := funext fun _ => by ring
    rwa [ha, hb] at hcs
  have hpos1 : 0 ≤ 4 * lam * TestFnR2.l2Inner g h * (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ) :=
    mul_nonneg (mul_nonneg (by positivity) (l2Inner_massiveLap_nonneg hm g)) (integral_nonneg fun _ => sq_nonneg _)
  have hpos2 : 0 ≤ 12 * lam * (∫ ω, cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ) ^ 2 := by positivity
  have hinner :
      6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ)
        - 12 * lam * ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ)
        - 4 * lam * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ≤
      6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * (∫ ω, phiTorusFn k hm g3 ω * cubicTorusFn k hm g ω ∂μ)
        + 4 * lam * TestFnR2.l2Inner g h * (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ)
        - 12 * lam * (∫ ω, quadTorusFn k hm g2 ω * cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ)
        - 4 * lam * (∫ ω, (cubicTorusFn k hm g ω) ^ 2 * (phiTorusFn k hm h ω) ^ 2 ∂μ)
        + 12 * lam * (∫ ω, cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ) ^ 2 := by
    nlinarith [h1, h2, h3, hpos1, hpos2, hlam]
  nlinarith [hinner, hlam]

/-- **Four-Moment Upper Bound on `u₄^{(k)}(h, h, h, h)`:**
uses `√(∫ X²) ≤ (∫ X⁴)^{1/4}` under the probability measure `torusMeasure` so the bound depends
solely on the four moments `∫ φ(h)⁴`, `∫ φ(g³)²`, `∫ :φ²:(g²)⁴`, and `∫ :φ³:(g)⁴`. -/
theorem torus_u4_le_of_four_moments {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
    let h := g.massiveLap m
    let g2 := g * g
    let g3 := g * g * g
    torusSchwinger k hm hlam 4 ![h, h, h, h] - 3 * (torusSchwinger k hm hlam 2 ![h, h]) ^ 2 ≤
      -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) *
            ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
        - 12 * lam * ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
        - 4 * lam * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ)) := by
  intro μ h g2 g3
  have hbase := torus_u4_le_of_moments hk hm hlam g hg
  have hc := sqrt_integral_sq_le_rpow_quarter (μ := μ) (measurable_cubicTorusFn k hm g)
    (integrable_cubicTorusFn_pow k hm hlam.le g 4)
  have hp := sqrt_integral_sq_le_rpow_quarter (μ := μ) (measurable_phiTorusFn k hm h)
    (integrable_phiTorusFn_pow k hm hlam.le h 4)
  have hnn1 : 0 ≤ Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
      ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) :=
    mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
  have ht1 : Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) * ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hc hnn1
  have ht2 : ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) * Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ) ≤
      ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) * ((∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hp hnn2
  have ht1' : 24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ) ≤
      24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) * ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 24 * lam)
  have ht2' : 12 * lam * ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) * Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ) ≤
      12 * lam * ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
        ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) * ((∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 12 * lam)
  have hstep : -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 2 ∂μ)
        - 12 * lam * ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ)
        - 4 * lam * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ)) ≤
      -4 * lam * (
        6 * (∫ x : ℝ × ℝ, (g.toFun x) ^ 4)
        - 24 * lam * Real.sqrt (∫ ω, (phiTorusFn k hm g3 ω) ^ 2 ∂μ) *
            ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
        - 12 * lam * ((∫ ω, (quadTorusFn k hm g2 ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) *
            ((∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ) ^ ((1 : ℝ) / 4))
        - 4 * lam * Real.sqrt (∫ ω, (cubicTorusFn k hm g ω) ^ 4 ∂μ) *
            Real.sqrt (∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ)) := by
    nlinarith [ht1', ht2', hlam]
  exact hbase.trans hstep

/-! ### 4. Free-Field (`lam = 0`) Sanity Checks -/

/-- Sanity check: at `lam = 0` (free torus GFF), the connected 4-point function vanishes identically. -/
theorem freeTorus_u4_eq_zero {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm
    let h := g.massiveLap m
    ∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ - 3 * (∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ) ^ 2 = 0 := by
  intro μ h
  have hh_supp : h.SupportedIn R := TestFnR2.massiveLap_supportedIn m hg
  have h2 := freeTorus_schwinger_dyson_2pt hk hm g h hg hh_supp
  have h4 := freeTorus_schwinger_dyson_4pt hk hm g h hg hh_supp
  have hsq : ∫ ω, phiTorusFn k hm h ω * phiTorusFn k hm h ω ∂μ = ∫ ω, (phiTorusFn k hm h ω) ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hpow4 : ∫ ω, phiTorusFn k hm h ω * (phiTorusFn k hm h ω) ^ 3 ∂μ = ∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hsq] at h2; rw [hpow4] at h4
  rw [h4, h2]; ring

/-- Sanity check: at `lam = 0`, the four continuum Stein identities cancel identically to give
`∫ :φ³:(g) φ(h)³ - 3 ⟨g, h⟩ ∫ :φ³:(g) φ(h) = 6 ∫ g⁴`. -/
theorem freeTorus_stein_cancellation_eq_six_l4 {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) (g : TestFnR2) (hg : g.SupportedIn R) :
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm 0 le_rfl
    let h := g.massiveLap m
    ∫ ω, cubicTorusFn k hm g ω * (phiTorusFn k hm h ω) ^ 3 ∂μ -
      3 * TestFnR2.l2Inner g h * ∫ ω, cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ =
      6 * ∫ x : ℝ × ℝ, (g.toFun x) ^ 4 := by
  intro μ h
  have ha := torus_stein_cubic_linear hk hm le_rfl g hg
  have hb := torus_stein_cubic_linear_sq hk hm le_rfl g hg
  have hc := torus_stein_quad_linear hk hm le_rfl g hg
  have hd := torus_stein_linear_cube hk hm le_rfl g hg
  dsimp only at ha hb hc hd
  have h1 : ∫ ω, cubicTorusFn k hm g ω * (phiTorusFn k hm h ω) ^ 3 ∂μ =
      ∫ ω, phiTorusFn k hm h ω * (cubicTorusFn k hm g ω * (phiTorusFn k hm h ω) ^ 2) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have h2 : ∫ ω, cubicTorusFn k hm g ω * phiTorusFn k hm h ω ∂μ =
      ∫ ω, phiTorusFn k hm h ω * cubicTorusFn k hm g ω ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have h3 : ∫ ω, quadTorusFn k hm (g * g) ω * (phiTorusFn k hm h ω) ^ 2 ∂μ =
      ∫ ω, phiTorusFn k hm h ω * (quadTorusFn k hm (g * g) ω * phiTorusFn k hm h ω) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have h4 : ∫ ω, phiTorusFn k hm (g * g * g) ω * phiTorusFn k hm h ω ∂μ =
      ∫ ω, phiTorusFn k hm h ω * phiTorusFn k hm (g * g * g) ω ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [h1, h2]
  rw [h2, h3] at hb
  rw [h4] at hc
  rw [hb, hc, hd, ha]
  ring

end

end EverythingIsALie.Bridge.Phi42D
