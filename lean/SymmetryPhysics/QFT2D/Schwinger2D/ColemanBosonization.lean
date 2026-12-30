/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerOSHilbert
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# 2D Massive Schwinger Model (`QED₂`): Fixed-Cutoff Sine-Gordon Measure, Kernel Match & Radial UV Dichotomy

Constructs the UV-cutoff 2D massive sine-Gordon measure at `β = 2√π` (`β² = 4π < 8π`) and mass
`m_γ = |e| / √π > 0`, establishes term-by-term pointwise kernel/integrand matching at fixed UV
cutoff `N` (the massive fermion partition function is not constructed separately and the UV cutoff
is not removed at `β² = 4π`), and proves the 2D radial UV-integral dichotomy at `β² = 4π`:

1. **UV-Cutoff Wick-Ordered Sine-Gordon Measure (`wickCosineCutoff`, `sineGordonActionCutoff`,
   `sineGordonPartitionCutoff`, `sineGordonMeasureCutoff`):**
   Constructs `dμ_{SG, N} = Z_N⁻¹ exp(m_f C₀ ∫_{T²} :cos(2√π Φ_N + θ): dx) dμ_{GFF}(m_γ)` for
   every `N : ℕ`, `e ≠ 0`, `m_f, θ : ℝ`, proving `0 < Z_N`, `IsProbabilityMeasure`, exact
   `2π`-periodicity in `θ`, exact CP symmetry at `θ = 0, π`, exact time-reflection invariance
   `V_N(Θ ω) = V_N(ω)`, and strict invariance of the normalized measure under adding any constant
   vacuum-energy counterterm `δE_N`.
2. **Fixed-Cutoff Grand-Canonical Series, Binomial Sector Decomposition & Pointwise Kernel Match
   (`hasSum_sineGordonPartitionCutoff`, `coleman_topological_sector_binomial`,
   `coleman_bosonization_neutral_term_match`):**
   Proves exact convergence of the grand-canonical partition-function series at every UV cutoff `N`,
   expands `(e^{iθ} z_+ + e^{-iθ} z_-)^k` binomially into `Q = p - q` sectors with phase
   `exp(i Q θ)`, and proves pointwise term-by-term equality between the `2n`-point neutral
   Cauchy-determinant integrand and the massive sine-Gordon Wick-exponential integrand for any
   kernel `G_m`.
3. **2-Point Wick-Cosine Formula & 2D Radial UV Dichotomy (`integral_wickCosineCutoff_mul`,
   `coleman_uv_radial_dichotomy`):**
   Computes the exact 2-point UV-cutoff Wick-cosine expectation
   `E[:cos(β Φ_N(x) + θ): :cos(β Φ_N(y) + θ):] = (1/2) (e^{β² C_N(x,y)} + cos(2θ) e^{-β² C_N(x,y)})`,
   and proves that the 2D radial integral `∫_ε^1 r^{1 - β²/(2π)} dr` converges as `ε → 0⁺` for
   `0 ≤ β² < 4π` while diverging logarithmically (`-log ε → ∞`) at `β² = 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. UV-Cutoff Massive Sine-Gordon Interaction & Constructive Probability Measure -/

/-- Exact Coleman–Schwinger sine-Gordon coupling `β = 2√π` (`β² = 4π < 8π`). -/
def colemanBeta : ℝ := 2 * Real.sqrt Real.pi

theorem colemanBeta_sq : colemanBeta ^ 2 = 4 * Real.pi := by
  unfold colemanBeta; rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num

theorem colemanBeta_sq_lt_eight_pi : colemanBeta ^ 2 < 8 * Real.pi := by
  rw [colemanBeta_sq]; linarith [Real.pi_pos]

/-- UV-cutoff Wick-ordered cosine vertex `:cos(β Φ_N(x) + θ): = exp((β² / 2) V_N) cos(β Φ_N(x) + θ)`. -/
def wickCosineCutoff (m : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  Real.exp (β ^ 2 / 2 * gffVar m N) * Real.cos (β * gffCutoff N ω x + θ)

/-- Exact Euler decomposition of `:cos(β Φ_N(x) + θ):` into Wick-ordered vertex operators `q = ±1`. -/
theorem wickCosineCutoff_eq_vertex (m : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) (x : ℝ × ℝ) :
    (wickCosineCutoff m N β θ ω x : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) * wickVertexCutoff m N β 1 ω x +
         Complex.exp (-(Complex.I * (θ : ℂ))) * wickVertexCutoff m N β (-1) ω x) := by
  unfold wickCosineCutoff wickVertexCutoff
  have hcos : (Real.cos (β * gffCutoff N ω x + θ) : ℂ) =
      (Complex.exp (Complex.I * ((β * gffCutoff N ω x + θ : ℝ) : ℂ)) +
       Complex.exp (-(Complex.I * ((β * gffCutoff N ω x + θ : ℝ) : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  rw [Complex.ofReal_mul, Complex.ofReal_exp, hcos]
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((β * 1 * gffCutoff N ω x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((β * gffCutoff N ω x + θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * ((β * (-1) * gffCutoff N ω x : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((β * gffCutoff N ω x + θ : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hnorm1 : (((β ^ 2 * 1 ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) = (((β ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) := by
    congr 1; ring
  have hnorm2 : (((β ^ 2 * (-1) ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) = (((β ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) := by
    congr 1; ring
  rw [hnorm1, hnorm2]
  calc Complex.exp (((β ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) *
        ((Complex.exp (Complex.I * ((β * gffCutoff N ω x + θ : ℝ) : ℂ)) +
          Complex.exp (-(Complex.I * ((β * gffCutoff N ω x + θ : ℝ) : ℂ)))) / 2)
      = (1 / 2 : ℂ) * (Complex.exp (((β ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((β * 1 * gffCutoff N ω x : ℝ) : ℂ))) +
        Complex.exp (((β ^ 2 / 2 * gffVar m N : ℝ) : ℂ)) *
          (Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * ((β * (-1) * gffCutoff N ω x : ℝ) : ℂ)))) := by
          rw [h1, h2]; ring
    _ = _ := by ring

/-- UV-cutoff integrated sine-Gordon interaction `V_N(ω) = ∫_{T²} :cos(β Φ_N(ω, x) + θ): dx`. -/
def sineGordonActionCutoff (m : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) : ℝ :=
  ∫ x in unitSquare, wickCosineCutoff m N β θ ω x

/-- Uniform pointwise bound `|V_N(ω)| ≤ exp((β² / 2) gffVar m N)` for every `ω : GFFSample`. -/
theorem abs_sineGordonActionCutoff_le (m : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    |sineGordonActionCutoff m N β θ ω| ≤ Real.exp (β ^ 2 / 2 * gffVar m N) := by
  unfold sineGordonActionCutoff
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (s := unitSquare) (f := wickCosineCutoff m N β θ ω) (C := Real.exp (β ^ 2 / 2 * gffVar m N))
    (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)
    (fun x _ => by
      unfold wickCosineCutoff
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
  simpa [Real.norm_eq_abs, Measure.real_def, volume_unitSquare] using hle

/-- Measurability of `sineGordonActionCutoff` on `GFFSample`. -/
theorem measurable_sineGordonActionCutoff (m : ℝ) (N : ℕ) (β θ : ℝ) :
    Measurable (sineGordonActionCutoff m N β θ) := by
  let proj : GFFSample → (box2D N → ℝ) := fun ω k => ω k.1
  have hproj : Measurable proj := measurable_pi_lambda _ fun k => measurable_pi_apply k.1
  let F : (box2D N → ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    Real.exp (β ^ 2 / 2 * gffVar m N) *
      Real.cos (β * (∑ k : box2D N, p.1 k * fourierBasis2D k.1 p.2) + θ)
  have hcont : Continuous F := by
    refine continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul ?_).add continuous_const))
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_fst).mul ((continuous_fourierBasis2D k.1).comp continuous_snd)
  have hmeas_int : Measurable fun v : box2D N → ℝ => ∫ x in unitSquare, F (v, x) :=
    hcont.stronglyMeasurable.integral_prod_right.measurable
  have hfac : sineGordonActionCutoff m N β θ = (fun v => ∫ x in unitSquare, F (v, x)) ∘ proj := by
    ext ω; dsimp only [Function.comp_apply, F, proj, sineGordonActionCutoff, wickCosineCutoff, gffCutoff]
    refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach (box2D N) (fun k => ω k * fourierBasis2D k x)]
  rw [hfac]; exact hmeas_int.comp hproj

/-- Exact `2π`-periodicity in the vacuum angle `θ`. -/
theorem sineGordonActionCutoff_theta_periodic (m : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    sineGordonActionCutoff m N β (θ + 2 * Real.pi) ω = sineGordonActionCutoff m N β θ ω := by
  unfold sineGordonActionCutoff wickCosineCutoff
  refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
  rw [← add_assoc, Real.cos_add_two_pi]

/-- Exact CP / charge-conjugation invariance `V_N(-ω) = V_N(ω)` at `θ = 0` and `θ = π`. -/
theorem sineGordonActionCutoff_cp_zero_pi (m : ℝ) (N : ℕ) (β : ℝ) (ω : GFFSample) :
    sineGordonActionCutoff m N β 0 (-ω) = sineGordonActionCutoff m N β 0 ω ∧
    sineGordonActionCutoff m N β Real.pi (-ω) = sineGordonActionCutoff m N β Real.pi ω := by
  have hneg : ∀ x, gffCutoff N (-ω) x = -gffCutoff N ω x := fun x => by
    unfold gffCutoff; simp [Finset.sum_neg_distrib]
  constructor <;> (
    unfold sineGordonActionCutoff wickCosineCutoff
    refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
    rw [hneg x])
  · simp [Real.cos_neg]
  · rw [show β * -gffCutoff N ω x + Real.pi = -(β * gffCutoff N ω x + Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]

/-- Exact Euclidean time-reflection invariance `V_N(Θ ω) = V_N(ω)` at every UV cutoff `N`. -/
theorem sineGordonActionCutoff_timeReflect (m : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    sineGordonActionCutoff m N β θ (gffTimeReflect ω) = sineGordonActionCutoff m N β θ ω := by
  unfold sineGordonActionCutoff wickCosineCutoff
  have hmp : MeasurePreserving timeReflect (volume.restrict unitSquare) (volume.restrict unitSquare) := by
    have h1 : MeasurePreserving (fun t : ℝ => 1 - t) (volume : Measure ℝ) volume := by
      have heq : ((fun x : ℝ => 1 + x) ∘ Neg.neg) = fun t : ℝ => 1 - t :=
        funext fun t => (sub_eq_add_neg 1 t).symm
      rw [← heq]
      exact (measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hprod : MeasurePreserving timeReflect (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact h1.prod (MeasurePreserving.id volume)
    have hpre : timeReflect ⁻¹' unitSquare = unitSquare := by
      ext x; exact timeReflect_mem_unitSquare
    refine ⟨hprod.measurable, ?_⟩
    rw [← hpre, ← Measure.restrict_map hprod.measurable measurableSet_unitSquare, hprod.map_eq, hpre]
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := timeReflect, invFun := timeReflect,
      left_inv := fun x => by simp [timeReflect], right_inv := fun x => by simp [timeReflect],
      measurable_toFun := hmp.measurable, measurable_invFun := hmp.measurable }
  have hrew : (fun x : ℝ × ℝ => Real.exp (β ^ 2 / 2 * gffVar m N) *
      Real.cos (β * gffCutoff N (gffTimeReflect ω) x + θ)) =
      fun x => Real.exp (β ^ 2 / 2 * gffVar m N) *
        Real.cos (β * gffCutoff N ω (timeReflect x) + θ) := funext fun x => by
    rw [gffCutoff_timeReflect]
  rw [hrew]
  exact hmp.integral_comp e.measurableEmbedding (fun y => Real.exp (β ^ 2 / 2 * gffVar m N) *
    Real.cos (β * gffCutoff N ω y + θ))

/-- UV-cutoff massive sine-Gordon partition function at the exact Coleman–Schwinger point
`m = m_γ = |e| / √π`, `β = 2√π`, `C₀ = (e^γ / (2π)) m_γ`. -/
def sineGordonPartitionCutoff (e : ℝ) (he : e ≠ 0) (N : ℕ) (m_f θ : ℝ) : ℝ :=
  ∫ ω, Real.exp (m_f * chiralCondensateScale e *
    sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω)
    ∂gffMeasure (schwingerMass e) (schwingerMass_pos he)

private lemma integrable_exp_sineGordonActionCutoff (e : ℝ) (he : e ≠ 0) (N : ℕ) (m_f θ : ℝ) :
    Integrable (fun ω => Real.exp (m_f * chiralCondensateScale e *
      sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω))
      (gffMeasure (schwingerMass e) (schwingerMass_pos he)) := by
  let M : ℝ := |m_f * chiralCondensateScale e| * Real.exp (colemanBeta ^ 2 / 2 * gffVar (schwingerMass e) N)
  refine (integrable_const (Real.exp M)).mono'
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_sineGordonActionCutoff (schwingerMass e) N colemanBeta θ))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sineGordonActionCutoff_le _ _ _ _ ω) (abs_nonneg _)

theorem sineGordonPartitionCutoff_pos (e : ℝ) (he : e ≠ 0) (N : ℕ) (m_f θ : ℝ) :
    0 < sineGordonPartitionCutoff e he N m_f θ := by
  unfold sineGordonPartitionCutoff
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (integrable_exp_sineGordonActionCutoff e he N m_f θ)]
  have hsupp : Function.support (fun ω => Real.exp (m_f * chiralCondensateScale e *
      sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Constructive UV-cutoff massive sine-Gordon probability measure at `β = 2√π`, `m_γ = |e| / √π`. -/
def sineGordonMeasureCutoff (e : ℝ) (he : e ≠ 0) (N : ℕ) (m_f θ : ℝ) : Measure GFFSample :=
  (ENNReal.ofReal (sineGordonPartitionCutoff e he N m_f θ)⁻¹) •
    (gffMeasure (schwingerMass e) (schwingerMass_pos he)).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (m_f * chiralCondensateScale e *
        sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω)))

instance instIsProbabilityMeasure_sineGordonMeasureCutoff (e : ℝ) (he : e ≠ 0) (N : ℕ) (m_f θ : ℝ) :
    IsProbabilityMeasure (sineGordonMeasureCutoff e he N m_f θ) := by
  constructor
  rw [sineGordonMeasureCutoff, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_sineGordonActionCutoff e he N m_f θ)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hZ := sineGordonPartitionCutoff_pos e he N m_f θ
  change ENNReal.ofReal (sineGordonPartitionCutoff e he N m_f θ)⁻¹ *
    ENNReal.ofReal (sineGordonPartitionCutoff e he N m_f θ) = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Exact invariance of the normalized massive sine-Gordon measure under subtracting ANY constant
vacuum-energy counterterm `δE : ℝ` (such as `δE_N = (1/2) (m_f C₀)² E[V_N²]`). -/
theorem sineGordonMeasureCutoff_const_shift_invariant (e : ℝ) (he : e ≠ 0) (N : ℕ)
    (m_f θ δE : ℝ) :
    let Zshift := ∫ ω, Real.exp (m_f * chiralCondensateScale e *
        sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω - δE)
      ∂gffMeasure (schwingerMass e) (schwingerMass_pos he)
    (ENNReal.ofReal Zshift⁻¹) •
      (gffMeasure (schwingerMass e) (schwingerMass_pos he)).withDensity
        (fun ω => ENNReal.ofReal (Real.exp (m_f * chiralCondensateScale e *
          sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω - δE))) =
      sineGordonMeasureCutoff e he N m_f θ := by
  intro Zshift
  have hZshift : Zshift = Real.exp (-δE) * sineGordonPartitionCutoff e he N m_f θ := by
    dsimp only [Zshift, sineGordonPartitionCutoff]
    have hrew : (fun ω => Real.exp (m_f * chiralCondensateScale e *
        sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω - δE)) =
        fun ω => Real.exp (-δE) * Real.exp (m_f * chiralCondensateScale e *
          sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω) :=
      funext fun ω => by rw [sub_eq_add_neg, Real.exp_add, mul_comm]
    rw [hrew, integral_const_mul]
  ext s hs
  rw [sineGordonMeasureCutoff, Measure.smul_apply, Measure.smul_apply,
    withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul, smul_eq_mul, hZshift, mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le)]
  have hrew : ∀ ω, ENNReal.ofReal (Real.exp (m_f * chiralCondensateScale e *
      sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω - δE)) =
      ENNReal.ofReal (Real.exp (-δE)) * ENNReal.ofReal (Real.exp (m_f * chiralCondensateScale e *
        sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω)) := fun ω => by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hrew]
  have hmeas_dens : Measurable fun a : GFFSample =>
      ENNReal.ofReal (Real.exp (m_f * chiralCondensateScale e *
        sineGordonActionCutoff (schwingerMass e) N colemanBeta θ a)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_sineGordonActionCutoff (schwingerMass e) N colemanBeta θ)))
  rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (-δE))) hmeas_dens,
    mul_comm (ENNReal.ofReal (Real.exp (-δE))⁻¹), mul_assoc, ← mul_assoc (ENNReal.ofReal (Real.exp (-δE))⁻¹),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le), inv_mul_cancel₀ (Real.exp_pos _).ne',
    ENNReal.ofReal_one, one_mul]

/-! ### 2. Fixed-Cutoff Grand-Canonical Expansion & Neutral-Sector Kernel Identity -/

/-- **Exact Grand-Canonical Series of the UV-Cutoff Massive Sine-Gordon Partition Function:**
`Z_N(e, m_f, θ) = ∑'_{k=0}^∞ ((m_f C₀)^k / k!) E_{GFF(m_γ)}[V_N^k]`. -/
theorem hasSum_sineGordonPartitionCutoff (e : ℝ) (he : e ≠ 0) (N : ℕ) (m_f θ : ℝ) :
    HasSum (fun k : ℕ => ((m_f * chiralCondensateScale e) ^ k / (k.factorial : ℝ)) *
      ∫ ω, (sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω) ^ k
        ∂gffMeasure (schwingerMass e) (schwingerMass_pos he))
      (sineGordonPartitionCutoff e he N m_f θ) := by
  let μ := gffMeasure (schwingerMass e) (schwingerMass_pos he)
  let c := m_f * chiralCondensateScale e
  let V := sineGordonActionCutoff (schwingerMass e) N colemanBeta θ
  let B := |c| * Real.exp (colemanBeta ^ 2 / 2 * gffVar (schwingerMass e) N)
  have hterm_int : ∀ k : ℕ, Integrable (fun ω => (c * V ω) ^ k / (k.factorial : ℝ)) μ := fun k => by
    refine (integrable_const (B ^ k / (k.factorial : ℝ))).mono'
      (((measurable_const.mul (measurable_sineGordonActionCutoff _ _ _ _)).pow_const k).div_const _).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ k) (by positivity)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sineGordonActionCutoff_le _ _ _ _ ω) (abs_nonneg _)
  have hsum_norm : Summable fun k : ℕ => ∫ ω, ‖(c * V ω) ^ k / (k.factorial : ℝ)‖ ∂μ := by
    have hexp_sum : Summable fun k : ℕ => B ^ k / (k.factorial : ℝ) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using (NormedSpace.expSeries_div_hasSum_exp B).summable
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hexp_sum
    calc ∫ ω, ‖(c * V ω) ^ k / (k.factorial : ℝ)‖ ∂μ
        ≤ ∫ _ω, B ^ k / (k.factorial : ℝ) ∂μ :=
          integral_mono (hterm_int k).norm (integrable_const _) fun ω => by
            rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
            refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ k) (by positivity)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sineGordonActionCutoff_le _ _ _ _ ω) (abs_nonneg _)
      _ = B ^ k / (k.factorial : ℝ) := by simp [μ]
  have htsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hterm_int hsum_norm
  have hpt : ∀ ω : GFFSample, (∑' k : ℕ, (c * V ω) ^ k / (k.factorial : ℝ)) = Real.exp (c * V ω) := fun ω => by
    have hs : HasSum (fun k : ℕ => (c * V ω) ^ k / (k.factorial : ℝ)) (Real.exp (c * V ω)) := by
      simpa [div_eq_inv_mul, smul_eq_mul, Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (c * V ω)
    exact hs.tsum_eq
  have heq_term : ∀ k : ℕ,
      (∫ ω, (c * V ω) ^ k / (k.factorial : ℝ) ∂μ) =
        (c ^ k / (k.factorial : ℝ)) * ∫ ω, (V ω) ^ k ∂μ := fun k => by
    have hrew : (fun ω => (c * V ω) ^ k / (k.factorial : ℝ)) =
        fun ω => (c ^ k / (k.factorial : ℝ)) * (V ω) ^ k := funext fun ω => by rw [mul_pow]; ring
    rw [hrew, integral_const_mul]
  simp_rw [heq_term, hpt] at htsum
  exact htsum

/-- **Exact Topological Sector Binomial Decomposition (`Q = p - q ∈ ℤ` with phase `e^{i Q θ}`):**
at order `k`, expanding `(m_f C₀)^k / k! * (e^{i θ} I_+ + e^{-i θ} I_-)^k` separates all
topological charge sectors `Q = p - (k - p)` weighted by `exp(i Q θ)`. -/
theorem coleman_topological_sector_binomial (m_f C₀ θ : ℝ) (I_plus I_minus : ℂ) (k : ℕ) :
    (((m_f * C₀) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (θ : ℂ)) * I_plus +
        Complex.exp (-(Complex.I * (θ : ℂ))) * I_minus) ^ k =
    ∑ p ∈ Finset.range (k + 1),
      (((m_f ^ k * C₀ ^ k / ((p.factorial * (k - p).factorial : ℕ) : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((p : ℤ) - ((k - p : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (I_plus ^ p * I_minus ^ (k - p)) := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hch : ((k.choose p : ℕ) : ℂ) / (k.factorial : ℂ) =
      (1 : ℂ) / ((p.factorial : ℂ) * ((k - p).factorial : ℂ)) := by
    have h1 : (k.choose p * (p.factorial * (k - p).factorial) : ℕ) = k.factorial := by
      rw [mul_comm, ← Nat.choose_mul_factorial_mul_factorial hpk]; ring
    have h1c : ((k.choose p : ℂ) * ((p.factorial : ℂ) * ((k - p).factorial : ℂ))) = (k.factorial : ℂ) := by
      exact_mod_cast h1
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpf : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hq : ((k - p).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - p))
    field_simp [hkf, hpf, hq]; rw [mul_assoc]; exact h1c
  have hexp : (Complex.exp (Complex.I * (θ : ℂ))) ^ p * (Complex.exp (-(Complex.I * (θ : ℂ)))) ^ (k - p) =
      Complex.exp (Complex.I * (((p : ℤ) - ((k - p : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc (((m_f * C₀) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * (θ : ℂ)) * I_plus) ^ p *
         (Complex.exp (-(Complex.I * (θ : ℂ))) * I_minus) ^ (k - p) * (k.choose p : ℂ))
      = ((m_f : ℂ) ^ k * (C₀ : ℂ) ^ k) * ((k.choose p : ℂ) / (k.factorial : ℂ)) *
        ((Complex.exp (Complex.I * (θ : ℂ)) ^ p * Complex.exp (-(Complex.I * (θ : ℂ))) ^ (k - p))) *
        (I_plus ^ p * I_minus ^ (k - p)) := by
          rw [mul_pow (Complex.exp _), mul_pow (Complex.exp _)]
          push_cast; rw [mul_pow]; ring
    _ = _ := by rw [hch, hexp]; push_cast; ring

/-- **Pointwise Neutral-Sector Kernel Identity (`Q = 0`, `p = q = n`):**
for every `n : ℕ` and any kernel `G_m`, combining the `2n`-point Cauchy determinant identity
with the neutral-pair weight `exp(4π (E_{G₀} - E_{G_m}))` cancels the massless 2D Green
function identically and yields the `2n`-point sine-Gordon integrand at `β = 2√π` (`β² = 4π`). -/
theorem coleman_bosonization_neutral_term_match {n : ℕ} (m_f C : ℝ)
    (G_m : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (x y : Fin n → ℝ × ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j : Fin n, x i ≠ y j) :
    (m_f ^ (2 * n) / ((n.factorial * n.factorial : ℕ) : ℝ)) *
      (((1 / (2 * Real.pi)) ^ (2 * n) * ‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2) *
        (C ^ (2 * n) * Real.exp (4 * Real.pi * (neutralPairEnergy masslessGreen2D x y -
          neutralPairEnergy G_m x y)))) =
    ((m_f * (C / (2 * Real.pi))) ^ (2 * n) / ((n.factorial * n.factorial : ℕ) : ℝ)) *
      Real.exp (-(colemanBeta ^ 2 * neutralPairEnergy G_m x y)) := by
  rw [schwinger_all_n_bosonization_kernel_cancellation C G_m x y hx hy hxy, colemanBeta_sq, mul_pow]
  ring

/-! ### 3. Exact 2-Point Sine-Gordon Moment & Sharp Coleman UV-Regularity Dichotomy -/

/-- **Exact UV-Cutoff 2-Point Wick-Cosine Expectation:**
`E_{GFF(m)}[:cos(β Φ_N(x) + θ): :cos(β Φ_N(y) + θ):] = (1/2) (exp(β² C_N(x, y)) + cos(2θ) exp(-β² C_N(x, y)))`. -/
theorem integral_wickCosineCutoff_mul (m : ℝ) (hm : 0 < m) (N : ℕ) (β θ : ℝ) (x y : ℝ × ℝ) :
    ∫ ω, wickCosineCutoff m N β θ ω x * wickCosineCutoff m N β θ ω y ∂gffMeasure m hm =
      (1 / 2) * (Real.exp (β ^ 2 * gffCov m N x y) +
        Real.cos (2 * θ) * Real.exp (-(β ^ 2 * gffCov m N x y))) := by
  have hcov_sum : ∀ s : ℝ,
      ∑ k ∈ box2D N, (β * (fourierBasis2D k x + s * fourierBasis2D k y)) ^ 2 * (gffEig m k)⁻¹ =
        β ^ 2 * ((1 + s ^ 2) * gffVar m N + 2 * s * gffCov m N x y) := fun s => by
    have hpair_sq : ∀ z : ℝ × ℝ, ∑ k ∈ box2D N, (fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ = gffVar m N := fun z => by
      have hneg : ∑ k ∈ box2D N, (fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ =
          ∑ k ∈ box2D N, (fourierBasis2D (-k) z) ^ 2 * (gffEig m k)⁻¹ :=
        Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
          (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
          (fun k _ => by simp [gffEig, neg_neg])
      have h2 : 2 * ∑ k ∈ box2D N, (fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ = 2 * gffVar m N := by
        rw [two_mul]; nth_rw 2 [hneg]; rw [← Finset.sum_add_distrib]
        have hp : ∀ k, (fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ +
            (fourierBasis2D (-k) z) ^ 2 * (gffEig m k)⁻¹ = 2 * (gffEig m k)⁻¹ := fun k => by
          rw [← add_mul, fourierBasis2D_pair_sq]
        simp_rw [hp, ← Finset.mul_sum]; rfl
      linarith
    have hpair_xy : ∑ k ∈ box2D N, (fourierBasis2D k x * fourierBasis2D k y) * (gffEig m k)⁻¹ =
        gffCov m N x y := by
      have hneg : ∑ k ∈ box2D N, (fourierBasis2D k x * fourierBasis2D k y) * (gffEig m k)⁻¹ =
          ∑ k ∈ box2D N, (fourierBasis2D (-k) x * fourierBasis2D (-k) y) * (gffEig m k)⁻¹ :=
        Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
          (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
          (fun k _ => by simp [gffEig, neg_neg])
      have hneg_c : ∑ k ∈ box2D N, (gffEig m k)⁻¹ *
          Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2))) =
          gffCov m N x y :=
        Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
          (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
          (fun k _ => by simp [gffEig])
      have h2 : 2 * ∑ k ∈ box2D N, (fourierBasis2D k x * fourierBasis2D k y) * (gffEig m k)⁻¹ =
          2 * gffCov m N x y := by
        rw [two_mul]; nth_rw 2 [hneg]; rw [← Finset.sum_add_distrib]
        have hp : ∀ k, (fourierBasis2D k x * fourierBasis2D k y) * (gffEig m k)⁻¹ +
            (fourierBasis2D (-k) x * fourierBasis2D (-k) y) * (gffEig m k)⁻¹ =
            (gffEig m k)⁻¹ * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) +
            (gffEig m k)⁻¹ * Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2))) :=
          fun k => by rw [← add_mul, fourierBasis2D_pair_mul]; ring
        simp_rw [hp, Finset.sum_add_distrib, hneg_c]; unfold gffCov; ring
      linarith
    have hexp : ∀ k : ℤ × ℤ,
        (β * (fourierBasis2D k x + s * fourierBasis2D k y)) ^ 2 * (gffEig m k)⁻¹ =
        β ^ 2 * ((fourierBasis2D k x) ^ 2 * (gffEig m k)⁻¹) +
        (β ^ 2 * s ^ 2) * ((fourierBasis2D k y) ^ 2 * (gffEig m k)⁻¹) +
        (2 * β ^ 2 * s) * ((fourierBasis2D k x * fourierBasis2D k y) * (gffEig m k)⁻¹) := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hpair_sq x, hpair_sq y, hpair_xy]; ring
  have hcos_int : ∀ (s φ0 : ℝ),
      ∫ ω, Real.cos (β * (gffCutoff N ω x + s * gffCutoff N ω y) + φ0) ∂gffMeasure m hm =
        Real.cos φ0 * Real.exp (-(β ^ 2 / 2) * ((1 + s ^ 2) * gffVar m N + 2 * s * gffCov m N x y)) := by
    intro s φ0
    let a : (ℤ × ℤ) → ℝ := fun k => β * (fourierBasis2D k x + s * fourierBasis2D k y)
    have hlin : ∀ ω, β * (gffCutoff N ω x + s * gffCutoff N ω y) = ∑ k ∈ box2D N, a k * ω k := fun ω => by
      unfold gffCutoff; simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [a]; ring
    have hcf := integral_cexp_linear_gff m hm N a
    have hce : ∫ ω, Complex.exp (Complex.I * ((β * (gffCutoff N ω x + s * gffCutoff N ω y) + φ0 : ℝ) : ℂ))
        ∂gffMeasure m hm =
        Complex.exp (Complex.I * (φ0 : ℂ)) *
          ((Real.exp (-(1 / 2) * ∑ k ∈ box2D N, (a k) ^ 2 * (gffEig m k)⁻¹) : ℝ) : ℂ) := by
      have hrew : (fun ω => Complex.exp (Complex.I * ((β * (gffCutoff N ω x + s * gffCutoff N ω y) + φ0 : ℝ) : ℂ))) =
          fun ω => Complex.exp (Complex.I * (φ0 : ℂ)) *
            Complex.exp (Complex.I * ((∑ k ∈ box2D N, a k * ω k : ℝ) : ℂ)) := funext fun ω => by
        rw [← Complex.exp_add, ← hlin ω]; congr 1; push_cast; ring
      rw [hrew, integral_const_mul, hcf]
    have hre_lhs : (∫ ω, Complex.exp (Complex.I * ((β * (gffCutoff N ω x + s * gffCutoff N ω y) + φ0 : ℝ) : ℂ))
        ∂gffMeasure m hm).re =
        ∫ ω, Real.cos (β * (gffCutoff N ω x + s * gffCutoff N ω y) + φ0) ∂gffMeasure m hm := by
      have hint_c : Integrable (fun ω => Complex.exp (Complex.I *
          ((β * (gffCutoff N ω x + s * gffCutoff N ω y) + φ0 : ℝ) : ℂ))) (gffMeasure m hm) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
        have hm1 : Measurable (fun ω : GFFSample => gffCutoff N ω x) :=
          Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul measurable_const
        have hm2 : Measurable (fun ω : GFFSample => gffCutoff N ω y) :=
          Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul measurable_const
        exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul (hm1.add (measurable_const.mul hm2))).add measurable_const)))).aestronglyMeasurable
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
        Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hre := congrArg Complex.re hce
    rw [hre_lhs] at hre
    rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    congr 2; rw [hcov_sum s]; ring
  have hprod : (fun ω : GFFSample => wickCosineCutoff m N β θ ω x * wickCosineCutoff m N β θ ω y) =
      fun ω => (1 / 2 * Real.exp (β ^ 2 * gffVar m N)) *
        (Real.cos (β * (gffCutoff N ω x + (-1) * gffCutoff N ω y) + 0) +
         Real.cos (β * (gffCutoff N ω x + 1 * gffCutoff N ω y) + 2 * θ)) := funext fun ω => by
    unfold wickCosineCutoff
    have htrig := Real.two_mul_cos_mul_cos (β * gffCutoff N ω x + θ) (β * gffCutoff N ω y + θ)
    have hsub : (β * gffCutoff N ω x + θ) - (β * gffCutoff N ω y + θ) =
        β * (gffCutoff N ω x + (-1) * gffCutoff N ω y) + 0 := by ring
    have hadd : (β * gffCutoff N ω x + θ) + (β * gffCutoff N ω y + θ) =
        β * (gffCutoff N ω x + 1 * gffCutoff N ω y) + 2 * θ := by ring
    rw [hsub, hadd] at htrig
    have hexp : Real.exp (β ^ 2 / 2 * gffVar m N) * Real.exp (β ^ 2 / 2 * gffVar m N) =
        Real.exp (β ^ 2 * gffVar m N) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination (Real.exp (β ^ 2 * gffVar m N) / 2) * htrig +
      (Real.cos (β * gffCutoff N ω x + θ) * Real.cos (β * gffCutoff N ω y + θ)) * hexp
  have hint_cos : ∀ (s φ0 : ℝ), Integrable (fun ω : GFFSample =>
      Real.cos (β * (gffCutoff N ω x + s * gffCutoff N ω y) + φ0)) (gffMeasure m hm) := fun s φ0 => by
    have hm1 : Measurable (fun ω : GFFSample => gffCutoff N ω x) :=
      Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul measurable_const
    have hm2 : Measurable (fun ω : GFFSample => gffCutoff N ω y) :=
      Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul measurable_const
    exact (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.measurable.comp
        ((measurable_const.mul (hm1.add (measurable_const.mul hm2))).add measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [hprod, integral_const_mul, integral_add (hint_cos (-1) 0) (hint_cos 1 (2 * θ)),
    hcos_int (-1) 0, hcos_int 1 (2 * θ), Real.cos_zero, one_mul]
  have h1 : β ^ 2 * gffVar m N +
      -(β ^ 2 / 2) * ((1 + (-1 : ℝ) ^ 2) * gffVar m N + 2 * (-1) * gffCov m N x y) =
      β ^ 2 * gffCov m N x y := by ring
  have h2 : β ^ 2 * gffVar m N +
      -(β ^ 2 / 2) * ((1 + (1 : ℝ) ^ 2) * gffVar m N + 2 * 1 * gffCov m N x y) =
      -(β ^ 2 * gffCov m N x y) := by ring
  rw [mul_add, mul_assoc (1 / 2), mul_assoc (1 / 2), ← Real.exp_add, h1,
    mul_left_comm (Real.exp (β ^ 2 * gffVar m N)), ← Real.exp_add, h2]; ring

/-- **Sharp Coleman UV-Regularity Dichotomy (`β² < 4π` vs. `β² = 4π`):**
for the 2D radial UV integral `I(β, ε) = ∫_ε^1 r^{1 - β² / (2π)} dr`:
1. In the subcritical regime `0 ≤ β² < 4π`, `I(β, ε) → (2 - β² / (2π))⁻¹ < ∞` as `ε → 0⁺`
   (`L²`-convergent Wick cosine without vacuum-energy subtraction).
2. At the exact Coleman–Schwinger free-fermion point `β = colemanBeta` (`β² = 4π`),
   `I(2√π, ε) = -log ε → +∞` logarithmically as `ε → 0⁺` (requiring the constant vacuum-energy
   counterterm `δE_N`, which cancels from all normalized correlators). -/
theorem coleman_uv_radial_dichotomy :
    (∀ β : ℝ, β ^ 2 < 4 * Real.pi →
      Tendsto (fun ε : ℝ => ∫ r in ε..1, r ^ (1 - β ^ 2 / (2 * Real.pi)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 - β ^ 2 / (2 * Real.pi))⁻¹))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ r in ε..1, r ^ (1 - colemanBeta ^ 2 / (2 * Real.pi))) = -Real.log ε) ∧
    Tendsto (fun ε : ℝ => ∫ r in ε..1, r ^ (1 - colemanBeta ^ 2 / (2 * Real.pi)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine ⟨fun β hβ => ?_, fun ε hε hε1 => ?_, ?_⟩
  · have hα_pos : 0 < 2 - β ^ 2 / (2 * Real.pi) := by
      have : β ^ 2 / (2 * Real.pi) < 2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith)
      linarith
    have hval : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ r in ε..1, r ^ (1 - β ^ 2 / (2 * Real.pi))) =
          (1 - ε ^ (2 - β ^ 2 / (2 * Real.pi))) / (2 - β ^ 2 / (2 * Real.pi)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have h0 : (0 : ℝ) ∉ Set.uIcc ε 1 := by
        rw [Set.uIcc_of_le hε.2.le]; intro h; linarith [h.1, hε.1]
      have hne : (1 - β ^ 2 / (2 * Real.pi)) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hne, h0⟩), show (1 - β ^ 2 / (2 * Real.pi)) + 1 =
          2 - β ^ 2 / (2 * Real.pi) by ring, Real.one_rpow]
    refine (tendsto_congr' hval).mpr ?_
    have hrpow : Tendsto (fun ε : ℝ => ε ^ (2 - β ^ 2 / (2 * Real.pi)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc := (Real.continuous_rpow_const hα_pos.le).tendsto 0
      rw [Real.zero_rpow hα_pos.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrpow).div_const (2 - β ^ 2 / (2 * Real.pi))
    simpa [sub_zero, one_div] using hlim
  · have hexp : 1 - colemanBeta ^ 2 / (2 * Real.pi) = -1 := by
      rw [colemanBeta_sq]; field_simp [Real.pi_ne_zero]; norm_num
    rw [hexp]
    have hrew : (fun r : ℝ => r ^ (-1 : ℝ)) = fun r => r⁻¹ := funext Real.rpow_neg_one
    rw [hrew, integral_inv_of_pos hε zero_lt_one, one_div, Real.log_inv]
  · have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ r in ε..1, r ^ (1 - colemanBeta ^ 2 / (2 * Real.pi))) = -Real.log ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hexp : 1 - colemanBeta ^ 2 / (2 * Real.pi) = -1 := by
        rw [colemanBeta_sq]; field_simp [Real.pi_ne_zero]; norm_num
      rw [hexp, show (fun r : ℝ => r ^ (-1 : ℝ)) = fun r => r⁻¹ from funext Real.rpow_neg_one,
        integral_inv_of_pos hε.1 zero_lt_one, one_div, Real.log_inv]
    exact (tendsto_congr' hev).mpr (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- Concrete non-vacuity sanity check at `e = 1, N = 0, m_f = 1, θ = 0`:
verifies `β² = 4π < 8π`, strictly positive UV-cutoff sine-Gordon partition function,
and exact `ε = e⁻¹` logarithmic divergence value `1`. -/
theorem coleman_bosonization_nonvacuity_check :
    colemanBeta ^ 2 = 4 * Real.pi ∧
    colemanBeta ^ 2 < 8 * Real.pi ∧
    0 < sineGordonPartitionCutoff 1 one_ne_zero 0 1 0 ∧
    (∫ r in (Real.exp (-1))..1, r ^ (1 - colemanBeta ^ 2 / (2 * Real.pi))) = 1 := by
  refine ⟨colemanBeta_sq, colemanBeta_sq_lt_eight_pi,
    sineGordonPartitionCutoff_pos 1 one_ne_zero 0 1 0, ?_⟩
  rw [(coleman_uv_radial_dichotomy.2.1 (Real.exp (-1)) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num))), Real.log_exp, neg_neg]

end

end SymmetryPhysics.QFT2D.Schwinger2D
