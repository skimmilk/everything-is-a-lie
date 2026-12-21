/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.U1Wilson
import EverythingIsALie.LatticeGauge.SU2.D4CoupledAreaLaw
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4ReflectionPositivity
import Mathlib.Analysis.Fourier.AddCircle

/-!
# 4D Compact `U(1)` Wilson Lattice Gauge Theory: Haar Measure, Character Expansion, and OS Positivity

Constructs 4D compact `U(1)` Wilson lattice gauge theory on arbitrary finite boxes `L : Fin 4 → ℕ`
with `U1 := AddCircle (2 * Real.pi)` and normalized Haar measure `u1HaarMeasure`, proving:
1. Exact `U(1)` character expansion `exp(β cos θ) = I_0(β) (1 + ∑_{q ≠ 0} a_q(β) e^{i q θ})` with
   `0 < a_q(β) < 1`, `∑_{q ≠ 0} a_q(β) = e^β / I_0(β) - 1`, and `|plaqPerturb β θ| ≤ e^{2β} - 1`.
2. Exact 4D local `U(1)` gauge invariance, `0 < partitionFn4D L β`, and exact single-plaquette
   Wilson loop `⟨W_{q, 1×1}⟩_{single plaq} = I_q(β) / I_0(β) ∈ (0, 1)` (`q ≠ 0`, `β > 0`).
3. Exact 4D Osterwalder–Schrader reflection positivity `0 ≤ osExpect4D β F F` on
   `symL Lx Ly Lz T = ![Lx, Ly, Lz, 2 * T]` for every bounded measurable positive-time observable `F`.
-/

namespace EverythingIsALie.LatticeGauge.U1D4Strong

open scoped Real ENNReal BigOperators
open MeasureTheory EverythingIsALie.YangMills2D.U1Wilson EverythingIsALie.LatticeGauge.Z2D4
open SU2D4Coupled (plaqEdge1 plaqEdge2 plaqEdge3 plaqEdge4 plaq4DEdges_eq_four
  plaqEdge1_ne_edge2 plaqEdge1_ne_edge3 plaqEdge1_ne_edge4 plaqEdge2_ne_edge3
  plaqEdge2_ne_edge4 plaqEdge3_ne_edge4 stepSite_comm' singlePlaqBox singlePlaq0)

noncomputable section

/-! ### 1. Compact `U(1) = AddCircle (2π)`, Normalized Haar Measure, and Character Expansion -/

instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
/-- Compact `U(1)` gauge group `ℝ / 2πℤ = AddCircle (2 * Real.pi)` and normalized Haar measure. -/
abbrev U1 := AddCircle (2 * Real.pi)
def u1HaarMeasure : Measure U1 := AddCircle.haarAddCircle
instance instIsProbabilityU1Haar : IsProbabilityMeasure u1HaarMeasure := by unfold u1HaarMeasure; infer_instance
instance instIsAddHaarU1Haar : Measure.IsAddHaarMeasure u1HaarMeasure := by unfold u1HaarMeasure; infer_instance
lemma measurePreserving_neg_u1 : MeasurePreserving (Neg.neg : U1 → U1) u1HaarMeasure u1HaarMeasure :=
  Measure.measurePreserving_neg u1HaarMeasure
lemma measurePreserving_add_left_u1 (a : U1) : MeasurePreserving (fun θ : U1 => a + θ) u1HaarMeasure u1HaarMeasure :=
  MeasureTheory.measurePreserving_add_left u1HaarMeasure a

/-- Exact bridge from `u1HaarMeasure` integration to `(1 / (2π)) ∫_0^{2π} f(φ) dφ`. -/
theorem integral_u1Haar_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : U1 → E) :
    ∫ θ, f θ ∂u1HaarMeasure = (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), f (φ : U1) := by
  rw [u1HaarMeasure, AddCircle.integral_haarAddCircle, one_div]; congr 1
  simpa [zero_add] using (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 f).symm

/-- `U(1)` irreducible character `θ ↦ e^{i q θ}` (`q : ℤ`) and cosine `u1Cos θ = cos θ` on `U1`. -/
def u1Char (q : ℤ) (θ : U1) : ℂ := fourier (T := 2 * Real.pi) q θ
@[fun_prop] lemma continuous_u1Char (q : ℤ) : Continuous (u1Char q) := (fourier q).continuous
@[simp] lemma u1Char_zero_arg (q : ℤ) : u1Char q 0 = 1 := by simp [u1Char, fourier_apply]
@[simp] lemma u1Char_zero_charge (θ : U1) : u1Char 0 θ = 1 := by simp [u1Char, fourier_apply]
lemma u1Char_coe (q : ℤ) (φ : ℝ) : u1Char q (φ : U1) = Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) := by
  rw [u1Char, fourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]
lemma u1Char_add (q : ℤ) (θ₁ θ₂ : U1) : u1Char q (θ₁ + θ₂) = u1Char q θ₁ * u1Char q θ₂ := by
  induction θ₁ using QuotientAddGroup.induction_on with | H φ₁ =>
  induction θ₂ using QuotientAddGroup.induction_on with | H φ₂ =>
  change u1Char q ((φ₁ + φ₂ : ℝ) : U1) = u1Char q (φ₁ : U1) * u1Char q (φ₂ : U1)
  rw [u1Char_coe, u1Char_coe, u1Char_coe, ← Complex.exp_add]; congr 1; push_cast; ring
lemma u1Char_neg (q : ℤ) (θ : U1) : u1Char q (-θ) = u1Char (-q) θ := by simp [u1Char, fourier_apply]
lemma u1Char_sub (q : ℤ) (θ₁ θ₂ : U1) : u1Char q (θ₁ - θ₂) = u1Char q θ₁ * u1Char (-q) θ₂ := by
  rw [sub_eq_add_neg, u1Char_add, u1Char_neg]
lemma norm_u1Char (q : ℤ) (θ : U1) : ‖u1Char q θ‖ = 1 := by
  induction θ using QuotientAddGroup.induction_on with | H φ =>
  rw [u1Char_coe, show Complex.I * (q : ℂ) * (φ : ℂ) = (((q : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
lemma integral_u1Char (q : ℤ) : ∫ θ, u1Char q θ ∂u1HaarMeasure = if q = 0 then 1 else 0 := by
  rw [integral_u1Haar_eq_interval, Complex.real_smul]; simp_rw [u1Char_coe]; simpa using u1_character_orthogonality q 0

def u1Cos (θ : U1) : ℝ := (u1Char 1 θ).re
@[fun_prop] lemma continuous_u1Cos : Continuous u1Cos := Complex.continuous_re.comp (continuous_u1Char 1)
lemma u1Cos_coe (φ : ℝ) : u1Cos (φ : U1) = Real.cos φ := by
  rw [u1Cos, u1Char_coe, Int.cast_one, mul_one, mul_comm, Complex.exp_ofReal_mul_I_re]
lemma u1Cos_zero : u1Cos 0 = 1 := by simp [u1Cos]
lemma u1Cos_neg (θ : U1) : u1Cos (-θ) = u1Cos θ := by
  induction θ using QuotientAddGroup.induction_on with | H φ =>
  change u1Cos ((-φ : ℝ) : U1) = u1Cos (φ : U1); rw [u1Cos_coe, u1Cos_coe, Real.cos_neg]
lemma abs_u1Cos_le_one (θ : U1) : |u1Cos θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with | H φ => rw [u1Cos_coe]; exact Real.abs_cos_le_one φ

/-- Single-plaquette `U(1)` Wilson Boltzmann weight `w_β(θ) = exp(β cos θ)` on `U1`. -/
def u1Weight (β : ℝ) (θ : U1) : ℝ := Real.exp (β * u1Cos θ)
@[fun_prop] lemma continuous_u1Weight (β : ℝ) : Continuous (u1Weight β) := by unfold u1Weight; fun_prop
lemma u1Weight_coe (β φ : ℝ) : u1Weight β (φ : U1) = u1PlaqWeight β φ := by simp [u1Weight, u1PlaqWeight, u1Cos_coe]
lemma u1Weight_pos (β : ℝ) (θ : U1) : 0 < u1Weight β θ := Real.exp_pos _
lemma u1Weight_neg (β : ℝ) (θ : U1) : u1Weight β (-θ) = u1Weight β θ := by simp [u1Weight, u1Cos_neg]
lemma u1Weight_bounds {β : ℝ} (hβ : 0 ≤ β) (θ : U1) : Real.exp (-β) ≤ u1Weight β θ ∧ u1Weight β θ ≤ Real.exp β := by
  have hc := abs_le.mp (abs_u1Cos_le_one θ); exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩
lemma u1Weight_abs_bounds (β : ℝ) (θ : U1) : Real.exp (-|β|) ≤ u1Weight β θ ∧ u1Weight β θ ≤ Real.exp |β| := by
  have hmul : |β * u1Cos θ| ≤ |β| := by
    rw [abs_mul]; simpa [mul_one] using mul_le_mul_of_nonneg_left (abs_u1Cos_le_one θ) (abs_nonneg β)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hmul).1, Real.exp_le_exp.mpr (abs_le.mp hmul).2⟩

theorem integral_u1Weight (β : ℝ) : ∫ θ, u1Weight β θ ∂u1HaarMeasure = besselIZ 0 β := by
  rw [integral_u1Haar_eq_interval, smul_eq_mul, besselIZ_eq_cos_integral 0 β]; congr 1
  exact intervalIntegral.integral_congr fun φ _ => by simp [u1Weight_coe]
theorem besselIZ_zero_pos (β : ℝ) : 0 < besselIZ 0 β := by
  rw [← integral_u1Weight β]
  have hint : Integrable (u1Weight β) u1HaarMeasure :=
    (continuous_u1Weight β).integrable_of_hasCompactSupport (μ := u1HaarMeasure) (HasCompactSupport.of_compactSpace _)
  have hle : Real.exp (-|β|) ≤ ∫ θ, u1Weight β θ ∂u1HaarMeasure :=
    (by simp : Real.exp (-|β|) = ∫ _θ : U1, Real.exp (-|β|) ∂u1HaarMeasure) ▸
      integral_mono (integrable_const _) hint (fun θ => (u1Weight_abs_bounds β θ).1)
  exact lt_of_lt_of_le (Real.exp_pos _) hle
theorem besselIZ_zero_bounds {β : ℝ} (hβ : 0 ≤ β) : Real.exp (-β) ≤ besselIZ 0 β ∧ besselIZ 0 β ≤ Real.exp β := by
  rw [← integral_u1Weight β]
  have hint : Integrable (u1Weight β) u1HaarMeasure :=
    (continuous_u1Weight β).integrable_of_hasCompactSupport (μ := u1HaarMeasure) (HasCompactSupport.of_compactSpace _)
  exact ⟨(by simp : Real.exp (-β) = ∫ _θ : U1, Real.exp (-β) ∂u1HaarMeasure) ▸
      integral_mono (integrable_const _) hint (fun θ => (u1Weight_bounds hβ θ).1),
    (by simp : Real.exp β = ∫ _θ : U1, Real.exp β ∂u1HaarMeasure) ▸
      integral_mono hint (integrable_const _) (fun θ => (u1Weight_bounds hβ θ).2)⟩
theorem integral_u1Char_mul_u1Weight (q : ℤ) (β : ℝ) :
    ∫ θ, u1Char q θ * (u1Weight β θ : ℂ) ∂u1HaarMeasure = (besselIZ q β : ℂ) := by
  rw [integral_u1Haar_eq_interval, Complex.real_smul, ← besselIZ_neg q β, ← u1PlaqWeight_fourier_coeff (-q) β]
  congr 1; exact intervalIntegral.integral_congr fun φ _ => by rw [u1Char_coe, u1Weight_coe, mul_comm]; congr 2; push_cast; ring

/-- Normalized `U(1)` character expansion coefficient `a_q(β) = I_q(β) / I_0(β)`. -/
def u1CharCoeff (q : ℤ) (β : ℝ) : ℝ := besselIZ q β / besselIZ 0 β
lemma u1CharCoeff_zero (β : ℝ) : u1CharCoeff 0 β = 1 := div_self (besselIZ_zero_pos β).ne'
theorem u1CharCoeff_bounds {q : ℤ} (hq : q ≠ 0) {β : ℝ} (hβ : 0 < β) :
    0 < u1CharCoeff q β ∧ u1CharCoeff q β < 1 :=
  ⟨div_pos (besselIZ_pos q hβ) (besselIZ_pos 0 hβ), (div_lt_one (besselIZ_pos 0 hβ)).mpr (besselIZ_lt_zero hq β)⟩
theorem hasSum_u1Weight_char (β : ℝ) (θ : U1) :
    HasSum (fun q : ℤ => (besselIZ q β : ℂ) * u1Char q θ) (u1Weight β θ : ℂ) := by
  induction θ using QuotientAddGroup.induction_on with | H φ =>
  simpa [u1Weight_coe, u1Char_coe] using hasSum_u1PlaqWeight_besselIZ β φ

/-- Exact normalized plaquette character expansion `e^{β cos θ} = I_0(β) (1 + ∑_{q ≠ 0} a_q(β) e^{i q θ})`. -/
theorem u1Weight_char_expansion (β : ℝ) (θ : U1) :
    (u1Weight β θ : ℂ) =
      (besselIZ 0 β : ℂ) * (1 + ∑' q : {q : ℤ // q ≠ 0}, (u1CharCoeff q.1 β : ℂ) * u1Char q.1 θ) := by
  have hI0 : (besselIZ 0 β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (besselIZ_zero_pos β).ne'
  have hsum := hasSum_u1Weight_char β θ
  have hsplit : (u1Weight β θ : ℂ) = (besselIZ 0 β : ℂ) + ∑' q : {q : ℤ // q ≠ 0}, (besselIZ q.1 β : ℂ) * u1Char q.1 θ := by
    rw [← hsum.tsum_eq]; have h0 := hsum.summable.tsum_eq_add_tsum_ite (b := (0 : ℤ))
    simp only [u1Char_zero_charge, mul_one] at h0; rw [h0]; congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := {q : ℤ | q ≠ 0}) (fun q hq => by intro hq0; subst hq0; simp at hq)]
    exact tsum_congr fun q => if_neg q.2
  rw [hsplit, mul_add, mul_one, ← tsum_mul_left]; congr 1; refine tsum_congr fun q => ?_
  simp only [u1CharCoeff, Complex.ofReal_div]; field_simp [hI0]

/-- Exact sum of nonzero character coefficients `∑_{q ≠ 0} a_q(β) = e^β / I_0(β) - 1`. -/
theorem tsum_u1CharCoeff_ne_zero (β : ℝ) :
    ∑' q : {q : ℤ // q ≠ 0}, u1CharCoeff q.1 β = Real.exp β / besselIZ 0 β - 1 := by
  have hI0 : besselIZ 0 β ≠ 0 := (besselIZ_zero_pos β).ne'
  have h0 := congrArg Complex.re (u1Weight_char_expansion β 0)
  have htsum_re : (∑' q : {q : ℤ // q ≠ 0}, (u1CharCoeff q.1 β : ℂ) * u1Char q.1 0).re =
      ∑' q : {q : ℤ // q ≠ 0}, u1CharCoeff q.1 β := by simp_rw [u1Char_zero_arg, mul_one, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [u1Weight, u1Cos_zero, mul_one, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re, htsum_re] at h0
  field_simp [hI0]; linarith

/-- Centered single-plaquette perturbation `w_β(θ) / I_0(β) - 1` on `U1`. -/
def plaqPerturb (β : ℝ) (θ : U1) : ℝ := u1Weight β θ / besselIZ 0 β - 1
@[fun_prop] lemma continuous_plaqPerturb (β : ℝ) : Continuous (plaqPerturb β) := by unfold plaqPerturb; fun_prop
theorem integral_plaqPerturb_zero (β : ℝ) : ∫ θ, plaqPerturb β θ ∂u1HaarMeasure = 0 := by
  have hint : Integrable (fun θ : U1 => u1Weight β θ / besselIZ 0 β) u1HaarMeasure :=
    ((continuous_u1Weight β).div_const _).integrable_of_hasCompactSupport (μ := u1HaarMeasure) (HasCompactSupport.of_compactSpace _)
  unfold plaqPerturb; rw [integral_sub hint (integrable_const 1), integral_div, integral_u1Weight,
    div_self (besselIZ_zero_pos β).ne', integral_const, probReal_univ, one_smul, sub_self]

theorem abs_plaqPerturb_le {β : ℝ} (hβ : 0 ≤ β) (θ : U1) : |plaqPerturb β θ| ≤ Real.exp (2 * β) - 1 := by
  have hw := u1Weight_bounds hβ θ; have hZ := besselIZ_zero_bounds hβ
  have hlo : Real.exp (-2 * β) ≤ u1Weight β θ / besselIZ 0 β :=
    (by rw [← Real.exp_sub]; congr 1; ring : Real.exp (-2 * β) = Real.exp (-β) / Real.exp β).trans_le
      (div_le_div₀ (Real.exp_nonneg _) hw.1 (besselIZ_zero_pos β) hZ.2)
  have hhi : u1Weight β θ / besselIZ 0 β ≤ Real.exp (2 * β) :=
    (div_le_div₀ (Real.exp_nonneg _) hw.2 (Real.exp_pos _) hZ.1).trans_eq (by rw [← Real.exp_sub]; congr 1; ring)
  have hsym : 2 ≤ Real.exp (2 * β) + Real.exp (-2 * β) := by
    have hsq : 0 ≤ (Real.exp β - Real.exp (-β)) ^ 2 := sq_nonneg _
    have h1 : Real.exp β * Real.exp β = Real.exp (2 * β) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-β) * Real.exp (-β) = Real.exp (-2 * β) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  rw [plaqPerturb, abs_le]; constructor <;> linarith

/-! ### 2. 4D Compact `U(1)` Wilson Lattice Gauge Theory, Gauge Invariance, and Single-Plaquette Check -/

abbrev Config4D (L : Fin 4 → ℕ) := Link4D L → U1
abbrev GaugeTransform4D (L : Fin 4 → ℕ) := Site4D L → U1
def μConfig4D (L : Fin 4 → ℕ) : Measure (Config4D L) := Measure.pi (fun _ : Link4D L => u1HaarMeasure)
instance instIsProbabilityμConfig4D (L : Fin 4 → ℕ) : IsProbabilityMeasure (μConfig4D L) := by unfold μConfig4D; infer_instance
lemma integrable_of_continuous_config4D {L : Fin 4 → ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Config4D L → E} (hf : Continuous f) : Integrable f (μConfig4D L) :=
  hf.integrable_of_hasCompactSupport (μ := μConfig4D L) (HasCompactSupport.of_compactSpace _)

section GaugeTheory4D
variable {L : Fin 4 → ℕ}

/-- Oriented `U(1)` plaquette angle `θ_p(U) = U(e₁) + U(e₂) - U(e₃) - U(e₄)` in `U1`. -/
def plaqAngle4D (U : Config4D L) (p : Z2D4.Plaq4D L) : U1 :=
  U (plaqEdge1 p) + U (plaqEdge2 p) - U (plaqEdge3 p) - U (plaqEdge4 p)
@[fun_prop] lemma continuous_plaqAngle4D (p : Z2D4.Plaq4D L) : Continuous (fun U : Config4D L => plaqAngle4D U p) := by
  unfold plaqAngle4D; fun_prop
lemma plaqAngle4D_eq_of_eq_on_edges {U V : Config4D L} {p : Z2D4.Plaq4D L}
    (h : ∀ e ∈ plaq4DEdges p, U e = V e) : plaqAngle4D U p = plaqAngle4D V p := by
  have hm : plaqEdge1 p ∈ plaq4DEdges p ∧ plaqEdge2 p ∈ plaq4DEdges p ∧
      plaqEdge3 p ∈ plaq4DEdges p ∧ plaqEdge4 p ∈ plaq4DEdges p := by rw [plaq4DEdges_eq_four]; simp
  simp only [plaqAngle4D, h _ hm.1, h _ hm.2.1, h _ hm.2.2.1, h _ hm.2.2.2]

/-- Local 4D `U(1)` gauge transformation and exact gauge invariance of plaquette angles. -/
def gaugeAct4D (g : GaugeTransform4D L) (U : Config4D L) : Config4D L :=
  fun ⟨μ, ⟨v, hμ⟩⟩ => g v + U ⟨μ, ⟨v, hμ⟩⟩ - g (stepSite v μ hμ)
theorem plaqAngle4D_gaugeAct (g : GaugeTransform4D L) (U : Config4D L) (p : Z2D4.Plaq4D L) :
    plaqAngle4D (gaugeAct4D g U) p = plaqAngle4D U p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  simp only [plaqAngle4D, plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4, gaugeAct4D]
  rw [stepSite_comm' v (ne_of_lt hlt) hμ hν]; abel

/-- 4D compact `U(1)` Wilson Boltzmann weight `∏_p exp(β cos θ_p)` and partition function. -/
def boltzmann4D (β : ℝ) (U : Config4D L) : ℝ := ∏ p : Z2D4.Plaq4D L, u1Weight β (plaqAngle4D U p)
lemma boltzmann4D_eq_exp_sum (β : ℝ) (U : Config4D L) :
    boltzmann4D β U = Real.exp (β * ∑ p : Z2D4.Plaq4D L, u1Cos (plaqAngle4D U p)) := by
  unfold boltzmann4D u1Weight; rw [← Real.exp_sum, Finset.mul_sum]
@[fun_prop] lemma continuous_boltzmann4D (β : ℝ) : Continuous (boltzmann4D (L := L) β) :=
  continuous_finsetProd _ fun p _ => (continuous_u1Weight β).comp (continuous_plaqAngle4D p)
lemma boltzmann4D_pos (β : ℝ) (U : Config4D L) : 0 < boltzmann4D β U := Finset.prod_pos fun _ _ => u1Weight_pos β _
theorem boltzmann4D_gauge_invariant (g : GaugeTransform4D L) (U : Config4D L) (β : ℝ) :
    boltzmann4D β (gaugeAct4D g U) = boltzmann4D β U := Finset.prod_congr rfl fun p _ => by rw [plaqAngle4D_gaugeAct]

def partitionFn4D (L : Fin 4 → ℕ) (β : ℝ) : ℝ := ∫ U, boltzmann4D β U ∂(μConfig4D L)
theorem partitionFn4D_pos (L : Fin 4 → ℕ) (β : ℝ) : 0 < partitionFn4D L β := by
  have hlb : ∀ U : Config4D L, Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) ≤ boltzmann4D β U := fun U => by
    rw [boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => (u1Weight_abs_bounds β (plaqAngle4D U p)).1
  have hle : Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) ≤ partitionFn4D L β :=
    (by simp : Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) =
        ∫ _U, Real.exp (-|β|) ^ Fintype.card (Z2D4.Plaq4D L) ∂(μConfig4D L)) ▸
      integral_mono (integrable_const _) (integrable_of_continuous_config4D (continuous_boltzmann4D β)) hlb
  exact lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hle

/-- Single-link coordinate splitting `Config4D L ≃ᵐ U1 × (Link4D L \ {e₀} → U1)`. -/
def splitLinkEquiv (e₀ : Link4D L) : Config4D L ≃ᵐ U1 × (∀ _ : {l : Link4D L // l ≠ e₀}, U1) where
  toFun U := (U e₀, fun l => U l.1); invFun uv l := if h : l = e₀ then uv.1 else uv.2 ⟨l, h⟩
  left_inv U := funext fun l => by by_cases h : l = e₀ <;> simp [h]
  right_inv uv := Prod.ext (by simp) (funext fun ⟨l, hl⟩ => by simp [hl])
  measurable_toFun := (measurable_pi_apply e₀).prodMk (measurable_pi_lambda _ fun l => measurable_pi_apply l.1)
  measurable_invFun := measurable_pi_lambda _ fun l => by
    change Measurable fun uv : U1 × (∀ _ : {l : Link4D L // l ≠ e₀}, U1) => if h : l = e₀ then uv.1 else uv.2 ⟨l, h⟩
    by_cases h : l = e₀
    · rw [show (fun uv : U1 × (∀ _ : {l : Link4D L // l ≠ e₀}, U1) => if h' : l = e₀ then uv.1 else uv.2 ⟨l, h'⟩) = Prod.fst from funext fun _ => dif_pos h]; exact measurable_fst
    · rw [show (fun uv : U1 × (∀ _ : {l : Link4D L // l ≠ e₀}, U1) => if h' : l = e₀ then uv.1 else uv.2 ⟨l, h'⟩) = (fun f => f ⟨l, h⟩) ∘ Prod.snd from funext fun _ => dif_neg h]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : Link4D L // l ≠ e₀})).comp measurable_snd

lemma measurePreserving_splitLinkEquiv_symm (e₀ : Link4D L) :
    MeasurePreserving (splitLinkEquiv e₀).symm
      (u1HaarMeasure.prod (Measure.pi fun _ : {l : Link4D L // l ≠ e₀} => u1HaarMeasure)) (μConfig4D L) := by
  refine ⟨(splitLinkEquiv e₀).symm.measurable, ?_⟩; rw [μConfig4D]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (splitLinkEquiv e₀).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitLinkEquiv e₀).symm ⁻¹' (Set.univ.pi s) = s e₀ ×ˢ Set.univ.pi (fun l : {l : Link4D L // l ≠ e₀} => s l.1) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitLinkEquiv]
    refine ⟨fun h => ⟨by simpa using h e₀, fun ⟨l, hl⟩ => by simpa [hl] using h l⟩, fun ⟨h1, h2⟩ l => ?_⟩
    by_cases hl : l = e₀; (subst hl; simpa using h1); simpa [hl] using h2 ⟨l, hl⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]; symm
  rw [← Finset.mul_prod_erase Finset.univ (fun l => u1HaarMeasure (s l)) (Finset.mem_univ e₀)]; congr 1
  exact (Finset.prod_bij (fun (l : {l : Link4D L // l ≠ e₀}) _ => l.1)
    (fun l _ => Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩) (fun _ _ _ _ h => Subtype.ext h)
    (fun l hl => ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm

end GaugeTheory4D

/-- Exact single-plaquette `U(1)` Haar reduction on `singlePlaqBox = ![1, 0, 0, 1]`. -/
theorem integral_plaqAngle_singlePlaq {E : Type*} [RCLike E] (f : U1 → E) (hf : Continuous f) :
    ∫ U, f (plaqAngle4D U singlePlaq0) ∂(μConfig4D singlePlaqBox) = ∫ θ, f θ ∂u1HaarMeasure := by
  let e₀ := plaqEdge1 singlePlaq0
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.comp (continuous_plaqAngle4D singlePlaq0)).continuousOn
  have hInt : Integrable (fun z => f (plaqAngle4D ((splitLinkEquiv e₀).symm z) singlePlaq0))
      (u1HaarMeasure.prod (Measure.pi fun _ : {l : Link4D singlePlaqBox // l ≠ e₀} => u1HaarMeasure)) :=
    Integrable.of_bound ((hf.measurable.comp (continuous_plaqAngle4D singlePlaq0).measurable).comp
      (splitLinkEquiv e₀).symm.measurable).aestronglyMeasurable M (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  rw [← (measurePreserving_splitLinkEquiv_symm e₀).integral_comp' (g := fun U => f (plaqAngle4D U singlePlaq0)), integral_prod_symm _ hInt]
  have hInner : ∀ v : {l : Link4D singlePlaqBox // l ≠ e₀} → U1,
      ∫ u, f (plaqAngle4D ((splitLinkEquiv e₀).symm (u, v)) singlePlaq0) ∂u1HaarMeasure = ∫ θ, f θ ∂u1HaarMeasure := fun v => by
    have h12 := plaqEdge1_ne_edge2 singlePlaq0; have h13 := plaqEdge1_ne_edge3 singlePlaq0; have h14 := plaqEdge1_ne_edge4 singlePlaq0
    let b : U1 := v ⟨plaqEdge2 singlePlaq0, h12.symm⟩ - v ⟨plaqEdge3 singlePlaq0, h13.symm⟩ - v ⟨plaqEdge4 singlePlaq0, h14.symm⟩
    simp_rw [show ∀ u : U1, plaqAngle4D ((splitLinkEquiv e₀).symm (u, v)) singlePlaq0 = u + b from
      fun u => by simp [plaqAngle4D, splitLinkEquiv, e₀, h12.symm, h13.symm, h14.symm, b]; abel]
    exact integral_add_right_eq_self (μ := u1HaarMeasure) f b
  simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]

lemma singlePlaq_unique (p : Z2D4.Plaq4D singlePlaqBox) : p = singlePlaq0 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; fin_cases μ <;> fin_cases ν <;> simp [singlePlaqBox] at hlt hμ hν
  have hv : v = fun _ => 0 := funext fun ρ => Fin.ext (by
    fin_cases ρ; exact congrArg Fin.val hμ; exact Nat.lt_one_iff.mp (v 1).2; exact Nat.lt_one_iff.mp (v 2).2; exact congrArg Fin.val hν)
  subst hv; rfl

def singlePlaqWilsonExpect (q : ℤ) (β : ℝ) : ℂ :=
  (∫ U, u1Char q (plaqAngle4D U singlePlaq0) * (boltzmann4D β U : ℂ) ∂(μConfig4D singlePlaqBox)) /
    (partitionFn4D singlePlaqBox β : ℂ)

/-- Exact single-plaquette Wilson-loop check: `⟨W_{q, 1×1}⟩_{single plaq} = I_q(β) / I_0(β) ∈ (0, 1)`. -/
theorem singlePlaqWilsonExpect_eq (q : ℤ) (β : ℝ) : singlePlaqWilsonExpect q β = (u1CharCoeff q β : ℂ) := by
  have huniv : (Finset.univ : Finset (Z2D4.Plaq4D singlePlaqBox)) = {singlePlaq0} := by ext p; simp [singlePlaq_unique p]
  have hBoltz : ∀ U : Config4D singlePlaqBox, boltzmann4D β U = u1Weight β (plaqAngle4D U singlePlaq0) :=
    fun U => by unfold boltzmann4D; rw [huniv, Finset.prod_singleton]
  have hZ : partitionFn4D singlePlaqBox β = besselIZ 0 β := by
    unfold partitionFn4D; simp_rw [hBoltz]; rw [integral_plaqAngle_singlePlaq (u1Weight β) (continuous_u1Weight β), integral_u1Weight]
  have hNum : ∫ U, u1Char q (plaqAngle4D U singlePlaq0) * (boltzmann4D β U : ℂ) ∂(μConfig4D singlePlaqBox) = (besselIZ q β : ℂ) := by
    simp_rw [hBoltz]; rw [integral_plaqAngle_singlePlaq (fun θ => u1Char q θ * (u1Weight β θ : ℂ))
      ((continuous_u1Char q).mul (Complex.continuous_ofReal.comp (continuous_u1Weight β))), integral_u1Char_mul_u1Weight]
  rw [singlePlaqWilsonExpect, hNum, hZ, u1CharCoeff, Complex.ofReal_div]

theorem singlePlaqWilsonExpect_bounds {q : ℤ} (hq : q ≠ 0) {β : ℝ} (hβ : 0 < β) :
    0 < (singlePlaqWilsonExpect q β).re ∧ (singlePlaqWilsonExpect q β).re < 1 := by
  rw [singlePlaqWilsonExpect_eq, Complex.ofReal_re]; exact u1CharCoeff_bounds hq hβ

/-! ### 3. Exact 4D Osterwalder–Schrader Reflection Positivity for Bounded Measurable Observables -/

section ReflectionPositivity
variable {Lx Ly Lz T : ℕ}

private lemma link4D_mk_eq' {L : Fin 4 → ℕ} {μ : Fin 4} {v₁ v₂ : Site4D L}
    {h₁ : (v₁ μ).1 < L μ} {h₂ : (v₂ μ).1 < L μ} (h : v₁ = v₂) : (⟨μ, ⟨v₁, h₁⟩⟩ : Link4D L) = ⟨μ, ⟨v₂, h₂⟩⟩ := by subst h; rfl
private lemma fin4_ne_three_of_lt' {μ ν : Fin 4} (hlt : μ < ν) : μ ≠ 3 :=
  fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
private lemma stepSite_self' {L : Fin 4 → ℕ} (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) : (stepSite v μ h μ).1 = (v μ).1 + 1 := by
  unfold stepSite; rw [Function.update_self]
private lemma stepSite_ne' {L : Fin 4 → ℕ} (v : Site4D L) {μ ρ : Fin 4} (h : (v μ).1 < L μ) (hne : ρ ≠ μ) : stepSite v μ h ρ = v ρ :=
  Function.update_of_ne hne _ v
private lemma refSite_3 (v : Site4D (symL Lx Ly Lz T)) : (reflectSite4D v 3).1 = 2 * T - (v 3).1 := by unfold reflectSite4D; rw [Function.update_self]
private lemma refSite_ne (v : Site4D (symL Lx Ly Lz T)) {ρ : Fin 4} (h : ρ ≠ 3) : reflectSite4D v ρ = v ρ := Function.update_of_ne h _ v
private lemma refEdge_3 (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) : (reflectTimeEdge4D v ht 3).1 = 2 * T - 1 - (v 3).1 := by
  unfold reflectTimeEdge4D; rw [Function.update_self]
private lemma refEdge_ne (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) {ρ : Fin 4} (h : ρ ≠ 3) :
    reflectTimeEdge4D v ht ρ = v ρ := Function.update_of_ne h _ v
private lemma reflectLink4D_fst (e : Link4D (symL Lx Ly Lz T)) : (reflectLink4D e).1 = e.1 := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3; (subst h3; rfl)
  change (if h : μ = 3 then _ else (⟨μ, _⟩ : Link4D (symL Lx Ly Lz T))).1 = μ; rw [dif_neg h3]
private lemma isMid_not_pos {e : Link4D (symL Lx Ly Lz T)} (h : isMidLink4D e) : ¬ isPosLink4D e := by
  rcases h with ⟨h3, ht⟩; rintro (⟨_, hlt⟩ | ⟨heq, _⟩) <;> [omega; exact h3 heq]
private lemma isMid_not_neg {e : Link4D (symL Lx Ly Lz T)} (h : isMidLink4D e) : ¬ isNegLink4D e := by
  rcases h with ⟨_, ht⟩; unfold isNegLink4D; omega
private lemma isPos_not_neg {e : Link4D (symL Lx Ly Lz T)} (h : isPosLink4D e) : ¬ isNegLink4D e := by
  unfold isNegLink4D; rcases h with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> omega
private lemma isNeg_of_not {e : Link4D (symL Lx Ly Lz T)} (hm : ¬ isMidLink4D e) (hp : ¬ isPosLink4D e) : isNegLink4D e := by
  simp only [isMidLink4D, isPosLink4D, isNegLink4D] at hm hp ⊢; by_cases h3 : e.1 = 3 <;> [simp_all; (simp_all; omega)]

/-- 4D site-plane Euclidean time reflection `Θ` on `U(1)` link configurations. -/
def reflectConfig4D (U : Config4D (symL Lx Ly Lz T)) : Config4D (symL Lx Ly Lz T) :=
  fun e => if e.1 = 3 then -U (reflectLink4D e) else U (reflectLink4D e)
@[simp] theorem reflectConfig4D_invol (U : Config4D (symL Lx Ly Lz T)) : reflectConfig4D (reflectConfig4D U) = U := by
  funext e; simp only [reflectConfig4D, reflectLink4D_fst, reflectLink4D_invol]; split_ifs <;> simp

private lemma refLink_3 {v : Site4D (symL Lx Ly Lz T)} (ht : (v 3).1 < symL Lx Ly Lz T 3) :
    reflectLink4D (⟨3, ⟨v, ht⟩⟩ : Link4D (symL Lx Ly Lz T)) =
      ⟨3, ⟨reflectTimeEdge4D v ht, by rw [refEdge_3]; have h2 : (v 3).1 < 2 * T := ht; show 2 * T - 1 - (v 3).1 < 2 * T; omega⟩⟩ := by
  change (if h : (3 : Fin 4) = 3 then _ else (⟨3, ⟨v, ht⟩⟩ : Link4D (symL Lx Ly Lz T))) = _; exact dif_pos rfl
private lemma refLink_sp {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL Lx Ly Lz T)} (hμ : (v μ).1 < symL Lx Ly Lz T μ) :
    reflectLink4D (⟨μ, ⟨v, hμ⟩⟩ : Link4D (symL Lx Ly Lz T)) = ⟨μ, ⟨reflectSite4D v, by rw [refSite_ne v h3]; exact hμ⟩⟩ :=
  dif_neg h3

/-- Exact plaquette-angle equivariance under 4D site-plane reflection. -/
theorem plaqAngle4D_reflectConfig (U : Config4D (symL Lx Ly Lz T)) (p : Z2D4.Plaq4D (symL Lx Ly Lz T)) :
    plaqAngle4D (reflectConfig4D U) p =
      if p.2.1 = 3 then -plaqAngle4D U (reflectPlaq4D p) else plaqAngle4D U (reflectPlaq4D p) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt' hlt
  by_cases h3 : ν = 3
  · subst h3; have hvt : (v 3).1 < 2 * T := hν
    have hμ' : (reflectTimeEdge4D v hν μ).1 < symL Lx Ly Lz T μ := by rw [refEdge_ne v hν hμ3]; exact hμ
    have hlt' : (reflectTimeEdge4D v hν 3).1 < symL Lx Ly Lz T 3 := by rw [refEdge_3]; show 2 * T - 1 - (v 3).1 < 2 * T; omega
    have hRp : reflectPlaq4D (⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩ : Z2D4.Plaq4D (symL Lx Ly Lz T)) =
        ⟨μ, 3, ⟨reflectTimeEdge4D v hν, hlt, hμ', hlt'⟩⟩ := by
      change (if h : (3 : Fin 4) = 3 then _ else (⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩ : Z2D4.Plaq4D (symL Lx Ly Lz T))) = _; exact dif_pos rfl
    rw [if_pos rfl, hRp]; unfold plaqAngle4D reflectConfig4D; simp only [plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4, hμ3, ↓reduceIte]
    rw [refLink_sp hμ3 hμ, refLink_3, refLink_sp hμ3, refLink_3]
    have e1 : reflectSite4D v = stepSite (reflectTimeEdge4D v hν) 3 hlt' := funext fun ρ => by
      by_cases hρ : ρ = 3; (subst hρ; apply Fin.ext; rw [refSite_3, stepSite_self', refEdge_3]; omega)
      rw [refSite_ne _ hρ, stepSite_ne' _ _ hρ, refEdge_ne _ _ hρ]
    have e2 : reflectTimeEdge4D (stepSite v μ hμ) (by rw [stepSite_ne' _ _ hμ3.symm]; exact hν) = stepSite (reflectTimeEdge4D v hν) μ hμ' :=
      funext fun ρ => by
        by_cases hρ3 : ρ = 3; (subst hρ3; apply Fin.ext; rw [refEdge_3, stepSite_ne' _ _ hμ3.symm, stepSite_ne' _ _ hμ3.symm, refEdge_3])
        by_cases hρμ : ρ = μ; (subst hρμ; apply Fin.ext; rw [refEdge_ne _ _ hρ3, stepSite_self', stepSite_self', refEdge_ne _ _ hρ3])
        rw [refEdge_ne _ _ hρ3, stepSite_ne' _ _ hρμ, stepSite_ne' _ _ hρμ, refEdge_ne _ _ hρ3]
    have e3 : reflectSite4D (stepSite v 3 hν) = reflectTimeEdge4D v hν := funext fun ρ => by
      by_cases hρ : ρ = 3; (subst hρ; apply Fin.ext; rw [refSite_3, stepSite_self', refEdge_3]; omega)
      rw [refSite_ne _ hρ, stepSite_ne' _ _ hρ, refEdge_ne _ _ hρ]
    rw [link4D_mk_eq' (h₂ := by rw [stepSite_ne' _ _ hμ3]; exact hμ') e1,
      link4D_mk_eq' (h₂ := by rw [stepSite_ne' _ _ hμ3.symm]; exact hlt') e2, link4D_mk_eq' (h₂ := hμ') e3]; abel
  · have hμ' : (reflectSite4D v μ).1 < symL Lx Ly Lz T μ := by rw [refSite_ne v hμ3]; exact hμ
    have hν' : (reflectSite4D v ν).1 < symL Lx Ly Lz T ν := by rw [refSite_ne v h3]; exact hν
    have hRp : reflectPlaq4D (⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ : Z2D4.Plaq4D (symL Lx Ly Lz T)) =
        ⟨μ, ν, ⟨reflectSite4D v, hlt, hμ', hν'⟩⟩ := dif_neg h3
    rw [if_neg h3, hRp]; unfold plaqAngle4D reflectConfig4D; simp only [plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4, hμ3, h3, ↓reduceIte]
    rw [refLink_sp hμ3 hμ, refLink_sp h3, refLink_sp hμ3, refLink_sp h3 hν]
    have hstep_sp : ∀ (α : Fin 4) (hα3 : α ≠ 3) (w : Site4D (symL Lx Ly Lz T)) (hw : (w α).1 < symL Lx Ly Lz T α),
        reflectSite4D (stepSite w α hw) = stepSite (reflectSite4D w) α (by rw [refSite_ne w hα3]; exact hw) :=
      fun α hα3 w hw => funext fun ρ => by
        by_cases hρ3 : ρ = 3; (subst hρ3; apply Fin.ext; rw [refSite_3, stepSite_ne' _ _ hα3.symm, stepSite_ne' _ _ hα3.symm, refSite_3])
        by_cases hρα : ρ = α; (subst hρα; apply Fin.ext; rw [refSite_ne _ hρ3, stepSite_self', stepSite_self', refSite_ne _ hρ3])
        rw [refSite_ne _ hρ3, stepSite_ne' _ _ hρα, stepSite_ne' _ _ hρα, refSite_ne _ hρ3]
    rw [link4D_mk_eq' (h₂ := by rw [stepSite_ne' _ _ (ne_of_gt hlt)]; exact hν') (hstep_sp μ hμ3 v hμ),
      link4D_mk_eq' (h₂ := by rw [stepSite_ne' _ _ (ne_of_lt hlt)]; exact hμ') (hstep_sp ν h3 v hν)]

theorem boltzmann4D_reflect (β : ℝ) (U : Config4D (symL Lx Ly Lz T)) : boltzmann4D β (reflectConfig4D U) = boltzmann4D β U := by
  unfold boltzmann4D
  have hpt : ∀ p : Z2D4.Plaq4D (symL Lx Ly Lz T),
      u1Weight β (plaqAngle4D (reflectConfig4D U) p) = u1Weight β (plaqAngle4D U (reflectPlaq4D p)) := fun p => by
    rw [plaqAngle4D_reflectConfig]; split_ifs; exact u1Weight_neg β _; rfl
  simp_rw [hpt]; exact Equiv.prod_comp reflectPlaq4D (fun p => u1Weight β (plaqAngle4D U p))

abbrev MidConfig4D (Lx Ly Lz T : ℕ) := MidLink4D Lx Ly Lz T → U1
abbrev PosConfig4D (Lx Ly Lz T : ℕ) := PosLink4D Lx Ly Lz T → U1
def μMid4D (Lx Ly Lz T : ℕ) : Measure (MidConfig4D Lx Ly Lz T) := Measure.pi fun _ => u1HaarMeasure
def μPos4D (Lx Ly Lz T : ℕ) : Measure (PosConfig4D Lx Ly Lz T) := Measure.pi fun _ => u1HaarMeasure
instance : IsProbabilityMeasure (μMid4D Lx Ly Lz T) := by unfold μMid4D; infer_instance
instance : IsProbabilityMeasure (μPos4D Lx Ly Lz T) := by unfold μPos4D; infer_instance

def mergeConfig4D (u0 : MidConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) : Config4D (symL Lx Ly Lz T) := fun e =>
  if h0 : isMidLink4D e then u0 ⟨e, h0⟩ else if hp : isPosLink4D e then uP ⟨e, hp⟩
  else let v := uM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr (isNeg_of_not h0 hp)⟩; if e.1 = 3 then -v else v
private lemma merge_mid (u0 : MidConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) {e : Link4D (symL Lx Ly Lz T)} (h0 : isMidLink4D e) : mergeConfig4D u0 uP uM e = u0 ⟨e, h0⟩ := by rw [mergeConfig4D, dif_pos h0]
private lemma merge_pos (u0 : MidConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) {e : Link4D (symL Lx Ly Lz T)} (hp : isPosLink4D e) : mergeConfig4D u0 uP uM e = uP ⟨e, hp⟩ := by rw [mergeConfig4D, dif_neg (fun h => isMid_not_pos h hp), dif_pos hp]
private lemma merge_neg (u0 : MidConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) {e : Link4D (symL Lx Ly Lz T)} (hn : isNegLink4D e) : mergeConfig4D u0 uP uM e = if e.1 = 3 then -uM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr hn⟩ else uM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr hn⟩ := by rw [mergeConfig4D, dif_neg (fun h => isMid_not_neg h hn), dif_neg (fun h => isPos_not_neg h hn)]
theorem reflectConfig4D_merge (u0 : MidConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) : reflectConfig4D (mergeConfig4D u0 uP uM) = mergeConfig4D u0 uM uP := by
  funext e; simp only [reflectConfig4D]; by_cases h0 : isMidLink4D e
  · rw [isMidLink4D_reflect_eq h0, merge_mid _ _ _ h0, merge_mid _ _ _ h0, if_neg h0.1]
  · by_cases hp : isPosLink4D e
    · have hn := (isNegLink4D_reflect_iff e).mpr hp
      rw [merge_neg _ _ _ hn, merge_pos _ _ _ hp, reflectLink4D_fst, show (⟨reflectLink4D (reflectLink4D e), (isPosLink4D_reflect_iff _).mpr hn⟩ : PosLink4D _ _ _ _) = ⟨e, hp⟩ from Subtype.ext (reflectLink4D_invol e)]; split_ifs <;> simp
    · have hn := isNeg_of_not h0 hp; rw [merge_pos _ _ _ ((isPosLink4D_reflect_iff e).mpr hn), merge_neg _ _ _ hn]
private def mergeConfig4DEquiv (Lx Ly Lz T : ℕ) : (MidConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T) ≃ᵐ Config4D (symL Lx Ly Lz T) where
  toFun t := mergeConfig4D t.1 t.2.1 t.2.2
  invFun U := (fun e => U e.1, fun e => U e.1, fun e => if e.1.1 = 3 then -U (reflectLink4D e.1) else U (reflectLink4D e.1))
  left_inv := fun ⟨u0, uP, uM⟩ => Prod.ext (funext fun e => merge_mid u0 uP uM e.2) (Prod.ext (funext fun e => merge_pos u0 uP uM e.2) (funext fun e => by
    have hn := (isNegLink4D_reflect_iff e.1).mpr e.2; dsimp only; rw [merge_neg u0 uP uM hn, reflectLink4D_fst, show (⟨reflectLink4D (reflectLink4D e.1), (isPosLink4D_reflect_iff _).mpr hn⟩ : PosLink4D _ _ _ _) = e from Subtype.ext (reflectLink4D_invol e.1)]; split_ifs <;> simp))
  right_inv U := funext fun e => by dsimp only; by_cases h0 : isMidLink4D e; (rw [merge_mid _ _ _ h0]); by_cases hp : isPosLink4D e; (rw [merge_pos _ _ _ hp]); rw [merge_neg _ _ _ (isNeg_of_not h0 hp), reflectLink4D_fst, reflectLink4D_invol]; split_ifs <;> simp
  measurable_toFun := measurable_pi_lambda _ fun e => by
    change Measurable fun t : MidConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => mergeConfig4D t.1 t.2.1 t.2.2 e
    unfold mergeConfig4D; split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact continuous_neg.measurable.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  measurable_invFun := (measurable_pi_lambda _ fun e => measurable_pi_apply e.1).prodMk ((measurable_pi_lambda _ fun e => measurable_pi_apply e.1).prodMk (measurable_pi_lambda _ fun e => by
    change Measurable fun U : Config4D (symL Lx Ly Lz T) => if e.1.1 = 3 then -U (reflectLink4D e.1) else U (reflectLink4D e.1)
    split_ifs; exact continuous_neg.measurable.comp (measurable_pi_apply (reflectLink4D e.1)); exact measurable_pi_apply (reflectLink4D e.1)))
private def linkSplitU1 : (MidLink4D Lx Ly Lz T ⊕ PosLink4D Lx Ly Lz T ⊕ PosLink4D Lx Ly Lz T) ≃ Link4D (symL Lx Ly Lz T) where
  toFun | .inl e => e.1 | .inr (.inl e) => e.1 | .inr (.inr e) => reflectLink4D e.1
  invFun e := if h0 : isMidLink4D e then .inl ⟨e, h0⟩ else if hp : isPosLink4D e then .inr (.inl ⟨e, hp⟩) else .inr (.inr ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr (isNeg_of_not h0 hp)⟩)
  left_inv
    | .inl ⟨_, h0⟩ => by dsimp only; rw [dif_pos h0]
    | .inr (.inl ⟨_, hp⟩) => by dsimp only; rw [dif_neg (fun h => isMid_not_pos h hp), dif_pos hp]
    | .inr (.inr ⟨e, hp⟩) => by have hn := (isNegLink4D_reflect_iff e).mpr hp; dsimp only; rw [dif_neg (fun h => isMid_not_neg h hn), dif_neg (fun h => isPos_not_neg h hn)]; exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (reflectLink4D_invol e))
  right_inv e := by dsimp only; by_cases h0 : isMidLink4D e; (rw [dif_pos h0]); by_cases hp : isPosLink4D e; (rw [dif_neg h0, dif_pos hp]); rw [dif_neg h0, dif_neg hp]; exact reflectLink4D_invol e
private lemma mp_mergeConfig4DEquiv : MeasurePreserving (mergeConfig4DEquiv Lx Ly Lz T) ((μMid4D Lx Ly Lz T).prod ((μPos4D Lx Ly Lz T).prod (μPos4D Lx Ly Lz T))) (μConfig4D (symL Lx Ly Lz T)) := by
  refine ⟨(mergeConfig4DEquiv Lx Ly Lz T).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (mergeConfig4DEquiv Lx Ly Lz T).measurable (MeasurableSet.univ_pi hs)]
  let sM : PosLink4D Lx Ly Lz T → Set U1 := fun e => if e.1.1 = 3 then Neg.neg ⁻¹' s (reflectLink4D e.1) else s (reflectLink4D e.1)
  have hpre : mergeConfig4DEquiv Lx Ly Lz T ⁻¹' (Set.univ.pi s) = (Set.univ.pi fun e : MidLink4D Lx Ly Lz T => s e.1) ×ˢ ((Set.univ.pi fun e : PosLink4D Lx Ly Lz T => s e.1) ×ˢ (Set.univ.pi sM)) := by
    ext ⟨u0, uP, uM⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, sM, mergeConfig4DEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine ⟨fun h => ⟨fun e => by simpa [merge_mid _ _ _ e.2] using h e.1, fun e => by simpa [merge_pos _ _ _ e.2] using h e.1, fun e => ?_⟩, fun ⟨h0, hP, hM⟩ e => ?_⟩
    · have hn := (isNegLink4D_reflect_iff e.1).mpr e.2; have h' := h (reflectLink4D e.1)
      rw [merge_neg _ _ _ hn, reflectLink4D_fst, show (⟨reflectLink4D (reflectLink4D e.1), (isPosLink4D_reflect_iff _).mpr hn⟩ : PosLink4D _ _ _ _) = e from Subtype.ext (reflectLink4D_invol e.1)] at h'; split_ifs at h' ⊢ <;> exact h'
    · by_cases h0e : isMidLink4D e; (rw [merge_mid _ _ _ h0e]; exact h0 ⟨e, h0e⟩)
      by_cases hpe : isPosLink4D e; (rw [merge_pos _ _ _ hpe]; exact hP ⟨e, hpe⟩)
      have hn := isNeg_of_not h0e hpe; rw [merge_neg _ _ _ hn]; have h' := hM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr hn⟩; rw [reflectLink4D_fst, reflectLink4D_invol] at h'; split_ifs at h' ⊢ <;> exact h'
  rw [hpre, Measure.prod_prod, Measure.prod_prod, μMid4D, μPos4D, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp_rw [show ∀ e : PosLink4D Lx Ly Lz T, u1HaarMeasure (sM e) = u1HaarMeasure (s (reflectLink4D e.1)) from fun e => by simp only [sM]; split_ifs; exact measurePreserving_neg_u1.measure_preimage (hs _).nullMeasurableSet; rfl]
  rw [← Equiv.prod_comp (linkSplitU1 (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)), Fintype.prod_sum_type, Fintype.prod_sum_type]; rfl
def midWeight4D (β : ℝ) (u0 : MidConfig4D Lx Ly Lz T) : ℝ := ∏ p : Z2D4.Plaq4D (symL Lx Ly Lz T), if isMidPlaq4D p then u1Weight β (plaqAngle4D (mergeConfig4D u0 0 0) p) else 1
def posWeight4D (β : ℝ) (u0 : MidConfig4D Lx Ly Lz T) (uP : PosConfig4D Lx Ly Lz T) : ℝ := ∏ p : Z2D4.Plaq4D (symL Lx Ly Lz T), if isPosPlaq4D p then u1Weight β (plaqAngle4D (mergeConfig4D u0 uP 0) p) else 1
lemma midWeight4D_pos (β : ℝ) (u0 : MidConfig4D Lx Ly Lz T) : 0 < midWeight4D β u0 := Finset.prod_pos fun _ _ => by split_ifs; exact u1Weight_pos β _; exact zero_lt_one
/-- Exact 4D Boltzmann weight factorization across `t = T`. -/
theorem boltzmann4D_split (β : ℝ) (u0 : MidConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) :
    boltzmann4D β (mergeConfig4D u0 uP uM) = midWeight4D β u0 * posWeight4D β u0 uP * posWeight4D β u0 uM := by
  have hMidB : ∀ {p : Z2D4.Plaq4D (symL Lx Ly Lz T)}, isMidPlaq4D p → ∀ e ∈ plaq4DEdges p, isMidLink4D e := by
    rintro ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ⟨hν3, ht⟩ e he; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt' hlt; dsimp at hν3 ht
    simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl
    · exact ⟨hμ3, ht⟩
    · exact ⟨hν3, by change (stepSite v μ hμ 3).1 = T; rw [stepSite_ne' _ _ hμ3.symm]; exact ht⟩
    · exact ⟨hμ3, by change (stepSite v ν hν 3).1 = T; rw [stepSite_ne' _ _ (Ne.symm hν3)]; exact ht⟩
    · exact ⟨hν3, ht⟩
  have hPosB : ∀ {p : Z2D4.Plaq4D (symL Lx Ly Lz T)}, isPosPlaq4D p → ∀ e ∈ plaq4DEdges p, ¬ isNegLink4D e := by
    rintro ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ hp e he; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt' hlt
    simp only [isPosPlaq4D] at hp; have hge : T ≤ (v 3).1 := by rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp only [isNegLink4D]
    · omega
    · change ¬ (stepSite v μ hμ 3).1 < T; rw [stepSite_ne' v hμ hμ3.symm]; omega
    · change ¬ (stepSite v ν hν 3).1 < T; by_cases hν3 : ν = 3; (subst hν3; rw [stepSite_self']; omega); rw [stepSite_ne' v hν (Ne.symm hν3)]; omega
    · omega
  have hTri : ∀ p : Z2D4.Plaq4D (symL Lx Ly Lz T), u1Weight β (plaqAngle4D (mergeConfig4D u0 uP uM) p) =
      (if isMidPlaq4D p then u1Weight β (plaqAngle4D (mergeConfig4D u0 uP uM) p) else 1) * (if isPosPlaq4D p then u1Weight β (plaqAngle4D (mergeConfig4D u0 uP uM) p) else 1) * (if isNegPlaq4D p then u1Weight β (plaqAngle4D (mergeConfig4D u0 uP uM) p) else 1) := fun p => by
    have hcases : (isMidPlaq4D p ∧ ¬ isPosPlaq4D p ∧ ¬ isNegPlaq4D p) ∨ (¬ isMidPlaq4D p ∧ isPosPlaq4D p ∧ ¬ isNegPlaq4D p) ∨ (¬ isMidPlaq4D p ∧ ¬ isPosPlaq4D p ∧ isNegPlaq4D p) := by
      unfold isMidPlaq4D isPosPlaq4D isNegPlaq4D; by_cases h3 : p.2.1 = 3
      · by_cases ht : (p.2.2.1 3).1 < T
        · right; right; exact ⟨fun h => h.1 h3, fun h => by rcases h with ⟨h', _⟩ | ⟨_, h'⟩; exact h' h3; omega, ht⟩
        · right; left; exact ⟨fun h => h.1 h3, Or.inr ⟨h3, by omega⟩, ht⟩
      · rcases lt_trichotomy (p.2.2.1 3).1 T with hlt | heq | hgt
        · right; right; exact ⟨fun h => by omega, fun h => by rcases h with ⟨_, h'⟩ | ⟨h', _⟩; omega; exact h3 h', hlt⟩
        · left; exact ⟨⟨h3, heq⟩, fun h => by rcases h with ⟨_, h'⟩ | ⟨h', _⟩; omega; exact h3 h', by omega⟩
        · right; left; exact ⟨fun h => by omega, Or.inl ⟨h3, hgt⟩, by omega⟩
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [if_pos h1, if_neg h2, if_neg h3, mul_one, mul_one]
    · rw [if_neg h1, if_pos h2, if_neg h3, one_mul, mul_one]
    · rw [if_neg h1, if_neg h2, if_pos h3, one_mul, one_mul]
  have hPos : ∀ (u1 u2 : PosConfig4D Lx Ly Lz T) {p : Z2D4.Plaq4D (symL Lx Ly Lz T)}, isPosPlaq4D p →
      plaqAngle4D (mergeConfig4D u0 u1 u2) p = plaqAngle4D (mergeConfig4D u0 u1 0) p := fun u1 u2 p hp =>
    plaqAngle4D_eq_of_eq_on_edges fun e he => by
      have hnn := hPosB hp e he; by_cases hm : isMidLink4D e; (rw [merge_mid _ _ _ hm, merge_mid _ _ _ hm])
      have hpe : isPosLink4D e := by by_contra hnp; exact hnn (isNeg_of_not hm hnp)
      rw [merge_pos _ _ _ hpe, merge_pos _ _ _ hpe]
  unfold boltzmann4D; rw [Finset.prod_congr rfl fun p _ => hTri p, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun p _ => by split_ifs with hp; exact congrArg (u1Weight β) (plaqAngle4D_eq_of_eq_on_edges fun e he => by have hm := hMidB hp e he; rw [merge_mid _ _ _ hm, merge_mid _ _ _ hm]); rfl
    · exact Finset.prod_congr rfl fun p _ => by split_ifs with hp; rw [hPos uP uM hp]; rfl
  · rw [← Equiv.prod_comp (reflectPlaq4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))]
    refine Finset.prod_congr rfl fun p _ => ?_; simp only [isNegPlaq4D_reflect_iff]; split_ifs with hp
    · have href : u1Weight β (plaqAngle4D (mergeConfig4D u0 uP uM) (reflectPlaq4D p)) = u1Weight β (plaqAngle4D (reflectConfig4D (mergeConfig4D u0 uP uM)) p) := by rw [plaqAngle4D_reflectConfig]; split_ifs; exact (u1Weight_neg β _).symm; rfl
      rw [href, reflectConfig4D_merge, hPos uM uP hp]
    · rfl
/-- Observable supported on the positive Euclidean time half `t ≥ T`, and OS bilinear form `⟨Θ F, G⟩_β`. -/
def SupportedInPosHalf4D (F : Config4D (symL Lx Ly Lz T) → ℝ) : Prop := ∀ u0 uP uM₁ uM₂, F (mergeConfig4D u0 uP uM₁) = F (mergeConfig4D u0 uP uM₂)
def osExpect4D (β : ℝ) (F G : Config4D (symL Lx Ly Lz T) → ℝ) : ℝ := (∫ U, boltzmann4D β U * F (reflectConfig4D U) * G U ∂(μConfig4D (symL Lx Ly Lz T))) / partitionFn4D (symL Lx Ly Lz T) β
theorem osExpect4D_const_one (β : ℝ) : osExpect4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β (fun _ => 1) (fun _ => 1) = 1 := by unfold osExpect4D; simp only [mul_one]; exact div_self (partitionFn4D_pos (symL Lx Ly Lz T) β).ne'
theorem osExpect4D_symm (β : ℝ) {F G : Config4D (symL Lx Ly Lz T) → ℝ} : osExpect4D β F G = osExpect4D β G F := by
  unfold osExpect4D; congr 1
  let sw : (MidConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T) ≃ᵐ (MidConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T) := (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
  have hmpSw : MeasurePreserving sw ((μMid4D Lx Ly Lz T).prod ((μPos4D Lx Ly Lz T).prod (μPos4D Lx Ly Lz T))) ((μMid4D Lx Ly Lz T).prod ((μPos4D Lx Ly Lz T).prod (μPos4D Lx Ly Lz T))) := (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := μPos4D Lx Ly Lz T) (ν := μPos4D Lx Ly Lz T))
  rw [← (mp_mergeConfig4DEquiv (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).integral_comp' (g := fun U => boltzmann4D β U * F (reflectConfig4D U) * G U), ← (mp_mergeConfig4DEquiv (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).integral_comp' (g := fun U => boltzmann4D β U * G (reflectConfig4D U) * F U), ← hmpSw.integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun ⟨u0, uP, uM⟩ => by
    change boltzmann4D β (mergeConfig4D u0 uM uP) * F (reflectConfig4D (mergeConfig4D u0 uM uP)) * G (mergeConfig4D u0 uM uP) = boltzmann4D β (mergeConfig4D u0 uP uM) * G (reflectConfig4D (mergeConfig4D u0 uP uM)) * F (mergeConfig4D u0 uP uM)
    rw [← reflectConfig4D_merge u0 uP uM, boltzmann4D_reflect, reflectConfig4D_invol]; ring)
/-- **Exact 4D Compact `U(1)` Osterwalder–Schrader Reflection Positivity** for every bounded measurable
positive-time observable `F` supported on `t ≥ T`. -/
theorem u1_4d_os_reflection_positivity (β : ℝ) {F : Config4D (symL Lx Ly Lz T) → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ U, |F U| ≤ C) (hF_supp : SupportedInPosHalf4D F) : 0 ≤ osExpect4D β F F := by
  refine div_nonneg ?_ (partitionFn4D_pos (symL Lx Ly Lz T) β).le
  obtain ⟨C, hC⟩ := hF_bdd; have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hBmax : ∀ U : Config4D (symL Lx Ly Lz T), |boltzmann4D β U| ≤ Real.exp |β| ^ Fintype.card (Z2D4.Plaq4D (symL Lx Ly Lz T)) := fun U => by
    rw [abs_of_pos (boltzmann4D_pos β U), boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => (u1Weight_pos β _).le) fun p _ => (u1Weight_abs_bounds β (plaqAngle4D U p)).2
  let M : ℝ := Real.exp |β| ^ Fintype.card (Z2D4.Plaq4D (symL Lx Ly Lz T)) * C ^ 2
  let G : MidConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T → ℝ := fun t => boltzmann4D β (mergeConfig4DEquiv Lx Ly Lz T t) * F (reflectConfig4D (mergeConfig4DEquiv Lx Ly Lz T t)) * F (mergeConfig4DEquiv Lx Ly Lz T t)
  have hMeasRef : Measurable (reflectConfig4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) := measurable_pi_lambda _ fun e => by
    change Measurable fun U : Config4D (symL Lx Ly Lz T) => if e.1 = 3 then -U (reflectLink4D e) else U (reflectLink4D e)
    split_ifs; exact continuous_neg.measurable.comp (measurable_pi_apply (reflectLink4D e)); exact measurable_pi_apply (reflectLink4D e)
  have hG_int : Integrable G ((μMid4D Lx Ly Lz T).prod ((μPos4D Lx Ly Lz T).prod (μPos4D Lx Ly Lz T))) := by
    have hm : Measurable G := (((continuous_boltzmann4D β).measurable.comp (mergeConfig4DEquiv Lx Ly Lz T).measurable).mul ((hF_meas.comp hMeasRef).comp (mergeConfig4DEquiv Lx Ly Lz T).measurable)).mul (hF_meas.comp (mergeConfig4DEquiv Lx Ly Lz T).measurable)
    refine Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ Real.exp |β| ^ Fintype.card (Z2D4.Plaq4D (symL Lx Ly Lz T)) * C * C := mul_le_mul (mul_le_mul (hBmax _) (hC _) (abs_nonneg _) (by positivity)) (hC _) (abs_nonneg _) (mul_nonneg (by positivity) hC0)
      _ = M := by dsimp only [M]; ring
  have hrew : (∫ U, boltzmann4D β U * F (reflectConfig4D U) * F U ∂(μConfig4D (symL Lx Ly Lz T))) =
      ∫ u0, midWeight4D β u0 * (∫ uP, posWeight4D β u0 uP * F (mergeConfig4D u0 uP 0) ∂(μPos4D Lx Ly Lz T)) ^ 2 ∂(μMid4D Lx Ly Lz T) := by
    rw [← (mp_mergeConfig4DEquiv (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).integral_comp' (g := fun U => boltzmann4D β U * F (reflectConfig4D U) * F U), integral_prod G hG_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u0 => ?_); dsimp only
    have hslice : (fun p : PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => G (u0, p)) = fun p => midWeight4D β u0 * ((posWeight4D β u0 p.1 * F (mergeConfig4D u0 p.1 0)) * (posWeight4D β u0 p.2 * F (mergeConfig4D u0 p.2 0))) :=
      funext fun ⟨uP, uM⟩ => by dsimp only [G, mergeConfig4DEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]; rw [boltzmann4D_split, reflectConfig4D_merge, hF_supp u0 uM uP 0, hF_supp u0 uP uM 0]; ring
    rw [hslice, integral_const_mul, integral_prod_mul (μ := μPos4D Lx Ly Lz T) (ν := μPos4D Lx Ly Lz T) (fun uP => posWeight4D β u0 uP * F (mergeConfig4D u0 uP 0)) (fun uM => posWeight4D β u0 uM * F (mergeConfig4D u0 uM 0)), sq]
  rw [hrew]; exact integral_nonneg fun u0 => mul_nonneg (midWeight4D_pos β u0).le (sq_nonneg _)
/-- Corollary: exact 4D `U(1)` OS reflection positivity for every continuous positive-time observable. -/
theorem u1_4d_os_reflection_positivity_continuous (β : ℝ) {F : Config4D (symL Lx Ly Lz T) → ℝ} (hF_cont : Continuous F) (hF_supp : SupportedInPosHalf4D F) : 0 ≤ osExpect4D β F F := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  exact u1_4d_os_reflection_positivity β hF_cont.measurable ⟨C, fun U => by simpa [Real.norm_eq_abs] using hC U (Set.mem_univ U)⟩ hF_supp

end ReflectionPositivity

end
end EverythingIsALie.LatticeGauge.U1D4Strong
