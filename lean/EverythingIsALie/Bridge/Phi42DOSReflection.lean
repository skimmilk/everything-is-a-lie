/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DNelsonEstimate
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Osterwalder–Schrader Time Reflection, 1D Green's Function, and Smeared GFF Functionals

Constructs exact Euclidean time reflection on `T² = [0, 1]²` and on GFF Fourier-mode samples,
proves the exact rank-2 factorization of the 1D periodic massive Green's function, and establishes
exact Gaussian characteristic functionals for continuum smeared fields:

1. **Euclidean time reflection (`timeReflect`, `gffTimeReflect`):** defines `(t, x) ↦ (1 - t, x)`
   and its exact Fourier-mode involution `gffTimeReflect`, proving
   `gffCutoff N (gffTimeReflect ω) x = gffCutoff N ω (timeReflect x)` and
   `MeasurePreserving gffTimeReflect (gffMeasure m hm) (gffMeasure m hm)`.
2. **Exact 1D periodic massive Green's function (`hasSum_green1D`, `green1D_reflected_eq`):**
   proves `∑' k : ℤ, ((2π k)² + ω²)⁻¹ cos(2π k u) = (e^{-ω u} + e^{-ω(1-u)}) / (2ω(1 - e^{-ω}))`
   for `u ∈ [0, 1]` and its rank-2 positive-semidefinite factorization at `u = 1 - (t + s)`.
3. **Continuum smeared GFF (`PosTimeTest`, `phiSmeared`, `integral_cexp_phiSmeared`):** defines
   positive-time test functions and proves `E[exp(i φ(f))] = exp(-E[φ(f)²] / 2)`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Euclidean Time Reflection on `T²` and Measure-Preserving Mode Involution -/

/-- Euclidean time reflection `(t, x) ↦ (1 - t, x)` on `T² = [0, 1]²`. -/
def timeReflect (x : ℝ × ℝ) : ℝ × ℝ := (1 - x.1, x.2)

/-- Positive-time half-torus `[0, 1/2] × [0, 1] ⊆ unitSquare`. -/
def posHalfSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1

/-- Indicator function `1_{[0, 1/2] × [0, 1]}` of the positive-time half-torus. -/
def posHalfInd : ℝ × ℝ → ℝ := Set.indicator posHalfSquare (fun _ => 1)

theorem measurableSet_posHalfSquare : MeasurableSet posHalfSquare := measurableSet_Icc.prod measurableSet_Icc
theorem measurable_posHalfInd : Measurable posHalfInd := measurable_const.indicator measurableSet_posHalfSquare
theorem abs_posHalfInd_le (x : ℝ × ℝ) : |posHalfInd x| ≤ 1 := by unfold posHalfInd; by_cases h : x ∈ posHalfSquare <;> simp [h]
theorem posHalfInd_nonneg (x : ℝ × ℝ) : 0 ≤ posHalfInd x := by unfold posHalfInd; by_cases h : x ∈ posHalfSquare <;> simp [h]
theorem posHalfInd_le_one (x : ℝ × ℝ) : posHalfInd x ≤ 1 := by unfold posHalfInd; by_cases h : x ∈ posHalfSquare <;> simp [h]
theorem timeReflect_involutive : Function.Involutive timeReflect := fun ⟨_, _⟩ => by simp [timeReflect]
theorem timeReflect_mem_unitSquare {x : ℝ × ℝ} : timeReflect x ∈ unitSquare ↔ x ∈ unitSquare := by
  simp only [timeReflect, unitSquare, Set.mem_prod, Set.mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- Fourier-mode permutation induced by time reflection `(t, x) ↦ (1 - t, x)`. -/
def modeTimeFlip (k : ℤ × ℤ) : ℤ × ℤ := if k.1 = 0 then k else (k.1, -k.2)
/-- Fourier-mode sign `±1` induced by time reflection `(t, x) ↦ (1 - t, x)`. -/
def modeTimeSign (k : ℤ × ℤ) : ℝ := if k.1 < 0 then -1 else 1
theorem modeTimeFlip_involutive : Function.Involutive modeTimeFlip := fun ⟨a, _⟩ => by unfold modeTimeFlip; by_cases ha : a = 0 <;> simp [ha]
theorem modeTimeSign_flip (k : ℤ × ℤ) : modeTimeSign (modeTimeFlip k) = modeTimeSign k := by unfold modeTimeSign modeTimeFlip; by_cases h : k.1 = 0 <;> simp [h]
theorem modeTimeSign_sq (k : ℤ × ℤ) : modeTimeSign k * modeTimeSign k = 1 := by unfold modeTimeSign; split_ifs <;> norm_num
theorem gffEig_modeTimeFlip (m : ℝ) (k : ℤ × ℤ) : gffEig m (modeTimeFlip k) = gffEig m k := by unfold gffEig modeTimeFlip; by_cases h : k.1 = 0 <;> simp [h]
theorem modeTimeFlip_mem_box2D {N : ℕ} {k : ℤ × ℤ} (hk : k ∈ box2D N) : modeTimeFlip k ∈ box2D N := by
  unfold modeTimeFlip; simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢
  by_cases h : k.1 = 0
  · simp [h, hk]
  · simp only [h, ↓reduceIte]; omega

/-- Exact transformation of the real Fourier basis under time reflection `(t, x) ↦ (1 - t, x)`. -/
theorem fourierBasis2D_timeReflect (k : ℤ × ℤ) (x : ℝ × ℝ) :
    fourierBasis2D k (timeReflect x) = modeTimeSign k * fourierBasis2D (modeTimeFlip k) x := by
  rcases k with ⟨a, b⟩
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hpos1 : ¬ isPosMode2D (a, b) := by simp [isPosMode2D]; omega
    have hpos2 : isPosMode2D (-(a, b)) := by simp [isPosMode2D]; omega
    have hpos3 : ¬ isPosMode2D (a, -b) := by simp [isPosMode2D]; omega
    have hpos4 : isPosMode2D (-(a, -b)) := by simp [isPosMode2D]; omega
    have ha0 : a ≠ 0 := ne_of_lt ha
    simp only [fourierBasis2D, timeReflect, modeTimeSign, modeTimeFlip, ha, ha0, hpos1, hpos2,
      hpos3, hpos4, ↓reduceIte, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    have harg : 2 * Real.pi * (-(a : ℝ) * (1 - x.1) + -(b : ℝ) * x.2) =
        -(2 * Real.pi * (-(a : ℝ) * x.1 + (b : ℝ) * x.2)) + ((-a : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [Int.cast_neg]; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_neg]; ring
  · simp only [fourierBasis2D, timeReflect, modeTimeSign, modeTimeFlip, lt_irrefl, ↓reduceIte, one_mul]
    split_ifs <;> simp
  · have hpos1 : isPosMode2D (a, b) := by simp [isPosMode2D, ha]
    have hpos2 : isPosMode2D (a, -b) := by simp [isPosMode2D, ha]
    have ha0 : a ≠ 0 := ne_of_gt ha
    have ha_not_lt : ¬ a < 0 := not_lt.mpr ha.le
    simp only [fourierBasis2D, timeReflect, modeTimeSign, modeTimeFlip, ha_not_lt, ha0, hpos1, hpos2,
      ↓reduceIte, one_mul, Int.cast_neg]
    have harg : 2 * Real.pi * ((a : ℝ) * (1 - x.1) + (b : ℝ) * x.2) =
        -(2 * Real.pi * ((a : ℝ) * x.1 + -(b : ℝ) * x.2)) + (a : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Time-reflection involution `Θ` on GFF Fourier-mode samples `GFFSample = (ℤ × ℤ) → ℝ`. -/
def gffTimeReflect (ω : GFFSample) : GFFSample :=
  fun k => modeTimeSign k * ω (modeTimeFlip k)

theorem measurable_gffTimeReflect : Measurable gffTimeReflect :=
  measurable_pi_lambda _ fun k => measurable_const.mul (measurable_pi_apply (modeTimeFlip k))

theorem gffTimeReflect_involutive : Function.Involutive gffTimeReflect := fun ω => funext fun k => by
  simp only [gffTimeReflect, modeTimeSign_flip, modeTimeFlip_involutive k, ← mul_assoc,
    modeTimeSign_sq, one_mul]

/-- Exact equivariance of UV-cutoff GFF fields under time reflection:
`φ_N(Θ ω, x) = φ_N(ω, θ x)`. -/
theorem gffCutoff_timeReflect (N : ℕ) (ω : GFFSample) (x : ℝ × ℝ) :
    gffCutoff N (gffTimeReflect ω) x = gffCutoff N ω (timeReflect x) := by
  unfold gffCutoff gffTimeReflect
  refine Finset.sum_nbij modeTimeFlip (fun _ hk => modeTimeFlip_mem_box2D hk)
    (fun _ _ _ _ h => modeTimeFlip_involutive.injective h)
    (fun k hk => ⟨modeTimeFlip k, modeTimeFlip_mem_box2D hk, modeTimeFlip_involutive k⟩)
    fun k _ => ?_
  rw [fourierBasis2D_timeReflect, modeTimeFlip_involutive k, modeTimeSign_flip]; ring

/-- **Time-reflection invariance of the 2D massive GFF measure.** -/
theorem measurePreserving_gffTimeReflect (m : ℝ) (hm : 0 < m) :
    MeasurePreserving gffTimeReflect (gffMeasure m hm) (gffMeasure m hm) := by
  refine ⟨measurable_gffTimeReflect, ?_⟩
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := modeTimeFlip_involutive.toPerm
  have hvar : ∀ k : ℤ × ℤ, gffModeVar m hm (e k) = gffModeVar m hm k := fun k =>
    Subtype.ext (by simp [gffModeVar, e, gffEig_modeTimeFlip])
  have hcomp : gffTimeReflect = (fun ω k => modeTimeSign k * ω k) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e) := funext fun ω => funext fun k => by
    change modeTimeSign k * ω (modeTimeFlip k) =
      modeTimeSign k * (Equiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e ω k)
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp [e, Function.Involutive.toPerm_symm]
  have hm1 : Measurable (fun (ω : GFFSample) (k : ℤ × ℤ) => modeTimeSign k * ω k) :=
    measurable_pi_lambda _ fun k => measurable_const.mul (measurable_pi_apply k)
  rw [hcomp, ← Measure.map_map hm1 (MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e).measurable]
  have hperm : (gffMeasure m hm).map (MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e) =
      gffMeasure m hm := by
    unfold gffMeasure
    have hmu : (fun k => gaussianReal 0 (gffModeVar m hm k)) =
        fun k => gaussianReal 0 (gffModeVar m hm (e k)) := funext fun k => by rw [hvar k]
    conv_lhs => rw [hmu]
    exact Measure.infinitePi_map_piCongrLeft (fun k => gaussianReal 0 (gffModeVar m hm k)) e
  rw [hperm]; unfold gffMeasure
  rw [Measure.infinitePi_map_pi (f := fun k x => modeTimeSign k * x)
    (μ := fun k => gaussianReal 0 (gffModeVar m hm k)) (fun _ => measurable_const.mul measurable_id)]
  refine congrArg Measure.infinitePi (funext fun k => ?_)
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1; apply Subtype.ext; simp [sq, modeTimeSign_sq]

/-- Integral change-of-variables under `timeReflect` on `unitSquare = [0, 1]²`. -/
theorem integral_unitSquare_timeReflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : IntegrableOn f unitSquare volume) :
    ∫ x in unitSquare, f (timeReflect x) = ∫ x in unitSquare, f x := by
  have hmeas_tr : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hcomp_int : IntegrableOn (fun x => f (timeReflect x)) unitSquare volume := by
    have hpre : timeReflect ⁻¹' unitSquare = unitSquare := Set.ext fun _ => timeReflect_mem_unitSquare
    have h1 : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
      Measure.measurePreserving_sub_left volume (1 : ℝ)
    have htr_vol : MeasurePreserving timeReflect volume volume := by
      rw [Measure.volume_eq_prod]; exact h1.prod (MeasurePreserving.id volume)
    have := (htr_vol.integrableOn_comp_preimage (MeasurableEquiv.ofInvolutive timeReflect
      timeReflect_involutive hmeas_tr).measurableEmbedding (s := unitSquare) (f := f)).mpr hf
    rwa [hpre] at this
  rw [integral_unitSquare_eq hcomp_int, integral_unitSquare_eq hf]
  simpa [timeReflect] using intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => ∫ x₂ in (0 : ℝ)..1, f (t, x₂)) (1 : ℝ) (a := 0) (b := 1)

theorem wickSmeared_timeReflect (m : ℝ) (N n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    (ω : GFFSample) :
    wickSmeared m N n f (gffTimeReflect ω) = wickSmeared m N n (fun x => f (timeReflect x)) ω := by
  unfold wickSmeared
  have hrew : (fun x => wickPoly n (gffVar m N) (gffCutoff N (gffTimeReflect ω) x) * f x) =
      fun x => wickPoly n (gffVar m N) (gffCutoff N ω (timeReflect x)) * f (timeReflect (timeReflect x)) :=
    funext fun x => by rw [gffCutoff_timeReflect, timeReflect_involutive]
  rw [hrew]
  have hcont : Continuous fun x : ℝ × ℝ => wickPoly n (gffVar m N) (gffCutoff N ω x) :=
    (continuous_wickPoly n _).comp (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_fourierBasis2D k))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn
    hcont.continuousOn
  have hint : IntegrableOn (fun x => wickPoly n (gffVar m N) (gffCutoff N ω x) * f (timeReflect x))
      unitSquare volume := by
    refine (integrableOn_const (C := max C 0 * M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hcont.measurable.mul (hf_meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hCx : |wickPoly n (gffVar m N) (gffCutoff N ω x)| ≤ max C 0 :=
      (by simpa [Real.norm_eq_abs] using hC x hx : |wickPoly n (gffVar m N) (gffCutoff N ω x)| ≤ C).trans (le_max_left C 0)
    exact mul_le_mul hCx (hf_bd (timeReflect x) (timeReflect_mem_unitSquare.mpr hx)) (abs_nonneg _) (le_max_right C 0)
  exact integral_unitSquare_timeReflect hint

/-! ### 2. Exact 1D Periodic Massive Green's Function Fourier Series and Rank-2 Factorization -/

/-- Exact 1D periodic massive Green's function on `[0, 1]` with mass `ω > 0`. -/
def green1D (ω u : ℝ) : ℝ :=
  (Real.exp (-ω * u) + Real.exp (-ω * (1 - u))) / (2 * ω * (1 - Real.exp (-ω)))

/-- First rank-1 factor `φ₁(ω, t)` of `G_ω(1 - (t + s))`. -/
def green1DPhi1 (ω t : ℝ) : ℝ :=
  Real.exp (-ω * (1 / 2 - t)) / Real.sqrt (2 * ω * (1 - Real.exp (-ω)))

/-- Second rank-1 factor `φ₂(ω, t)` of `G_ω(1 - (t + s))`. -/
def green1DPhi2 (ω t : ℝ) : ℝ :=
  Real.exp (-ω * t) / Real.sqrt (2 * ω * (1 - Real.exp (-ω)))

theorem green1D_reflected_eq {ω : ℝ} (hω : 0 < ω) (t s : ℝ) :
    green1D ω (1 - (t + s)) = green1DPhi1 ω t * green1DPhi1 ω s + green1DPhi2 ω t * green1DPhi2 ω s := by
  have hden : 0 < 2 * ω * (1 - Real.exp (-ω)) :=
    mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  unfold green1D green1DPhi1 green1DPhi2
  rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt hden.le, ← add_div,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; congr 1 <;> (congr 1; ring)

theorem integral_green1DPhi_sq {ω : ℝ} (hω : 0 < ω) :
    (∫ t in (0 : ℝ)..(1 / 2), (green1DPhi1 ω t) ^ 2 = (4 * ω ^ 2)⁻¹) ∧
    (∫ t in (0 : ℝ)..(1 / 2), (green1DPhi2 ω t) ^ 2 = (4 * ω ^ 2)⁻¹) := by
  have hden : 0 < 2 * ω * (1 - Real.exp (-ω)) :=
    mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have h1e : 1 - Real.exp (-ω) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), Real.exp (2 * ω * t - ω) = (1 - Real.exp (-ω)) / (2 * ω) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.exp (2 * ω * t - ω) / (2 * ω)) (f' := fun t => Real.exp (2 * ω * t - ω))
      (a := 0) (b := 1 / 2) (fun t _ => by
        have hd : HasDerivAt (fun s => 2 * ω * s - ω) (2 * ω) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * ω)).sub_const ω
        simpa [mul_div_cancel_right₀ _ (by positivity : 2 * ω ≠ 0)] using (hd.exp).div_const (2 * ω))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [hftc]; ring_nf; rw [Real.exp_zero]; field_simp [hω.ne']
  have h2 : ∫ t in (0 : ℝ)..(1 / 2), Real.exp (-2 * ω * t) = (1 - Real.exp (-ω)) / (2 * ω) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -Real.exp (-2 * ω * t) / (2 * ω)) (f' := fun t => Real.exp (-2 * ω * t))
      (a := 0) (b := 1 / 2) (fun t _ => by
        have hd : HasDerivAt (fun s => -2 * ω * s) (-2 * ω) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 * ω)
        exact ((hd.exp).neg.div_const (2 * ω)).congr_deriv (by field_simp [hω.ne']))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [hftc]; ring_nf; rw [Real.exp_zero]; field_simp [hω.ne']
  refine ⟨?_, ?_⟩
  · rw [show (fun t => (green1DPhi1 ω t) ^ 2) = fun t => Real.exp (2 * ω * t - ω) / (2 * ω * (1 - Real.exp (-ω))) from
      funext fun t => by unfold green1DPhi1; rw [div_pow, Real.sq_sqrt hden.le, ← Real.exp_nat_mul]; congr 2; push_cast; ring,
      intervalIntegral.integral_div, h1]; field_simp [hω.ne', h1e]; norm_num
  · rw [show (fun t => (green1DPhi2 ω t) ^ 2) = fun t => Real.exp (-2 * ω * t) / (2 * ω * (1 - Real.exp (-ω))) from
      funext fun t => by unfold green1DPhi2; rw [div_pow, Real.sq_sqrt hden.le, ← Real.exp_nat_mul]; congr 2; push_cast; ring,
      intervalIntegral.integral_div, h2]; field_simp [hω.ne', h1e]; norm_num

theorem summable_inv_two_pi_sq_add {ω : ℝ} (hω : 0 < ω) :
    Summable (fun k : ℤ => ((2 * Real.pi * (k : ℝ)) ^ 2 + ω ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((2 * Real.pi * (n : ℝ)) ^ 2 + ω ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    have hp2 : Summable (fun n : ℕ => ((2 * Real.pi) ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective 1)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hp2
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    push_cast; nlinarith [sq_nonneg ω]
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
  simp [hnat]

/-- **Exact Fourier series of the 1D periodic massive Green's function on `[0, 1]`.** -/
theorem hasSum_green1D {ω : ℝ} (hω : 0 < ω) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℤ => ((2 * Real.pi * (k : ℝ)) ^ 2 + ω ^ 2)⁻¹ * Real.cos (2 * Real.pi * (k : ℝ) * u))
      (green1D ω u) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h1eq0 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
  let g_real : ℝ → ℂ := fun t => (green1D ω t : ℂ)
  have hg_cont : ContinuousOn g_real (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.comp (by unfold green1D; fun_prop : Continuous (green1D ω))).continuousOn
  have hg_end : g_real 0 = g_real (0 + 1) := by simp [g_real, green1D, add_comm]
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 g_real, AddCircle.liftIco_continuous hg_end (by simp [hg_cont])⟩
  have hG_coeff : ∀ k : ℤ, fourierCoeff G k = ((((2 * Real.pi * (k : ℝ)) ^ 2 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral G k 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    have he2pi : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ))) = 1 := by
      rw [show -(2 * Real.pi * Complex.I * (k : ℂ)) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        (@fourier 1 (-k) (x : AddCircle (1 : ℝ))) • G (x : AddCircle (1 : ℝ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (green1D ω x : ℂ) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      by_cases hx1 : x = 1
      · subst hx1
        change (@fourier 1 (-k) ((1 : ℝ) : AddCircle (1 : ℝ))) * G ((1 : ℝ) : AddCircle (1 : ℝ)) = _
        rw [h1eq0]
        change (@fourier 1 (-k) ((0 : ℝ) : AddCircle (1 : ℝ))) *
          AddCircle.liftIco 1 0 g_real ((0 : ℝ) : AddCircle (1 : ℝ)) = _
        rw [AddCircle.liftIco_coe_apply (by simp : (0 : ℝ) ∈ Set.Ico 0 (0 + 1)), fourier_coe_apply]
        simp [g_real, green1D, he2pi, add_comm]
      · have hx_ico : x ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hx.1, by rw [zero_add]; exact lt_of_le_of_ne hx.2 hx1⟩
        change (@fourier 1 (-k) (x : AddCircle (1 : ℝ))) *
          AddCircle.liftIco 1 0 g_real (x : AddCircle (1 : ℝ)) = _
        rw [AddCircle.liftIco_coe_apply hx_ico, fourier_coe_apply]
        congr 1; congr 1; push_cast; ring
    rw [intervalIntegral.integral_congr hcongr]
    set a1 : ℂ := -(ω : ℂ) - 2 * Real.pi * Complex.I * (k : ℂ)
    set a2 : ℂ := (ω : ℂ) - 2 * Real.pi * Complex.I * (k : ℂ)
    have ha1_ne : a1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [a1] at this; linarith
    have ha2_ne : a2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [a2] at this; linarith
    have hcexp_ftc : ∀ c : ℂ, c ≠ 0 → ∫ x in (0 : ℝ)..1, Complex.exp (c * (x : ℂ)) = (Complex.exp c - 1) / c := fun c hc => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (f' := fun x : ℝ => Complex.exp (c * (x : ℂ))) (a := 0) (b := 1) (fun x _ => by
          have hd : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c x := by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
          simpa [mul_div_cancel_right₀ _ hc] using (hd.cexp).div_const c) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [hftc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero, ← sub_div]
    have hI1 : ∫ x in (0 : ℝ)..1, Complex.exp (a1 * (x : ℂ)) = (Complex.exp (-(ω : ℂ)) - 1) / a1 := by
      rw [hcexp_ftc a1 ha1_ne]; congr 1; simp only [a1, sub_eq_add_neg, Complex.exp_add, he2pi, mul_one]
    have hI2 : ∫ x in (0 : ℝ)..1, Complex.exp (-(ω : ℂ)) * Complex.exp (a2 * (x : ℂ)) =
        (1 - Complex.exp (-(ω : ℂ))) / a2 := by
      rw [intervalIntegral.integral_const_mul, hcexp_ftc a2 ha2_ne]
      have he : Complex.exp a2 = Complex.exp (ω : ℂ) := by simp only [a2, sub_eq_add_neg, Complex.exp_add, he2pi, mul_one]
      rw [he, mul_div_assoc', mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [show (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (green1D ω x : ℂ)) =
        fun x : ℝ => (Complex.exp (a1 * (x : ℂ)) + Complex.exp (-(ω : ℂ)) * Complex.exp (a2 * (x : ℂ))) /
          (2 * (ω : ℂ) * (1 - Complex.exp (-(ω : ℂ)))) from funext fun x => by
      simp only [green1D]; push_cast
      rw [mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; congr 1
      · congr 1; simp only [a1]; ring
      · congr 1; simp only [a2]; ring,
      intervalIntegral.integral_div,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), hI1, hI2]
    have hprod : a1 * a2 = -((((2 * Real.pi * (k : ℝ)) ^ 2 + ω ^ 2 : ℝ) : ℂ)) := by
      simp only [a1, a2]; push_cast
      linear_combination ((2 * Real.pi * (k : ℂ)) ^ 2) * Complex.I_sq
    have hdiff : a1 - a2 = -2 * (ω : ℂ) := by simp only [a1, a2]; ring
    have hden_ne : (2 * (ω : ℂ) * (1 - Complex.exp (-(ω : ℂ)))) ≠ 0 := by
      exact_mod_cast (mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))).ne'
    have hden2 : ((((2 * Real.pi * (k : ℝ)) ^ 2 + ω ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi * (k : ℝ)) ^ 2 + ω ^ 2).ne'
    have hsub1 : (1 - Complex.exp (-(ω : ℂ))) ≠ 0 := by
      exact_mod_cast (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have hnum : (Complex.exp (-(ω : ℂ)) - 1) / a1 + (1 - Complex.exp (-(ω : ℂ))) / a2 =
        (1 - Complex.exp (-(ω : ℂ))) * (a1 - a2) / (a1 * a2) := by
      field_simp [ha1_ne, ha2_ne]; ring
    rw [hnum, hdiff, hprod]; push_cast; field_simp [hden_ne, hden2, hsub1, hωc]
  have hsum_coeff : Summable (fourierCoeff G) :=
    (Complex.summable_ofReal.mpr (summable_inv_two_pi_sq_add hω)).congr fun k => (hG_coeff k).symm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (u : AddCircle (1 : ℝ))
  have hval : G (u : AddCircle (1 : ℝ)) = (green1D ω u : ℂ) := by
    by_cases hu1 : u = 1
    · subst hu1
      change AddCircle.liftIco 1 0 g_real ((1 : ℝ) : AddCircle (1 : ℝ)) = _
      rw [h1eq0, AddCircle.liftIco_coe_apply (by simp : (0 : ℝ) ∈ Set.Ico 0 (0 + 1))]
      simp only [g_real, green1D]; congr 2; ring_nf
    · exact AddCircle.liftIco_coe_apply (f := g_real) ⟨hu.1, by rw [zero_add]; exact lt_of_le_of_ne hu.2 hu1⟩
  rw [hval] at hpt
  refine (Complex.reCLM.hasSum hpt).congr_fun fun k => ?_
  simp only [Complex.reCLM_apply, smul_eq_mul, hG_coeff, fourier_coe_apply]
  rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]

/-! ### 3. Smeared Fields, Reflected Covariance PSD, and Free GFF OS Reflection Positivity -/

/-- Bounded measurable positive-time test function supported on `[0, 1/2] × [0, 1]`. -/
structure PosTimeTest where
  toFun : ℝ × ℝ → ℝ
  measurable : Measurable toFun
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le : ∀ x ∈ unitSquare, |toFun x| ≤ bound
  support_pos : ∀ x ∈ unitSquare, 1 / 2 < x.1 → toFun x = 0

/-- Continuum smeared 2D massive GFF field `φ(f)` for any bounded measurable `f` on `unitSquare`. -/
def phiSmeared (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) : GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd)).mk _

theorem measurable_phiSmeared (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    Measurable (phiSmeared m hm hf_meas hM hf_bd) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem phiSmeared_ae_eq (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    phiSmeared m hm hf_meas hM hf_bd =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-- Smeared 2D massive GFF field evaluated on a `PosTimeTest`. -/
def phiSmearedPos (m : ℝ) (hm : 0 < m) (f : PosTimeTest) : GFFSample → ℝ :=
  phiSmeared m hm f.measurable f.bound_nonneg f.abs_le

/-- Exact Gaussian characteristic functional `E[exp (i φ(f))] = exp (-E[φ(f)²] / 2)`. -/
theorem integral_cexp_phiSmeared (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ∫ ω, Complex.exp (Complex.I * (phiSmeared m hm hf_meas hM hf_bd ω : ℂ)) ∂gffMeasure m hm =
      Complex.exp (-((∫ ω, (phiSmeared m hm hf_meas hM hf_bd ω) ^ 2 ∂gffMeasure m hm : ℝ) : ℂ) / 2) := by
  have hcf_N : ∀ N : ℕ,
      ∫ ω, Complex.exp (Complex.I * (wickSmeared m N 1 f ω : ℂ)) ∂gffMeasure m hm =
        Complex.exp (-((∫ ω, (wickSmeared m N 1 f ω) ^ 2 ∂gffMeasure m hm : ℝ) : ℂ) / 2) := by
    intro N
    let a : ℤ × ℤ → ℝ := fun k => ∫ x in unitSquare, fourierBasis2D k x * f x
    have hfk_int : ∀ k : ℤ × ℤ, IntegrableOn (fun x => fourierBasis2D k x * f x) unitSquare volume := fun k => by
      refine (integrableOn_const (C := Real.sqrt 2 * M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((continuous_fourierBasis2D k).measurable.mul hf_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_fourierBasis2D_le k x) (hf_bd x hx) (abs_nonneg _) (Real.sqrt_nonneg 2)
    have hlin : ∀ ω, wickSmeared m N 1 f ω = ∑ k ∈ box2D N, a k * ω k := fun ω => by
      unfold wickSmeared wickPoly gffCutoff
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ fun k _ => by
        simpa [mul_assoc] using (hfk_int k).const_mul (ω k)]
      exact Finset.sum_congr rfl fun k _ => by
        simp_rw [mul_assoc]; rw [integral_const_mul]; ring
    have hint_kl : ∀ k l : ℤ × ℤ, Integrable (fun ω : GFFSample => (a k * ω k) * (a l * ω l)) (gffMeasure m hm) :=
      fun k l => (((memLp_gff_eval m hm k 2 (by simp)).const_mul (a k)).integrable_mul
        ((memLp_gff_eval m hm l 2 (by simp)).const_mul (a l))).congr (Eventually.of_forall fun _ => rfl)
    have hvar : ∫ ω, (wickSmeared m N 1 f ω) ^ 2 ∂gffMeasure m hm =
        ∑ k ∈ box2D N, (a k) ^ 2 * (gffEig m k)⁻¹ := by
      simp_rw [hlin, sq, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_kl k l]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_finsetSum _ fun l _ => hint_kl k l]
      have hterm : ∀ l ∈ box2D N, ∫ ω, (a k * ω k) * (a l * ω l) ∂gffMeasure m hm =
          if l = k then (a k) ^ 2 * (gffEig m k)⁻¹ else 0 := fun l _ => by
        rw [show (fun ω : GFFSample => (a k * ω k) * (a l * ω l)) = fun ω => (a k * a l) * (ω k * ω l) from
          funext fun _ => by ring, integral_const_mul]
        by_cases hlk : l = k
        · subst hlk; rw [if_pos rfl, show (fun ω : GFFSample => ω l * ω l) = fun ω => (ω l) ^ 2 from
            funext fun _ => (sq _).symm, integral_gff_eval_sq]; ring
        · rw [if_neg hlk, integral_gff_eval_mul m hm (Ne.symm hlk), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk, sq]
    have hprod_eq : (fun ω => Complex.exp (Complex.I * (wickSmeared m N 1 f ω : ℂ))) =
        fun ω => ∏ k : box2D N, Complex.exp (Complex.I * ((a k.1 : ℂ) * (ω k.1 : ℂ))) := funext fun ω => by
      rw [hlin, ← Complex.exp_sum, Finset.univ_eq_attach, Finset.sum_attach (box2D N)
        (fun k => Complex.I * ((a k : ℂ) * (ω k : ℂ)))]
      congr 1; push_cast; rw [Finset.mul_sum]
    rw [hprod_eq, ((gff_iIndepFun m hm).precomp Subtype.val_injective).integral_fun_prod_comp
      (f := fun (k : box2D N) (x : ℝ) => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ))))
      (fun k => (measurable_pi_apply k.1).aemeasurable)
      (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)]
    have h1d : ∀ k : box2D N,
        ∫ ω, Complex.exp (Complex.I * ((a k.1 : ℂ) * (ω k.1 : ℂ))) ∂gffMeasure m hm =
          Complex.exp (-(((a k.1) ^ 2 * (gffEig m k.1)⁻¹ : ℝ) : ℂ) / 2) := fun k => by
      have hmap := integral_map (μ := gffMeasure m hm) (φ := fun ω : GFFSample => ω k.1)
        (measurable_pi_apply k.1).aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ)))).aestronglyMeasurable
      rw [gffMeasure_map_eval] at hmap; rw [← hmap]
      have hcf := charFun_gaussianReal (μ := 0) (v := gffModeVar m hm k.1) (a k.1)
      rw [charFun_apply_real] at hcf
      have heq : (fun x : ℝ => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ)))) =
          fun x : ℝ => Complex.exp ((a k.1 : ℂ) * (x : ℂ) * Complex.I) := funext fun x => by
        congr 1; ring
      rw [heq, hcf]; congr 1
      have hv : (((gffModeVar m hm k.1 : ℝ) : ℂ)) = (((gffEig m k.1)⁻¹ : ℝ) : ℂ) := rfl
      rw [hv]; push_cast; ring
    simp_rw [h1d]
    rw [← Complex.exp_sum, Finset.univ_eq_attach, Finset.sum_attach (box2D N)
      (fun k => -(((a k) ^ 2 * (gffEig m k)⁻¹ : ℝ) : ℂ) / 2), hvar]
    congr 1; push_cast; rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      Complex.exp (-((∫ ω, (wickSmeared m N 1 f ω) ^ 2 ∂gffMeasure m hm : ℝ) : ℂ) / 2)) atTop
      (nhds (Complex.exp (-((∫ ω, (phiSmeared m hm hf_meas hM hf_bd ω) ^ 2 ∂gffMeasure m hm : ℝ) : ℂ) / 2))) := by
    have hL2 : Tendsto (fun N : ℕ => ∫ ω, (wickSmeared m N 1 f ω) ^ 2 ∂gffMeasure m hm) atTop
        (nhds (∫ ω, (phiSmeared m hm hf_meas hM hf_bd ω) ^ 2 ∂gffMeasure m hm)) := by
      have h1 : ∀ N, ∫ ω, (wickSmeared m N 1 f ω) ^ 2 ∂gffMeasure m hm =
          ‖wickSmearedLp m hm N 1 hf_meas hM hf_bd‖ ^ 2 := fun N => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared m hm N 1 hf_meas hM hf_bd 2 (by simp))] with ω hω
        dsimp only [wickSmearedLp]; rw [hω, RCLike.inner_apply, conj_trivial, sq]
      have h2 : ∫ ω, (phiSmeared m hm hf_meas hM hf_bd ω) ^ 2 ∂gffMeasure m hm =
          ‖wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [phiSmeared_ae_eq m hm hf_meas hM hf_bd] with ω hω
        rw [hω, RCLike.inner_apply, conj_trivial, sq]
      simp_rw [h1, h2]
      exact ((tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd).norm).pow 2
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((((Complex.continuous_ofReal.tendsto _).comp hL2).neg).div_const 2)
  have hlim_lhs : Tendsto (fun N : ℕ =>
      ∫ ω, Complex.exp (Complex.I * (wickSmeared m N 1 f ω : ℂ)) ∂gffMeasure m hm) atTop
      (nhds (∫ ω, Complex.exp (Complex.I * (phiSmeared m hm hf_meas hM hf_bd ω : ℂ)) ∂gffMeasure m hm)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hiN : Integrable (fun ω => Complex.exp (Complex.I * (wickSmeared m N 1 f ω : ℂ))) (gffMeasure m hm) := by
      refine (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (memLp_wickSmeared m hm N 1 hf_meas hM hf_bd 2 (by simp)).aestronglyMeasurable).const_mul Complex.I))
        (Eventually.of_forall fun ω => ?_)
      rw [show Complex.I * (wickSmeared m N 1 f ω : ℂ) = (wickSmeared m N 1 f ω : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    have hiL : Integrable (fun ω => Complex.exp (Complex.I * (phiSmeared m hm hf_meas hM hf_bd ω : ℂ))) (gffMeasure m hm) := by
      refine (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (measurable_phiSmeared m hm hf_meas hM hf_bd).aestronglyMeasurable).const_mul Complex.I))
        (Eventually.of_forall fun ω => ?_)
      rw [show Complex.I * (phiSmeared m hm hf_meas hM hf_bd ω : ℂ) = (phiSmeared m hm hf_meas hM hf_bd ω : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [← integral_sub hiN hiL]
    have hlip : ∀ a b : ℝ, ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := fun a b => by
      have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
          Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring; ring
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hnsq : ‖(Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1‖ ^ 2 ≤ |a - b| ^ 2 := by
        rw [show (Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1 =
            ((Real.cos (a - b) - 1 : ℝ) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I by push_cast; ring,
          Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        have htr : (Real.cos (a - b) - 1) * (Real.cos (a - b) - 1) +
            Real.sin (a - b) * Real.sin (a - b) = 4 * Real.sin ((a - b) / 2) ^ 2 := by
          have hc := Real.cos_two_mul' ((a - b) / 2); have hs := Real.sin_two_mul ((a - b) / 2)
          rw [show 2 * ((a - b) / 2) = a - b by ring] at hc hs
          rw [hc, hs]; nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
        rw [htr]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := (a - b) / 2)) 2
        rw [sq_abs, sq_abs, div_pow] at hsq; rw [sq_abs]; linarith
      nlinarith [norm_nonneg ((Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1), abs_nonneg (a - b)]
    have hdist_L1 : ∫ ω, |wickSmeared m N 1 f ω - phiSmeared m hm hf_meas hM hf_bd ω| ∂gffMeasure m hm ≤
        ‖wickSmearedLp m hm N 1 hf_meas hM hf_bd - wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd‖ := by
      have hL2sub : MemLp (fun ω => |wickSmeared m N 1 f ω - phiSmeared m hm hf_meas hM hf_bd ω|) 2 (gffMeasure m hm) :=
        ((memLp_wickSmeared m hm N 1 hf_meas hM hf_bd 2 (by simp)).sub
          ((Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm hf_meas hM hf_bd).symm)).norm
      let h1L2 : MemLp (fun _ : GFFSample => (1 : ℝ)) 2 (gffMeasure m hm) := memLp_const 1
      have hcs := abs_real_inner_le_norm (hL2sub.toLp _) (h1L2.toLp _)
      have hl : inner ℝ (hL2sub.toLp _) (h1L2.toLp _) =
          ∫ ω, |wickSmeared m N 1 f ω - phiSmeared m hm hf_meas hM hf_bd ω| ∂gffMeasure m hm := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hL2sub.coeFn_toLp, h1L2.coeFn_toLp] with ω h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul]
      have hn1 : ‖h1L2.toLp _‖ = 1 := by
        have hsq : ‖h1L2.toLp _‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def,
            integral_congr_ae (h1L2.coeFn_toLp.mono fun ω hω => by rw [hω, RCLike.inner_apply, conj_trivial, mul_one])]; simp
        nlinarith [norm_nonneg (h1L2.toLp _)]
      have hn2 : ‖hL2sub.toLp _‖ =
          ‖wickSmearedLp m hm N 1 hf_meas hM hf_bd - wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd‖ := by
        have hsq : ‖hL2sub.toLp _‖ ^ 2 =
            ‖wickSmearedLp m hm N 1 hf_meas hM hf_bd - wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hL2sub.coeFn_toLp, Lp.coeFn_sub (wickSmearedLp m hm N 1 hf_meas hM hf_bd)
              (wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd),
            MemLp.coeFn_toLp (memLp_wickSmeared m hm N 1 hf_meas hM hf_bd 2 (by simp)),
            phiSmeared_ae_eq m hm hf_meas hM hf_bd] with ω ha hsub h1 h2
          rw [ha, hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]
          rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, ← sq, sq_abs]
        nlinarith [norm_nonneg (hL2sub.toLp _), norm_nonneg (wickSmearedLp m hm N 1 hf_meas hM hf_bd -
            wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd)]
      rw [hl, hn1, hn2, mul_one] at hcs; exact (le_abs_self _).trans hcs
    calc ‖∫ ω, (Complex.exp (Complex.I * (wickSmeared m N 1 f ω : ℂ)) -
            Complex.exp (Complex.I * (phiSmeared m hm hf_meas hM hf_bd ω : ℂ))) ∂gffMeasure m hm‖
        ≤ ∫ ω, ‖Complex.exp (Complex.I * (wickSmeared m N 1 f ω : ℂ)) -
            Complex.exp (Complex.I * (phiSmeared m hm hf_meas hM hf_bd ω : ℂ))‖ ∂gffMeasure m hm :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |wickSmeared m N 1 f ω - phiSmeared m hm hf_meas hM hf_bd ω| ∂gffMeasure m hm :=
          integral_mono (hiN.sub hiL).norm
            (memLp_one_iff_integrable.mp (((memLp_wickSmeared m hm N 1 hf_meas hM hf_bd 2 (by simp)).sub
              ((Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm hf_meas hM hf_bd).symm)).norm.mono_exponent one_le_two))
            fun ω => hlip _ _
      _ ≤ ‖wickSmearedLp m hm N 1 hf_meas hM hf_bd - wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd‖ := hdist_L1
      _ < ε := by simpa [dist_eq_norm] using hN₀ N hN
  exact tendsto_nhds_unique (hlim_lhs.congr hcf_N) hlim_rhs

end

end EverythingIsALie.Bridge.Phi42D
